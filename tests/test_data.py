# Copyright 2026 The Capacity Atlas Authors
# SPDX-License-Identifier: Apache-2.0

import re
from copy import deepcopy
from pathlib import Path
from typing import Any

import pytest

from capacity_atlas.data import load_atlas
from capacity_atlas.validate import validate_atlas


def _lean_report() -> dict[str, Any]:
    atlas = load_atlas()
    declarations = []
    for problem in atlas.problems:
        formalization = problem.get("formalization", {})
        files = formalization.get("files", [])
        for claim in formalization.get("claims", []):
            entry = next(
                entry
                for entry in files
                if entry.get("role") == "claim" and entry.get("claim_id") == claim["id"]
            )
            declaration = entry["declaration"]
            contents = (atlas.root / entry["path"]).read_text(encoding="utf-8")
            token = re.escape(declaration.rsplit(".", 1)[-1])
            match = re.search(rf"\b(?:def|theorem|lemma)\s+{token}\b", contents)
            assert match is not None
            prefix = contents[: match.start()]
            metadata = prefix[prefix.rfind("@[") :]
            proposition = "capacity_proposition" in metadata
            locally_proved = "capacity_formal_proof" in metadata
            declarations.append(
                {
                    "declaration": declaration,
                    "module": "test",
                    "problemId": problem["id"],
                    "claimId": claim["id"],
                    "claimVersion": claim["version"],
                    "category": claim["category"],
                    "formalProof": locally_proved,
                    "proposition": proposition,
                    "test": claim["category"] == "test",
                    "axioms": [] if locally_proved or proposition else ["sorryAx"],
                }
            )
    return {"declarations": declarations, "errors": []}


def test_registry_is_valid() -> None:
    assert validate_atlas() == []


@pytest.mark.parametrize(
    "problem_id",
    [
        "finite-dmc-input-cost",
        "compound-discrete-memoryless-channel",
        "causal-state-information-channel",
        "discrete-memoryless-channel-with-feedback",
        "two-user-discrete-memoryless-mac",
        "finite-common-message-broadcast-channel",
    ],
)
@pytest.mark.parametrize("compiled", [False, True])
def test_local_capacity_proof_does_not_require_external_records(
    problem_id: str, compiled: bool
) -> None:
    atlas = deepcopy(load_atlas())
    formalization = atlas.problems_by_id[problem_id]["formalization"]
    formalization["proofs"] = []
    claim = next(claim for claim in formalization["claims"] if claim["id"] == "exact-capacity")
    assert claim["formal_status"] == "proved"

    report = _lean_report()
    assert validate_atlas(atlas, report if compiled else None) == []
    declaration = next(
        item
        for item in report["declarations"]
        if item["problemId"] == problem_id and item["claimId"] == claim["id"]
    )
    assert declaration["formalProof"] is True
    assert declaration["proposition"] is False


def test_registry_uses_controlled_axes() -> None:
    atlas = load_atlas()
    assert list(atlas.tag_axes) == ["model", "features", "quantity", "knowledge"]
    assert "AMS" not in str(atlas.tag_axes)
    assert not (atlas.root / "data" / "categories.yaml").exists()
    for problem in atlas.problems:
        assert "category" not in problem
        assert set(problem["tags"]) == set(atlas.tag_axes)
        assert problem["tags"]["model"]
        assert problem["tags"]["quantity"]
        assert problem["tags"]["knowledge"]
    knowledge = atlas.tag_values["knowledge"]
    assert "linear-encoder-only" in knowledge
    assert "linear-only" not in knowledge


def test_discussion_configuration_matches_the_enabled_repository() -> None:
    atlas = load_atlas()
    social = atlas.site["social"]
    giscus = social["giscus"]

    assert social["discussions_enabled"] is True
    assert giscus["enabled"] is True
    assert giscus["repo"] == "TomasOrtega/CapacityAtlas"
    assert giscus["repo_id"] == "R_kgDOTzuIlQ"
    assert giscus["category"] == "General"
    assert giscus["category_id"] == "DIC_kwDOTzuIlc4DDFDj"
    assert giscus["term_prefix"] == "capacityatlas:"
    assert giscus["strict"] is True


def test_formal_proof_must_match_claim_version() -> None:
    atlas = deepcopy(load_atlas())
    problem = atlas.problems_by_id["binary-symmetric-channel"]
    problem["formalization"]["proofs"] = [
        {
            "id": "example-proof",
            "claim_id": "operational-capacity",
            "status": "complete",
            "system": "Lean",
            "repository": "example/bsc-proof",
            "commit": "0" * 40,
            "url": f"https://github.com/example/bsc-proof/commit/{'0' * 40}",
            "file": "BSC/Main.lean",
            "declaration": "BSC.capacity",
            "claim_version": 1,
        }
    ]
    messages = [issue.message for issue in validate_atlas(atlas)]
    assert any("targets claim version 1, expected 2" in message for message in messages)


def test_formalized_entries_link_existing_declarations() -> None:
    atlas = load_atlas()
    formalized = [
        problem for problem in atlas.problems if problem["formalization"]["status"] != "none"
    ]
    assert formalized
    assert all(problem["formalization"]["files"] for problem in formalized)


def test_every_problem_statement_is_registered() -> None:
    atlas = load_atlas()
    registered = {
        (entry["path"], entry["declaration"].rsplit(".", 1)[-1])
        for problem in atlas.problems
        for entry in problem["formalization"]["files"]
        if entry["role"] == "claim"
    }
    declared: set[tuple[str, str]] = set()
    pattern = re.compile(
        r"@\[[^\]]*\bcapacity_statement\b[^\]]*\]\s*"
        r"(?:noncomputable\s+)?(?:def|theorem|lemma)\s+(\w+)",
        re.MULTILINE,
    )
    for layer in ("CapacityAtlas", "CapacityAtlasForMathlib", "CapacityAtlasUtil"):
        for lean_path in (atlas.root / "lean" / layer).rglob("*.lean"):
            relative = lean_path.relative_to(atlas.root).as_posix()
            contents = lean_path.read_text(encoding="utf-8")
            declared.update((relative, match.group(1)) for match in pattern.finditer(contents))

    assert declared == registered


def test_registered_statement_inventory_matches_expected_problems() -> None:
    atlas = load_atlas()
    expected = {
        "additive-white-gaussian-noise-channel",
        "amplitude-constrained-gaussian-channel",
        "arbitrarily-varying-discrete-memoryless-channel",
        "awgn-channel-with-feedback",
        "binary-deletion-channel",
        "binary-erasure-channel",
        "binary-memory-with-stuck-defects",
        "binary-skew-symmetric-broadcast-channel",
        "binary-symmetric-channel",
        "binary-z-channel",
        "blackwell-broadcast-channel",
        "broadcast-channel-confidential-messages",
        "causal-state-information-channel",
        "compound-discrete-memoryless-channel",
        "constrained-bec-with-feedback",
        "costa-dirty-paper-channel",
        "degraded-gaussian-broadcast-channel",
        "degraded-wiretap-channel",
        "directed-cycle-index-coding",
        "discrete-memoryless-channel",
        "discrete-memoryless-channel-with-feedback",
        "discrete-memoryless-two-way-channel",
        "erasure-wiretap-channel",
        "finite-common-message-broadcast-channel",
        "finite-dmc-decoder-state",
        "finite-dmc-input-cost",
        "finite-group-additive-noise-channel",
        "finite-group-markov-noise-channel",
        "five-cycle-index-coding",
        "gaussian-fading-receiver-state",
        "gaussian-mimo-broadcast-channel",
        "gaussian-mimo-channel",
        "gaussian-wiretap-channel",
        "gelfand-pinsker-channel",
        "general-finite-wiretap-channel",
        "general-relay-channel",
        "general-two-receiver-broadcast-channel",
        "general-two-user-interference-channel",
        "k-user-gaussian-interference-channel",
        "less-noisy-broadcast-channel",
        "modulo-additive-two-way-channel",
        "more-capable-broadcast-channel",
        "multiple-access-channel-with-feedback",
        "no-consecutive-ones-noiseless-channel",
        "noiseless-multicast-network",
        "noiseless-multisource-multicast-network",
        "noiseless-q-ary-channel",
        "pentagon-zero-error-channel",
        "physically-degraded-broadcast-channel",
        "physically-degraded-relay-channel",
        "primitive-relay-channel",
        "q-ary-symmetric-channel",
        "seven-cycle-zero-error-channel",
        "strong-interference-two-user-dmc",
        "sun-jafar-11-message-index-coding",
        "sun-jafar-six-message-groupcast-index-coding",
        "three-receiver-broadcast-degraded-message-sets",
        "trapdoor-channel-with-feedback",
        "trapdoor-channel-without-feedback",
        "two-user-discrete-memoryless-mac",
        "two-user-gaussian-mac",
        "two-user-gaussian-mac-with-feedback",
        "wireless-network-transport-capacity",
    }

    stated = {
        problem["id"]
        for problem in atlas.problems
        if problem["formalization"]["status"] == "stated"
    }

    assert stated == expected


def test_removed_statement_shells_are_definitions_only() -> None:
    atlas = load_atlas()
    # The remaining two models still lack concrete operational claims.
    # The other former shells now have code-level statements in CapacityAtlas.Claims.
    downgraded = {
        "binary-insertion-channel",
        "index-coding-at-most-five-messages",
    }

    for problem_id in downgraded:
        formalization = atlas.problems_by_id[problem_id]["formalization"]
        assert formalization["status"] == "definitions"
        assert formalization["claims"] == []


def test_formal_claims_have_independent_identity_and_status() -> None:
    atlas = load_atlas()
    claims = atlas.problems_by_id["sun-jafar-11-message-index-coding"]["formalization"]["claims"]
    claims_by_id = {claim["id"]: claim for claim in claims}

    assert claims_by_id["linear-achievability"]["kind"] == "achievability"
    assert claims_by_id["linear-achievability"]["category"] == "solved"
    assert claims_by_id["linear-achievability"]["formal_status"] == "stated"
    assert claims_by_id["exact-capacity"]["category"] == "open"
    assert claims_by_id["exact-capacity"]["formal_status"] == "stated"
    assert claims_by_id["internal-conflicts-exact"]["kind"] == "structural"
    assert claims_by_id["internal-conflicts-exact"]["category"] == "test"
    assert claims_by_id["internal-conflicts-exact"]["formal_status"] == "proved"


def test_linear_encoder_quantity_is_named_conservatively() -> None:
    atlas = load_atlas()
    for problem_id in (
        "sun-jafar-11-message-index-coding",
        "sun-jafar-six-message-groupcast-index-coding",
    ):
        problem = atlas.problems_by_id[problem_id]
        linear_bound = next(
            bound for bound in problem["bounds"] if bound["id"] == "linear-encoder-capacity"
        )
        assert linear_bound["direction"] == "linear-encoder-exact"
        assert "linear-encoder" in problem["capacity"]["notes"].lower()
        assert "arbitrary zero-error decoders" in problem["capacity"]["notes"].lower()

    issue_template = Path(".github/ISSUE_TEMPLATE/add_bound.yml").read_text(encoding="utf-8")
    assert "Linear-encoder-only exact result" in issue_template
    assert "Linear-only exact result" not in issue_template


def test_open_claim_requires_theorem_declaration() -> None:
    atlas = deepcopy(load_atlas())
    problem = atlas.problems_by_id["sun-jafar-11-message-index-coding"]
    files = problem["formalization"]["files"]
    problem["formalization"]["files"] = [
        entry for entry in files if entry.get("claim_id") != "exact-capacity"
    ]

    messages = [issue.message for issue in validate_atlas(atlas)]

    assert any(
        "formal claim 'exact-capacity' needs one theorem or lemma declaration" in message
        for message in messages
    )


def test_open_claim_cannot_be_formally_proved() -> None:
    atlas = deepcopy(load_atlas())
    problem = atlas.problems_by_id["binary-symmetric-channel"]
    claim = next(
        claim
        for claim in problem["formalization"]["claims"]
        if claim["id"] == "operational-capacity"
    )
    claim["category"] = "open"

    messages = [issue.message for issue in validate_atlas(atlas)]

    assert any(
        "open claim 'operational-capacity' cannot be formally proved" in message
        for message in messages
    )


def test_formally_stated_claim_requires_transitive_sorry() -> None:
    atlas = deepcopy(load_atlas())
    problem = atlas.problems_by_id["binary-symmetric-channel"]
    claim = next(
        claim
        for claim in problem["formalization"]["claims"]
        if claim["id"] == "operational-capacity"
    )
    claim["formal_status"] = "stated"

    messages = [issue.message for issue in validate_atlas(atlas, _lean_report())]

    assert any(
        "formally stated claim 'operational-capacity' must transitively depend on sorryAx"
        in message
        for message in messages
    )


def test_reusable_api_claim_cannot_contain_placeholder() -> None:
    atlas = deepcopy(load_atlas())
    problem = atlas.problems_by_id["seven-cycle-zero-error-channel"]
    claim = problem["formalization"]["claims"][0]
    claim["category"] = "API"
    report = _lean_report()
    declaration = next(
        item
        for item in report["declarations"]
        if item["problemId"] == problem["id"] and item["claimId"] == claim["id"]
    )
    declaration["category"] = "API"

    messages = [issue.message for issue in validate_atlas(atlas, report)]

    assert any(
        "reusable API claim 'capacity-bounds' transitively depends on sorryAx" in message
        for message in messages
    )


def test_lean_claim_version_must_match_yaml() -> None:
    report = _lean_report()
    declaration = next(
        item
        for item in report["declarations"]
        if item["problemId"] == "binary-symmetric-channel"
        and item["claimId"] == "information-capacity"
    )
    declaration["claimVersion"] = 1

    messages = [issue.message for issue in validate_atlas(lean_report=report)]

    assert any("Lean version 1 does not match YAML version 2" in message for message in messages)


def test_orphan_tagged_lean_claim_fails_validation() -> None:
    report = _lean_report()
    report["declarations"].append(
        {
            "declaration": "CapacityAtlas.Orphan.claim",
            "module": "CapacityAtlas.Orphan",
            "problemId": "missing-problem",
            "claimId": "orphan",
            "claimVersion": 1,
            "category": "open",
            "formalProof": False,
            "test": False,
            "axioms": ["sorryAx"],
        }
    )

    messages = [issue.message for issue in validate_atlas(lean_report=report)]

    assert any("tagged Lean claim has no YAML record" in message for message in messages)


def test_duplicate_tagged_lean_claim_fails_validation() -> None:
    report = _lean_report()
    report["declarations"].append(dict(report["declarations"][0]))

    messages = [issue.message for issue in validate_atlas(lean_report=report)]

    assert any("duplicate tagged Lean claim" in message for message in messages)


def test_derived_sun_jafar_claims_do_not_need_direct_sorry() -> None:
    for relative, theorem_names in {
        "lean/CapacityAtlas/Network/SunJafar11.lean": (
            "sunJafar11_unrestricted_achievability",
            "sunJafar11_shannon_outer_bound",
        ),
        "lean/CapacityAtlas/Network/SunJafarGroupcast.lean": (
            "sunJafarGroupcast_unrestricted_achievability",
            "sunJafarGroupcast_shannon_outer_bound",
        ),
    }.items():
        contents = Path(relative).read_text(encoding="utf-8")
        for theorem_name in theorem_names:
            body = contents.split(f"theorem {theorem_name} :", 1)[1].split("\n\n", 1)[0]
            assert "sorry" not in body

    assert validate_atlas(lean_report=_lean_report()) == []


def test_structural_proof_does_not_prove_capacity_claim() -> None:
    atlas = load_atlas()
    problem = atlas.problems_by_id["sun-jafar-11-message-index-coding"]
    structural = next(
        claim
        for claim in problem["formalization"]["claims"]
        if claim["id"] == "internal-conflicts-exact"
    )
    assert structural["kind"] == "structural"
    assert structural["formal_status"] == "proved"
    assert not any(
        claim["kind"] != "structural" and claim["formal_status"] == "proved"
        for claim in problem["formalization"]["claims"]
    )
