# Formal verification guide

Capacity Atlas uses Lean 4 to keep shared definitions, precise research claims,
and proofs in one monorepo by default. External proof repositories remain welcome
when contributors prefer them. The statement-first policy follows Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures): an
open claim is still valuable as a precise theorem declaration even when its
central proof is intentionally admitted.

## Package layers

### `CapacityAtlasUtil`

This layer defines metadata attributes that connect declarations to registry
records:

```lean
@[capacity_problem "binary-symmetric-channel", capacity_definition]
def binarySymmetric ...

@[capacity_problem "binary-symmetric-channel",
  capacity_claim "operational-capacity" 2,
  capacity_statement, capacity_solved, capacity_formal_proof]
theorem binarySymmetric_operational_capacity ... := ...
```

Declaration roles use `capacity_definition`, `capacity_statement`, and
`capacity_shared_api`. Claim categories use `capacity_open`,
`capacity_solved`, `capacity_api`, and `capacity_test`. A declaration with a
complete local proof also carries `capacity_formal_proof`.
An unproved research proposition can use `capacity_proposition` on a `def`
returning `Prop`, together with `capacity_statement` and its claim metadata.

### `CapacityAtlasForMathlib`

This is reusable information-theory infrastructure that may eventually be
proposed to Mathlib. It contains finite distributions and channels, code and
capacity definitions and proofs, network models, graph zero-error capacity, and
finite index coding. It is part of the trusted layer and may not contain `sorry`
or `admit`.

The input-cost, compound-channel, causal-state, feedback, multiple-access, and
common-message proof developments live under `InformationTheory/` in the `InputCost`,
`CompoundChannel`, `CausalState`, `Feedback`, `MultipleAccess`, and
`CommonMessageBroadcast` subdirectories.
These modules retain their original declaration namespaces so proofs and lemmas
can be reused directly. Shared input-cost definitions live in
`InformationTheory/InputCost.lean`; proof modules depend on this layer without
importing problem statements.

These developments were imported from six standalone proof repositories;
[the acknowledgements](../ACKNOWLEDGEMENTS.md#imported-lean-proof-developments)
record their original repository names, source commits, and paths for attribution.
The common environment audit checks the local sources. Canonical claim theorems
apply the shared proofs directly, so Lean checks their types without a separate
external-certificate comparison.
The common-message proof reduces receiver-specific output alphabets to tagged
compound channels and applies the local compound-channel capacity theorem.

Common proof steps are shared across channel models:

- `CodingConverse` normalizes Fano bounds and takes the vanishing-error limit.
- `OperationalCapacity` bounds rounded message counts and proves convergence of
  weighted random-coding estimates.
- `SequentialInformation` compares output relabelings and bounds the information
  added by sequential or latent channel extensions.
- `MultipleAccess.swap` exchanges sender roles, letting right-sender bounds reuse
  left-sender proofs.

`ConfidentialBroadcast` proves the finite common-message and confidential-message
region under weak secrecy. Its stochastic-code model fixes separate receiver
decoders and normalized leakage. The direct proof uses superposition codebooks,
seed decoding, and Fano; the converse constructs finite auxiliaries from each
code using the Csiszár sum identity and time sharing. Both directions include
zero-rate boundaries. `FiniteInformation/` supplies the finite-observation
identities, disintegration, and sequence chain rules used in this proof.

`Network/Multisource` proves the cut-constraint capacity region for independent
messages in finite acyclic noiseless networks. Integral flow decomposition and
finite-field polynomial specialization give simultaneous linear codes for all
sinks. Binary packet packing, rate rounding, and code repetition cover real link
capacities and every sufficiently large blocklength. The converse bounds the
number of successfully decoded message tuples across each cut. Locality is
expressed through observation factorization, including sources located at sinks.

`Network/WirelessTransport` proves matching square-root bounds for arbitrary
placements under protocol interference. Finite executions account for integer
packet bits, causal routes, subchannel service, and delivered endpoint distance.
Receiver-disk packing supplies the converse; a separated grid supplies the lower
bound for every node count at least four. The constants are nonsharp.

`GaussianInterference` proves K/2 sum degrees of freedom for independent bounded
nonatomic fading with global causal channel knowledge. Monomial alignment,
almost-sure invertibility, and QAM with finite-channel outer codes give the lower
bound. A Gaussian genie and finite-message Fano give the pairwise converse.
The operational model averages total power over messages and fading, counts
joint decoding error, and permits every sufficiently large blocklength.

### `CapacityAtlas`

This layer contains concrete channel definitions, problem claims, proofs, and
focused tests. Every problem claim must fix the physical channel, code class,
operational criterion, rate normalization, and claimed capacity or bound.
Statements parameterized by an arbitrary operational theory, capacity function,
region, or bound do not qualify.

The canonical input-cost, compound-channel, causal-state, feedback,
multiple-access, and common-message claims are locally proved theorems that
import the shared proof modules. Their declaration names, propositions, and claim
versions are preserved.

## Mathlib reuse

Check the version pinned in `lean/lake-manifest.json` before adding general
infrastructure. The mathlib 4.32.0 audit identified reusable Hamming distance,
cycle graphs, linear-map predicates, finite-function restrictions and
equivalences, finite-product identities, supremum lemmas, and the convexity and
logarithm inequalities underlying our entropy bounds. Local wrappers preserve
atlas terminology; use mathlib for their general mathematical content.

`FiniteDistribution` keeps its existing real-valued interface, with checked
equivalences to mathlib's `Convexity.StdSimplex ℝ X` and `PMF X` on finite types.
Import `FiniteDistribution.StdSimplex` or `FiniteDistribution.PMF` under
`CapacityAtlasForMathlib.InformationTheory` for these adapters. Both preserve
weights and pushforwards. `mapStdSimplex` supports arbitrary target types,
including `ℝ`, through mathlib's finitely supported simplex. This uppercase
`Convexity.StdSimplex` differs from the finite-dimensional set `stdSimplex`.

`FiniteChannel.equivRows` identifies a channel with a distribution for each
input. `FiniteChannel.PMF` connects output distributions and serial channel
composition to `PMF.bind`. These adapters preserve the public structure fields
and existing finite-sum formulas. Mathlib's `Matrix.rowStochastic` only covers
square matrices, whereas our channels allow different input and output alphabets.

Strong subadditivity and entropy monotonicity under deterministic observations
specialize PFR's
[`entropy_triple_add_entropy_le`](https://github.com/teorth/pfr/blob/85d5879ae144170098815201491639f6e7d3c352/PFR/ForMathlib/Entropy/Basic.lean#L1110)
and [`entropy_comp_le`](https://github.com/teorth/pfr/blob/85d5879ae144170098815201491639f6e7d3c352/PFR/ForMathlib/Entropy/Basic.lean#L643).
`FiniteDistribution.Entropy` proves that our finite entropy and pushforward formulas
agree with PFR random-variable entropy under the corresponding PMF measure.
The necessary PFR code is copied locally from commit
`85d5879ae144170098815201491639f6e7d3c352` and maintained against our mathlib pin.
The entropy development lives in `InformationTheory/Entropy`, with supporting
lemmas in `MeasureTheory` and `Probability` under `CapacityAtlasForMathlib`.
Copied files credit their source and identify local adaptations; see
[the acknowledgements](../ACKNOWLEDGEMENTS.md#copied-lean-entropy-code) and
[the upstream license](../LICENSES/PFR-Apache-2.0.txt).
PFR, `AddCombi`, and `checkdecls` are not package dependencies.
The atlas audit checks the copied code and its transitive axioms.

Kraft's
[`gibbs_sum_log_ratio_nonneg_of_ac`](https://github.com/elazarg/kraft/blob/f742ff92fed86732fbca8b8ff7df2860c6b9a11b/InformationTheory/Entropy/Basic.lean#L141)
was also tested: its subprobability hypothesis generalizes our normalized Gibbs
statement, and its specialization compiles against our mathlib pin with only
standard axioms. We retain the short mathlib-based Gibbs proof rather than add
a second entropy-library dependency for that elementary inequality.

## Claim metadata

Each problem records one coverage status:

- `none`: no linked formal declaration
- `definitions`: concrete definitions or reusable API only
- `stated`: at least one research or structural claim is formally stated

Each claim has a stable `id`, mathematical `kind`, `category`, independent
`formal_status`, integer `version`, and description. Categories are:

- `open`: an open research claim
- `solved`: a mathematically solved research claim
- `API`: a reusable interface property
- `test`: a structural or computational check

The formal status is `stated` or `proved`. It records proof coverage, not the
mathematical status of the problem. In particular, a proved structural test does
not make a capacity claim formally proved.

Every claim declaration carries `@[capacity_claim "claim-id" version]`. Its problem
ID, claim ID, category, and version must agree with exactly one YAML record.
Every public theorem or lemma in the problem layer is classified as open
research, solved research, API, or test; a complete local research proof also
carries `capacity_formal_proof`.

For an external proof, the canonical statement can be a `def`
returning `Prop` tagged `capacity_proposition`, `capacity_statement`,
`capacity_claim`, and `capacity_open` or `capacity_solved`. The audit opens its
parameters and checks that its result type is definitionally `Prop`. It also
checks the body's transitive axioms. This definition supplies a proposition,
not evidence for it: it cannot have local-proof, API, or test tags, and marking
it `proved` requires a complete linked proof. The audit report identifies this
declaration role with `proposition: true`.

For theorem declarations, formal status follows compiled, transitive proof
dependencies. A stated theorem may contain `sorry` directly or prove an
implication from another admitted research claim. Both forms depend transitively
on `sorryAx`. A proposition definition, local proof, API, or test must not depend
on `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, or an unreviewed axiom.
Consequently, registered local results use
kernel-checked tools such as `decide`, `norm_num`, and `omega`, not
`native_decide`.

Increment a claim version only when its proposition changes materially.
Editorial changes and API refactors that preserve the proposition do not require
an increment.

## Formal proof provenance

Proof records are independent of both mathematical status and local statement
coverage. A linked proof is `partial` or `complete` and identifies an immutable
repository commit, file, declaration, claim identifier, and claim version. See
[formal-proofs.md](formal-proofs.md).

## What belongs here

Develop Lean code here by default: neutral shared definitions, concrete models,
canonical claims, tests, proofs, and the infrastructure they need. There is no
proof-length threshold. Extract reusable definitions and lemmas into
`CapacityAtlasForMathlib` so other developments can import them; keep
problem-specific code in `CapacityAtlas`.

An external repository is also an option when contributors prefer separate
development. It should import a pinned Atlas version and prove the canonical
statement, following the [formal proof provenance contract](formal-proofs.md).
Its code need not be copied here to register a proof.

## Build and trust boundary

The package enables Lean's `linter.missingDocs` for all local libraries and the
audit executable. Library targets include every source module, including files
not yet imported by an umbrella module. Public definitions, abbreviations,
structures/classes, fields,
inductive types and constructors, initializers, and syntax declarations need
nonempty docstrings or inherited documentation. Private helpers and
theorem/lemma declarations are exempt from this linter. Describe what a
declaration represents, including its domain and units where useful; repeating
its name is not sufficient documentation.

The builds below treat documentation warnings as errors. Documentation regression
tests also check missing and empty docstrings, structure fields, private helpers,
and `inherit_doc`, so disabling the package option breaks the test suite.

Unused-variable linting is enabled explicitly. The compiled audit also rejects
unused parameters of public proved theorems across the local libraries: a
parameter must occur in the proof, the result, or another parameter's type or
value. This check includes typeclass instances and underscore-prefixed names;
source linter options and `nolint` attributes do not disable it. Private helpers,
generated declarations, and admitted research statements are excluded. The
existing trust checks still reject admissions in reusable infrastructure and
local proofs.

Compiled dependency checks cannot establish every mathematical generalization.
An assumption used by the current proof may still be removable with a stronger
proof; those changes need mathematical review and a regression check of the
stronger theorem signature. A materially strengthened registered claim must
increment its version in both Lean and YAML.

```bash
cd lean
lake exe cache get
lake --wfail build CapacityAtlasForMathlib CapacityAtlasUtil
lake --wfail build CapacityAtlas
lake --wfail build CapacityAtlasAuditTests
lake --wfail exe capacity_audit > /tmp/capacity-audit.json
cd ..
uv run --locked capacity-atlas validate --lean-report /tmp/capacity-audit.json
```

The first build treats every warning as an error in reusable infrastructure and
metadata utilities. Only the `CapacityAtlas` library disables the individual
`warn.sorry` diagnostic; `--wfail` remains enabled for every build. The audit
loads the compiled environment, computes each checked declaration's transitive
axioms as `#print axioms` does, and permits only `propext`, `Quot.sound`, and
`Classical.choice`, plus `sorryAx` for a registered admitted research claim.
It checks every declaration in the reusable libraries, all tagged tests and
local proofs, and every public problem-layer theorem or lemma.

CI reuses a successful audit report only when the entire `lean/` Git tree and
the CI workflow are unchanged. Every run validates the current registry against
the report. On a miss, Lake checks all the targets above, reusing compiled
dependencies and local build outputs when available. Run **Site, Lean, and Pages**
manually from the Actions tab to rebuild without the Lean caches.

Comparator is reserved for a future untrusted proof-submission or external-proof
ingestion service. The curated central repository uses the environment-level
axiom audit and does not run Comparator, `lean4export`, or Landrun in CI.

Compilation and the audit do not establish statement faithfulness, so every
claim change also needs mathematical review. A materially changed proposition
must increment its claim version; a proposition diff without the corresponding
metadata change is intentionally visible during review.
