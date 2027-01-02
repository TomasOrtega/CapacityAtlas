# Copyright 2027 The Capacity Atlas Authors
# SPDX-License-Identifier: Apache-2.0

from pathlib import Path

import pytest

from capacity_atlas.build import build_site


@pytest.fixture(scope="session")
def built_site(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Share the default site for read-only checks. Tests with custom data build their own."""
    return build_site(output=tmp_path_factory.mktemp("atlas") / "site")
