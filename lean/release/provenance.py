"""Bind the two archived audit receipts to the public, manuscript-free inputs.

The archived audits read a separate reference text. The public replay reads
its label index. Both contain the same 2,501 other inputs, including every
Lean file. The live audit always checks its own full tool and input lists.
"""

import hashlib

from common import inputs, read_hashes, require, sha

ARCHIVED_INPUTS = "ad7c68334d2fa7378c50baccc2c86101a47d267b2b4c14bafb219710c6eb6a11"
ARCHIVED_TOOLS = "0bf2c94a7d16afb0b54898f5f9022e6eb0e19b3dd280e3a2c65d5e0717087501"
# These are three historical manifest entries, never filesystem inputs.
# They let readers recover the complete original digest without the manuscript.
ORIGINAL_ROWS = {
    "arxiv_submission/upload/main.tex": "30f23ab884ca7653898829390bacfec4843929823d38a8aa719973baed7d7965",
    "lean/check_coverage.py": "6fb04c5f86e4eb22abf21d1b47f85bac7c84fe20a2df225f76bc760a683f2538",
    "lean/test_checkerboard_coverage.py": "7fba73144dd1ce62b0d2ac7657317fbbe2b23e9b72a20f3841aea85c37e8fc11",
}
PUBLIC_CHANGES = {
    "release/common.py": "c39013fdd0bc74e782fc04563f04d08c95730f28bd454c6b891812fa21766c9a",
    "release/inputs.sha256": "f77ad31ba2cffbf1926907e3064379c04db6ea4340c66b6ebbeda259f8dcc835",
    "release/verify_release.py": "e99ee2e42ae9cc7e03a875edf834ec63a3a4d1b266362a082c75b5b608b5f779",
}


def check_archived_tools(evidence, current):
    # Fix both versions independently. No receipt or source hash is rewritten.
    for stage in ("project", "joint"):
        record = evidence / stage / "tools.sha256"
        require(sha(record) == ARCHIVED_TOOLS, f"Unexpected archived tools for {stage}")
        original = read_hashes(record)
        require(original["release/inputs.sha256"] == ARCHIVED_INPUTS and
                current == {**original, **PUBLIC_CHANGES}, "Different public audit tools")

    # Verify all public files, then restore only the historical manifest rows
    # in memory. The two complete lists share every Lean input, byte for byte.
    public = inputs()
    rows = {key: value for key, value in public.items() if key != "lean/theorem_index.tsv"}
    require(len(public) == 2504 and len(rows) == 2503 and
            len(rows.keys() - ORIGINAL_ROWS.keys()) == 2501, "Unexpected input selection")
    rows.update(ORIGINAL_ROWS)
    lines = "".join(f"{v}  {k}\n" for k, v in sorted(rows.items()))
    require(hashlib.sha256(lines.encode("utf-8")).hexdigest() == ARCHIVED_INPUTS,
            "Cannot reconstruct the archived input manifest")
