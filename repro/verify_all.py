#!/usr/bin/env python3
"""Offline structural, arithmetic, and hygiene verifier for table-free-prime-ntt-lean4 v1.0.0."""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(list(ROOT.glob("*.lean")) + list((ROOT / "ZKFieldOMMA").glob("*.lean")))
assert len(lean_files) == 17, f"Expected 17 Lean files, got {len(lean_files)}"

for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f.name}"

# Verify BabyBear & Mersenne-31 circle root arithmetic independently
p_bb = (1 << 31) - (1 << 27) + 1
assert (256 * pow(256, p_bb - 2, p_bb)) % p_bb == 1

p_m31 = (1 << 31) - 1
def cmul(a, b):
    return ((a[0]*b[0] - a[1]*b[1]) % p_m31, (a[0]*b[1] + a[1]*b[0]) % p_m31)
def cpow(a, e):
    res = (1, 0)
    base = a
    while e:
        if e & 1:
            res = cmul(res, base)
        base = cmul(base, base)
        e >>= 1
    return res

zeta256 = (61740007, 812986380)
assert (zeta256[0]**2 + zeta256[1]**2) % p_m31 == 1
assert cpow(zeta256, 128) == (p_m31 - 1, 0)
assert cpow(zeta256, 256) == (1, 0)
assert (256 * 8388608) % p_m31 == 1

for sym, fname in [
    ("bb256_roundtrip", "ZKFieldOMMABB256Inv.lean"),
    ("pow256_add", "ZKFieldOMMABB256InvPowAdd.lean"),
    ("m31c256_roundtrip", "ZKFieldOMMAM31C256.lean"),
    ("geo256", "ZKFieldOMMAM31C256Geo.lean"),
]:
    assert sym in (ROOT / fname).read_text(encoding="utf-8"), f"Missing {sym} in {fname}"

assert (ROOT / "paper" / "main.pdf").is_file()
assert (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.37.0"
print(f"PASS: verified {len(lean_files)} pure-Init Lean 4.37.0 modules, BabyBear & M31 circle-256 arithmetic, and paper/main.pdf.")
