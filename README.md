# Table-Free Exact 256-Point Prime-Field and Circle-Group NTT Inverses in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25428349.svg)](https://doi.org/10.5281/zenodo.25428349)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 19, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25428349`](https://doi.org/10.5281/zenodo.25428349) (Concept DOI: [`10.5281/zenodo.25428348`](https://doi.org/10.5281/zenodo.25428348))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Companion Release:** Extends the unmodified pure-`Init` pure-`Init` prime-field radix-16 base (companion to [`exact-dense-ff-fp4-transforms`](https://doi.org/10.5281/zenodo.25416095)).  
**Scope & Priority:** Certifies exact mathematical orthogonality and round-trip inversion for the stated `256`-point BabyBear NTT and `256`-point Mersenne-31 circle-group DFT without evaluating a dense $256 \times 256$ kernel table. No hardware throughput claim and no lowered balanced-E2M1 pipeline claim at `256` points. **Priority is unassessed** (dated December 19, 2026 comparison).

---

## Certified Companions (Dual-ISA `x86_64` + `aarch64`, Official `Lean 4.37.0`, `Init` Only)

1. **BabyBear `256`-Point NTT Inverse (`BabyBear 256-Point Inverse (`BB256Inv`)`, $p = 2^{31} - 2^{27} + 1$):**
   - `37` standard-axiom public theorems across 5 modules (`Defs`, `PowAdd`, `Geo`, `Delta`, `Main`), byte-identical cross-ISA `pp.all` (`1a779aad…`).
   - Structural power addition `pow256_add` (`8cc15c76…`) eliminates the $65{,}536$-case kernel `decide`, cutting `Main` `leanchecker --fresh` time by `51%` (`139.31 s` `x86_64` / `69.72 s` `aarch64`) and peak RSS by `47%`.
   - Headline theorems: `bb256_orthogonality` (`1e813680…`) and `bb256_roundtrip` (`e2a0f71b…`); `5/5` false mutants killed + `2/2` true controls passing.
2. **Mersenne-31 Circle-Group `256`-Point DFT Inverse (`Mersenne-31 Circle 256-Point Inverse (`M31C256`)`, $\mathbb{F}_{2^{31}-1}[i]$):**
   - `81` standard-axiom public theorems across 6 modules (`CPow`, `Defs`, `Pow`, `Geo`, `Delta`, `Main`), byte-identical cross-ISA `pp.all` (`c0a9d4a0…`).
   - Order-`256` lift $\zeta_{256} = (61740007, 812986380)$ with $\zeta_{256}^{16} = \zeta_{16}$ and $256^{-1} = 8388608$; structural radix-16 geometric sum factorization (`geo256` onto `geo16`) requires zero $256 \times 256$ table evaluation (`leanchecker --fresh` `Main`: `77.14 s` `x86_64` / `43.46 s` `aarch64`).
   - Headline theorems: `m31c256_orthogonality` (`1829883d…`) and `m31c256_roundtrip` (`b327d872…`); `6/6` false mutants killed + `2/2` true controls passing.

## Credits

Cooley & Tukey (*Math. Comp.* **19**, 1965, `doi:10.1090/S0025-5718-1965-0178586-1`); Haböck, Levit, & Papini (*Circle STARKs*, IACR ePrint 2024/278); de Moura & Ullrich (*CADE 28*, 2021, `doi:10.1007/978-3-030-79876-5_37`); Crick (`doi:10.5281/zenodo.25416095`).

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build
# Verify both 256-point Main targets with leanchecker --fresh (see lakefile.toml)
```
