# Sum-of-Square-Roots Lower Bounds (v5)

**Exact Norm-Method Ceilings, Uniform Degree-6 Narrow-Window Separation, and Sixth-Moment Parseval Bounds — Machine-Checked in Lean 4.36.0 + Mathlib**

[![CI](https://github.com/ivan-fr/ssr-k3-lower-bounds-v5/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/ssr-k3-lower-bounds-v5/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib-blue)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

---

## Overview

This repository accompanies the preprint [`paper/SSR_K3_Lower_Bounds_V5.pdf`](paper/SSR_K3_Lower_Bounds_V5.pdf) and provides a complete, zero-gap **Lean 4.36.0 + Mathlib** formalization (`11` modules, `135` public theorems, `14,148` lines) together with an independent zero-dependency exact-rational Python verifier (`verifier/verify_all.py`) establishing four main results on the **Sum-of-Square-Roots problem** (TOPP Problem #33):

| Pillar | Main Certified Theorem | Lean 4 Module | Key Metric |
|---|---|---|---|
| **1. Exact $\Sigma_{3,3}$ Ceiling** | $\lceil \max_{\Sigma_{3,3}} \Phi_3 \rceil = 5\,980$, $r(n,3) \ge \frac{1}{5980} n^{-31/2}$ (even parity: $\frac{16384}{1495} n^{-31/2}$) | [`Phi3Exact5980.lean`](lean/SSRV5/Phi3Exact5980.lean), [`K3NormBridge.lean`](lean/SSRV5/K3NormBridge.lean) | Peak $5979.8594\ldots < 5980$; $3\,772$ `Nat` leaves + 8-AM–GM + $16$-sub Bernstein |
| **2. Exact $\Sigma_{4,2}$ Ceiling** | $\lceil \max_{\Sigma_{4,2}} \Phi_{4,2} \rceil = 305$, exact duality $\Phi_{4,2,\mathrm{1D}}(a) = -\Phi_{3,\mathrm{1D}}(a)$ | [`Phi42Exact305.lean`](lean/SSRV5/Phi42Exact305.lean) | Peak $304.0017\ldots < 305$; $4\,473$ Face A + $4\,089$ Face B leaves + $4$-sub Bernstein |
| **3. Uniform $k = 6$ Window** | $D_6 = 7\,200 \mid \Delta e_6$, $|\Delta e_6| = 7\,200$ unattainable $\forall L \ge 1$, sharp $|\Delta e_6| \ge 14\,400$, exact $C_6(\alpha) = 120\prod_{j=0}^5 |\alpha - j|$ for $m \ge 203, L^6 \le m$ | [`SexticInterlacing.lean`](lean/SSRV5/SexticInterlacing.lean), [`PTE6Divisibility.lean`](lean/SSRV5/PTE6Divisibility.lean), [`K6NarrowExact.lean`](lean/SSRV5/K6NarrowExact.lean) | Unique minimal witness $L=16$: $\{0,3,5,11,13,16\}$ vs $\{1,1,8,8,15,15\}$; $C_6(\tfrac{1}{2}) = \frac{14175}{8}$, $C_6(\tfrac{1}{3}) = \frac{492800}{243}$ |
| **4. Parseval-6 & Barriers** | $\Phi_4 \le 8.92 \times 10^{38}$ ($3\,400\times$), $\Phi_5 \le 1.13 \times 10^{202}$ ($249\times$), $\Phi_6 \le 1.42 \times 10^{941}$ ($1.04 \times 10^{20}\times$), $\Phi_7 \le 3.55 \times 10^{4179}$ ($1.71 \times 10^{107}\times$), plus exact collapse barriers for $\Phi_6$ and $\Phi_7$ | [`Parseval6Certs.lean`](lean/SSRV5/Parseval6Certs.lean), [`Parseval6HigherOrder.lean`](lean/SSRV5/Parseval6HigherOrder.lean), [`Phi6Phi7Barriers.lean`](lean/SSRV5/Phi6Phi7Barriers.lean) | $40$ 3D dyadic trees ($15\,461$ leaves verified purely by `by rfl`, zero axioms) |

All four pillars are bundled into the single master theorem `SSRV5.ssr_v5_master_suite` in [`lean/SSRV5/Main.lean`](lean/SSRV5/Main.lean).

---

## Repository Structure

```text
ssr-k3-lower-bounds-v5/
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Lake project configuration
│   ├── lake-manifest.json              # Pinned Mathlib dependency
│   ├── SSRV5.lean                      # Root library import
│   ├── check_axioms.lean               # Automated #print axioms audit
│   └── SSRV5/
│       ├── Common.lean                 # Shared Parseval, Hölder & Bernstein engines
│       ├── Phi3Exact5980.lean          # Pillar 1: exact ceil(max Phi_3) = 5980
│       ├── K3NormBridge.lean           # Pillar 1: sharp r(n,3) & even-parity bridge
│       ├── Phi42Exact305.lean          # Pillar 2: exact ceil(max Phi_{4,2}) = 305
│       ├── SexticInterlacing.lean      # Pillar 3: sextic root interlacing & Rolle
│       ├── PTE6Divisibility.lean       # Pillar 3: 7200 | Delta e_6 & |Delta e_6| >= 14400
│       ├── K6NarrowExact.lean          # Pillar 3: uniform k=6 narrow-window theorems
│       ├── Parseval6Certs.lean         # Pillar 4: 40 pure-kernel (by rfl) 3D trees
│       ├── Parseval6HigherOrder.lean   # Pillar 4: Parseval-6 bounds for Phi_4..Phi_7
│       ├── Phi6Phi7Barriers.lean       # Pillar 4: 2,047- & 8,191-factor barriers
│       └── Main.lean                   # Master theorem ssr_v5_master_suite
├── verifier/
│   ├── verify_all.py                   # Standalone zero-dependency exact-rational verifier
│   └── certs/                          # Exported exact rational/integer certificates
├── paper/
│   ├── SSR_K3_Lower_Bounds_V5.tex      # Publication-grade AMS LaTeX source
│   ├── SSR_K3_Lower_Bounds_V5.pdf      # Compiled 20-page PDF manuscript
│   ├── generate_figures.py             # Reproducible vector figure generator
│   └── figures/                        # 3 vector PDF figures
├── .github/workflows/ci.yml            # Continuous Integration (Lean 4 + Verifier + Paper)
├── CITATION.cff
└── LICENSE
```

---

## Verification & Reproducibility

### 1. Lean 4.36.0 Kernel Verification & Axiom Audit

```bash
cd lean
lake exe cache get
lake build SSRV5
lake env lean check_axioms.lean
```

- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**, **zero `bv_decide`**.
- Every real-analytic headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`; `Parseval6Certs.checkLnTab256_ok` and the 40 pure-kernel certificate trees reduce by `by rfl` with **zero axioms**.

### 2. Independent Exact-Rational Python Verifier (0.33 s, Python 3 stdlib only)

```bash
python3 verifier/verify_all.py
```

### 3. Rebuilding the Manuscript

```bash
cd paper
tectonic -X compile SSR_K3_Lower_Bounds_V5.tex
```

---

## Citation

If you use this work, please cite [`CITATION.cff`](CITATION.cff) or:

```bibtex
@misc{Besevic2026SSRV5,
  author       = {Be\v{s}evi\'{c}, Ivan},
  title        = {Exact Norm-Method Ceilings, Uniform Degree-6 Narrow-Window Separation, and Sixth-Moment Parseval Bounds for the Sum-of-Square-Roots Problem},
  year         = {2026},
  howpublished = {\url{https://github.com/ivan-fr/ssr-k3-lower-bounds-v5}},
  note         = {Independent Researcher, ORCID: 0009-0004-4124-1465}
}
```
