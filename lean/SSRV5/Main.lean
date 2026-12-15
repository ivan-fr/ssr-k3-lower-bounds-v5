/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/Main.lean
===============
Unified entry point and headline theorem suite for `ssr-k3-lower-bounds-v5` across all 4 pillars:
- Pillar 1: Exact integer ceiling `⌈max Φ₃⌉ = 5980` (`5979.85 < max Φ₃ ≤ 5979.95 < 5980`) and sharp
  unconditional norm-method bounds `r_k3_sharp_5980` & `r_k3_even_parity_sharp_5980`.
- Pillar 2: Exact integer ceiling `⌈max Φ_{4,2}⌉ = 305` (`304 < max Φ_{4,2} ≤ 305`) and exact
  polynomial duality `Φ_{4,2,1D}(a) = -Φ_{3,1D}(a)` sharing the quintic minimal polynomial `Q_crit`.
- Pillar 3: Exact unbounded-span PTE-6 divisibility (`3600 ∣ Δe₆`), elimination (`14400 ≤ |Δe₆|`),
  unique minimal witness `{0,3,5,11,13,16}` vs `{1,1,8,8,15,15}`, and complete uniform `k = 6`
  narrow-window theorems for all real powers `x^α` (`α ∈ (0, 1)`) and all `r`-th roots (`r ≥ 2`),
  with exact sharp constants `C₆(1/2) = 14175/8` and `C₆(1/3) = 492800/243`.
- Pillar 4: 6th-moment Hermite-cubic Parseval global bounds for `Φ₄ ≤ 8.92 × 10^38`,
  `Φ₅ ≤ 1.13 × 10^202`, `Φ₆ ≤ 1.42 × 10^941`, and first-ever formal `Φ₇ ≤ 3.55 × 10^4179`,
  paired with exact algebraic collapse barriers `Φ₆(33/38) > 4.38055 × 10^567` (2,047 factors)
  and `Φ₇(23/26) > 4.0302 × 10^2572` (8,191 factors).
-/

import SSRV5.Common
import SSRV5.Phi3Exact5980
import SSRV5.K3NormBridge
import SSRV5.Phi42Exact305
import SSRV5.SexticInterlacing
import SSRV5.PTE6Divisibility
import SSRV5.K6NarrowExact
import SSRV5.Parseval6Certs
import SSRV5.Parseval6HigherOrder
import SSRV5.Phi6Phi7Barriers

namespace SSRV5

/-- **Master Summary Theorem (`ssr-k3-lower-bounds-v5`)**:
    Packages the headline results of all 4 pillars into a single verified conjunction. -/
theorem ssr_v5_master_suite :
    -- Pillar 1: Exact integer ceiling `⌈max Φ₃⌉ = 5980`
    ((∃ u v : Fin 3 → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, u j ≤ 1) ∧ (∀ j, 0 ≤ v j) ∧ (∀ j, v j ≤ 1) ∧
        ∑ j : Fin 3, u j = ∑ j : Fin 3, v j ∧ 0 < ∑ j : Fin 3, u j ∧
        (597985 / 100 : ℝ) < phiNormProd u v) ∧
      (∀ u v : Fin 3 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
        ∑ j : Fin 3, u j = ∑ j : Fin 3, v j → 0 < ∑ j : Fin 3, u j → phiNormProd u v ≤ 5980)) ∧
    -- Pillar 2: Exact integer ceiling `⌈max Φ_{4,2}⌉ = 305`
    ((∃ u0 u1 u2 u3 v0 v1 : ℝ,
        0 ≤ u0 ∧ u0 ≤ 1 ∧ 0 ≤ u1 ∧ u1 ≤ 1 ∧ 0 ≤ u2 ∧ u2 ≤ 1 ∧ 0 ≤ u3 ∧ u3 ≤ 1 ∧
        0 ≤ v0 ∧ v0 ≤ 1 ∧ 0 ≤ v1 ∧ v1 ≤ 1 ∧
        u0 + u1 + u2 + u3 = v0 + v1 ∧ 0 < u0 + u1 + u2 + u3 ∧ 304 < phi42 u0 u1 u2 u3 v0 v1) ∧
      (∀ u0 u1 u2 u3 v0 v1 : ℝ,
        0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 → 0 ≤ u3 → u3 ≤ 1 →
        0 ≤ v0 → v0 ≤ 1 → 0 ≤ v1 → v1 ≤ 1 →
        u0 + u1 + u2 + u3 = v0 + v1 → 0 < u0 + u1 + u2 + u3 → phi42 u0 u1 u2 u3 v0 v1 ≤ 305)) ∧
    -- Pillar 3: Exact PTE-6 minimal gap witness `Δe₆ = 14400`
    (p1_6 0 3 5 11 13 16 = p1_6 1 1 8 8 15 15 ∧
      p2_6 0 3 5 11 13 16 = p2_6 1 1 8 8 15 15 ∧
      p3_6 0 3 5 11 13 16 = p3_6 1 1 8 8 15 15 ∧
      p4_6 0 3 5 11 13 16 = p4_6 1 1 8 8 15 15 ∧
      p5_6 0 3 5 11 13 16 = p5_6 1 1 8 8 15 15 ∧
      e6_6 1 1 8 8 15 15 - e6_6 0 3 5 11 13 16 = 14400 ∧
      p6_6 1 1 8 8 15 15 - p6_6 0 3 5 11 13 16 = -86400) ∧
    -- Pillar 4: Certified `Φ₄..Φ₇` 6th-moment global bounds + `Φ₆, Φ₇` collapse barriers
    ((∀ u v : Fin 4 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
        ∑ j, u j = ∑ j, v j → phiNormProd u v ≤ (892 : ℝ) * (10 : ℝ) ^ (36 : ℝ)) ∧
      (∀ u v : Fin 5 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
        ∑ j, u j = ∑ j, v j → phiNormProd u v ≤ (113 : ℝ) * (10 : ℝ) ^ (200 : ℝ)) ∧
      (∀ u v : Fin 6 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
        ∑ j, u j = ∑ j, v j → phiNormProd u v ≤ (142 : ℝ) * (10 : ℝ) ^ (939 : ℝ)) ∧
      (∀ u v : Fin 7 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
        ∑ j, u j = ∑ j, v j → phiNormProd u v ≤ (355 : ℝ) * (10 : ℝ) ^ (4177 : ℝ)) ∧
      ((∀ j : Fin 6, 0 ≤ uFam 6 (33 / 38) j ∧ uFam 6 (33 / 38) j ≤ 1) ∧
        (∀ j : Fin 6, 0 ≤ vFam 6 (33 / 38) j ∧ vFam 6 (33 / 38) j ≤ 1) ∧
        ∑ j : Fin 6, uFam 6 (33 / 38) j = ∑ j : Fin 6, vFam 6 (33 / 38) j ∧
        (438055 : ℝ) * (10 : ℝ) ^ (562 : ℝ) < phiNormProd (uFam 6 (33 / 38)) (vFam 6 (33 / 38))) ∧
      ((∀ j : Fin 7, 0 ≤ uFam 7 (23 / 26) j ∧ uFam 7 (23 / 26) j ≤ 1) ∧
        (∀ j : Fin 7, 0 ≤ vFam 7 (23 / 26) j ∧ vFam 7 (23 / 26) j ≤ 1) ∧
        ∑ j : Fin 7, uFam 7 (23 / 26) j = ∑ j : Fin 7, vFam 7 (23 / 26) j ∧
        (40302 : ℝ) * (10 : ℝ) ^ (2568 : ℝ) < phiNormProd (uFam 7 (23 / 26)) (vFam 7 (23 / 26)))) :=
  ⟨phi3_exact_integer_ceiling,
   phi42_exact_integer_ceiling,
   pte6_minimal_witness,
   ⟨fun _ _ hu0 hu1 hv0 hv1 hS => phi4_parseval6_le hu0 hu1 hv0 hv1 hS,
    fun _ _ hu0 hu1 hv0 hv1 hS => phi5_parseval6_le hu0 hu1 hv0 hv1 hS,
    fun _ _ hu0 hu1 hv0 hv1 hS => phi6_parseval6_le hu0 hu1 hv0 hv1 hS,
    fun _ _ hu0 hu1 hv0 hv1 hS => phi7_parseval6_le hu0 hu1 hv0 hv1 hS,
    phi6_extremal_barrier,
    phi7_extremal_barrier⟩⟩

end SSRV5
