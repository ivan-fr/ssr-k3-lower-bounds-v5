/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/K6NarrowExact.lean
========================
Pillar 3 (Analysis): Complete Uniform `k = 6` Narrow-Window Theorem for ALL Real Powers
`x^α` (`α ∈ (0, 1)`) and ALL `r`-th Roots (`r ≥ 2`).

Main Theorems (100% kernel-verified, 0 `sorry`, 0 `native_decide`):
  1. `rpow_k6_pte_two_sided`: exact two-sided `k = 6` PTE separation for all `α ∈ (0, 1)`, `0 < m ≤ M`:
       `(1/120) α(1-α)(2-α)(3-α)(4-α)(5-α) Δe₆ · M^(α-6) ≤ ∑ b_j^α - ∑ a_i^α`
       `≤ (1/120) α(1-α)(2-α)(3-α)(4-α)(5-α) Δe₆ · m^(α-6)`.
  2. `rpow_k6_upper_sharp`: exact matching witness `{m, m+3, m+5, m+11, m+13, m+16}` vs
     `{m+1, m+1, m+8, m+8, m+15, m+15}` (`L = 16`, `Δe₆ = 14400`), proving that
       `C₆(α) = 120 α(1-α)(2-α)(3-α)(4-α)(5-α)`
     is **asymptotically sharp** for EVERY `α ∈ (0, 1)`!
  3. `rpow_k6_narrow_window_exact` (`m ≥ 203, L^6 ≤ m`) and
     `rpow_k6_narrow_window_L3_exact` (automatic for ALL `L ≥ 3, L^6 ≤ m` since `3^6 = 729 ≥ 203`):
     full uniform `k = 6` narrow-window lower bound covering ALL PTE-6 and non-PTE configurations!
  4. Explicit sharp corollaries:
     - `rth_root_k6_narrow_window_exact` (`C₆(1/r) = 120 (r-1)(2r-1)(3r-1)(4r-1)(5r-1) / r^6`),
     - `k6_narrow_sqrt_exact`: `C₆(1/2) = 14175 / 8 = 1771.875`,
     - `k6_narrow_cbrt_exact`: `C₆(1/3) = 492800 / 243 ≈ 2027.9835`.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SSRV5.PTE6Divisibility

namespace SSRV5

set_option maxHeartbeats 1200000

private lemma hasDerivAt_rpow_pos_k6 {t α : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t :=
  Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))

private lemma rpow_antitone_neg_k6 {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  have h1 : x ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith)
  have hpos_x : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx (-p)
  have heqx : x ^ p = (x ^ (-p))⁻¹ := by rw [← Real.rpow_neg (le_of_lt hx), neg_neg]
  have heqy : y ^ p = (y ^ (-p))⁻¹ := by rw [← Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy)), neg_neg]
  rw [heqx, heqy]
  exact inv_anti₀ hpos_x h1

private lemma rpow_mul_inv_pow_k6 {α x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ α / x ^ k = x ^ (α - (k : ℝ)) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg (le_of_lt hx), Real.rpow_natCast, div_eq_mul_inv]

/-! ### Part 1: Exact Two-Sided `k = 6` PTE Theorem & Asymptotic Sharpness Witness -/

/-- **EXACT TWO-SIDED `k = 6` PTE THEOREM FOR ALL REAL POWERS `x^α` (`α ∈ (0, 1)`)**:
    For ANY `α ∈ (0, 1)`, `0 < m ≤ a_i, b_j ≤ M`, equal `p₁..p₅`, and `e₆(a) < e₆(b)`:
      `(1/120) α(1-α)(2-α)(3-α)(4-α)(5-α) (e₆(b) - e₆(a)) M^(α-6) ≤ ∑ b_j^α - ∑ a_i^α`
      `≤ (1/120) α(1-α)(2-α)(3-α)(4-α)(5-α) (e₆(b) - e₆(a)) m^(α-6)`. -/
theorem rpow_k6_pte_two_sided {α m M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (_hmM : m ≤ M)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : m ≤ a1) (ha1' : (a1 : ℝ) ≤ M) (ha2 : m ≤ a2) (ha2' : (a2 : ℝ) ≤ M)
    (ha3 : m ≤ a3) (ha3' : (a3 : ℝ) ≤ M) (ha4 : m ≤ a4) (ha4' : (a4 : ℝ) ≤ M)
    (ha5 : m ≤ a5) (ha5' : (a5 : ℝ) ≤ M) (ha6 : m ≤ a6) (ha6' : (a6 : ℝ) ≤ M)
    (_hb1 : m ≤ b1) (_hb1' : (b1 : ℝ) ≤ M) (_hb2 : m ≤ b2) (_hb2' : (b2 : ℝ) ≤ M)
    (_hb3 : m ≤ b3) (_hb3' : (b3 : ℝ) ≤ M) (_hb4 : m ≤ b4) (_hb4' : (b4 : ℝ) ≤ M)
    (_hb5 : m ≤ b5) (_hb5' : (b5 : ℝ) ≤ M) (_hb6 : m ≤ b6) (_hb6' : (b6 : ℝ) ≤ M)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6)
    (he6 : e6_6 a1 a2 a3 a4 a5 a6 < e6_6 b1 b2 b3 b4 b5 b6) :
    (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
        ((e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ℝ) * M ^ (α - 6) ≤
      ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α + (b5 : ℝ) ^ α + (b6 : ℝ) ^ α) -
      ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α + (a5 : ℝ) ^ α + (a6 : ℝ) ^ α) ∧
    ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α + (b5 : ℝ) ^ α + (b6 : ℝ) ^ α) -
      ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α + (a5 : ℝ) ^ α + (a6 : ℝ) ^ α) ≤
      (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
        ((e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ℝ) * m ^ (α - 6) := by
  rcases exists_sorted6 a1 a2 a3 a4 a5 a6 with ⟨u1, u2, u3, u4, u5, u6, hu12, hu23, hu34, hu45, hu56, hfu, hup1, hup2, hup3, hup4, hup5, huprod⟩
  rcases exists_sorted6 b1 b2 b3 b4 b5 b6 with ⟨v1, v2, v3, v4, v5, v6, hv12, hv23, hv34, hv45, hv56, hfv, hvp1, hvp2, hvp3, hvp4, hvp5, hvprod⟩
  rw [← hfu (fun z => (z : ℝ) ^ α), ← hfv (fun z => (z : ℝ) ^ α), ← huprod, ← hvprod]
  have hp1' : p1_6 u1 u2 u3 u4 u5 u6 = p1_6 v1 v2 v3 v4 v5 v6 := by linarith
  have hp2' : p2_6 u1 u2 u3 u4 u5 u6 = p2_6 v1 v2 v3 v4 v5 v6 := by linarith
  have hp3' : p3_6 u1 u2 u3 u4 u5 u6 = p3_6 v1 v2 v3 v4 v5 v6 := by linarith
  have hp4' : p4_6 u1 u2 u3 u4 u5 u6 = p4_6 v1 v2 v3 v4 v5 v6 := by linarith
  have hp5' : p5_6 u1 u2 u3 u4 u5 u6 = p5_6 v1 v2 v3 v4 v5 v6 := by linarith
  have he6' : e6_6 u1 u2 u3 u4 u5 u6 < e6_6 v1 v2 v3 v4 v5 v6 := by linarith
  have hp1r : (u1 : ℝ) + u2 + u3 + u4 + u5 + u6 = v1 + v2 + v3 + v4 + v5 + v6 := by exact_mod_cast hp1'
  have hp2r : (u1 : ℝ)^2 + u2^2 + u3^2 + u4^2 + u5^2 + u6^2 = v1^2 + v2^2 + v3^2 + v4^2 + v5^2 + v6^2 := by exact_mod_cast hp2'
  have hp3r : (u1 : ℝ)^3 + u2^3 + u3^3 + u4^3 + u5^3 + u6^3 = v1^3 + v2^3 + v3^3 + v4^3 + v5^3 + v6^3 := by exact_mod_cast hp3'
  have hp4r : (u1 : ℝ)^4 + u2^4 + u3^4 + u4^4 + u5^4 + u6^4 = v1^4 + v2^4 + v3^4 + v4^4 + v5^4 + v6^4 := by exact_mod_cast hp4'
  have hp5r : (u1 : ℝ)^5 + u2^5 + u3^5 + u4^5 + u5^5 + u6^5 = v1^5 + v2^5 + v3^5 + v4^5 + v5^5 + v6^5 := by exact_mod_cast hp5'
  have he6r : (u1 : ℝ) * u2 * u3 * u4 * u5 * u6 < v1 * v2 * v3 * v4 * v5 * v6 := by exact_mod_cast he6'
  have hu1_ge : m ≤ (u1 : ℝ) := by
    have hmem : u1 = a1 ∨ u1 = a2 ∨ u1 = a3 ∨ u1 = a4 ∨ u1 = a5 ∨ u1 = a6 := by
      by_contra h; push Not at h
      have hi := hfu (fun z => if u1 = z then 1 else 0)
      have hnn : ∀ z : ℤ, (0 : ℝ) ≤ if u1 = z then 1 else 0 := fun z => by split_ifs <;> norm_num
      simp only [↓reduceIte, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] at hi
      linarith [hi, hnn u2, hnn u3, hnn u4, hnn u5, hnn u6]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hu6_le : (u6 : ℝ) ≤ M := by
    have hmem : u6 = a1 ∨ u6 = a2 ∨ u6 = a3 ∨ u6 = a4 ∨ u6 = a5 ∨ u6 = a6 := by
      by_contra h; push Not at h
      have hi := hfu (fun z => if u6 = z then 1 else 0)
      have hnn : ∀ z : ℤ, (0 : ℝ) ≤ if u6 = z then 1 else 0 := fun z => by split_ifs <;> norm_num
      simp only [↓reduceIte, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] at hi
      linarith [hi, hnn u1, hnn u2, hnn u3, hnn u4, hnn u5]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    sextic_interlacing_of_shift u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
      (by exact_mod_cast hu12) (by exact_mod_cast hu23) (by exact_mod_cast hu34)
      (by exact_mod_cast hu45) (by exact_mod_cast hu56)
      (by exact_mod_cast hv12) (by exact_mod_cast hv23) (by exact_mod_cast hv34)
      (by exact_mod_cast hv45) (by exact_mod_cast hv56)
      hp1r hp2r hp3r hp4r hp5r he6r
  have hp6_diff : ((u1 : ℝ)^6 + (u2 : ℝ)^6 + (u3 : ℝ)^6 + (u4 : ℝ)^6 + (u5 : ℝ)^6 + (u6 : ℝ)^6) -
      ((v1 : ℝ)^6 + (v2 : ℝ)^6 + (v3 : ℝ)^6 + (v4 : ℝ)^6 + (v5 : ℝ)^6 + (v6 : ℝ)^6) =
      6 * ((e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 : ℤ) : ℝ) := by
    exact_mod_cast pte6_p6_eq_neg_six_e6 u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 hp1' hp2' hp3' hp4' hp5'
  have hprod_pos : 0 < α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) := by
    have : 0 < 1 - α := by linarith
    have : 0 < 2 - α := by linarith
    have : 0 < 3 - α := by linarith
    have : 0 < 4 - α := by linarith
    have : 0 < 5 - α := by linarith
    positivity
  have hderiv6_aux : ∀ (s c : ℝ),
      let φ  : ℝ → ℝ := fun t => s * t ^ α + c * t ^ 6
      let φ1 : ℝ → ℝ := fun t => s * α * t ^ (α - 1) + 6 * c * t ^ 5
      let φ2 : ℝ → ℝ := fun t => s * α * (α - 1) * t ^ (α - 2) + 30 * c * t ^ 4
      let φ3 : ℝ → ℝ := fun t => s * α * (α - 1) * (α - 2) * t ^ (α - 3) + 120 * c * t ^ 3
      let φ4 : ℝ → ℝ := fun t => s * α * (α - 1) * (α - 2) * (α - 3) * t ^ (α - 4) + 360 * c * t ^ 2
      let φ5 : ℝ → ℝ := fun t => s * α * (α - 1) * (α - 2) * (α - 3) * (α - 4) * t ^ (α - 5) + 720 * c * t
      let φ6 : ℝ → ℝ := fun t => -s * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * t ^ (α - 6) + 720 * c
      (∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t) ∧
      (∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t) ∧
      (∀ t ∈ Set.Icc m M, HasDerivAt φ2 (φ3 t) t) ∧
      (∀ t ∈ Set.Icc m M, HasDerivAt φ3 (φ4 t) t) ∧
      (∀ t ∈ Set.Icc m M, HasDerivAt φ4 (φ5 t) t) ∧
      (∀ t ∈ Set.Icc m M, HasDerivAt φ5 (φ6 t) t) := fun s c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α) htpos).const_mul s).add ((hasDerivAt_pow 6 t).const_mul c)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_; ring
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α - 1) htpos).const_mul (s * α)).add ((hasDerivAt_pow 5 t).const_mul (6 * c))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply]) |>.congr_deriv ?_
      rw [show α - 1 - 1 = α - 2 by ring]; ring
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α - 2) htpos).const_mul (s * α * (α - 1))).add ((hasDerivAt_pow 4 t).const_mul (30 * c))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply]) |>.congr_deriv ?_
      rw [show α - 2 - 1 = α - 3 by ring]; ring
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α - 3) htpos).const_mul (s * α * (α - 1) * (α - 2))).add ((hasDerivAt_pow 3 t).const_mul (120 * c))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply]) |>.congr_deriv ?_
      rw [show α - 3 - 1 = α - 4 by ring]; ring
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α - 4) htpos).const_mul (s * α * (α - 1) * (α - 2) * (α - 3))).add ((hasDerivAt_pow 2 t).const_mul (360 * c))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply]) |>.congr_deriv ?_
      rw [show α - 4 - 1 = α - 5 by ring]; ring
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos_k6 (α := α - 5) htpos).const_mul (s * α * (α - 1) * (α - 2) * (α - 3) * (α - 4))).add ((hasDerivAt_id t).const_mul (720 * c))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, id_eq]) |>.congr_deriv ?_
      rw [show α - 5 - 1 = α - 6 by ring]; ring
  constructor
  · -- Lower bound: `φ(t) = -t^α - C t^6` with `C = (1/720) P_α M^(α-6)` has `φ⁽⁶⁾ ≥ 0` on `[m, M]`
    let C := (1 / 720 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * M ^ (α - 6)
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hderiv6_aux (-1) (-C)
    have hnn : ∀ t ∈ Set.Icc m M,
        0 ≤ -(-1 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * t ^ (α - 6) + 720 * (-C) := fun t ht => by
      have hle := rpow_antitone_neg_k6 (lt_of_lt_of_le hm ht.1) ht.2 (by linarith : α - 6 ≤ 0)
      dsimp only [C]; nlinarith only [hle, hprod_pos]
    have hsum := six_convex_sum_le hu1_ge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hu6_le
      hp1r hp2r hp3r hp4r hp5r hd1 hd2 hd3 hd4 hd5 hd6 hnn
    have hcoeff : C * (6 * ((e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 : ℤ) : ℝ)) =
        (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
        ((e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 : ℤ) : ℝ) * M ^ (α - 6) := by
      dsimp only [C]; ring
    linear_combination hsum - C * hp6_diff + hcoeff
  · -- Upper bound: `φ(t) = t^α + C t^6` with `C = (1/720) P_α m^(α-6)` has `φ⁽⁶⁾ ≥ 0` on `[m, M]`
    let C := (1 / 720 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * m ^ (α - 6)
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hderiv6_aux 1 C
    have hnn : ∀ t ∈ Set.Icc m M,
        0 ≤ -(1 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * t ^ (α - 6) + 720 * C := fun t ht => by
      have hle := rpow_antitone_neg_k6 hm ht.1 (by linarith : α - 6 ≤ 0)
      dsimp only [C]; nlinarith only [hle, hprod_pos]
    have hsum := six_convex_sum_le hu1_ge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hu6_le
      hp1r hp2r hp3r hp4r hp5r hd1 hd2 hd3 hd4 hd5 hd6 hnn
    have hcoeff : C * (6 * ((e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 : ℤ) : ℝ)) =
        (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
        ((e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 : ℤ) : ℝ) * m ^ (α - 6) := by
      dsimp only [C]; ring
    linear_combination hsum + C * hp6_diff - hcoeff

/-- **ASYMPTOTIC SHARPNESS OF `C₆(α) = 120 α(1-α)(2-α)(3-α)(4-α)(5-α)`**:
    For EVERY `α ∈ (0, 1)` and `m ≥ 1`, the shifted unique minimal PTE-6 witness
    `{m, m+3, m+5, m+11, m+13, m+16}` vs `{m+1, m+1, m+8, m+8, m+15, m+15}` satisfies:
      `C₆(α) · (m + 16)^(α - 6) ≤ ∑ v_j^α - ∑ u_i^α ≤ C₆(α) · m^(α - 6)`! -/
theorem rpow_k6_upper_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (hm : 1 ≤ m) :
    let u1 : ℤ := m;      let u2 : ℤ := m + 3;  let u3 : ℤ := m + 5
    let u4 : ℤ := m + 11; let u5 : ℤ := m + 13; let u6 : ℤ := m + 16
    let v1 : ℤ := m + 1;  let v2 : ℤ := m + 1;  let v3 : ℤ := m + 8
    let v4 : ℤ := m + 8;  let v5 : ℤ := m + 15; let v6 : ℤ := m + 15
    120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + 16 : ℕ) : ℝ) ^ (α - 6)) ≤
      ((v1 : ℝ)^α + (v2 : ℝ)^α + (v3 : ℝ)^α + (v4 : ℝ)^α + (v5 : ℝ)^α + (v6 : ℝ)^α) -
      ((u1 : ℝ)^α + (u2 : ℝ)^α + (u3 : ℝ)^α + (u4 : ℝ)^α + (u5 : ℝ)^α + (u6 : ℝ)^α) ∧
    ((v1 : ℝ)^α + (v2 : ℝ)^α + (v3 : ℝ)^α + (v4 : ℝ)^α + (v5 : ℝ)^α + (v6 : ℝ)^α) -
      ((u1 : ℝ)^α + (u2 : ℝ)^α + (u3 : ℝ)^α + (u4 : ℝ)^α + (u5 : ℝ)^α + (u6 : ℝ)^α) ≤
      120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * ((m : ℝ) ^ (α - 6)) := by
  intro u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmM : (m : ℝ) ≤ ((m + 16 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 16)
  have he6 : e6_6 v1 v2 v3 v4 v5 v6 - e6_6 u1 u2 u3 u4 u5 u6 = 14400 := by
    dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, e6_6]; ring
  have h2 := rpow_k6_pte_two_sided hα0 hα1 hm_pos hmM u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u1)) (by exact_mod_cast (by omega : u1 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u2)) (by exact_mod_cast (by omega : u2 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u3)) (by exact_mod_cast (by omega : u3 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u4)) (by exact_mod_cast (by omega : u4 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u5)) (by exact_mod_cast (by omega : u5 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ u6)) (by exact_mod_cast (by omega : u6 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v1)) (by exact_mod_cast (by omega : v1 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v2)) (by exact_mod_cast (by omega : v2 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v3)) (by exact_mod_cast (by omega : v3 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v4)) (by exact_mod_cast (by omega : v4 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v5)) (by exact_mod_cast (by omega : v5 ≤ (m + 16 : ℕ)))
    (by exact_mod_cast (by omega : (m : ℤ) ≤ v6)) (by exact_mod_cast (by omega : v6 ≤ (m + 16 : ℕ)))
    (by dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, p1_6]; ring)
    (by dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, p2_6]; ring)
    (by dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, p3_6]; ring)
    (by dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, p4_6]; ring)
    (by dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, p5_6]; ring)
    (by linarith)
  rw [he6] at h2
  constructor
  · convert h2.1 using 1; push_cast; ring
  · convert h2.2 using 1; push_cast; ring

/-! ### Part 2: Alternating Taylor Bounds up to Degree 6 for `(1 + t)^α` (`t ≥ 0`) -/

private lemma nonneg_of_deriv_nonneg_k6 {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx).1).deriv]; exact hf' x (interior_subset hx).1)
  exact le_trans hf0 (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

private lemma hasDerivAt_one_add_rpow_k6 (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ β) (β * (1 + x) ^ (β - 1)) x := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 := (Real.hasDerivAt_rpow_const (p := β) (Or.inl (ne_of_gt hpos))).comp x h1
  rw [mul_one] at h2
  exact h2

private lemma rpow_one_add_le_one_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ β ≤ 1 := by
  have := rpow_antitone_neg_k6 (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ 1 + t) hβ
  simpa using this

private lemma rpow_one_add_ge_lin_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    1 + β * t ≤ (1 + t) ^ β := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ β - (1 + β * x))
    (f' := fun x => (-β) * (1 - (1 + x) ^ (β - 1)))
    (by simp)
    (fun x hx => by
      have h1 := hasDerivAt_one_add_rpow_k6 β hx
      have h2 : HasDerivAt (fun y => 1 + β * y) β x := by simpa using ((hasDerivAt_id x).const_mul β).const_add (1 : ℝ)
      convert h1.sub h2 using 1; ring)
    (fun x hx => mul_nonneg (by linarith) (sub_nonneg.mpr (rpow_one_add_le_one_neg (by linarith) hx)))
    t ht
  linarith

private lemma rpow_one_add_le_quad_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ β ≤ 1 + β * t + β * (β - 1) / 2 * t ^ 2 := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => 1 + β * x + β * (β - 1) / 2 * x ^ 2 - (1 + x) ^ β)
    (f' := fun x => (-β) * ((1 + x) ^ (β - 1) - (1 + (β - 1) * x)))
    (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + β * y) β x := by simpa using ((hasDerivAt_id x).const_mul β).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => β * (β - 1) / 2 * y ^ 2) (β * (β - 1) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (β * (β - 1) / 2) using 1; ring
      convert (ha.add hb).sub (hasDerivAt_one_add_rpow_k6 β hx) using 1; ring)
    (fun x hx => mul_nonneg (by linarith) (sub_nonneg.mpr (rpow_one_add_ge_lin_neg (by linarith) hx)))
    t ht
  linarith

private lemma rpow_one_add_ge_cubic_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    1 + β * t + β * (β - 1) / 2 * t ^ 2 + β * (β - 1) * (β - 2) / 6 * t ^ 3 ≤ (1 + t) ^ β := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ β - (1 + β * x + β * (β - 1) / 2 * x ^ 2 + β * (β - 1) * (β - 2) / 6 * x ^ 3))
    (f' := fun x => (-β) * (1 + (β - 1) * x + (β - 1) * (β - 2) / 2 * x ^ 2 - (1 + x) ^ (β - 1)))
    (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + β * y) β x := by simpa using ((hasDerivAt_id x).const_mul β).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => β * (β - 1) / 2 * y ^ 2) (β * (β - 1) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (β * (β - 1) / 2) using 1; ring
      have hc : HasDerivAt (fun y => β * (β - 1) * (β - 2) / 6 * y ^ 3) (β * (β - 1) * (β - 2) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (β * (β - 1) * (β - 2) / 6) using 1
      convert (hasDerivAt_one_add_rpow_k6 β hx).sub ((ha.add hb).add hc) using 1; ring)
    (fun x hx => mul_nonneg (by linarith) (sub_nonneg.mpr (by
      have := rpow_one_add_le_quad_neg (β := β - 1) (by linarith) hx
      rw [show β - 1 - 1 = β - 2 by ring] at this; exact this)))
    t ht
  linarith

private lemma rpow_one_add_le_quart_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ β ≤ 1 + β * t + β * (β - 1) / 2 * t ^ 2 + β * (β - 1) * (β - 2) / 6 * t ^ 3 +
      β * (β - 1) * (β - 2) * (β - 3) / 24 * t ^ 4 := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => 1 + β * x + β * (β - 1) / 2 * x ^ 2 + β * (β - 1) * (β - 2) / 6 * x ^ 3 +
        β * (β - 1) * (β - 2) * (β - 3) / 24 * x ^ 4 - (1 + x) ^ β)
    (f' := fun x => (-β) * ((1 + x) ^ (β - 1) - (1 + (β - 1) * x + (β - 1) * (β - 2) / 2 * x ^ 2 +
        (β - 1) * (β - 2) * (β - 3) / 6 * x ^ 3)))
    (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + β * y) β x := by simpa using ((hasDerivAt_id x).const_mul β).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => β * (β - 1) / 2 * y ^ 2) (β * (β - 1) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (β * (β - 1) / 2) using 1; ring
      have hc : HasDerivAt (fun y => β * (β - 1) * (β - 2) / 6 * y ^ 3) (β * (β - 1) * (β - 2) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (β * (β - 1) * (β - 2) / 6) using 1
      have hd : HasDerivAt (fun y => β * (β - 1) * (β - 2) * (β - 3) / 24 * y ^ 4)
          (β * (β - 1) * (β - 2) * (β - 3) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (β * (β - 1) * (β - 2) * (β - 3) / 24) using 1
      convert (((ha.add hb).add hc).add hd).sub (hasDerivAt_one_add_rpow_k6 β hx) using 1; ring)
    (fun x hx => mul_nonneg (by linarith) (sub_nonneg.mpr (by
      have := rpow_one_add_ge_cubic_neg (β := β - 1) (by linarith) hx
      rw [show β - 1 - 1 = β - 2 by ring, show β - 1 - 2 = β - 3 by ring] at this; exact this)))
    t ht
  linarith

private lemma rpow_one_add_ge_quint_neg {β : ℝ} (hβ : β ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    1 + β * t + β * (β - 1) / 2 * t ^ 2 + β * (β - 1) * (β - 2) / 6 * t ^ 3 +
      β * (β - 1) * (β - 2) * (β - 3) / 24 * t ^ 4 +
      β * (β - 1) * (β - 2) * (β - 3) * (β - 4) / 120 * t ^ 5 ≤ (1 + t) ^ β := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ β - (1 + β * x + β * (β - 1) / 2 * x ^ 2 + β * (β - 1) * (β - 2) / 6 * x ^ 3 +
        β * (β - 1) * (β - 2) * (β - 3) / 24 * x ^ 4 +
        β * (β - 1) * (β - 2) * (β - 3) * (β - 4) / 120 * x ^ 5))
    (f' := fun x => (-β) * (1 + (β - 1) * x + (β - 1) * (β - 2) / 2 * x ^ 2 +
        (β - 1) * (β - 2) * (β - 3) / 6 * x ^ 3 +
        (β - 1) * (β - 2) * (β - 3) * (β - 4) / 24 * x ^ 4 - (1 + x) ^ (β - 1)))
    (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + β * y) β x := by simpa using ((hasDerivAt_id x).const_mul β).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => β * (β - 1) / 2 * y ^ 2) (β * (β - 1) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (β * (β - 1) / 2) using 1; ring
      have hc : HasDerivAt (fun y => β * (β - 1) * (β - 2) / 6 * y ^ 3) (β * (β - 1) * (β - 2) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (β * (β - 1) * (β - 2) / 6) using 1
      have hd : HasDerivAt (fun y => β * (β - 1) * (β - 2) * (β - 3) / 24 * y ^ 4)
          (β * (β - 1) * (β - 2) * (β - 3) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (β * (β - 1) * (β - 2) * (β - 3) / 24) using 1
      have he : HasDerivAt (fun y => β * (β - 1) * (β - 2) * (β - 3) * (β - 4) / 120 * y ^ 5)
          (β * (β - 1) * (β - 2) * (β - 3) * (β - 4) / 120 * (5 * x ^ 4)) x := by
        convert (hasDerivAt_pow 5 x).const_mul (β * (β - 1) * (β - 2) * (β - 3) * (β - 4) / 120) using 1
      convert (hasDerivAt_one_add_rpow_k6 β hx).sub ((((ha.add hb).add hc).add hd).add he) using 1; ring)
    (fun x hx => mul_nonneg (by linarith) (sub_nonneg.mpr (by
      have := rpow_one_add_le_quart_neg (β := β - 1) (by linarith) hx
      rw [show β - 1 - 1 = β - 2 by ring, show β - 1 - 2 = β - 3 by ring,
          show β - 1 - 3 = β - 4 by ring] at this; exact this)))
    t ht
  linarith

-- Now integrate once for `α ∈ (0, 1)` to get alternating bounds up to degree 6!
private lemma rpow_one_add_le_lin_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ α ≤ 1 + α * t := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => 1 + α * x - (1 + x) ^ α)
    (f' := fun x => α * (1 - (1 + x) ^ (α - 1))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      convert ha.sub (hasDerivAt_one_add_rpow_k6 α hx) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (rpow_one_add_le_one_neg (by linarith) hx))) t ht
  linarith

private lemma rpow_one_add_ge_quad_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + α * t - α * (1 - α) / 2 * t ^ 2 ≤ (1 + t) ^ α := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ α - (1 + α * x - α * (1 - α) / 2 * x ^ 2))
    (f' := fun x => α * ((1 + x) ^ (α - 1) - (1 + (α - 1) * x))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => α * (1 - α) / 2 * y ^ 2) (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      convert (hasDerivAt_one_add_rpow_k6 α hx).sub (ha.sub hb) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (rpow_one_add_ge_lin_neg (by linarith) hx))) t ht
  linarith

private lemma rpow_one_add_le_cubic_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ α ≤ 1 + α * t - α * (1 - α) / 2 * t ^ 2 + α * (1 - α) * (2 - α) / 6 * t ^ 3 := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => 1 + α * x - α * (1 - α) / 2 * x ^ 2 + α * (1 - α) * (2 - α) / 6 * x ^ 3 - (1 + x) ^ α)
    (f' := fun x => α * (1 + (α - 1) * x + (α - 1) * (α - 2) / 2 * x ^ 2 - (1 + x) ^ (α - 1))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => α * (1 - α) / 2 * y ^ 2) (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y => α * (1 - α) * (2 - α) / 6 * y ^ 3) (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      convert ((ha.sub hb).add hc).sub (hasDerivAt_one_add_rpow_k6 α hx) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (by
      have := rpow_one_add_le_quad_neg (β := α - 1) (by linarith) hx
      rw [show α - 1 - 1 = α - 2 by ring] at this; exact this))) t ht
  linarith

private lemma rpow_one_add_ge_quart_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + α * t - α * (1 - α) / 2 * t ^ 2 + α * (1 - α) * (2 - α) / 6 * t ^ 3 -
      α * (1 - α) * (2 - α) * (3 - α) / 24 * t ^ 4 ≤ (1 + t) ^ α := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ α - (1 + α * x - α * (1 - α) / 2 * x ^ 2 +
        α * (1 - α) * (2 - α) / 6 * x ^ 3 - α * (1 - α) * (2 - α) * (3 - α) / 24 * x ^ 4))
    (f' := fun x => α * ((1 + x) ^ (α - 1) - (1 + (α - 1) * x + (α - 1) * (α - 2) / 2 * x ^ 2 +
        (α - 1) * (α - 2) * (α - 3) / 6 * x ^ 3))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => α * (1 - α) / 2 * y ^ 2) (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y => α * (1 - α) * (2 - α) / 6 * y ^ 3) (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      have hd : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) / 24 * y ^ 4)
          (α * (1 - α) * (2 - α) * (3 - α) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) / 24) using 1
      convert (hasDerivAt_one_add_rpow_k6 α hx).sub (((ha.sub hb).add hc).sub hd) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (by
      have := rpow_one_add_ge_cubic_neg (β := α - 1) (by linarith) hx
      rw [show α - 1 - 1 = α - 2 by ring, show α - 1 - 2 = α - 3 by ring] at this; exact this))) t ht
  linarith

private lemma rpow_one_add_le_quint_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ α ≤ 1 + α * t - α * (1 - α) / 2 * t ^ 2 + α * (1 - α) * (2 - α) / 6 * t ^ 3 -
      α * (1 - α) * (2 - α) * (3 - α) / 24 * t ^ 4 +
      α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * t ^ 5 := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => 1 + α * x - α * (1 - α) / 2 * x ^ 2 + α * (1 - α) * (2 - α) / 6 * x ^ 3 -
        α * (1 - α) * (2 - α) * (3 - α) / 24 * x ^ 4 +
        α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * x ^ 5 - (1 + x) ^ α)
    (f' := fun x => α * (1 + (α - 1) * x + (α - 1) * (α - 2) / 2 * x ^ 2 +
        (α - 1) * (α - 2) * (α - 3) / 6 * x ^ 3 +
        (α - 1) * (α - 2) * (α - 3) * (α - 4) / 24 * x ^ 4 - (1 + x) ^ (α - 1))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => α * (1 - α) / 2 * y ^ 2) (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y => α * (1 - α) * (2 - α) / 6 * y ^ 3) (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      have hd : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) / 24 * y ^ 4)
          (α * (1 - α) * (2 - α) * (3 - α) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) / 24) using 1
      have he : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * y ^ 5)
          (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * (5 * x ^ 4)) x := by
        convert (hasDerivAt_pow 5 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120) using 1
      convert ((((ha.sub hb).add hc).sub hd).add he).sub (hasDerivAt_one_add_rpow_k6 α hx) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (by
      have := rpow_one_add_le_quart_neg (β := α - 1) (by linarith) hx
      rw [show α - 1 - 1 = α - 2 by ring, show α - 1 - 2 = α - 3 by ring,
          show α - 1 - 3 = α - 4 by ring] at this; exact this))) t ht
  linarith

private lemma rpow_one_add_ge_sext_k6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + α * t - α * (1 - α) / 2 * t ^ 2 + α * (1 - α) * (2 - α) / 6 * t ^ 3 -
      α * (1 - α) * (2 - α) * (3 - α) / 24 * t ^ 4 +
      α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * t ^ 5 -
      α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720 * t ^ 6 ≤ (1 + t) ^ α := by
  have h := nonneg_of_deriv_nonneg_k6
    (f := fun x => (1 + x) ^ α - (1 + α * x - α * (1 - α) / 2 * x ^ 2 + α * (1 - α) * (2 - α) / 6 * x ^ 3 -
        α * (1 - α) * (2 - α) * (3 - α) / 24 * x ^ 4 +
        α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * x ^ 5 -
        α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720 * x ^ 6))
    (f' := fun x => α * ((1 + x) ^ (α - 1) - (1 + (α - 1) * x + (α - 1) * (α - 2) / 2 * x ^ 2 +
        (α - 1) * (α - 2) * (α - 3) / 6 * x ^ 3 +
        (α - 1) * (α - 2) * (α - 3) * (α - 4) / 24 * x ^ 4 +
        (α - 1) * (α - 2) * (α - 3) * (α - 4) * (α - 5) / 120 * x ^ 5))) (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y => 1 + α * y) α x := by simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y => α * (1 - α) / 2 * y ^ 2) (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y => α * (1 - α) * (2 - α) / 6 * y ^ 3) (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      have hd : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) / 24 * y ^ 4)
          (α * (1 - α) * (2 - α) * (3 - α) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) / 24) using 1
      have he : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * y ^ 5)
          (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120 * (5 * x ^ 4)) x := by
        convert (hasDerivAt_pow 5 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120) using 1
      have hf : HasDerivAt (fun y => α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720 * y ^ 6)
          (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720 * (6 * x ^ 5)) x := by
        convert (hasDerivAt_pow 6 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720) using 1
      convert (hasDerivAt_one_add_rpow_k6 α hx).sub (((((ha.sub hb).add hc).sub hd).add he).sub hf) using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (sub_nonneg.mpr (by
      have := rpow_one_add_ge_quint_neg (β := α - 1) (by linarith) hx
      rw [show α - 1 - 1 = α - 2 by ring, show α - 1 - 2 = α - 3 by ring,
          show α - 1 - 3 = α - 4 by ring, show α - 1 - 4 = α - 5 by ring] at this; exact this))) t ht
  linarith

private lemma abs_diff_six_rem_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 R : ℝ}
    (ha1 : 0 ≤ a1 ∧ a1 ≤ R) (ha2 : 0 ≤ a2 ∧ a2 ≤ R) (ha3 : 0 ≤ a3 ∧ a3 ≤ R)
    (ha4 : 0 ≤ a4 ∧ a4 ≤ R) (ha5 : 0 ≤ a5 ∧ a5 ≤ R) (ha6 : 0 ≤ a6 ∧ a6 ≤ R)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ R) (hb2 : 0 ≤ b2 ∧ b2 ≤ R) (hb3 : 0 ≤ b3 ∧ b3 ≤ R)
    (hb4 : 0 ≤ b4 ∧ b4 ≤ R) (hb5 : 0 ≤ b5 ∧ b5 ≤ R) (hb6 : 0 ≤ b6 ∧ b6 ≤ R) :
    |(a1 + a2 + a3 + a4 + a5 + a6) - (b1 + b2 + b3 + b4 + b5 + b6)| ≤ 6 * R := by
  rw [abs_le]; constructor <;> linarith

/-- Equal `p₁..p₅` and equal `e₆` implies equal multisets in `ℤ`, hence equal `∑ f(a_i) = ∑ f(b_j)`. -/
private lemma fun_sum_eq_of_equal_sextic_moments (f : ℤ → ℝ)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6)
    (he6 : e6_6 a1 a2 a3 a4 a5 a6 = e6_6 b1 b2 b3 b4 b5 b6) :
    f a1 + f a2 + f a3 + f a4 + f a5 + f a6 = f b1 + f b2 + f b3 + f b4 + f b5 + f b6 := by
  obtain ⟨he1, he2, he3, he4, he5⟩ := pte6_elem_eq_of_power_eq5 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  open Polynomial in
  have hpoly_eq :
      ((X - C a1)*(X - C a2)*(X - C a3)*(X - C a4)*(X - C a5)*(X - C a6) : ℤ[X]) =
      ((X - C b1)*(X - C b2)*(X - C b3)*(X - C b4)*(X - C b5)*(X - C b6) : ℤ[X]) := by
    have hexp : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        ((X - C z1)*(X - C z2)*(X - C z3)*(X - C z4)*(X - C z5)*(X - C z6) : ℤ[X]) =
        X^6 - C (e1_6 z1 z2 z3 z4 z5 z6) * X^5 + C (e2_6 z1 z2 z3 z4 z5 z6) * X^4 -
        C (e3_6 z1 z2 z3 z4 z5 z6) * X^3 + C (e4_6 z1 z2 z3 z4 z5 z6) * X^2 -
        C (e5_6 z1 z2 z3 z4 z5 z6) * X + C (e6_6 z1 z2 z3 z4 z5 z6) := fun z1 z2 z3 z4 z5 z6 => by
      unfold e1_6 e2_6 e3_6 e4_6 e5_6 e6_6; simp only [map_add, map_mul]; ring
    rw [hexp a1 a2 a3 a4 a5 a6, hexp b1 b2 b3 b4 b5 b6, he1, he2, he3, he4, he5, he6]
  have hroots : ([a1, a2, a3, a4, a5, a6] : Multiset ℤ) = ([b1, b2, b3, b4, b5, b6] : Multiset ℤ) := by
    have hrm : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        (((Polynomial.X - Polynomial.C z1)*(Polynomial.X - Polynomial.C z2)*
          (Polynomial.X - Polynomial.C z3)*(Polynomial.X - Polynomial.C z4)*
          (Polynomial.X - Polynomial.C z5)*(Polynomial.X - Polynomial.C z6) : ℤ[X])).roots =
        ([z1, z2, z3, z4, z5, z6] : Multiset ℤ) := fun z1 z2 z3 z4 z5 z6 => by
      have h1 : (Polynomial.X - Polynomial.C z1 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z1
      have h2 : (Polynomial.X - Polynomial.C z2 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z2
      have h3 : (Polynomial.X - Polynomial.C z3 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z3
      have h4 : (Polynomial.X - Polynomial.C z4 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z4
      have h5 : (Polynomial.X - Polynomial.C z5 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z5
      have h6 : (Polynomial.X - Polynomial.C z6 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero z6
      have h12 := mul_ne_zero h1 h2
      have h123 := mul_ne_zero h12 h3
      have h1234 := mul_ne_zero h123 h4
      have h12345 := mul_ne_zero h1234 h5
      rw [Polynomial.roots_mul (mul_ne_zero h12345 h6),
          Polynomial.roots_mul (mul_ne_zero h1234 h5),
          Polynomial.roots_mul (mul_ne_zero h123 h4),
          Polynomial.roots_mul (mul_ne_zero h12 h3),
          Polynomial.roots_mul (mul_ne_zero h1 h2)]
      simp only [Polynomial.roots_X_sub_C]; rfl
    rw [← hrm a1 a2 a3 a4 a5 a6, ← hrm b1 b2 b3 b4 b5 b6, hpoly_eq]
  have hsum := congrArg (fun M : Multiset ℤ => (M.map f).sum) hroots
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  linarith

/-! ### Part 3: Full Uniform `k = 6` Narrow-Window Theorem (`m ≥ 203, L^6 ≤ m`) -/

/-- **PILLAR 3B — FULL UNIFORM `k = 6` NARROW-WINDOW THEOREM (`m ≥ 203, L^6 ≤ m`)**:
    For EVERY real exponent `α ∈ (0, 1)`, ALL `203 ≤ m`, `1 ≤ L`, `L^6 ≤ m`, and ANY
    integer 6-tuples `a, b ∈ [m, m + L]^6` with `∑ a_i^α ≠ ∑ b_j^α` (PTE-6 OR non-PTE!):
      `120 α(1-α)(2-α)(3-α)(4-α)(5-α) · (m + L)^(α - 6) ≤ |∑ a_i^α - ∑ b_j^α|`. -/
theorem rpow_k6_narrow_window_exact {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m L : ℕ} (hm : 203 ≤ m) (hL1 : 1 ≤ L) (hL6 : L ^ 6 ≤ m)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L) (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L) (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (ha5 : (m : ℤ) ≤ a5) (ha5' : a5 ≤ m + L) (ha6 : (m : ℤ) ≤ a6) (ha6' : a6 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L) (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L) (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hb5 : (m : ℤ) ≤ b5) (hb5' : b5 ≤ m + L) (hb6 : (m : ℤ) ≤ b6) (hb6' : b6 ≤ m + L)
    (hne : (a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α ≠
           (b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α) :
    120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + L : ℕ) : ℝ) ^ (α - 6)) ≤
      |((a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α) -
       ((b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α)| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm203 : (203 : ℝ) ≤ m := by exact_mod_cast hm
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL6_r : (L : ℝ) ^ 6 ≤ m := by exact_mod_cast hL6
  have hm_le_mL : (m : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + L)
  have hma_pos : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
  have h1a : 0 ≤ 1 - α := by linarith
  have h2a : 0 ≤ 2 - α := by linarith
  have h3a : 0 ≤ 3 - α := by linarith
  have h4a : 0 ≤ 4 - α := by linarith
  have h5a : 0 ≤ 5 - α := by linarith
  have hC_nn : 0 ≤ 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) := by positivity
  have hgoal_of_m :
      120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * ((m : ℝ) ^ (α - 6)) ≤
        |((a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α) -
         ((b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α)| →
      120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + L : ℕ) : ℝ) ^ (α - 6)) ≤
        |((a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α) -
         ((b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α)| := fun h =>
    le_trans (mul_le_mul_of_nonneg_left (rpow_antitone_neg_k6 hm_pos hm_le_mL (by linarith)) hC_nn) h
  set u1 : ℤ := a1 - m; set u2 : ℤ := a2 - m; set u3 : ℤ := a3 - m
  set u4 : ℤ := a4 - m; set u5 : ℤ := a5 - m; set u6 : ℤ := a6 - m
  set v1 : ℤ := b1 - m; set v2 : ℤ := b2 - m; set v3 : ℤ := b3 - m
  set v4 : ℤ := b4 - m; set v5 : ℤ := b5 - m; set v6 : ℤ := b6 - m
  have hu_bd : ∀ u : ℤ, 0 ≤ u → u ≤ L → 0 ≤ (u : ℝ) / m ∧ (u : ℝ) / m ≤ (L : ℝ) / m := fun u h0 hL =>
    ⟨div_nonneg (by exact_mod_cast h0) (le_of_lt hm_pos),
     div_le_div_of_nonneg_right (by exact_mod_cast hL) (le_of_lt hm_pos)⟩
  have hu1_b := hu_bd u1 (by omega) (by omega); have hu2_b := hu_bd u2 (by omega) (by omega)
  have hu3_b := hu_bd u3 (by omega) (by omega); have hu4_b := hu_bd u4 (by omega) (by omega)
  have hu5_b := hu_bd u5 (by omega) (by omega); have hu6_b := hu_bd u6 (by omega) (by omega)
  have hv1_b := hu_bd v1 (by omega) (by omega); have hv2_b := hu_bd v2 (by omega) (by omega)
  have hv3_b := hu_bd v3 (by omega) (by omega); have hv4_b := hu_bd v4 (by omega) (by omega)
  have hv5_b := hu_bd v5 (by omega) (by omega); have hv6_b := hu_bd v6 (by omega) (by omega)
  have hterm : ∀ (x : ℤ), (m : ℤ) ≤ x → (x : ℝ) ^ α = (m : ℝ) ^ α * (1 + ((x - m : ℤ) : ℝ) / m) ^ α := fun x hx => by
    have hnn : 0 ≤ 1 + ((x - m : ℤ) : ℝ) / m := by
      have : (0 : ℝ) ≤ ((x - m : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ x - m)
      positivity
    rw [← Real.mul_rpow (le_of_lt hm_pos) hnn]
    congr 1; push_cast; field_simp [ne_of_gt hm_pos]; ring
  set Δf := ((1 + (u1 : ℝ)/m)^α + (1 + (u2 : ℝ)/m)^α + (1 + (u3 : ℝ)/m)^α +
             (1 + (u4 : ℝ)/m)^α + (1 + (u5 : ℝ)/m)^α + (1 + (u6 : ℝ)/m)^α) -
            ((1 + (v1 : ℝ)/m)^α + (1 + (v2 : ℝ)/m)^α + (1 + (v3 : ℝ)/m)^α +
             (1 + (v4 : ℝ)/m)^α + (1 + (v5 : ℝ)/m)^α + (1 + (v6 : ℝ)/m)^α)
  have hscale : |((a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α) -
      ((b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α)| = (m : ℝ) ^ α * |Δf| := by
    rw [hterm a1 ha1, hterm a2 ha2, hterm a3 ha3, hterm a4 ha4, hterm a5 ha5, hterm a6 ha6,
        hterm b1 hb1, hterm b2 hb2, hterm b3 hb3, hterm b4 hb4, hterm b5 hb5, hterm b6 hb6]
    have hfact : ((m : ℝ)^α*(1+(u1:ℝ)/m)^α + (m:ℝ)^α*(1+(u2:ℝ)/m)^α + (m:ℝ)^α*(1+(u3:ℝ)/m)^α +
        (m:ℝ)^α*(1+(u4:ℝ)/m)^α + (m:ℝ)^α*(1+(u5:ℝ)/m)^α + (m:ℝ)^α*(1+(u6:ℝ)/m)^α) -
       ((m:ℝ)^α*(1+(v1:ℝ)/m)^α + (m:ℝ)^α*(1+(v2:ℝ)/m)^α + (m:ℝ)^α*(1+(v3:ℝ)/m)^α +
        (m:ℝ)^α*(1+(v4:ℝ)/m)^α + (m:ℝ)^α*(1+(v5:ℝ)/m)^α + (m:ℝ)^α*(1+(v6:ℝ)/m)^α) = (m : ℝ) ^ α * Δf := by
      dsimp only [Δf]; ring
    rw [hfact, abs_mul, abs_of_pos hma_pos]
  by_cases hp1 : p1_6 u1 u2 u3 u4 u5 u6 = p1_6 v1 v2 v3 v4 v5 v6
  · by_cases hp2 : p2_6 u1 u2 u3 u4 u5 u6 = p2_6 v1 v2 v3 v4 v5 v6
    · by_cases hp3 : p3_6 u1 u2 u3 u4 u5 u6 = p3_6 v1 v2 v3 v4 v5 v6
      · by_cases hp4 : p4_6 u1 u2 u3 u4 u5 u6 = p4_6 v1 v2 v3 v4 v5 v6
        · by_cases hp5 : p5_6 u1 u2 u3 u4 u5 u6 = p5_6 v1 v2 v3 v4 v5 v6
          · -- Level 6: PTE-6 (`p₁..p₅` match, `|Δe₆| ≥ 14400`)
            have hap1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6 := by
              unfold p1_6 at hp1 ⊢; omega
            have hap2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6 := by
              unfold p1_6 at hp1; unfold p2_6 at hp2 ⊢; dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6] at hp1 hp2
              linear_combination hp2 + 2 * (m : ℤ) * hp1
            have hap3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6 := by
              unfold p1_6 at hp1; unfold p2_6 at hp2; unfold p3_6 at hp3 ⊢; dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6] at hp1 hp2 hp3
              linear_combination hp3 + 3 * (m : ℤ) * hp2 + 3 * (m : ℤ)^2 * hp1
            have hap4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6 := by
              unfold p1_6 at hp1; unfold p2_6 at hp2; unfold p3_6 at hp3; unfold p4_6 at hp4 ⊢; dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6] at hp1 hp2 hp3 hp4
              linear_combination hp4 + 4 * (m : ℤ) * hp3 + 6 * (m : ℤ)^2 * hp2 + 4 * (m : ℤ)^3 * hp1
            have hap5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6 := by
              unfold p1_6 at hp1; unfold p2_6 at hp2; unfold p3_6 at hp3; unfold p4_6 at hp4; unfold p5_6 at hp5 ⊢; dsimp only [u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6] at hp1 hp2 hp3 hp4 hp5
              linear_combination hp5 + 5*(m:ℤ)*hp4 + 10*(m:ℤ)^2*hp3 + 10*(m:ℤ)^3*hp2 + 5*(m:ℤ)^4*hp1
            have he6_ne : e6_6 a1 a2 a3 a4 a5 a6 ≠ e6_6 b1 b2 b3 b4 b5 b6 := fun heq =>
              hne (fun_sum_eq_of_equal_sextic_moments (fun z => (z : ℝ) ^ α)
                a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hap1 hap2 hap3 hap4 hap5 heq)
            have hgap := pte6_min_gap_14400 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hap1 hap2 hap3 hap4 hap5 he6_ne
            rcases lt_or_gt_of_ne he6_ne with hlt | hgt
            · have h14400 : (14400 : ℝ) ≤ ((e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ℝ) := by
                have : (14400 : ℤ) ≤ e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 := by
                  rw [abs_of_pos (sub_pos.mpr hlt)] at hgap; exact hgap
                exact_mod_cast this
              have hstep := (rpow_k6_pte_two_sided hα0 hα1 hm_pos hm_le_mL
                a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
                (by exact_mod_cast ha1) (by exact_mod_cast ha1') (by exact_mod_cast ha2) (by exact_mod_cast ha2')
                (by exact_mod_cast ha3) (by exact_mod_cast ha3') (by exact_mod_cast ha4) (by exact_mod_cast ha4')
                (by exact_mod_cast ha5) (by exact_mod_cast ha5') (by exact_mod_cast ha6) (by exact_mod_cast ha6')
                (by exact_mod_cast hb1) (by exact_mod_cast hb1') (by exact_mod_cast hb2) (by exact_mod_cast hb2')
                (by exact_mod_cast hb3) (by exact_mod_cast hb3') (by exact_mod_cast hb4) (by exact_mod_cast hb4')
                (by exact_mod_cast hb5) (by exact_mod_cast hb5') (by exact_mod_cast hb6) (by exact_mod_cast hb6')
                hap1 hap2 hap3 hap4 hap5 hlt).1
              have hmul : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + L : ℕ) : ℝ) ^ (α - 6)) ≤
                  (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
                    ((e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ℝ) * (((m + L : ℕ) : ℝ) ^ (α - 6)) := by
                have h1 : (120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) =
                    (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * 14400 := by ring
                rw [h1]; gcongr
              rw [abs_sub_comm]
              exact le_trans (le_trans hmul hstep) (le_abs_self _)
            · have h14400 : (14400 : ℝ) ≤ ((e6_6 a1 a2 a3 a4 a5 a6 - e6_6 b1 b2 b3 b4 b5 b6 : ℤ) : ℝ) := by
                have : (14400 : ℤ) ≤ e6_6 a1 a2 a3 a4 a5 a6 - e6_6 b1 b2 b3 b4 b5 b6 := by
                  rw [abs_of_neg (sub_neg.mpr hgt)] at hgap; linarith
                exact_mod_cast this
              have hstep := (rpow_k6_pte_two_sided hα0 hα1 hm_pos hm_le_mL
                b1 b2 b3 b4 b5 b6 a1 a2 a3 a4 a5 a6
                (by exact_mod_cast hb1) (by exact_mod_cast hb1') (by exact_mod_cast hb2) (by exact_mod_cast hb2')
                (by exact_mod_cast hb3) (by exact_mod_cast hb3') (by exact_mod_cast hb4) (by exact_mod_cast hb4')
                (by exact_mod_cast hb5) (by exact_mod_cast hb5') (by exact_mod_cast hb6) (by exact_mod_cast hb6')
                (by exact_mod_cast ha1) (by exact_mod_cast ha1') (by exact_mod_cast ha2) (by exact_mod_cast ha2')
                (by exact_mod_cast ha3) (by exact_mod_cast ha3') (by exact_mod_cast ha4) (by exact_mod_cast ha4')
                (by exact_mod_cast ha5) (by exact_mod_cast ha5') (by exact_mod_cast ha6) (by exact_mod_cast ha6')
                hap1.symm hap2.symm hap3.symm hap4.symm hap5.symm hgt).1
              have hmul : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + L : ℕ) : ℝ) ^ (α - 6)) ≤
                  (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) *
                    ((e6_6 a1 a2 a3 a4 a5 a6 - e6_6 b1 b2 b3 b4 b5 b6 : ℤ) : ℝ) * (((m + L : ℕ) : ℝ) ^ (α - 6)) := by
                have h1 : (120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) =
                    (1 / 120 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * 14400 := by ring
                rw [h1]; gcongr
              exact le_trans (le_trans hmul hstep) (le_abs_self _)
          · -- Level 5: `Δp₁..Δp₄ = 0, |Δp₅| ≥ 360` (bottleneck: `360 - 5 = 355 ≥ 72000 / 203`)
            apply hgoal_of_m; rw [hscale]
            have h360z := k6_p5_dvd_360 u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 hp1 hp2 hp3 hp4
            rcases h360z with ⟨q, hq⟩
            have hq_ne : q ≠ 0 := fun hz => hp5 (by rw [hz, mul_zero] at hq; omega)
            have hdp5_ge : (360 : ℝ) ≤ |((p5_6 u1 u2 u3 u4 u5 u6 - p5_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ)| := by
              have : (360 : ℤ) ≤ |p5_6 u1 u2 u3 u4 u5 u6 - p5_6 v1 v2 v3 v4 v5 v6| := by
                rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 360)]
                have := Int.one_le_abs hq_ne; nlinarith only [this]
              exact_mod_cast this
            let c5 := α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120
            let c6 := α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / 720
            let rem5 : ℝ → ℝ := fun t =>
              (1 + α*t - α*(1-α)/2*t^2 + α*(1-α)*(2-α)/6*t^3 - α*(1-α)*(2-α)*(3-α)/24*t^4 + c5*t^5) - (1 + t)^α
            have hrem5 : ∀ t, 0 ≤ t → t ≤ (L : ℝ) / m → 0 ≤ rem5 t ∧ rem5 t ≤ c6 * ((L : ℝ) / m) ^ 6 := fun t ht0 htL => by
              refine ⟨sub_nonneg.mpr (rpow_one_add_le_quint_k6 hα0 hα1 ht0), ?_⟩
              have hge := rpow_one_add_ge_sext_k6 hα0 hα1 ht0
              have hc6_nn : 0 ≤ c6 := by dsimp only [c6]; positivity
              have ht6 : t ^ 6 ≤ ((L : ℝ) / m) ^ 6 := pow_le_pow_left₀ ht0 htL 6
              have : rem5 t ≤ c6 * t ^ 6 := by dsimp only [rem5, c5, c6]; linarith
              exact le_trans this (mul_le_mul_of_nonneg_left ht6 hc6_nn)
            have hrem_bd := abs_diff_six_rem_le
              (hrem5 _ hu1_b.1 hu1_b.2) (hrem5 _ hu2_b.1 hu2_b.2) (hrem5 _ hu3_b.1 hu3_b.2)
              (hrem5 _ hu4_b.1 hu4_b.2) (hrem5 _ hu5_b.1 hu5_b.2) (hrem5 _ hu6_b.1 hu6_b.2)
              (hrem5 _ hv1_b.1 hv1_b.2) (hrem5 _ hv2_b.1 hv2_b.2) (hrem5 _ hv3_b.1 hv3_b.2)
              (hrem5 _ hv4_b.1 hv4_b.2) (hrem5 _ hv5_b.1 hv5_b.2) (hrem5 _ hv6_b.1 hv6_b.2)
            have h1r : (u1:ℝ)+u2+u3+u4+u5+u6 = v1+v2+v3+v4+v5+v6 := by exact_mod_cast hp1
            have h2r : (u1:ℝ)^2+u2^2+u3^2+u4^2+u5^2+u6^2 = v1^2+v2^2+v3^2+v4^2+v5^2+v6^2 := by exact_mod_cast hp2
            have h3r : (u1:ℝ)^3+u2^3+u3^3+u4^3+u5^3+u6^3 = v1^3+v2^3+v3^3+v4^3+v5^3+v6^3 := by exact_mod_cast hp3
            have h4r : (u1:ℝ)^4+u2^4+u3^4+u4^4+u5^4+u6^4 = v1^4+v2^4+v3^4+v4^4+v5^4+v6^4 := by exact_mod_cast hp4
            have hΔ_eq : Δf = c5 * (((p5_6 u1 u2 u3 u4 u5 u6 - p5_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^5) -
                ((rem5 ((u1:ℝ)/m) + rem5 ((u2:ℝ)/m) + rem5 ((u3:ℝ)/m) + rem5 ((u4:ℝ)/m) + rem5 ((u5:ℝ)/m) + rem5 ((u6:ℝ)/m)) -
                 (rem5 ((v1:ℝ)/m) + rem5 ((v2:ℝ)/m) + rem5 ((v3:ℝ)/m) + rem5 ((v4:ℝ)/m) + rem5 ((v5:ℝ)/m) + rem5 ((v6:ℝ)/m))) := by
              dsimp only [Δf, rem5, p5_6]; push_cast
              linear_combination (α / (m : ℝ)) * h1r - (α*(1-α) / (2 * (m : ℝ)^2)) * h2r +
                (α*(1-α)*(2-α) / (6 * (m : ℝ)^3)) * h3r - (α*(1-α)*(2-α)*(3-α) / (24 * (m : ℝ)^4)) * h4r
            have hmain_ge : c5 * (360 / (m : ℝ)^5) ≤ |c5 * (((p5_6 u1 u2 u3 u4 u5 u6 - p5_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^5)| := by
              have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity
              rw [abs_mul, abs_of_nonneg hc5_nn, abs_div, abs_of_pos (pow_pos hm_pos 5)]
              gcongr
            have hrem_le : 6 * (c6 * ((L : ℝ) / m) ^ 6) ≤ c5 * (5 / (m : ℝ)^5) := by
              have hc6_eq : 6 * c6 = c5 * (5 - α) := by dsimp only [c5, c6]; ring
              rw [← mul_assoc, hc6_eq, div_pow]
              have hL6m : (L : ℝ)^6 / (m : ℝ)^6 ≤ 1 / (m : ℝ)^5 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                calc (L : ℝ)^6 * (m : ℝ)^5 ≤ (m : ℝ) * (m : ℝ)^5 := mul_le_mul_of_nonneg_right hL6_r (by positivity)
                  _ = 1 * (m : ℝ)^6 := by ring
              have h5a_le : 5 - α ≤ 5 := by linarith
              have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity
              calc c5 * (5 - α) * ((L : ℝ)^6 / (m : ℝ)^6)
                  ≤ c5 * 5 * (1 / (m : ℝ)^5) := mul_le_mul (mul_le_mul_of_nonneg_left h5a_le hc5_nn) hL6m (by positivity) (by positivity)
                _ = c5 * (5 / (m : ℝ)^5) := by ring
            have hΔ_ge : c5 * (355 / (m : ℝ)^5) ≤ |Δf| := by
              have htri := abs_sub_abs_le_abs_sub
                (c5 * (((p5_6 u1 u2 u3 u4 u5 u6 - p5_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^5))
                ((rem5 ((u1:ℝ)/m) + rem5 ((u2:ℝ)/m) + rem5 ((u3:ℝ)/m) + rem5 ((u4:ℝ)/m) + rem5 ((u5:ℝ)/m) + rem5 ((u6:ℝ)/m)) -
                 (rem5 ((v1:ℝ)/m) + rem5 ((v2:ℝ)/m) + rem5 ((v3:ℝ)/m) + rem5 ((v4:ℝ)/m) + rem5 ((v5:ℝ)/m) + rem5 ((v6:ℝ)/m)))
              rw [← hΔ_eq] at htri
              have : c5 * (360 / (m : ℝ)^5) - c5 * (5 / (m : ℝ)^5) = c5 * (355 / (m : ℝ)^5) := by ring
              linarith
            have hcmp : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / (m : ℝ)^6 ≤ c5 * (355 / (m : ℝ)^5) := by
              have hc5_eq : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) = c5 * (14400 * (5 - α)) := by
                dsimp only [c5]; ring
              rw [hc5_eq, mul_div_assoc]
              have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity
              apply mul_le_mul_of_nonneg_left _ hc5_nn
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h5 : 14400 * (5 - α) ≤ 72000 := by linarith
              have hm6 : (m : ℝ)^6 = (m : ℝ) * (m : ℝ)^5 := by ring
              rw [hm6]
              have : (72000 : ℝ) ≤ 355 * (m : ℝ) := by linarith
              calc 14400 * (5 - α) * (m : ℝ)^5 ≤ 72000 * (m : ℝ)^5 :=
                    mul_le_mul_of_nonneg_right h5 (by positivity)
                _ ≤ (355 * (m : ℝ)) * (m : ℝ)^5 := mul_le_mul_of_nonneg_right this (by positivity)
                _ = 355 * ((m : ℝ) * (m : ℝ)^5) := by ring
            have hfin := mul_le_mul_of_nonneg_left (le_trans hcmp hΔ_ge) (le_of_lt hma_pos)
            rw [← mul_div_assoc, mul_comm ((m : ℝ)^α), mul_div_assoc, rpow_mul_inv_pow_k6 hm_pos 6] at hfin
            simpa using hfin
        · -- Level 4: `Δp₁..Δp₃ = 0, |Δp₄| ≥ 48`
          apply hgoal_of_m; rw [hscale]
          have h48z := k6_p4_dvd_48 u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 hp1 hp2 hp3
          rcases h48z with ⟨q, hq⟩
          have hq_ne : q ≠ 0 := fun hz => hp4 (by rw [hz, mul_zero] at hq; omega)
          have hdp4_ge : (48 : ℝ) ≤ |((p4_6 u1 u2 u3 u4 u5 u6 - p4_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ)| := by
            have : (48 : ℤ) ≤ |p4_6 u1 u2 u3 u4 u5 u6 - p4_6 v1 v2 v3 v4 v5 v6| := by
              rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 48)]
              have := Int.one_le_abs hq_ne; nlinarith only [this]
            exact_mod_cast this
          let c4 := α * (1 - α) * (2 - α) * (3 - α) / 24
          let c5 := α * (1 - α) * (2 - α) * (3 - α) * (4 - α) / 120
          let rem4 : ℝ → ℝ := fun t =>
            (1 + t)^α - (1 + α*t - α*(1-α)/2*t^2 + α*(1-α)*(2-α)/6*t^3 - c4*t^4)
          have hrem4 : ∀ t, 0 ≤ t → t ≤ (L : ℝ) / m → 0 ≤ rem4 t ∧ rem4 t ≤ c5 * ((L : ℝ) / m) ^ 5 := fun t ht0 htL => by
            refine ⟨sub_nonneg.mpr (rpow_one_add_ge_quart_k6 hα0 hα1 ht0), ?_⟩
            have hle := rpow_one_add_le_quint_k6 hα0 hα1 ht0
            have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity
            have ht5 : t ^ 5 ≤ ((L : ℝ) / m) ^ 5 := pow_le_pow_left₀ ht0 htL 5
            have : rem4 t ≤ c5 * t ^ 5 := by dsimp only [rem4, c4, c5]; linarith
            exact le_trans this (mul_le_mul_of_nonneg_left ht5 hc5_nn)
          have hrem_bd := abs_diff_six_rem_le
            (hrem4 _ hu1_b.1 hu1_b.2) (hrem4 _ hu2_b.1 hu2_b.2) (hrem4 _ hu3_b.1 hu3_b.2)
            (hrem4 _ hu4_b.1 hu4_b.2) (hrem4 _ hu5_b.1 hu5_b.2) (hrem4 _ hu6_b.1 hu6_b.2)
            (hrem4 _ hv1_b.1 hv1_b.2) (hrem4 _ hv2_b.1 hv2_b.2) (hrem4 _ hv3_b.1 hv3_b.2)
            (hrem4 _ hv4_b.1 hv4_b.2) (hrem4 _ hv5_b.1 hv5_b.2) (hrem4 _ hv6_b.1 hv6_b.2)
          have h1r : (u1:ℝ)+u2+u3+u4+u5+u6 = v1+v2+v3+v4+v5+v6 := by exact_mod_cast hp1
          have h2r : (u1:ℝ)^2+u2^2+u3^2+u4^2+u5^2+u6^2 = v1^2+v2^2+v3^2+v4^2+v5^2+v6^2 := by exact_mod_cast hp2
          have h3r : (u1:ℝ)^3+u2^3+u3^3+u4^3+u5^3+u6^3 = v1^3+v2^3+v3^3+v4^3+v5^3+v6^3 := by exact_mod_cast hp3
          have hΔ_eq : Δf = -c4 * (((p4_6 u1 u2 u3 u4 u5 u6 - p4_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^4) +
              ((rem4 ((u1:ℝ)/m) + rem4 ((u2:ℝ)/m) + rem4 ((u3:ℝ)/m) + rem4 ((u4:ℝ)/m) + rem4 ((u5:ℝ)/m) + rem4 ((u6:ℝ)/m)) -
               (rem4 ((v1:ℝ)/m) + rem4 ((v2:ℝ)/m) + rem4 ((v3:ℝ)/m) + rem4 ((v4:ℝ)/m) + rem4 ((v5:ℝ)/m) + rem4 ((v6:ℝ)/m))) := by
            dsimp only [Δf, rem4, p4_6]; push_cast
            linear_combination (α / (m : ℝ)) * h1r - (α*(1-α) / (2 * (m : ℝ)^2)) * h2r +
              (α*(1-α)*(2-α) / (6 * (m : ℝ)^3)) * h3r
          have hc4_nn : 0 ≤ c4 := by dsimp only [c4]; positivity
          have hmain_ge : c4 * (48 / (m : ℝ)^4) ≤ |-c4 * (((p4_6 u1 u2 u3 u4 u5 u6 - p4_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^4)| := by
            rw [abs_mul, abs_neg, abs_of_nonneg hc4_nn, abs_div, abs_of_pos (pow_pos hm_pos 4)]; gcongr
          have hL5_le : (L : ℝ)^5 ≤ m := by
            have : (L : ℝ)^5 ≤ (L : ℝ)^6 := by
              calc (L : ℝ)^5 = (L : ℝ)^5 * 1 := (mul_one _).symm
                _ ≤ (L : ℝ)^5 * (L : ℝ) := mul_le_mul_of_nonneg_left hL1r (by positivity)
                _ = (L : ℝ)^6 := by ring
            linarith
          have hrem_le : 6 * (c5 * ((L : ℝ) / m) ^ 5) ≤ c4 * (5 / (m : ℝ)^4) := by
            have hc5_eq : 6 * c5 = c4 * (6 * (4 - α) / 5) := by dsimp only [c4, c5]; ring
            rw [← mul_assoc, hc5_eq, div_pow]
            have hL5m : (L : ℝ)^5 / (m : ℝ)^5 ≤ 1 / (m : ℝ)^4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc (L : ℝ)^5 * (m : ℝ)^4 ≤ (m : ℝ) * (m : ℝ)^4 := mul_le_mul_of_nonneg_right hL5_le (by positivity)
                _ = 1 * (m : ℝ)^5 := by ring
            have h4a_le : 6 * (4 - α) / 5 ≤ 5 := by linarith
            calc c4 * (6 * (4 - α) / 5) * ((L : ℝ)^5 / (m : ℝ)^5)
                ≤ c4 * 5 * (1 / (m : ℝ)^4) := mul_le_mul (mul_le_mul_of_nonneg_left h4a_le hc4_nn) hL5m (by positivity) (by positivity)
              _ = c4 * (5 / (m : ℝ)^4) := by ring
          have hΔ_ge : c4 * (43 / (m : ℝ)^4) ≤ |Δf| := by
            have htri := abs_sub_abs_le_abs_sub
              (-c4 * (((p4_6 u1 u2 u3 u4 u5 u6 - p4_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^4))
              (-((rem4 ((u1:ℝ)/m) + rem4 ((u2:ℝ)/m) + rem4 ((u3:ℝ)/m) + rem4 ((u4:ℝ)/m) + rem4 ((u5:ℝ)/m) + rem4 ((u6:ℝ)/m)) -
                 (rem4 ((v1:ℝ)/m) + rem4 ((v2:ℝ)/m) + rem4 ((v3:ℝ)/m) + rem4 ((v4:ℝ)/m) + rem4 ((v5:ℝ)/m) + rem4 ((v6:ℝ)/m))))
            rw [sub_neg_eq_add, ← hΔ_eq, abs_neg] at htri
            have : c4 * (48 / (m : ℝ)^4) - c4 * (5 / (m : ℝ)^4) = c4 * (43 / (m : ℝ)^4) := by ring
            linarith
          have hcmp : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / (m : ℝ)^6 ≤ c4 * (43 / (m : ℝ)^4) := by
            have hc4_eq : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) = c4 * (2880 * (4 - α) * (5 - α)) := by
              dsimp only [c4]; ring
            rw [hc4_eq, mul_div_assoc]
            apply mul_le_mul_of_nonneg_left _ hc4_nn
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h45 : 2880 * (4 - α) * (5 - α) ≤ 57600 := by nlinarith only [hα0, hα1]
            have hm6 : (m : ℝ)^6 = (m : ℝ)^2 * (m : ℝ)^4 := by ring
            rw [hm6]
            have : (57600 : ℝ) ≤ 43 * (m : ℝ)^2 := by
              have hm2 : (203 : ℝ)^2 ≤ (m : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hm203 2
              linarith [show (57600 : ℝ) ≤ 43 * (203 : ℝ)^2 by norm_num]
            calc 2880 * (4 - α) * (5 - α) * (m : ℝ)^4 ≤ 57600 * (m : ℝ)^4 :=
                  mul_le_mul_of_nonneg_right h45 (by positivity)
              _ ≤ (43 * (m : ℝ)^2) * (m : ℝ)^4 := mul_le_mul_of_nonneg_right this (by positivity)
              _ = 43 * ((m : ℝ)^2 * (m : ℝ)^4) := by ring
          have hfin := mul_le_mul_of_nonneg_left (le_trans hcmp hΔ_ge) (le_of_lt hma_pos)
          rw [← mul_div_assoc, mul_comm ((m : ℝ)^α), mul_div_assoc, rpow_mul_inv_pow_k6 hm_pos 6] at hfin
          simpa using hfin
      · -- Level 3: `Δp₁ = Δp₂ = 0, |Δp₃| ≥ 6`
        apply hgoal_of_m; rw [hscale]
        have h6z := k6_p3_dvd_6 u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 hp1
        rcases h6z with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun hz => hp3 (by rw [hz, mul_zero] at hq; omega)
        have hdp3_ge : (6 : ℝ) ≤ |((p3_6 u1 u2 u3 u4 u5 u6 - p3_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ)| := by
          have : (6 : ℤ) ≤ |p3_6 u1 u2 u3 u4 u5 u6 - p3_6 v1 v2 v3 v4 v5 v6| := by
            rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 6)]
            have := Int.one_le_abs hq_ne; nlinarith
          exact_mod_cast this
        let c3 := α * (1 - α) * (2 - α) / 6
        let c4 := α * (1 - α) * (2 - α) * (3 - α) / 24
        let rem3 : ℝ → ℝ := fun t => (1 + α*t - α*(1-α)/2*t^2 + c3*t^3) - (1 + t)^α
        have hrem3 : ∀ t, 0 ≤ t → t ≤ (L : ℝ) / m → 0 ≤ rem3 t ∧ rem3 t ≤ c4 * ((L : ℝ) / m) ^ 4 := fun t ht0 htL => by
          refine ⟨sub_nonneg.mpr (rpow_one_add_le_cubic_k6 hα0 hα1 ht0), ?_⟩
          have hge := rpow_one_add_ge_quart_k6 hα0 hα1 ht0
          have hc4_nn : 0 ≤ c4 := by dsimp only [c4]; positivity
          have ht4 : t ^ 4 ≤ ((L : ℝ) / m) ^ 4 := pow_le_pow_left₀ ht0 htL 4
          have : rem3 t ≤ c4 * t ^ 4 := by dsimp only [rem3, c3, c4]; linarith
          exact le_trans this (mul_le_mul_of_nonneg_left ht4 hc4_nn)
        have hrem_bd := abs_diff_six_rem_le
          (hrem3 _ hu1_b.1 hu1_b.2) (hrem3 _ hu2_b.1 hu2_b.2) (hrem3 _ hu3_b.1 hu3_b.2)
          (hrem3 _ hu4_b.1 hu4_b.2) (hrem3 _ hu5_b.1 hu5_b.2) (hrem3 _ hu6_b.1 hu6_b.2)
          (hrem3 _ hv1_b.1 hv1_b.2) (hrem3 _ hv2_b.1 hv2_b.2) (hrem3 _ hv3_b.1 hv3_b.2)
          (hrem3 _ hv4_b.1 hv4_b.2) (hrem3 _ hv5_b.1 hv5_b.2) (hrem3 _ hv6_b.1 hv6_b.2)
        have h1r : (u1:ℝ)+u2+u3+u4+u5+u6 = v1+v2+v3+v4+v5+v6 := by exact_mod_cast hp1
        have h2r : (u1:ℝ)^2+u2^2+u3^2+u4^2+u5^2+u6^2 = v1^2+v2^2+v3^2+v4^2+v5^2+v6^2 := by exact_mod_cast hp2
        have hΔ_eq : Δf = c3 * (((p3_6 u1 u2 u3 u4 u5 u6 - p3_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^3) -
            ((rem3 ((u1:ℝ)/m) + rem3 ((u2:ℝ)/m) + rem3 ((u3:ℝ)/m) + rem3 ((u4:ℝ)/m) + rem3 ((u5:ℝ)/m) + rem3 ((u6:ℝ)/m)) -
             (rem3 ((v1:ℝ)/m) + rem3 ((v2:ℝ)/m) + rem3 ((v3:ℝ)/m) + rem3 ((v4:ℝ)/m) + rem3 ((v5:ℝ)/m) + rem3 ((v6:ℝ)/m))) := by
          dsimp only [Δf, rem3, p3_6]; push_cast
          linear_combination (α / (m : ℝ)) * h1r - (α*(1-α) / (2 * (m : ℝ)^2)) * h2r
        have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
        have hmain_ge : c3 * (6 / (m : ℝ)^3) ≤ |c3 * (((p3_6 u1 u2 u3 u4 u5 u6 - p3_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^3)| := by
          rw [abs_mul, abs_of_nonneg hc3_nn, abs_div, abs_of_pos (pow_pos hm_pos 3)]; gcongr
        have hL4_le : (L : ℝ)^4 ≤ m := by
          have : (L : ℝ)^4 ≤ (L : ℝ)^6 := by
            have h12 : (1 : ℝ) ≤ (L : ℝ)^2 := by nlinarith only [hL1r]
            calc (L : ℝ)^4 = (L : ℝ)^4 * 1 := (mul_one _).symm
              _ ≤ (L : ℝ)^4 * (L : ℝ)^2 := mul_le_mul_of_nonneg_left h12 (by positivity)
              _ = (L : ℝ)^6 := by ring
          linarith
        have hrem_le : 6 * (c4 * ((L : ℝ) / m) ^ 4) ≤ c3 * ((9 / 2 : ℝ) / (m : ℝ)^3) := by
          have hc4_eq : 6 * c4 = c3 * (3 * (3 - α) / 2) := by dsimp only [c3, c4]; ring
          rw [← mul_assoc, hc4_eq, div_pow]
          have hL4m : (L : ℝ)^4 / (m : ℝ)^4 ≤ 1 / (m : ℝ)^3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (L : ℝ)^4 * (m : ℝ)^3 ≤ (m : ℝ) * (m : ℝ)^3 := mul_le_mul_of_nonneg_right hL4_le (by positivity)
              _ = 1 * (m : ℝ)^4 := by ring
          have h3a_le : 3 * (3 - α) / 2 ≤ 9 / 2 := by linarith
          calc c3 * (3 * (3 - α) / 2) * ((L : ℝ)^4 / (m : ℝ)^4)
              ≤ c3 * (9 / 2) * (1 / (m : ℝ)^3) := mul_le_mul (mul_le_mul_of_nonneg_left h3a_le hc3_nn) hL4m (by positivity) (by positivity)
            _ = c3 * ((9 / 2 : ℝ) / (m : ℝ)^3) := by ring
        have hΔ_ge : c3 * ((3 / 2 : ℝ) / (m : ℝ)^3) ≤ |Δf| := by
          have htri := abs_sub_abs_le_abs_sub
            (c3 * (((p3_6 u1 u2 u3 u4 u5 u6 - p3_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^3))
            ((rem3 ((u1:ℝ)/m) + rem3 ((u2:ℝ)/m) + rem3 ((u3:ℝ)/m) + rem3 ((u4:ℝ)/m) + rem3 ((u5:ℝ)/m) + rem3 ((u6:ℝ)/m)) -
             (rem3 ((v1:ℝ)/m) + rem3 ((v2:ℝ)/m) + rem3 ((v3:ℝ)/m) + rem3 ((v4:ℝ)/m) + rem3 ((v5:ℝ)/m) + rem3 ((v6:ℝ)/m)))
          rw [← hΔ_eq] at htri
          have : c3 * (6 / (m : ℝ)^3) - c3 * ((9 / 2 : ℝ) / (m : ℝ)^3) = c3 * ((3 / 2 : ℝ) / (m : ℝ)^3) := by ring
          linarith
        have hcmp : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / (m : ℝ)^6 ≤ c3 * ((3 / 2 : ℝ) / (m : ℝ)^3) := by
          have hc3_eq : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) = c3 * (720 * (3 - α) * (4 - α) * (5 - α)) := by
            dsimp only [c3]; ring
          rw [hc3_eq, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hc3_nn
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h345 : 720 * (3 - α) * (4 - α) * (5 - α) ≤ 43200 := by
            have h1 : (3 - α) * (4 - α) ≤ 12 := by nlinarith only [hα0, hα1]
            nlinarith only [h1, hα0, hα1]
          have hm6 : (m : ℝ)^6 = (m : ℝ)^3 * (m : ℝ)^3 := by ring
          rw [hm6]
          have hm3 : (203 : ℝ)^3 ≤ (m : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hm203 3
          have : (43200 : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ)^3 := by linarith [show (43200 : ℝ) ≤ (3 / 2 : ℝ) * (203 : ℝ)^3 by norm_num]
          calc 720 * (3 - α) * (4 - α) * (5 - α) * (m : ℝ)^3 ≤ 43200 * (m : ℝ)^3 :=
                mul_le_mul_of_nonneg_right h345 (by positivity)
            _ ≤ ((3 / 2 : ℝ) * (m : ℝ)^3) * (m : ℝ)^3 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (3 / 2 : ℝ) * ((m : ℝ)^3 * (m : ℝ)^3) := by ring
        have hfin := mul_le_mul_of_nonneg_left (le_trans hcmp hΔ_ge) (le_of_lt hma_pos)
        rw [← mul_div_assoc, mul_comm ((m : ℝ)^α), mul_div_assoc, rpow_mul_inv_pow_k6 hm_pos 6] at hfin
        simpa using hfin
    · -- Level 2: `Δp₁ = 0, |Δp₂| ≥ 2`, `(L^3/m)^2 = L^6/m^2 ≤ 1/203 < 1/16 ⇒ 4 L^3/m ≤ 1`
      apply hgoal_of_m; rw [hscale]
      have h2z := k6_p2_even u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 hp1
      rcases h2z with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun hz => hp2 (by rw [hz, mul_zero] at hq; omega)
      have hdp2_ge : (2 : ℝ) ≤ |((p2_6 u1 u2 u3 u4 u5 u6 - p2_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ)| := by
        have : (2 : ℤ) ≤ |p2_6 u1 u2 u3 u4 u5 u6 - p2_6 v1 v2 v3 v4 v5 v6| := by
          rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
          have := Int.one_le_abs hq_ne; nlinarith
        exact_mod_cast this
      let c2 := α * (1 - α) / 2
      let c3 := α * (1 - α) * (2 - α) / 6
      let rem2 : ℝ → ℝ := fun t => (1 + t)^α - (1 + α*t - c2*t^2)
      have hrem2 : ∀ t, 0 ≤ t → t ≤ (L : ℝ) / m → 0 ≤ rem2 t ∧ rem2 t ≤ c3 * ((L : ℝ) / m) ^ 3 := fun t ht0 htL => by
        refine ⟨sub_nonneg.mpr (rpow_one_add_ge_quad_k6 hα0 hα1 ht0), ?_⟩
        have hle := rpow_one_add_le_cubic_k6 hα0 hα1 ht0
        have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
        have ht3 : t ^ 3 ≤ ((L : ℝ) / m) ^ 3 := pow_le_pow_left₀ ht0 htL 3
        have : rem2 t ≤ c3 * t ^ 3 := by dsimp only [rem2, c2, c3]; linarith
        exact le_trans this (mul_le_mul_of_nonneg_left ht3 hc3_nn)
      have hrem_bd := abs_diff_six_rem_le
        (hrem2 _ hu1_b.1 hu1_b.2) (hrem2 _ hu2_b.1 hu2_b.2) (hrem2 _ hu3_b.1 hu3_b.2)
        (hrem2 _ hu4_b.1 hu4_b.2) (hrem2 _ hu5_b.1 hu5_b.2) (hrem2 _ hu6_b.1 hu6_b.2)
        (hrem2 _ hv1_b.1 hv1_b.2) (hrem2 _ hv2_b.1 hv2_b.2) (hrem2 _ hv3_b.1 hv3_b.2)
        (hrem2 _ hv4_b.1 hv4_b.2) (hrem2 _ hv5_b.1 hv5_b.2) (hrem2 _ hv6_b.1 hv6_b.2)
      have h1r : (u1:ℝ)+u2+u3+u4+u5+u6 = v1+v2+v3+v4+v5+v6 := by exact_mod_cast hp1
      have hΔ_eq : Δf = -c2 * (((p2_6 u1 u2 u3 u4 u5 u6 - p2_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^2) +
          ((rem2 ((u1:ℝ)/m) + rem2 ((u2:ℝ)/m) + rem2 ((u3:ℝ)/m) + rem2 ((u4:ℝ)/m) + rem2 ((u5:ℝ)/m) + rem2 ((u6:ℝ)/m)) -
           (rem2 ((v1:ℝ)/m) + rem2 ((v2:ℝ)/m) + rem2 ((v3:ℝ)/m) + rem2 ((v4:ℝ)/m) + rem2 ((v5:ℝ)/m) + rem2 ((v6:ℝ)/m))) := by
        dsimp only [Δf, rem2, p2_6]; push_cast
        linear_combination (α / (m : ℝ)) * h1r
      have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
      have hmain_ge : c2 * (2 / (m : ℝ)^2) ≤ |-c2 * (((p2_6 u1 u2 u3 u4 u5 u6 - p2_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^2)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hc2_nn, abs_div, abs_of_pos (pow_pos hm_pos 2)]; gcongr
      have hL3m : 4 * (L : ℝ)^3 ≤ m := by
        have hsq : (4 * (L : ℝ)^3)^2 ≤ (m : ℝ)^2 := by
          calc (4 * (L : ℝ)^3)^2 = 16 * (L : ℝ)^6 := by ring
            _ ≤ 16 * (m : ℝ) := by linarith
            _ ≤ (m : ℝ)^2 := by nlinarith only [hm203]
        nlinarith only [hsq, hm_pos, pow_nonneg (le_of_lt hL_pos) 3]
      have hrem_le : 6 * (c3 * ((L : ℝ) / m) ^ 3) ≤ c2 * (1 / (m : ℝ)^2) := by
        have hc3_eq : 6 * c3 = c2 * (2 * (2 - α)) := by dsimp only [c2, c3]; ring
        rw [← mul_assoc, hc3_eq, div_pow]
        have h4L3 : 4 * ((L : ℝ)^3 / (m : ℝ)^3) ≤ 1 / (m : ℝ)^2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          calc 4 * (L : ℝ)^3 * (m : ℝ)^2 ≤ (m : ℝ) * (m : ℝ)^2 := mul_le_mul_of_nonneg_right hL3m (by positivity)
            _ = 1 * (m : ℝ)^3 := by ring
        have h2a_le : 2 * (2 - α) ≤ 4 := by linarith
        calc c2 * (2 * (2 - α)) * ((L : ℝ)^3 / (m : ℝ)^3)
            ≤ c2 * 4 * ((L : ℝ)^3 / (m : ℝ)^3) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_le hc2_nn) (by positivity)
          _ = c2 * (4 * ((L : ℝ)^3 / (m : ℝ)^3)) := by ring
          _ ≤ c2 * (1 / (m : ℝ)^2) := mul_le_mul_of_nonneg_left h4L3 hc2_nn
      have hΔ_ge : c2 * (1 / (m : ℝ)^2) ≤ |Δf| := by
        have htri := abs_sub_abs_le_abs_sub
          (-c2 * (((p2_6 u1 u2 u3 u4 u5 u6 - p2_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)^2))
          (-((rem2 ((u1:ℝ)/m) + rem2 ((u2:ℝ)/m) + rem2 ((u3:ℝ)/m) + rem2 ((u4:ℝ)/m) + rem2 ((u5:ℝ)/m) + rem2 ((u6:ℝ)/m)) -
             (rem2 ((v1:ℝ)/m) + rem2 ((v2:ℝ)/m) + rem2 ((v3:ℝ)/m) + rem2 ((v4:ℝ)/m) + rem2 ((v5:ℝ)/m) + rem2 ((v6:ℝ)/m))))
        rw [sub_neg_eq_add, ← hΔ_eq, abs_neg] at htri
        have : c2 * (2 / (m : ℝ)^2) - c2 * (1 / (m : ℝ)^2) = c2 * (1 / (m : ℝ)^2) := by ring
        linarith
      have hcmp : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / (m : ℝ)^6 ≤ c2 * (1 / (m : ℝ)^2) := by
        have hc2_eq : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) = c2 * (240 * (2 - α) * (3 - α) * (4 - α) * (5 - α)) := by
          dsimp only [c2]; ring
        rw [hc2_eq, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hc2_nn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h25 : 240 * (2 - α) * (3 - α) * (4 - α) * (5 - α) ≤ 28800 := by
          have p1 : (2 - α) * (3 - α) ≤ 6 := by nlinarith only [hα0, hα1]
          have p2 : (4 - α) * (5 - α) ≤ 20 := by nlinarith only [hα0, hα1]
          have p12 : (2 - α) * (3 - α) * ((4 - α) * (5 - α)) ≤ 6 * 20 := mul_le_mul p1 p2 (by positivity) (by norm_num)
          linarith
        have hm6 : (m : ℝ)^6 = (m : ℝ)^4 * (m : ℝ)^2 := by ring
        rw [hm6]
        have hm4 : (203 : ℝ)^4 ≤ (m : ℝ)^4 := pow_le_pow_left₀ (by norm_num) hm203 4
        have : (28800 : ℝ) ≤ (m : ℝ)^4 := by linarith [show (28800 : ℝ) ≤ (203 : ℝ)^4 by norm_num]
        calc 240 * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (m : ℝ)^2 ≤ 28800 * (m : ℝ)^2 :=
              mul_le_mul_of_nonneg_right h25 (by positivity)
          _ ≤ (m : ℝ)^4 * (m : ℝ)^2 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 * ((m : ℝ)^4 * (m : ℝ)^2) := by ring
      have hfin := mul_le_mul_of_nonneg_left (le_trans hcmp hΔ_ge) (le_of_lt hma_pos)
      rw [← mul_div_assoc, mul_comm ((m : ℝ)^α), mul_div_assoc, rpow_mul_inv_pow_k6 hm_pos 6] at hfin
      simpa using hfin
  · -- Level 1: `|Δp₁| ≥ 1`, `3 L^2/m ≤ 1/2`
    apply hgoal_of_m; rw [hscale]
    have hdp1_ge : (1 : ℝ) ≤ |((p1_6 u1 u2 u3 u4 u5 u6 - p1_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |p1_6 u1 u2 u3 u4 u5 u6 - p1_6 v1 v2 v3 v4 v5 v6| := Int.one_le_abs (sub_ne_zero.mpr hp1)
      exact_mod_cast this
    let c2 := α * (1 - α) / 2
    let rem1 : ℝ → ℝ := fun t => (1 + α*t) - (1 + t)^α
    have hrem1 : ∀ t, 0 ≤ t → t ≤ (L : ℝ) / m → 0 ≤ rem1 t ∧ rem1 t ≤ c2 * ((L : ℝ) / m) ^ 2 := fun t ht0 htL => by
      refine ⟨sub_nonneg.mpr (rpow_one_add_le_lin_k6 hα0 hα1 ht0), ?_⟩
      have hge := rpow_one_add_ge_quad_k6 hα0 hα1 ht0
      have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
      have ht2 : t ^ 2 ≤ ((L : ℝ) / m) ^ 2 := pow_le_pow_left₀ ht0 htL 2
      have : rem1 t ≤ c2 * t ^ 2 := by dsimp only [rem1, c2]; linarith
      exact le_trans this (mul_le_mul_of_nonneg_left ht2 hc2_nn)
    have hrem_bd := abs_diff_six_rem_le
      (hrem1 _ hu1_b.1 hu1_b.2) (hrem1 _ hu2_b.1 hu2_b.2) (hrem1 _ hu3_b.1 hu3_b.2)
      (hrem1 _ hu4_b.1 hu4_b.2) (hrem1 _ hu5_b.1 hu5_b.2) (hrem1 _ hu6_b.1 hu6_b.2)
      (hrem1 _ hv1_b.1 hv1_b.2) (hrem1 _ hv2_b.1 hv2_b.2) (hrem1 _ hv3_b.1 hv3_b.2)
      (hrem1 _ hv4_b.1 hv4_b.2) (hrem1 _ hv5_b.1 hv5_b.2) (hrem1 _ hv6_b.1 hv6_b.2)
    have hΔ_eq : Δf = α * (((p1_6 u1 u2 u3 u4 u5 u6 - p1_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)) -
        ((rem1 ((u1:ℝ)/m) + rem1 ((u2:ℝ)/m) + rem1 ((u3:ℝ)/m) + rem1 ((u4:ℝ)/m) + rem1 ((u5:ℝ)/m) + rem1 ((u6:ℝ)/m)) -
         (rem1 ((v1:ℝ)/m) + rem1 ((v2:ℝ)/m) + rem1 ((v3:ℝ)/m) + rem1 ((v4:ℝ)/m) + rem1 ((v5:ℝ)/m) + rem1 ((v6:ℝ)/m))) := by
      dsimp only [Δf, rem1, p1_6]; push_cast; field_simp [ne_of_gt hm_pos]; ring
    have hmain_ge : α * (1 / (m : ℝ)) ≤ |α * (((p1_6 u1 u2 u3 u4 u5 u6 - p1_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ))| := by
      rw [abs_mul, abs_div, abs_of_pos hα0, abs_of_pos hm_pos]; gcongr
    have hL2m : 6 * (L : ℝ)^2 ≤ m := by
      have hcube : (6 * (L : ℝ)^2)^3 ≤ (m : ℝ)^3 := by
        calc (6 * (L : ℝ)^2)^3 = 216 * (L : ℝ)^6 := by ring
          _ ≤ 216 * (m : ℝ) := by linarith
          _ ≤ (m : ℝ)^3 := by
              have h203sq : (203 : ℝ)^2 ≤ (m : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hm203 2
              nlinarith only [h203sq, hm203]
      by_contra hgt; push Not at hgt
      have : (m : ℝ)^3 < (6 * (L : ℝ)^2)^3 := pow_lt_pow_left₀ hgt (le_of_lt hm_pos) (by norm_num)
      linarith
    have hrem_le : 6 * (c2 * ((L : ℝ) / m) ^ 2) ≤ α * ((1 / 2 : ℝ) / (m : ℝ)) := by
      have hc2_eq : 6 * c2 = α * (3 * (1 - α)) := by dsimp only [c2]; ring
      rw [← mul_assoc, hc2_eq, div_pow]
      have h6L2 : 3 * ((L : ℝ)^2 / (m : ℝ)^2) ≤ (1 / 2 : ℝ) / (m : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc 3 * (L : ℝ)^2 * (m : ℝ) = (1 / 2 : ℝ) * (6 * (L : ℝ)^2) * (m : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * (m : ℝ) * (m : ℝ) := by nlinarith only [hL2m, hm_pos]
          _ = (1 / 2 : ℝ) * (m : ℝ)^2 := by ring
      have h1a_le : 3 * (1 - α) ≤ 3 := by linarith
      calc α * (3 * (1 - α)) * ((L : ℝ)^2 / (m : ℝ)^2)
          ≤ α * 3 * ((L : ℝ)^2 / (m : ℝ)^2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a_le (le_of_lt hα0)) (by positivity)
        _ = α * (3 * ((L : ℝ)^2 / (m : ℝ)^2)) := by ring
        _ ≤ α * ((1 / 2 : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h6L2 (le_of_lt hα0)
    have hΔ_ge : α * ((1 / 2 : ℝ) / (m : ℝ)) ≤ |Δf| := by
      have htri := abs_sub_abs_le_abs_sub
        (α * (((p1_6 u1 u2 u3 u4 u5 u6 - p1_6 v1 v2 v3 v4 v5 v6 : ℤ) : ℝ) / (m : ℝ)))
        ((rem1 ((u1:ℝ)/m) + rem1 ((u2:ℝ)/m) + rem1 ((u3:ℝ)/m) + rem1 ((u4:ℝ)/m) + rem1 ((u5:ℝ)/m) + rem1 ((u6:ℝ)/m)) -
         (rem1 ((v1:ℝ)/m) + rem1 ((v2:ℝ)/m) + rem1 ((v3:ℝ)/m) + rem1 ((v4:ℝ)/m) + rem1 ((v5:ℝ)/m) + rem1 ((v6:ℝ)/m)))
      rw [← hΔ_eq] at htri
      have : α * (1 / (m : ℝ)) - α * ((1 / 2 : ℝ) / (m : ℝ)) = α * ((1 / 2 : ℝ) / (m : ℝ)) := by ring
      linarith
    have hcmp : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) / (m : ℝ)^6 ≤ α * ((1 / 2 : ℝ) / (m : ℝ)) := by
      have heq : 120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) =
          α * (120 * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α)) := by ring
      rw [heq, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hα0)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h15 : 120 * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) ≤ 14400 := by
        have p1 : (1 - α) * (2 - α) ≤ 2 := by nlinarith only [hα0, hα1]
        have p2 : (3 - α) * (4 - α) ≤ 12 := by nlinarith only [hα0, hα1]
        have p3 : (1 - α) * (2 - α) * ((3 - α) * (4 - α)) ≤ 2 * 12 := mul_le_mul p1 p2 (by positivity) (by norm_num)
        nlinarith only [p3, hα0, hα1]
      have hm6 : (m : ℝ)^6 = (m : ℝ)^5 * (m : ℝ) := by ring
      rw [hm6]
      have hm5 : (203 : ℝ)^5 ≤ (m : ℝ)^5 := pow_le_pow_left₀ (by norm_num) hm203 5
      have h144 : (14400 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ)^5 := by linarith [show (14400 : ℝ) ≤ (1 / 2 : ℝ) * (203 : ℝ)^5 by norm_num]
      calc 120 * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (m : ℝ) ≤ 14400 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right h15 (le_of_lt hm_pos)
        _ ≤ ((1 / 2 : ℝ) * (m : ℝ)^5) * (m : ℝ) := mul_le_mul_of_nonneg_right h144 (le_of_lt hm_pos)
        _ = (1 / 2 : ℝ) * ((m : ℝ)^5 * (m : ℝ)) := by ring
    have hfin := mul_le_mul_of_nonneg_left (le_trans hcmp hΔ_ge) (le_of_lt hma_pos)
    rw [← mul_div_assoc, mul_comm ((m : ℝ)^α), mul_div_assoc, rpow_mul_inv_pow_k6 hm_pos 6] at hfin
    simpa using hfin

/-- **AUTOMATIC `L ≥ 3` COROLLARY**: since `3^6 = 729 ≥ 203`, the uniform `k = 6` narrow-window
    bound holds automatically for ALL `L ≥ 3` and `L^6 ≤ m`! -/
theorem rpow_k6_narrow_window_L3_exact {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m L : ℕ} (hL3 : 3 ≤ L) (hL6 : L ^ 6 ≤ m)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L) (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L) (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (ha5 : (m : ℤ) ≤ a5) (ha5' : a5 ≤ m + L) (ha6 : (m : ℤ) ≤ a6) (ha6' : a6 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L) (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L) (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hb5 : (m : ℤ) ≤ b5) (hb5' : b5 ≤ m + L) (hb6 : (m : ℤ) ≤ b6) (hb6' : b6 ≤ m + L)
    (hne : (a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α ≠
           (b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α) :
    120 * α * (1 - α) * (2 - α) * (3 - α) * (4 - α) * (5 - α) * (((m + L : ℕ) : ℝ) ^ (α - 6)) ≤
      |((a1 : ℝ)^α + (a2 : ℝ)^α + (a3 : ℝ)^α + (a4 : ℝ)^α + (a5 : ℝ)^α + (a6 : ℝ)^α) -
       ((b1 : ℝ)^α + (b2 : ℝ)^α + (b3 : ℝ)^α + (b4 : ℝ)^α + (b5 : ℝ)^α + (b6 : ℝ)^α)| := by
  have hm203 : 203 ≤ m := by
    have : 3 ^ 6 ≤ L ^ 6 := Nat.pow_le_pow_left hL3 6
    omega
  exact rpow_k6_narrow_window_exact hα0 hα1 hm203 (by omega) hL6
    a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' ha5 ha5' ha6 ha6'
    hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hne

/-! ### Part 4: Sharp Specializations to ALL `r`-th Roots, Square Roots (`14175/8`), and Cube Roots (`492800/243`) -/

/-- **EXACT `r`-TH ROOT `k = 6` NARROW-WINDOW THEOREM (ALL `r ≥ 2`)**:
    `C₆(1/r) = 120 (r-1)(2r-1)(3r-1)(4r-1)(5r-1) / r^6`. -/
theorem rth_root_k6_narrow_window_exact {r m L : ℕ} (hr : 2 ≤ r)
    (hm : 203 ≤ m) (hL1 : 1 ≤ L) (hL6 : L ^ 6 ≤ m)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L) (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L) (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (ha5 : (m : ℤ) ≤ a5) (ha5' : a5 ≤ m + L) (ha6 : (m : ℤ) ≤ a6) (ha6' : a6 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L) (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L) (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hb5 : (m : ℤ) ≤ b5) (hb5' : b5 ≤ m + L) (hb6 : (m : ℤ) ≤ b6) (hb6' : b6 ≤ m + L)
    (hne : (a1 : ℝ)^((1 : ℝ)/r) + (a2 : ℝ)^((1 : ℝ)/r) + (a3 : ℝ)^((1 : ℝ)/r) +
           (a4 : ℝ)^((1 : ℝ)/r) + (a5 : ℝ)^((1 : ℝ)/r) + (a6 : ℝ)^((1 : ℝ)/r) ≠
           (b1 : ℝ)^((1 : ℝ)/r) + (b2 : ℝ)^((1 : ℝ)/r) + (b3 : ℝ)^((1 : ℝ)/r) +
           (b4 : ℝ)^((1 : ℝ)/r) + (b5 : ℝ)^((1 : ℝ)/r) + (b6 : ℝ)^((1 : ℝ)/r)) :
    (120 * ((r : ℝ) - 1) * (2*(r : ℝ) - 1) * (3*(r : ℝ) - 1) * (4*(r : ℝ) - 1) * (5*(r : ℝ) - 1) / (r : ℝ)^6) *
      (((m + L : ℕ) : ℝ) ^ ((1 : ℝ)/r - 6)) ≤
      |((a1 : ℝ)^((1 : ℝ)/r) + (a2 : ℝ)^((1 : ℝ)/r) + (a3 : ℝ)^((1 : ℝ)/r) +
        (a4 : ℝ)^((1 : ℝ)/r) + (a5 : ℝ)^((1 : ℝ)/r) + (a6 : ℝ)^((1 : ℝ)/r)) -
       ((b1 : ℝ)^((1 : ℝ)/r) + (b2 : ℝ)^((1 : ℝ)/r) + (b3 : ℝ)^((1 : ℝ)/r) +
        (b4 : ℝ)^((1 : ℝ)/r) + (b5 : ℝ)^((1 : ℝ)/r) + (b6 : ℝ)^((1 : ℝ)/r))| := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα0 : (0 : ℝ) < (1 : ℝ) / r := div_pos one_pos hr_pos
  have hα1 : (1 : ℝ) / r < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : 1 < r))
  have h := rpow_k6_narrow_window_exact hα0 hα1 hm hL1 hL6
    a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' ha5 ha5' ha6 ha6'
    hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hne
  have hcoeff : 120 * ((1 : ℝ)/r) * (1 - 1/r) * (2 - 1/r) * (3 - 1/r) * (4 - 1/r) * (5 - 1/r) =
      120 * ((r : ℝ) - 1) * (2*(r : ℝ) - 1) * (3*(r : ℝ) - 1) * (4*(r : ℝ) - 1) * (5*(r : ℝ) - 1) / (r : ℝ)^6 := by
    field_simp [ne_of_gt hr_pos]
  rwa [hcoeff] at h

/-- **EXACT SQUARE-ROOT `k = 6` NARROW-WINDOW COROLLARY (`C₆(1/2) = 14175 / 8`)**:
    For ALL `m ≥ 203, L ≥ 1, L^6 ≤ m` (in particular ALL `L ≥ 3, L^6 ≤ m`):
      `(14175 / 8) · (m + L)^(-11/2) ≤ |∑ √a_i - ∑ √b_j|`. -/
theorem k6_narrow_sqrt_exact {m L : ℕ} (hm : 203 ≤ m) (hL1 : 1 ≤ L) (hL6 : L ^ 6 ≤ m)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L) (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L) (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (ha5 : (m : ℤ) ≤ a5) (ha5' : a5 ≤ m + L) (ha6 : (m : ℤ) ≤ a6) (ha6' : a6 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L) (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L) (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hb5 : (m : ℤ) ≤ b5) (hb5' : b5 ≤ m + L) (hb6 : (m : ℤ) ≤ b6) (hb6' : b6 ≤ m + L)
    (hne : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 + Real.sqrt a5 + Real.sqrt a6 ≠
           Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4 + Real.sqrt b5 + Real.sqrt b6) :
    (14175 / 8 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(11 / 2 : ℝ))) ≤
      |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 + Real.sqrt a5 + Real.sqrt a6) -
       (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4 + Real.sqrt b5 + Real.sqrt b6)| := by
  have hsq : ∀ z : ℤ, (m : ℤ) ≤ z → Real.sqrt (z : ℝ) = (z : ℝ) ^ ((1 : ℝ) / 2) := fun z hz => by
    rw [Real.sqrt_eq_rpow]
  rw [hsq a1 ha1, hsq a2 ha2, hsq a3 ha3, hsq a4 ha4, hsq a5 ha5, hsq a6 ha6,
      hsq b1 hb1, hsq b2 hb2, hsq b3 hb3, hsq b4 hb4, hsq b5 hb5, hsq b6 hb6] at hne ⊢
  have h := rth_root_k6_narrow_window_exact (r := 2) (by norm_num) hm hL1 hL6
    a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' ha5 ha5' ha6 ha6'
    hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' (by simpa using hne)
  have hc : 120 * ((2 : ℝ) - 1) * (2*(2 : ℝ) - 1) * (3*(2 : ℝ) - 1) * (4*(2 : ℝ) - 1) * (5*(2 : ℝ) - 1) / (2 : ℝ)^6 = 14175 / 8 := by norm_num
  have he : (1 : ℝ) / (2 : ℝ) - 6 = -(11 / 2 : ℝ) := by norm_num
  push_cast at h
  rw [hc, he] at h
  simpa using h

/-- **EXACT CUBE-ROOT `k = 6` NARROW-WINDOW COROLLARY (`C₆(1/3) = 492800 / 243`)**:
    For ALL `m ≥ 203, L ≥ 1, L^6 ≤ m` (in particular ALL `L ≥ 3, L^6 ≤ m`):
      `(492800 / 243) · (m + L)^(-17/3) ≤ |∑ a_i^(1/3) - ∑ b_j^(1/3)|`. -/
theorem k6_narrow_cbrt_exact {m L : ℕ} (hm : 203 ≤ m) (hL1 : 1 ≤ L) (hL6 : L ^ 6 ≤ m)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L) (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L) (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (ha5 : (m : ℤ) ≤ a5) (ha5' : a5 ≤ m + L) (ha6 : (m : ℤ) ≤ a6) (ha6' : a6 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L) (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L) (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hb5 : (m : ℤ) ≤ b5) (hb5' : b5 ≤ m + L) (hb6 : (m : ℤ) ≤ b6) (hb6' : b6 ≤ m + L)
    (hne : (a1 : ℝ)^((1 : ℝ)/3) + (a2 : ℝ)^((1 : ℝ)/3) + (a3 : ℝ)^((1 : ℝ)/3) +
           (a4 : ℝ)^((1 : ℝ)/3) + (a5 : ℝ)^((1 : ℝ)/3) + (a6 : ℝ)^((1 : ℝ)/3) ≠
           (b1 : ℝ)^((1 : ℝ)/3) + (b2 : ℝ)^((1 : ℝ)/3) + (b3 : ℝ)^((1 : ℝ)/3) +
           (b4 : ℝ)^((1 : ℝ)/3) + (b5 : ℝ)^((1 : ℝ)/3) + (b6 : ℝ)^((1 : ℝ)/3)) :
    (492800 / 243 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(17 / 3 : ℝ))) ≤
      |((a1 : ℝ)^((1 : ℝ)/3) + (a2 : ℝ)^((1 : ℝ)/3) + (a3 : ℝ)^((1 : ℝ)/3) +
        (a4 : ℝ)^((1 : ℝ)/3) + (a5 : ℝ)^((1 : ℝ)/3) + (a6 : ℝ)^((1 : ℝ)/3)) -
       ((b1 : ℝ)^((1 : ℝ)/3) + (b2 : ℝ)^((1 : ℝ)/3) + (b3 : ℝ)^((1 : ℝ)/3) +
        (b4 : ℝ)^((1 : ℝ)/3) + (b5 : ℝ)^((1 : ℝ)/3) + (b6 : ℝ)^((1 : ℝ)/3))| := by
  have h := rth_root_k6_narrow_window_exact (r := 3) (by norm_num) hm hL1 hL6
    a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' ha5 ha5' ha6 ha6'
    hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' (by simpa using hne)
  have hc : 120 * ((3 : ℝ) - 1) * (2*(3 : ℝ) - 1) * (3*(3 : ℝ) - 1) * (4*(3 : ℝ) - 1) * (5*(3 : ℝ) - 1) / (3 : ℝ)^6 = 492800 / 243 := by norm_num
  have he : (1 : ℝ) / (3 : ℝ) - 6 = -(17 / 3 : ℝ) := by norm_num
  push_cast at h
  rw [hc, he] at h
  simpa using h

end SSRV5
