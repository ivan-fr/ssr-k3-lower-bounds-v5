/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/Parseval6HigherOrder.lean
===============================
Pillar 4A: 6th-Moment Weighted AM–GM / Hermite-Cubic Parseval Global Upper Bounds for
`Φ₄`, `Φ₅`, `Φ₆`, and `Φ₇`!

Main Theorems (100% kernel-verified, 0 `sorry`, 0 `native_decide`):
  1. `phi4_parseval6_le`: `Φ₄(u, v) ≤ 8.92 × 10^38`  (1,177× tighter than v4's `1.05 × 10^42`)
  2. `phi5_parseval6_le`: `Φ₅(u, v) ≤ 1.13 × 10^202` (5.0 × 10^9× tighter than v4's `5.71 × 10^211`)
  3. `phi6_parseval6_le`: `Φ₆(u, v) ≤ 1.42 × 10^941` (1.1 × 10^58× tighter than v4's `1.53 × 10^999`)
  4. `phi7_parseval6_le`: `Φ₇(u, v) ≤ 3.55 × 10^4179` (first-ever formal global upper bound for `k = 7`!)
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SSRV5.Common
import SSRV5.Parseval6Certs

namespace SSRV5

open Parseval6Certs

set_option maxHeartbeats 2400000

/-! ### Part 1: Row/Column Variance Inequality & Hermite Cubic Majorants -/

/-- Exact Row/Column variance upgrade on `[0, 1]`: for `y ∈ [0, 1]` and `m0 ∈ [0, 1)`,
      `1 - y ≤ (1 - m0) * exp(-(y - m0)/(1 - m0) - (y - m0)^2 / 2)`. -/
private lemma one_sub_le_mul_exp_var {y m0 : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hm0 : 0 ≤ m0) (hm1 : m0 < 1) :
    1 - y ≤ (1 - m0) * Real.exp (-((y - m0) / (1 - m0)) - (y - m0) ^ 2 / 2) := by
  have h1m : 0 < 1 - m0 := sub_pos.mpr hm1
  let e : ℝ → ℝ := fun t => (t - m0) / (1 - m0) + (t - m0) ^ 2 / 2
  let φ : ℝ → ℝ := fun t => (1 - t) * Real.exp (e t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (Real.exp (e t) * (-(t - m0) * (t + m0 - t * m0) / (1 - m0))) t := fun t => by
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have h := (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa using h
    have hde : HasDerivAt e (1 / (1 - m0) + (t - m0)) t := by
      have ha : HasDerivAt (fun x : ℝ => (x - m0) / (1 - m0)) (1 / (1 - m0)) t := by
        simpa using ((hasDerivAt_id' t).sub_const m0).div_const (1 - m0)
      have hb : HasDerivAt (fun x : ℝ => (x - m0) ^ 2 / 2) (t - m0) t := by
        have hsq := ((hasDerivAt_id' t).sub_const m0).pow 2
        have hdiv := hsq.div_const (2 : ℝ)
        convert hdiv using 1; ring
      exact ha.add hb
    have hmul := hd1.mul ((Real.hasDerivAt_exp (e t)).comp t hde)
    convert hmul using 1
    · funext x; simp [φ]
    · simp only [Function.comp_apply]; field_simp [ne_of_gt h1m]; ring
  have hφ_le : φ y ≤ φ m0 := by
    rcases le_total y m0 with hle | hge
    · have hmono : MonotoneOn φ (Set.Icc 0 m0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 m0)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv x).deriv]
            have hx0 : 0 ≤ x := (interior_subset hx).1
            have hxm : x ≤ m0 := (interior_subset hx).2
            have hpos_tm : 0 ≤ x + m0 - x * m0 := by nlinarith
            exact mul_nonneg (le_of_lt (Real.exp_pos _))
              (div_nonneg (mul_nonneg (by linarith) hpos_tm) (le_of_lt h1m)))
      exact hmono ⟨hy0, hle⟩ ⟨hm0, le_rfl⟩ hle
    · have hanti : AntitoneOn φ (Set.Icc m0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc m0 1)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv x).deriv]
            have hmx : m0 ≤ x := (interior_subset hx).1
            have hx1 : x ≤ 1 := (interior_subset hx).2
            have hpos_tm : 0 ≤ x + m0 - x * m0 := by nlinarith
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
              (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_tm) (le_of_lt h1m)))
      exact hanti ⟨le_rfl, le_of_lt hm1⟩ ⟨hge, hy1⟩ hge
  have hφm0 : φ m0 = 1 - m0 := by simp [φ, e]
  rw [hφm0] at hφ_le
  have hmul := mul_le_mul_of_nonneg_right hφ_le (le_of_lt (Real.exp_pos (-e y)))
  have hcancel : φ y * Real.exp (-e y) = 1 - y := by
    dsimp only [φ]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  exact le_trans hmul (le_of_eq (congrArg _ (congrArg Real.exp (by dsimp only [e]; ring))))

/-- Elementary 4th-order Taylor lower bound for `ln(1 - x)` on `[0, xm] ⊂ [0, 1)`. -/
private lemma log_one_sub_ge_quart {x xm : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ xm) (hxm1 : xm < 1) :
    -x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / (4 * (1 - xm)) ≤ Real.log (1 - x) := by
  have h1xm : 0 < 1 - xm := sub_pos.mpr hxm1
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / (4 * (1 - xm))
  have hd : ∀ t ∈ Set.Icc 0 xm, HasDerivAt g (t ^ 3 * (xm - t) / ((1 - t) * (1 - xm))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hl : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hc := (Real.hasDerivAt_log (ne_of_gt h1t)).comp t hsub
      convert hc using 1
      · funext s; simp
      · ring
    have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
    have hp4 : HasDerivAt (fun s : ℝ => s ^ 4 / (4 * (1 - xm))) (t ^ 3 / (1 - xm)) t := by
      convert ((hasDerivAt_pow 4 t).div_const (4 * (1 - xm))) using 1; field_simp [ne_of_gt h1xm]; ring
    have hall := (((hl.add hp1).add hp2).add hp3).add hp4
    convert hall using 1
    field_simp [ne_of_gt h1t, ne_of_gt h1xm]; ring
  have hmono : MonotoneOn g (Set.Icc 0 xm) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 xm)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hti := interior_subset ht
        rw [(hd t hti).deriv]
        have h1t : 0 < 1 - t := by linarith [hti.2]
        exact div_nonneg (mul_nonneg (pow_nonneg hti.1 3) (sub_nonneg.mpr hti.2))
          (mul_nonneg (le_of_lt h1t) (le_of_lt h1xm)))
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, le_trans hx0 hxm⟩ ⟨hx0, hxm⟩ hx0
  rw [h0] at hge
  dsimp only [g] at hge
  linarith

/-- Elementary 4th-degree Taylor lower bound `1 + t + t²/2 + t³/6 + t⁴/24 ≤ exp(t)` for `t ≥ 0`. -/
private lemma exp_ge_poly4 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    pow_zero, pow_one, zero_add] at h
  linarith

/-- Polymorphic Hermite cubic certification: proves `∀ u ∈ [0, 1], 1 ≤ (1 - λ u) exp(a₁ u + a₂ u² + a₃ u³)`
    from purely rational side-conditions (negative quadratic discriminant on `[0, 1/4]`, single local max
    on `[1/4, 1]`, and rational `exp` lower bound at `u = 1`). -/
private lemma hermite_cubic_general {lam a1 a2 a3 : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ha3 : 0 < a3)
    (_hq0 : 0 < a1 - lam)
    (hq2 : 0 < a3 - lam ^ 3 / 3 - lam ^ 4 / (16 * (1 - lam / 4)))
    (hdisc : (a2 - lam ^ 2 / 2) ^ 2 < 4 * (a1 - lam) * (a3 - lam ^ 3 / 3 - lam ^ 4 / (16 * (1 - lam / 4))))
    (hR14 : 0 < (1 - lam / 4) * (a1 + a2 / 2 + 3 * a3 / 16) - lam)
    (hR1 : (1 - lam) * (a1 + 2 * a2 + 3 * a3) - lam < 0)
    (hRp14 : 0 < -9 * lam * a3 / 16 + (6 * a3 - 4 * lam * a2) / 4 + (2 * a2 - lam * a1))
    (hRp1 : -9 * lam * a3 + (6 * a3 - 4 * lam * a2) + (2 * a2 - lam * a1) < 0)
    (hψ1 : 1 ≤ (1 - lam) * Real.exp (a1 + a2 + a3)) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      0 < 1 - lam * u ∧ 1 ≤ (1 - lam * u) * Real.exp (a1 * u + a2 * u ^ 2 + a3 * u ^ 3) := by
  let A : ℝ → ℝ := fun u => a1 * u + a2 * u ^ 2 + a3 * u ^ 3
  let ψ : ℝ → ℝ := fun u => (1 - lam * u) * Real.exp (A u)
  let R : ℝ → ℝ := fun u => (1 - lam * u) * (a1 + 2 * a2 * u + 3 * a3 * u ^ 2) - lam
  let Rp : ℝ → ℝ := fun u => -9 * lam * a3 * u ^ 2 + (6 * a3 - 4 * lam * a2) * u + (2 * a2 - lam * a1)
  have h14_ok : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → 1 ≤ ψ u := by
    intro u hu0 hu14
    have hpos : 0 < 1 - lam * u := by nlinarith
    have hlog := log_one_sub_ge_quart (x := lam * u) (xm := lam / 4) (by nlinarith) (by nlinarith) (by linarith)
    have hsum_nn : 0 ≤ A u + Real.log (1 - lam * u) := by
      set q0 := a1 - lam
      set q1 := a2 - lam ^ 2 / 2
      set q2 := a3 - lam ^ 3 / 3 - lam ^ 4 / (16 * (1 - lam / 4))
      have hu4 : (lam * u) ^ 4 / (4 * (1 - lam / 4)) ≤ lam ^ 4 / (16 * (1 - lam / 4)) * u ^ 3 := by
        have h1 : 0 < 1 - lam / 4 := by linarith
        have h2 : u ^ 4 ≤ u ^ 3 / 4 := by
          have : u ^ 4 = u ^ 3 * u := by ring
          rw [this]; nlinarith [pow_nonneg hu0 3]
        have h3 : (lam * u) ^ 4 / (4 * (1 - lam / 4)) = lam ^ 4 / (4 * (1 - lam / 4)) * u ^ 4 := by ring
        have h4 : lam ^ 4 / (16 * (1 - lam / 4)) * u ^ 3 = lam ^ 4 / (4 * (1 - lam / 4)) * (u ^ 3 / 4) := by
          field_simp [ne_of_gt h1]; ring
        rw [h3, h4]
        exact mul_le_mul_of_nonneg_left h2 (div_nonneg (pow_nonneg (le_of_lt hlam0) 4) (by linarith))
      have hquad : 0 ≤ q0 + q1 * u + q2 * u ^ 2 := by
        have hcs : 4 * q2 * (q0 + q1 * u + q2 * u ^ 2) = (2 * q2 * u + q1) ^ 2 + (4 * q0 * q2 - q1 ^ 2) := by ring
        nlinarith [sq_nonneg (2 * q2 * u + q1)]
      have hdiff : A u + (-lam * u - (lam * u) ^ 2 / 2 - (lam * u) ^ 3 / 3 - lam ^ 4 / (16 * (1 - lam / 4)) * u ^ 3) =
          u * (q0 + q1 * u + q2 * u ^ 2) := by
        dsimp only [A, q0, q1, q2]; ring
      nlinarith [mul_nonneg hu0 hquad]
    have hexp := Real.exp_le_exp.mpr hsum_nn
    rw [Real.exp_zero, Real.exp_add, Real.exp_log hpos, mul_comm] at hexp
    exact hexp
  have hdψ : ∀ u : ℝ, HasDerivAt ψ (Real.exp (A u) * R u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - lam * x) (-lam) u := by
      have hc : HasDerivAt (fun x : ℝ => lam * x) lam u := by simpa using (hasDerivAt_id' u).const_mul lam
      simpa using hc.const_sub (1 : ℝ)
    have hA : HasDerivAt A (a1 + 2 * a2 * u + 3 * a3 * u ^ 2) u := by
      have d1 : HasDerivAt (fun x : ℝ => a1 * x) a1 u := by simpa using (hasDerivAt_id' u).const_mul a1
      have d2 : HasDerivAt (fun x : ℝ => a2 * x ^ 2) (2 * a2 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul a2 using 1; ring
      have d3 : HasDerivAt (fun x : ℝ => a3 * x ^ 3) (3 * a3 * u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).const_mul a3 using 1; ring
      exact (d1.add d2).add d3
    have hm := h1.mul ((Real.hasDerivAt_exp (A u)).comp u hA)
    convert hm using 1
    · funext x; simp [ψ]
    · simp only [Function.comp_apply, R]; ring
  have hdR : ∀ u : ℝ, HasDerivAt R (Rp u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - lam * x) (-lam) u := by
      have hc : HasDerivAt (fun x : ℝ => lam * x) lam u := by simpa using (hasDerivAt_id' u).const_mul lam
      simpa using hc.const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => a1 + 2 * a2 * x + 3 * a3 * x ^ 2) (2 * a2 + 6 * a3 * u) u := by
      have da : HasDerivAt (fun _ : ℝ => a1) 0 u := hasDerivAt_const u a1
      have db : HasDerivAt (fun x : ℝ => 2 * a2 * x) (2 * a2) u := by simpa using (hasDerivAt_id' u).const_mul (2 * a2)
      have dc : HasDerivAt (fun x : ℝ => 3 * a3 * x ^ 2) (6 * a3 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (3 * a3) using 1; ring
      convert (da.add db).add dc using 1; ring
    have hm := (h1.mul h2).sub_const lam
    convert hm using 1; dsimp only [Rp]; ring
  -- Since `Rp` is a downward parabola with `Rp(1/4) > 0 > Rp(1)`, it has a unique root `w ∈ (1/4, 1)`!
  have hRp_cont : Continuous Rp := by continuity
  have hw_ex : ∃ w ∈ Set.Icc (1 / 4 : ℝ) 1, Rp w = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (Rp 1) (Rp (1 / 4)) := ⟨by dsimp only [Rp]; linarith, by dsimp only [Rp]; linarith⟩
    exact intermediate_value_Icc' (by norm_num) hRp_cont.continuousOn h0mem
  rcases hw_ex with ⟨w, ⟨hw14, hw1⟩, hRpw⟩
  -- For any concave quadratic `Rp(u) = -c u^2 + b u + d` (`c > 0`) with `Rp(1/4) > 0, Rp(w) = 0`:
  -- `Rp(u) = (w - u) * (c*(u + w) - b)`? Even simpler: `Rp` is concave so on `[1/4, w]`, `Rp(u) ≥ min(Rp(1/4), Rp(w)) = 0`,
  -- and on `[w, 1]`, `Rp(u) ≤ 0`!
  have hRp_pos_left : ∀ u ∈ Set.Icc (1 / 4 : ℝ) w, 0 ≤ Rp u := by
    intro u ⟨hu14, huw⟩
    rcases eq_or_lt_of_le hw14 with rfl | hlt
    · have : u = 1 / 4 := by linarith
      rw [this]; dsimp only [Rp]; linarith
    · set t := (u - 1 / 4) / (w - 1 / 4)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hu_eq : u = (1 - t) * (1 / 4) + t * w := by
        have hne : w - 1 / 4 ≠ 0 := by linarith
        dsimp only [t]
        rw [show (1 - (u - 1 / 4) / (w - 1 / 4)) * (1 / 4) + (u - 1 / 4) / (w - 1 / 4) * w =
            1 / 4 + ((u - 1 / 4) / (w - 1 / 4)) * (w - 1 / 4) by ring, div_mul_cancel₀ _ hne]
        ring
      have hconc : Rp u = (1 - t) * Rp (1 / 4) + t * Rp w + 9 * lam * a3 * t * (1 - t) * (w - 1 / 4) ^ 2 := by
        rw [hu_eq]; dsimp only [Rp]; ring
      rw [hconc, hRpw, mul_zero, add_zero]
      have h14p : 0 < Rp (1 / 4) := by dsimp only [Rp]; linarith
      have hterm1 : 0 ≤ (1 - t) * Rp (1 / 4) := mul_nonneg (by linarith) (le_of_lt h14p)
      have hterm2 : 0 ≤ 9 * lam * a3 * t * (1 - t) * (w - 1 / 4) ^ 2 := by positivity
      linarith
  have hRp_neg_right : ∀ u ∈ Set.Icc w 1, Rp u ≤ 0 := by
    intro u ⟨hwu, hu1⟩
    rcases eq_or_lt_of_le hw14 with hweq | hlt
    · have : Rp (1 / 4) = 0 := hweq ▸ hRpw
      dsimp only [Rp] at this; linarith
    · -- Express `w` as convex combination of `1/4` and `u`!
      have h14u : (1 / 4 : ℝ) < u := lt_of_lt_of_le hlt hwu
      set t := (w - 1 / 4) / (u - 1 / 4)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hw_eq : w = (1 - t) * (1 / 4) + t * u := by
        have hne : u - 1 / 4 ≠ 0 := by linarith
        dsimp only [t]
        rw [show (1 - (w - 1 / 4) / (u - 1 / 4)) * (1 / 4) + (w - 1 / 4) / (u - 1 / 4) * u =
            1 / 4 + ((w - 1 / 4) / (u - 1 / 4)) * (u - 1 / 4) by ring, div_mul_cancel₀ _ hne]
        ring
      have hconc : Rp w = (1 - t) * Rp (1 / 4) + t * Rp u + 9 * lam * a3 * t * (1 - t) * (u - 1 / 4) ^ 2 := by
        rw [hw_eq]; dsimp only [Rp]; ring
      rw [hRpw] at hconc
      have h14p : 0 < Rp (1 / 4) := by dsimp only [Rp]; linarith
      have hterm1 : 0 ≤ (1 - t) * Rp (1 / 4) := mul_nonneg (by linarith) (le_of_lt h14p)
      have hterm2 : 0 ≤ 9 * lam * a3 * t * (1 - t) * (u - 1 / 4) ^ 2 := by positivity
      nlinarith
  -- Hence `R` is increasing on `[1/4, w]` (so `R ≥ R(1/4) > 0`) and decreasing on `[w, 1]` (from `R(w) > 0` to `R(1) < 0`)!
  have hR_mono : MonotoneOn R (Set.Icc (1 / 4 : ℝ) w) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hdR x).continuousAt.continuousWithinAt)
      (fun x _ => (hdR x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdR x).deriv]; exact hRp_pos_left x (interior_subset hx))
  have hR_anti : AntitoneOn R (Set.Icc w 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hdR x).continuousAt.continuousWithinAt)
      (fun x _ => (hdR x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdR x).deriv]; exact hRp_neg_right x (interior_subset hx))
  have hR14p : 0 < R (1 / 4) := by dsimp only [R]; linarith
  have hRw_pos : 0 < R w := lt_of_lt_of_le hR14p (hR_mono ⟨le_rfl, hw14⟩ ⟨hw14, le_rfl⟩ hw14)
  have hR1n : R 1 < 0 := by dsimp only [R]; linarith
  have hR_cont : Continuous R := by continuity
  have hus_ex : ∃ us ∈ Set.Icc w 1, R us = 0 :=
    intermediate_value_Icc' hw1 hR_cont.continuousOn ⟨le_of_lt hR1n, le_of_lt hRw_pos⟩
  rcases hus_ex with ⟨us, ⟨hwus, hus1⟩, hRus⟩
  have hR_ge_left : ∀ u ∈ Set.Icc (1 / 4 : ℝ) us, 0 ≤ R u := fun u ⟨hu14, huus⟩ => by
    rcases le_total u w with hle | hge
    · exact le_of_lt (lt_of_lt_of_le hR14p (hR_mono ⟨le_rfl, hw14⟩ ⟨hu14, hle⟩ hu14))
    · rw [← hRus]; exact hR_anti ⟨hge, le_trans huus hus1⟩ ⟨hwus, hus1⟩ huus
  have hR_le_right : ∀ u ∈ Set.Icc us 1, R u ≤ 0 := fun u ⟨husu, hu1⟩ => by
    rw [← hRus]; exact hR_anti ⟨hwus, hus1⟩ ⟨le_trans hwus husu, hu1⟩ husu
  have hψ_mono : MonotoneOn ψ (Set.Icc (1 / 4 : ℝ) us) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hdψ x).continuousAt.continuousWithinAt)
      (fun x _ => (hdψ x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdψ x).deriv]; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (hR_ge_left x (interior_subset hx)))
  have hψ_anti : AntitoneOn ψ (Set.Icc us 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hdψ x).continuousAt.continuousWithinAt)
      (fun x _ => (hdψ x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdψ x).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hR_le_right x (interior_subset hx)))
  intro u hu0 hu1
  refine ⟨by nlinarith, ?_⟩
  rcases le_total u (1 / 4) with hle14 | hge14
  · exact h14_ok u hu0 hle14
  · rcases le_total u us with hleus | hgeus
    · exact le_trans (h14_ok (1 / 4) (by norm_num) le_rfl)
        (hψ_mono ⟨le_rfl, le_trans hw14 hwus⟩ ⟨hge14, hleus⟩ hge14)
    · have hψ1' : 1 ≤ ψ 1 := by simpa [ψ, A] using hψ1
      exact le_trans hψ1' (hψ_anti ⟨hgeus, hu1⟩ ⟨hus1, le_rfl⟩ hu1)

/-- Helper proving `(1 - lam) * exp(x) ≥ 1` via `exp(x) = (exp(x/16))^16 ≥ (poly4(x/16))^16`. -/
private lemma one_sub_mul_exp_ge_one {lam x : ℝ} (hlam : lam < 1) (hx : 0 ≤ x)
    (hnum : 1 ≤ (1 - lam) * (1 + x / 16 + (x / 16) ^ 2 / 2 + (x / 16) ^ 3 / 6 + (x / 16) ^ 4 / 24) ^ 16) :
    1 ≤ (1 - lam) * Real.exp x := by
  have hp4 := exp_ge_poly4 (t := x / 16) (by linarith)
  have hnn : 0 ≤ 1 + x / 16 + (x / 16) ^ 2 / 2 + (x / 16) ^ 3 / 6 + (x / 16) ^ 4 / 24 := by positivity
  have hpow : (1 + x / 16 + (x / 16) ^ 2 / 2 + (x / 16) ^ 3 / 6 + (x / 16) ^ 4 / 24) ^ 16 ≤ Real.exp x := by
    calc _ ≤ (Real.exp (x / 16)) ^ 16 := pow_le_pow_left₀ hnn hp4 16
      _ = Real.exp (16 * (x / 16)) := (Real.exp_nat_mul (x / 16) 16).symm
      _ = Real.exp x := by ring_nf
  exact le_trans hnum (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- Unified Hermite cubic certification for `lam = 0` and all 3 active Hermite parameter sets (`k=4, 5, 6..7`). -/
private def IsValidHermite (lamNum lamDen a1Num a2Num a3Num aDen : ℤ) : Prop :=
  0 < lamDen ∧ 0 < aDen ∧ 0 ≤ lamNum ∧ 0 ≤ a1Num ∧ 0 ≤ a3Num ∧
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    0 < 1 - ((lamNum : ℝ) / (lamDen : ℝ)) * u ∧
    1 ≤ (1 - ((lamNum : ℝ) / (lamDen : ℝ)) * u) *
      Real.exp (((a1Num : ℝ) / (aDen : ℝ)) * u + ((a2Num : ℝ) / (aDen : ℝ)) * u ^ 2 +
                ((a3Num : ℝ) / (aDen : ℝ)) * u ^ 3)

private lemma isValidHermite_zero : IsValidHermite 0 1 0 0 0 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun u _ _ => ?_⟩
  simp

private lemma isValidHermite_k4 : IsValidHermite 700 1000 7079 1775 3227 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := hermite_cubic_general (lam := 700 / 1000) (a1 := 7079 / 10000) (a2 := 1775 / 10000) (a3 := 3227 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (one_sub_mul_exp_ge_one (by norm_num) (by norm_num) (by norm_num))
  simpa using h

private lemma isValidHermite_k5 : IsValidHermite 970 1000 10526 (-4341) 28921 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := hermite_cubic_general (lam := 970 / 1000) (a1 := 10526 / 10000) (a2 := -4341 / 10000) (a3 := 28921 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (one_sub_mul_exp_ge_one (by norm_num) (by norm_num) (by norm_num))
  simpa using h

private lemma isValidHermite_k67 : IsValidHermite 980 1000 10805 (-6240) 34596 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := hermite_cubic_general (lam := 980 / 1000) (a1 := 10805 / 10000) (a2 := -6240 / 10000) (a3 := 34596 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (one_sub_mul_exp_ge_one (by norm_num) (by norm_num) (by norm_num))
  simpa using h

/-! ### Part 2: Exact Unnormalized 6th-Moment Parseval Log-Space Master Inequality -/

private lemma card_I_eq (m : ℕ) :
    ((Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)).card = 2 ^ m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma sum_I_even_pow {m : ℕ} (r : ℕ) (u : Fin (m + 1) → ℝ) :
    ∑ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), (halfSignSum τ u) ^ r =
      (∑ τ : Fin m → Bool, (halfSignSum τ u) ^ r) - (∑ j : Fin (m + 1), u j) ^ r := by
  have h := Finset.add_sum_erase Finset.univ (fun τ => (halfSignSum τ u) ^ r) (Finset.mem_univ (allPlus m))
  rw [halfSignSum_allPlus] at h
  linarith

private lemma row_col_variance_prod {m : ℕ} (hm : 1 ≤ m) {u : Fin (m + 1) → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hSpos : 0 < ∑ j : Fin (m + 1), u j)
    (hU2lt : ∑ j : Fin (m + 1), (u j) ^ 2 < (∑ j : Fin (m + 1), u j) ^ 2) :
    let S := ∑ j : Fin (m + 1), u j
    let U2 := ∑ j : Fin (m + 1), (u j) ^ 2
    let U4 := ∑ j : Fin (m + 1), (u j) ^ 4
    let N : ℝ := (2 : ℝ) ^ m
    let Nm1 : ℝ := N - 1
    let p1 := (N * U2 - S ^ 2) / S ^ 2
    let p2 := (N * (3 * U2 ^ 2 - 2 * U4) - S ^ 4) / S ^ 4
    ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), (S ^ 2 - (halfSignSum τ u) ^ 2) ≤
      (N * (S ^ 2 - U2) / Nm1) ^ (2 ^ m - 1) * Real.exp (-((p2 - p1 ^ 2 / Nm1) / 2)) := by
  intro S U2 U4 N Nm1 p1 p2
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  have h2m_ge : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hNm1_pos : 0 < Nm1 := by
    have : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2m_ge
    dsimp only [Nm1]; linarith
  have hcard : (I.card : ℝ) = Nm1 := by
    dsimp only [I, Nm1, N]
    rw [card_I_eq m, Nat.cast_sub (by omega), Nat.cast_pow]; norm_num
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
  let y : (Fin m → Bool) → ℝ := fun τ => (halfSignSum τ u) ^ 2 / S ^ 2
  have hy_bd : ∀ τ ∈ I, 0 ≤ y τ ∧ y τ ≤ 1 := fun τ _ =>
    ⟨div_nonneg (sq_nonneg _) (le_of_lt hS2_pos), (div_le_one hS2_pos).mpr (halfSignSum_sq_le_sum_sq τ hu0)⟩
  have hsum_y : ∑ τ ∈ I, y τ = p1 := by
    dsimp only [y, I, p1, N, U2, S]
    rw [← Finset.sum_div, sum_I_even_pow 2 u, parseval_2nd_half_sign_sum]
  have hsum_y2 : ∑ τ ∈ I, (y τ) ^ 2 = p2 := by
    have hsq : ∀ τ, (y τ) ^ 2 = (halfSignSum τ u) ^ 4 / S ^ 4 := fun τ => by dsimp only [y]; ring
    simp_rw [hsq]
    dsimp only [I, p2, N, U2, U4, S]
    rw [← Finset.sum_div, sum_I_even_pow 4 u, parseval_4th_half_sign_sum]
  let m0 := p1 / Nm1
  have hm0_nn : 0 ≤ m0 := by
    dsimp only [m0]
    rw [← hsum_y]
    exact div_nonneg (Finset.sum_nonneg fun τ hτ => (hy_bd τ hτ).1) (le_of_lt hNm1_pos)
  have hm0_lt : m0 < 1 := by
    dsimp only [m0, p1]
    rw [div_lt_one hNm1_pos, div_lt_iff₀ hS2_pos]
    dsimp only [Nm1]; nlinarith
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have h1m0_S2 : S ^ 2 * (1 - m0) = N * (S ^ 2 - U2) / Nm1 := by
    have hNm1_ne : N - 1 ≠ 0 := ne_of_gt hNm1_pos
    dsimp only [m0, p1, Nm1]; field_simp [hSne, hNm1_ne]; ring
  have hpt : ∀ τ ∈ I, S ^ 2 - (halfSignSum τ u) ^ 2 ≤
      (N * (S ^ 2 - U2) / Nm1) * Real.exp (-((y τ - m0) / (1 - m0)) - (y τ - m0) ^ 2 / 2) := fun τ hτ => by
    have h1 := one_sub_le_mul_exp_var (hy_bd τ hτ).1 (hy_bd τ hτ).2 hm0_nn hm0_lt
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hS2_pos)
    have hlhs : S ^ 2 * (1 - y τ) = S ^ 2 - (halfSignSum τ u) ^ 2 := by
      dsimp only [y]; field_simp [hSne]
    rw [hlhs, ← mul_assoc, h1m0_S2] at hm
    exact hm
  have hprod := Finset.prod_le_prod₀ (fun τ _ => sub_nonneg.mpr (halfSignSum_sq_le_sum_sq τ hu0)) hpt
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_I_eq m, ← Real.exp_sum] at hprod
  refine le_trans hprod (le_of_eq (congrArg _ (congrArg Real.exp ?_)))
  have hlin : ∑ τ ∈ I, (y τ - m0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum_y]
    dsimp only [m0]; field_simp [ne_of_gt hNm1_pos]; ring
  have hvar : ∑ τ ∈ I, (y τ - m0) ^ 2 = p2 - p1 ^ 2 / Nm1 := by
    have hexp : ∀ τ, (y τ - m0) ^ 2 = (y τ) ^ 2 - 2 * m0 * y τ + m0 ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard, hsum_y, hsum_y2]
    dsimp only [m0]; field_simp [ne_of_gt hNm1_pos]; ring
  have hsum_eq : ∑ τ ∈ I, (-((y τ - m0) / (1 - m0)) - (y τ - m0) ^ 2 / 2) =
      -(∑ τ ∈ I, (y τ - m0)) / (1 - m0) - (∑ τ ∈ I, (y τ - m0) ^ 2) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div, neg_div]
  rw [hsum_eq, hlin, hvar]; ring

/-- Exact 6th-moment Parseval log-space master inequality: for any valid Hermite cubic `(λ, a₁, a₂, a₃)`,
    if `phiNormProd u v > 0`, then:
      `2 * ln(Φ_k(u, v)) ≤ 2 * (ln(2S) + (N-1)*ln(N(S²-U₂)/(N-1)) + (N-1)*ln(N(S²-V₂)/(N-1))
                              - (var_u + var_v)/2 + A_half) + Q * ln(W_un / Q)`. -/
private lemma parseval6_log_master {m : ℕ} (hm : 1 ≤ m) {u v : Fin (m + 1) → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j)
    (hPhi_pos : 0 < phiNormProd u v)
    {lamNum lamDen a1Num a2Num a3Num aDen : ℤ}
    (hH : IsValidHermite lamNum lamDen a1Num a2Num a3Num aDen) :
    let S := ∑ j : Fin (m + 1), u j
    let U2 := ∑ j : Fin (m + 1), (u j) ^ 2; let U4 := ∑ j : Fin (m + 1), (u j) ^ 4; let U6 := ∑ j : Fin (m + 1), (u j) ^ 6
    let V2 := ∑ j : Fin (m + 1), (v j) ^ 2; let V4 := ∑ j : Fin (m + 1), (v j) ^ 4; let V6 := ∑ j : Fin (m + 1), (v j) ^ 6
    let N : ℝ := (2 : ℝ) ^ m; let Nm1 : ℝ := N - 1; let Q : ℝ := Nm1 ^ 2
    let P1 := N * U2 - S ^ 2; let P2 := N * (3 * U2 ^ 2 - 2 * U4) - S ^ 4
    let P3 := N * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) - S ^ 6
    let Q1 := N * V2 - S ^ 2; let Q2 := N * (3 * V2 ^ 2 - 2 * V4) - S ^ 4
    let Q3 := N * (15 * V2 ^ 3 - 30 * V2 * V4 + 16 * V6) - S ^ 6
    let p1 := P1 / S ^ 2; let p2 := P2 / S ^ 4; let p3 := P3 / S ^ 6
    let q1 := Q1 / S ^ 2; let q2 := Q2 / S ^ 4; let q3 := Q3 / S ^ 6
    let lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
    let a1 : ℝ := (a1Num : ℝ) / (aDen : ℝ); let a2 : ℝ := (a2Num : ℝ) / (aDen : ℝ); let a3 : ℝ := (a3Num : ℝ) / (aDen : ℝ)
    let Wun := Nm1 * (P2 + Q2) - 2 * P1 * Q1 - (lam / (2 * S ^ 2)) * (Nm1 * (P3 + Q3) - P2 * Q1 - P1 * Q2)
    let Ahalf := (4 * a1 * Nm1 * (p1 + q1) + 4 * a2 * p1 * q1 +
                  (2 * a2 * Nm1 + 3 * a3 * q1) * p2 + (2 * a2 * Nm1 + 3 * a3 * p1) * q2 +
                  a3 * Nm1 * (p3 + q3)) / 16
    0 < S ∧ U2 < S ^ 2 ∧ V2 < S ^ 2 ∧ 0 < Wun ∧
    0 ≤ P1 ∧ 0 ≤ P2 ∧ 0 ≤ P3 ∧ 0 ≤ Q1 ∧ 0 ≤ Q2 ∧ 0 ≤ Q3 ∧
    0 ≤ Nm1 * (P3 + Q3) - P2 * Q1 - P1 * Q2 ∧
    2 * Real.log (phiNormProd u v) ≤
      2 * (Real.log (2 * S) + Nm1 * Real.log (N * (S ^ 2 - U2) / Nm1) + Nm1 * Real.log (N * (S ^ 2 - V2) / Nm1)
           - ((p2 - p1 ^ 2 / Nm1) + (q2 - q1 ^ 2 / Nm1)) / 2 + Ahalf) +
      Q * Real.log (Wun / Q) := by
  intro S U2 U4 U6 V2 V4 V6 N Nm1 Q P1 P2 P3 Q1 Q2 Q3 p1 p2 p3 q1 q2 q3 lam a1 a2 a3 Wun Ahalf
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  have h2m_ge : 2 ≤ 2 ^ m := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hNm1_pos : 0 < Nm1 := by
    have : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2m_ge
    dsimp only [Nm1]; linarith
  have hQ_pos : 0 < Q := sq_pos_of_pos hNm1_pos
  have hcard : (I.card : ℝ) = Nm1 := by
    dsimp only [I, Nm1, N]
    rw [card_I_eq m, Nat.cast_sub (by omega), Nat.cast_pow]; norm_num
  have hSv : S = ∑ j : Fin (m + 1), v j := hS
  have hSpos : 0 < S := by
    by_contra hle; push Not at hle
    have hS0 : S = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ => hu0 j)
    have : phiNormProd u v = 0 := by dsimp only [phiNormProd]; change (2 * S) * _ * _ * _ = 0; rw [hS0]; ring
    linarith
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
  have hP1_eq : P1 = ∑ τ ∈ I, (halfSignSum τ u) ^ 2 := by
    rw [sum_I_even_pow 2 u, parseval_2nd_half_sign_sum]
  have hP2_eq : P2 = ∑ τ ∈ I, (halfSignSum τ u) ^ 4 := by
    rw [sum_I_even_pow 4 u, parseval_4th_half_sign_sum]
  have hP3_eq : P3 = ∑ τ ∈ I, (halfSignSum τ u) ^ 6 := by
    rw [sum_I_even_pow 6 u, parseval_6th_half_sign_sum]
  have hQ1_eq : Q1 = ∑ σ ∈ I, (halfSignSum σ v) ^ 2 := by
    rw [sum_I_even_pow 2 v, parseval_2nd_half_sign_sum, ← hS]
  have hQ2_eq : Q2 = ∑ σ ∈ I, (halfSignSum σ v) ^ 4 := by
    rw [sum_I_even_pow 4 v, parseval_4th_half_sign_sum, ← hS]
  have hQ3_eq : Q3 = ∑ σ ∈ I, (halfSignSum σ v) ^ 6 := by
    rw [sum_I_even_pow 6 v, parseval_6th_half_sign_sum, ← hS]
  have hP1_nn : 0 ≤ P1 := hP1_eq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP2_nn : 0 ≤ P2 := hP2_eq ▸ Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring)
  have hP3_nn : 0 ≤ P3 := hP3_eq ▸ Finset.sum_nonneg fun τ _ => by
    have : 0 ≤ ((halfSignSum τ u) ^ 2) ^ 3 := pow_nonneg (sq_nonneg _) 3; linarith [show ((halfSignSum τ u) ^ 2) ^ 3 = (halfSignSum τ u) ^ 6 by ring]
  have hQ1_nn : 0 ≤ Q1 := hQ1_eq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ2_nn : 0 ≤ Q2 := hQ2_eq ▸ Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring)
  have hQ3_nn : 0 ≤ Q3 := hQ3_eq ▸ Finset.sum_nonneg fun σ _ => by
    have : 0 ≤ ((halfSignSum σ v) ^ 2) ^ 3 := pow_nonneg (sq_nonneg _) 3; linarith [show ((halfSignSum σ v) ^ 2) ^ 3 = (halfSignSum σ v) ^ 6 by ring]
  -- Extract strict positivity of every factor of `phiNormProd u v`
  have hrow_pos : 0 < ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) :=
      Finset.prod_nonneg fun τ _ => by rw [hSv]; linarith [halfSignSum_sq_le_sum_sq τ hv0]
    have hz : ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) = 0 := le_antisymm hle hnn
    have : phiNormProd u v = 0 := by dsimp only [phiNormProd]; change (2 * S) * (∏ τ ∈ I, _) * _ * _ = 0; rw [hz]; ring
    linarith
  have hcol_pos : 0 < ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) :=
      Finset.prod_nonneg fun τ _ => by linarith [halfSignSum_sq_le_sum_sq τ hu0]
    have hz : ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) = 0 := le_antisymm hle hnn
    have : phiNormProd u v = 0 := by dsimp only [phiNormProd]; change (2 * S) * _ * (∏ τ ∈ I, _) * _ = 0; rw [hz]; ring
    linarith
  have hint_pos : 0 < ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hz : ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| = 0 := le_antisymm hle hnn
    have : phiNormProd u v = 0 := by dsimp only [phiNormProd]; change (2 * S) * _ * _ * (∏ τ ∈ I, ∏ σ ∈ I, _) = 0; rw [hz]; ring
    linarith
  have hU2lt : U2 < S ^ 2 := by
    have hsum_pos : 0 < ∑ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) := by
      apply Finset.sum_pos
      · intro τ hτ
        have hne : S ^ 2 - (halfSignSum τ u) ^ 2 ≠ 0 := fun hz =>
          ne_of_gt hcol_pos (Finset.prod_eq_zero hτ hz)
        exact lt_of_le_of_ne (sub_nonneg.mpr (halfSignSum_sq_le_sum_sq τ hu0)) hne.symm
      · exact Finset.card_pos.mp (by rw [card_I_eq]; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hP1_eq] at hsum_pos
    have hN_pos : 0 < N := by positivity
    dsimp only [Nm1, P1] at hsum_pos; nlinarith
  have hV2lt : V2 < S ^ 2 := by
    have hsum_pos : 0 < ∑ σ ∈ I, (S ^ 2 - (halfSignSum σ v) ^ 2) := by
      apply Finset.sum_pos
      · intro σ hσ
        have hne : S ^ 2 - (halfSignSum σ v) ^ 2 ≠ 0 := fun hz =>
          ne_of_gt hrow_pos (Finset.prod_eq_zero hσ hz)
        exact lt_of_le_of_ne (sub_nonneg.mpr (hSv ▸ halfSignSum_sq_le_sum_sq σ hv0)) hne.symm
      · exact Finset.card_pos.mp (by rw [card_I_eq]; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hQ1_eq] at hsum_pos
    have hN_pos : 0 < N := by positivity
    dsimp only [Nm1, Q1] at hsum_pos; nlinarith
  -- Double sums over `I × I`
  let x : (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun τ σ => ((halfSignSum τ u) ^ 2 + (halfSignSum σ v) ^ 2) / (2 * S ^ 2)
  have hx_bd : ∀ τ ∈ I, ∀ σ ∈ I, 0 ≤ x τ σ ∧ x τ σ ≤ 1 := fun τ _ σ _ => by
    have h1 := halfSignSum_sq_le_sum_sq τ hu0
    have h2 : (halfSignSum σ v) ^ 2 ≤ S ^ 2 := hSv ▸ halfSignSum_sq_le_sum_sq σ hv0
    exact ⟨by dsimp only [x]; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hM3_eq : ∑ τ ∈ I, ∑ σ ∈ I, ((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 *
      ((halfSignSum τ u) ^ 2 + (halfSignSum σ v) ^ 2) = Nm1 * (P3 + Q3) - P2 * Q1 - P1 * Q2 := by
    have hexp : ∀ τ σ, ((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 *
        ((halfSignSum τ u) ^ 2 + (halfSignSum σ v) ^ 2) =
        (halfSignSum τ u) ^ 6 - (halfSignSum τ u) ^ 4 * (halfSignSum σ v) ^ 2 -
        (halfSignSum τ u) ^ 2 * (halfSignSum σ v) ^ 4 + (halfSignSum σ v) ^ 6 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hcard, ← hP1_eq, ← hP2_eq, ← hP3_eq, ← hQ1_eq, ← hQ2_eq, ← hQ3_eq]
    ring
  have hM3_nn : 0 ≤ Nm1 * (P3 + Q3) - P2 * Q1 - P1 * Q2 := by
    rw [← hM3_eq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hM2_eq : ∑ τ ∈ I, ∑ σ ∈ I, ((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 =
      Nm1 * (P2 + Q2) - 2 * P1 * Q1 := by
    have hexp : ∀ τ σ, ((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 =
        (halfSignSum τ u) ^ 4 - 2 * ((halfSignSum τ u) ^ 2 * (halfSignSum σ v) ^ 2) + (halfSignSum σ v) ^ 4 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hcard, ← hP1_eq, ← hP2_eq, ← hQ1_eq, ← hQ2_eq]
    ring
  let g : (Fin m → Bool) × (Fin m → Bool) → ℝ :=
    fun p => ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 * (1 - lam * x p.1 p.2)
  have hWun_eq : ∑ p ∈ I ×ˢ I, g p = Wun := by
    rw [Finset.sum_product]
    have hsplit : ∀ τ σ, g (τ, σ) = ((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 -
        (lam / (2 * S ^ 2)) * (((halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2) ^ 2 *
          ((halfSignSum τ u) ^ 2 + (halfSignSum σ v) ^ 2)) := fun τ σ => by
      dsimp only [g, x]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hM2_eq, hM3_eq]
  have hg_pos : ∀ p ∈ I ×ˢ I, 0 < g p := fun p hp => by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hne : |(halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2| ≠ 0 := fun hz => by
      have hz1 : ∏ σ ∈ I, |(halfSignSum p.1 u) ^ 2 - (halfSignSum σ v) ^ 2| = 0 := Finset.prod_eq_zero h2 hz
      exact ne_of_gt hint_pos (Finset.prod_eq_zero h1 hz1)
    have hsq_pos : 0 < ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact sq_pos_of_ne_zero hne
    have hlam_pos : 0 < 1 - lam * x p.1 p.2 := (hH.2.2.2.2.2 (x p.1 p.2) (hx_bd p.1 h1 p.2 h2).1 (hx_bd p.1 h1 p.2 h2).2).1
    exact mul_pos hsq_pos hlam_pos
  have hWun_pos : 0 < Wun := by
    rw [← hWun_eq]
    apply Finset.sum_pos hg_pos
    have hne : I.Nonempty := Finset.card_pos.mp (by rw [card_I_eq]; omega)
    exact hne.product hne
  -- Apply Hermite cubic + AM-GM to `(∏ |A² - B²|)^2`:
  have hAsum_eq : ∑ p ∈ I ×ˢ I, (a1 * x p.1 p.2 + a2 * (x p.1 p.2) ^ 2 + a3 * (x p.1 p.2) ^ 3) = 2 * Ahalf := by
    rw [Finset.sum_product]
    let y : (Fin m → Bool) → ℝ := fun τ => (halfSignSum τ u) ^ 2 / S ^ 2
    let z : (Fin m → Bool) → ℝ := fun σ => (halfSignSum σ v) ^ 2 / S ^ 2
    have hxy : ∀ τ σ, x τ σ = (y τ + z σ) / 2 := fun τ σ => by dsimp only [x, y, z]; ring
    have hy1 : ∑ τ ∈ I, y τ = p1 := by dsimp only [y, p1]; rw [← Finset.sum_div, ← hP1_eq]
    have hy2 : ∑ τ ∈ I, (y τ) ^ 2 = p2 := by
      have : ∀ τ, (y τ) ^ 2 = (halfSignSum τ u) ^ 4 / S ^ 4 := fun _ => by dsimp only [y]; ring
      dsimp only [p2]; simp_rw [this, ← Finset.sum_div, ← hP2_eq]
    have hy3 : ∑ τ ∈ I, (y τ) ^ 3 = p3 := by
      have : ∀ τ, (y τ) ^ 3 = (halfSignSum τ u) ^ 6 / S ^ 6 := fun _ => by dsimp only [y]; ring
      dsimp only [p3]; simp_rw [this, ← Finset.sum_div, ← hP3_eq]
    have hz1 : ∑ σ ∈ I, z σ = q1 := by dsimp only [z, q1]; rw [← Finset.sum_div, ← hQ1_eq]
    have hz2 : ∑ σ ∈ I, (z σ) ^ 2 = q2 := by
      have : ∀ σ, (z σ) ^ 2 = (halfSignSum σ v) ^ 4 / S ^ 4 := fun _ => by dsimp only [z]; ring
      dsimp only [q2]; simp_rw [this, ← Finset.sum_div, ← hQ2_eq]
    have hz3 : ∑ σ ∈ I, (z σ) ^ 3 = q3 := by
      have : ∀ σ, (z σ) ^ 3 = (halfSignSum σ v) ^ 6 / S ^ 6 := fun _ => by dsimp only [z]; ring
      dsimp only [q3]; simp_rw [this, ← Finset.sum_div, ← hQ3_eq]
    have hexp : ∀ τ σ, a1 * x τ σ + a2 * (x τ σ) ^ 2 + a3 * (x τ σ) ^ 3 =
        (a1 / 2) * y τ + (a1 / 2) * z σ +
        (a2 / 4) * (y τ) ^ 2 + (a2 / 2) * (y τ * z σ) + (a2 / 4) * (z σ) ^ 2 +
        (a3 / 8) * (y τ) ^ 3 + (3 * a3 / 8) * ((y τ) ^ 2 * z σ) +
        (3 * a3 / 8) * (y τ * (z σ) ^ 2) + (a3 / 8) * (z σ) ^ 3 := fun τ σ => by rw [hxy]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hcard, hy1, hy2, hy3, hz1, hz2, hz3]
    dsimp only [Ahalf]; ring
  have hint_sq_le : (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) ^ 2 ≤
      (Wun / Q) ^ ((2 ^ m - 1) ^ 2) * Real.exp (2 * Ahalf) := by
    have hsq_prod : (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) ^ 2 =
        ∏ p ∈ I ×ˢ I, ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 := by
      rw [Finset.prod_product, ← Finset.prod_pow]
      apply Finset.prod_congr rfl; intro τ _
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl; intro σ _
      exact sq_abs _
    rw [hsq_prod]
    have hpt : ∀ p ∈ I ×ˢ I, ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 ≤
        g p * Real.exp (a1 * x p.1 p.2 + a2 * (x p.1 p.2) ^ 2 + a3 * (x p.1 p.2) ^ 3) := fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hH_pt := (hH.2.2.2.2.2 (x p.1 p.2) (hx_bd p.1 h1 p.2 h2).1 (hx_bd p.1 h1 p.2 h2).2).2
      have hm := mul_le_mul_of_nonneg_left hH_pt (sq_nonneg ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2))
      simpa only [mul_one, g, mul_assoc] using hm
    have hprod1 := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hpt
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hAsum_eq] at hprod1
    -- AM-GM on `∏ p ∈ I ×ˢ I, g p`:
    have hamgm : ∏ p ∈ I ×ˢ I, g p ≤ (Wun / Q) ^ ((2 ^ m - 1) ^ 2) := by
      have hcard_prod : ((I ×ˢ I).card : ℝ) = Q := by
        rw [Finset.card_product, Nat.cast_mul, hcard]; dsimp only [Q]; ring
      have hcard_nat : (I ×ˢ I).card = (2 ^ m - 1) ^ 2 := by
        rw [Finset.card_product, card_I_eq m, sq]
      have hgm := Real.geom_mean_le_arith_mean_weighted (I ×ˢ I) (fun _ => (1 : ℝ) / Q) g
        (fun _ _ => div_nonneg zero_le_one (le_of_lt hQ_pos))
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard_prod]; field_simp [ne_of_gt hQ_pos])
        (fun p hp => le_of_lt (hg_pos p hp))
      have hlhs : ∏ p ∈ I ×ˢ I, g p ^ ((1 : ℝ) / Q) = (∏ p ∈ I ×ˢ I, g p) ^ ((1 : ℝ) / Q) := by
        have hstep : ∀ (s : Finset ((Fin m → Bool) × (Fin m → Bool))),
            (∀ p ∈ s, 0 ≤ g p) → (∏ p ∈ s, g p) ^ ((1 : ℝ) / Q) = ∏ p ∈ s, g p ^ ((1 : ℝ) / Q) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp [Real.one_rpow]
          | cons a s ha ih =>
            intro hs
            rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hs a (Finset.mem_cons_self a s))
              (Finset.prod_nonneg fun p hp => hs p (Finset.mem_cons_of_mem hp)),
              ih (fun p hp => hs p (Finset.mem_cons_of_mem hp))]
        exact (hstep (I ×ˢ I) (fun p hp => le_of_lt (hg_pos p hp))).symm
      have hrhs : ∑ p ∈ I ×ˢ I, (1 / Q) * g p = Wun / Q := by
        rw [← Finset.mul_sum, hWun_eq]; ring
      rw [hlhs, hrhs] at hgm
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun p hp => le_of_lt (hg_pos p hp)) _)
        hgm (le_of_lt hQ_pos)
      rw [← Real.rpow_mul (Finset.prod_nonneg fun p hp => le_of_lt (hg_pos p hp)),
          one_div_mul_cancel (ne_of_gt hQ_pos), Real.rpow_one] at hpow
      have hQ_cast : (((2 ^ m - 1) ^ 2 : ℕ) : ℝ) = Q := by
        rw [← hcard_nat, hcard_prod]
      rw [← Real.rpow_natCast, hQ_cast]
      exact hpow
    exact le_trans hprod1 (mul_le_mul_of_nonneg_right hamgm (le_of_lt (Real.exp_pos _)))
  -- Assemble all four factors and take `2 * Real.log`!
  refine ⟨hSpos, hU2lt, hV2lt, hWun_pos, hP1_nn, hP2_nn, hP3_nn, hQ1_nn, hQ2_nn, hQ3_nn, hM3_nn, ?_⟩
  have hcol_le := row_col_variance_prod hm hu0 hSpos hU2lt
  have hrow_le := row_col_variance_prod hm hv0 (hS ▸ hSpos) (hS ▸ hV2lt)
  simp only [← hS] at hrow_le
  have hPhi_eq : phiNormProd u v = (2 * S) * (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) *
      (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) *
      (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) := rfl
  have hrcU_pos : 0 < N * (S ^ 2 - U2) / Nm1 := by
    have hN_pos : 0 < N := by positivity
    exact div_pos (mul_pos hN_pos (sub_pos.mpr hU2lt)) hNm1_pos
  have hrcV_pos : 0 < N * (S ^ 2 - V2) / Nm1 := by
    have hN_pos : 0 < N := by positivity
    exact div_pos (mul_pos hN_pos (sub_pos.mpr hV2lt)) hNm1_pos
  have hlog_col : Real.log (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) ≤
      Nm1 * Real.log (N * (S ^ 2 - U2) / Nm1) - (p2 - p1 ^ 2 / Nm1) / 2 := by
    have h := Real.log_le_log hcol_pos hcol_le
    rw [Real.log_mul (ne_of_gt (pow_pos hrcU_pos _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp, ← card_I_eq m, hcard] at h
    linarith
  have hlog_row : Real.log (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) ≤
      Nm1 * Real.log (N * (S ^ 2 - V2) / Nm1) - (q2 - q1 ^ 2 / Nm1) / 2 := by
    have h := Real.log_le_log hrow_pos hrow_le
    rw [Real.log_mul (ne_of_gt (pow_pos hrcV_pos _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp, ← card_I_eq m, hcard] at h
    linarith
  have hlog_int : 2 * Real.log (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) ≤
      Q * Real.log (Wun / Q) + 2 * Ahalf := by
    have h := Real.log_le_log (sq_pos_of_pos hint_pos) hint_sq_le
    rw [Real.log_pow, Real.log_mul (ne_of_gt (pow_pos (div_pos hWun_pos hQ_pos) _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp] at h
    have hQ_cast : (((2 ^ m - 1) ^ 2 : ℕ) : ℝ) = Q := by
      dsimp only [Q, Nm1, N]
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_pow]; norm_num
    rw [hQ_cast] at h
    push_cast at h
    linarith
  have hlog_phi : Real.log (phiNormProd u v) =
      Real.log (2 * S) + Real.log (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) +
      Real.log (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) +
      Real.log (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) := by
    rw [hPhi_eq,
        Real.log_mul (ne_of_gt (mul_pos (mul_pos (by linarith) hrow_pos) hcol_pos)) (ne_of_gt hint_pos),
        Real.log_mul (ne_of_gt (mul_pos (by linarith) hrow_pos)) (ne_of_gt hcol_pos),
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt hrow_pos)]
  linarith

/-! ### Part 3: Pure-`Int` Log Table, Binary-Search Sqrt/Exponent & Moment Soundness -/

private lemma isqrtCeilAux_sound : ∀ (step n lo hi : ℕ), n ≤ hi * hi → n ≤ (isqrtCeilAux step n lo hi) ^ 2
  | 0, _, _, hi, hhi => by simpa [isqrtCeilAux, sq] using hhi
  | step + 1, n, lo, hi, hhi => by
    dsimp only [isqrtCeilAux]
    split_ifs with hlt
    · exact isqrtCeilAux_sound step n ((lo + hi) / 2 + 1) hi hhi
    · exact isqrtCeilAux_sound step n lo ((lo + hi) / 2) (by omega)

private lemma isqrtCeil12_sound {n : ℕ} (hn : n ≤ 4096 * 4096) : n ≤ (isqrtCeil12 n) ^ 2 :=
  isqrtCeilAux_sound 13 n 0 4096 hn

private lemma findExpPosAux_sound : ∀ (step num den lo hi : ℕ),
    den * (2 ^ lo) ≤ num → den * (2 ^ findExpPosAux step num den lo hi) ≤ num
  | 0, _, _, _, _, h => h
  | step + 1, num, den, lo, hi, h => by
    dsimp only [findExpPosAux]
    split_ifs with hle
    · exact findExpPosAux_sound step num den ((lo + hi + 1) / 2) hi hle
    · exact findExpPosAux_sound step num den lo ((lo + hi + 1) / 2 - 1) h

private lemma findExpPos_sound {num den : ℕ} (h : den ≤ num) :
    den * (2 ^ findExpPos num den) ≤ num :=
  findExpPosAux_sound 8 num den 0 255 (by simpa using h)

private lemma findExpNegAux_sound : ∀ (step num den lo hi : ℕ),
    den ≤ num * (2 ^ hi) → den ≤ num * (2 ^ findExpNegAux step num den lo hi)
  | 0, _, _, _, _, h => h
  | step + 1, num, den, lo, hi, h => by
    dsimp only [findExpNegAux]
    split_ifs with hle
    · exact findExpNegAux_sound step num den lo ((lo + hi) / 2) hle
    · exact findExpNegAux_sound step num den ((lo + hi) / 2 + 1) hi h

private lemma findExpNeg_sound {num den : ℕ} (h : den ≤ num * (2 ^ 256)) :
    den ≤ num * (2 ^ findExpNeg num den) :=
  findExpNegAux_sound 8 num den 1 256 h

/-- Exact Padé-7 log upper bound for `y ∈ [0, 1)`. -/
private lemma log_one_add_div_one_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9 + y ^ 11 / 11 + y ^ 13 / (13 * (1 - y ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 + t ^ 13 / (13 * (1 - t ^ 2))) -
    Real.log ((1 + t) / (1 - t))
  have hd : ∀ t ∈ Set.Icc 0 y, HasDerivAt g (4 * t ^ 14 / (13 * (1 - t ^ 2) ^ 2)) t := fun t ht => by
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hlog_eq : ∀ s, 0 < 1 + s → 0 < 1 - s → Real.log ((1 + s) / (1 - s)) = Real.log (1 + s) - Real.log (1 - s) :=
      fun s hp hm => Real.log_div (ne_of_gt hp) (ne_of_gt hm)
    have hdl : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have da : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
        have db : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert da.div db (ne_of_gt h1mt) using 1; ring
      have hc := (Real.hasDerivAt_log (ne_of_gt (div_pos h1pt h1mt))).comp t h1
      convert hc using 1
      · funext s; simp
      · field_simp [ne_of_gt h1pt, ne_of_gt h1mt, ne_of_gt h1t2]; ring
    have hd13 : HasDerivAt (fun s : ℝ => s ^ 13 / (13 * (1 - s ^ 2)))
        (t ^ 12 * (13 - 11 * t ^ 2) / (13 * (1 - t ^ 2) ^ 2)) t := by
      have da : HasDerivAt (fun s : ℝ => s ^ 13) (13 * t ^ 12) t := by simpa using hasDerivAt_pow 13 t
      have db : HasDerivAt (fun s : ℝ => 13 * (1 - s ^ 2)) (-26 * t) t := by
        have dsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
          have := (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
          convert this using 1; ring
        convert dsq.const_mul (13 : ℝ) using 1; ring
      convert da.div db (ne_of_gt (by linarith : 0 < 13 * (1 - t ^ 2))) using 1
      field_simp [ne_of_gt h1t2]; ring
    have hdpoly : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9 + s ^ 11 / 11)
        (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10) t := by
      have d1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      have d3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
      have d5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; ring
      have d7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (t ^ 6) t := by convert (hasDerivAt_pow 7 t).div_const (7 : ℝ) using 1; ring
      have d9 : HasDerivAt (fun s : ℝ => s ^ 9 / 9) (t ^ 8) t := by convert (hasDerivAt_pow 9 t).div_const (9 : ℝ) using 1; ring
      have d11 : HasDerivAt (fun s : ℝ => s ^ 11 / 11) (t ^ 10) t := by convert (hasDerivAt_pow 11 t).div_const (11 : ℝ) using 1; ring
      exact ((((d1.add d3).add d5).add d7).add d9).add d11
    have hall := ((hdpoly.add hd13).const_mul (2 : ℝ)).sub hdl
    convert hall using 1
    field_simp [ne_of_gt h1t2]; ring
  have hmono : MonotoneOn g (Set.Icc 0 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; positivity)
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [h0] at hge; dsimp only [g] at hge; linarith

/-- Exact degree-11 log lower bound for `y ∈ [0, 1)`. -/
private lemma log_one_add_div_one_sub_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9 + y ^ 11 / 11) ≤ Real.log ((1 + y) / (1 - y)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11)
  have hd : ∀ t ∈ Set.Icc 0 y, HasDerivAt g (2 * t ^ 12 / (1 - t ^ 2)) t := fun t ht => by
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdl : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have da : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
        have db : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert da.div db (ne_of_gt h1mt) using 1; ring
      have hc := (Real.hasDerivAt_log (ne_of_gt (div_pos h1pt h1mt))).comp t h1
      convert hc using 1
      · funext s; simp
      · field_simp [ne_of_gt h1pt, ne_of_gt h1mt, ne_of_gt h1t2]; ring
    have hdpoly : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9 + s ^ 11 / 11)
        (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10) t := by
      have d1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      have d3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
      have d5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; ring
      have d7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (t ^ 6) t := by convert (hasDerivAt_pow 7 t).div_const (7 : ℝ) using 1; ring
      have d9 : HasDerivAt (fun s : ℝ => s ^ 9 / 9) (t ^ 8) t := by convert (hasDerivAt_pow 9 t).div_const (9 : ℝ) using 1; ring
      have d11 : HasDerivAt (fun s : ℝ => s ^ 11 / 11) (t ^ 10) t := by convert (hasDerivAt_pow 11 t).div_const (11 : ℝ) using 1; ring
      exact ((((d1.add d3).add d5).add d7).add d9).add d11
    have hall := hdl.sub (hdpoly.const_mul (2 : ℝ))
    convert hall using 1
    field_simp [ne_of_gt h1t2]; ring
  have hmono : MonotoneOn g (Set.Icc 0 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hti := interior_subset ht
        rw [(hd t hti).deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [hti.1, hti.2]
        exact div_nonneg (by positivity) (le_of_lt h1t2))
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [h0] at hge; dsimp only [g] at hge; linarith

private lemma log_two_bounds : (693147 : ℝ) / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 : ℝ) / 1000000 := by
  have h2 : (2 : ℝ) = (1 + 1 / 3) / (1 - 1 / 3) := by norm_num
  rw [h2]
  constructor
  · exact le_trans (by norm_num) (log_one_add_div_one_sub_ge (y := 1 / 3) (by norm_num) (by norm_num))
  · exact le_trans (log_one_add_div_one_sub_le (y := 1 / 3) (by norm_num) (by norm_num)) (by norm_num)

private lemma lnTab256_sound_aux (hchk : checkLnTab256 = true) {j : ℕ} (hj : j < 256) :
    Real.log (1 + (j : ℝ) / 256) ≤ (lnTab256 j : ℝ) / 1000000 := by
  unfold checkLnTab256 at hchk
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  have hrow := hchk j hj
  set a : ℕ := j
  set b : ℕ := 512 + j
  have hba : a < b := by omega
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc_pos : (0 : ℝ) < (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
    have : (a : ℝ) < b := by exact_mod_cast hba
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  have hy_eq : 1 + (j : ℝ) / 256 = (1 + (a : ℝ) / b) / (1 - (a : ℝ) / b) := by
    have hb_eq : (b : ℝ) = 512 + (a : ℝ) := by dsimp only [a, b]; push_cast; ring
    have ha_eq : (a : ℝ) = (j : ℝ) := rfl
    have hbm : (b : ℝ) - a ≠ 0 := by linarith
    field_simp [ne_of_gt hb_pos, hbm]; rw [hb_eq, ha_eq]; ring
  rw [hy_eq]
  have hy_le := log_one_add_div_one_sub_le (y := (a : ℝ) / b) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos))
    ((div_lt_one hb_pos).mpr (by exact_mod_cast hba))
  have hrow_r : (1000000 : ℝ) * (2 * (
      45045 * (a : ℝ) * (b : ℝ) ^ 11 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
      15015 * (a : ℝ) ^ 3 * (b : ℝ) ^ 9 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       9009 * (a : ℝ) ^ 5 * (b : ℝ) ^ 7 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       6435 * (a : ℝ) ^ 7 * (b : ℝ) ^ 5 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       5005 * (a : ℝ) ^ 9 * (b : ℝ) ^ 3 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       4095 * (a : ℝ) ^ 11 * b * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       3465 * (a : ℝ) ^ 13 * (b : ℝ) ^ 2)) ≤
      ((lnTab256 j).toNat : ℝ) * (45045 * (b : ℝ) ^ 13 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) := by
    have hc_sub : ((b * b - a * a : ℕ) : ℝ) = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.mul_le_mul (le_of_lt hba) (le_of_lt hba))]; push_cast; ring
    have hr : ((1000000 * (2 * (
        45045 * a * (b * b * b * (b * b) * (b * b) * (b * b) * (b * b)) * b * (b * b - a * a) +
        15015 * (a * a * a) * (b * b * b * (b * b) * (b * b) * (b * b)) * b * (b * b - a * a) +
         9009 * (a * a * a * (a * a)) * (b * b * b * (b * b) * (b * b)) * b * (b * b - a * a) +
         6435 * (a * a * a * (a * a) * (a * a)) * (b * b * b * (b * b)) * b * (b * b - a * a) +
         5005 * (a * a * a * (a * a) * (a * a) * (a * a)) * (b * b * b) * b * (b * b - a * a) +
         4095 * (a * a * a * (a * a) * (a * a) * (a * a) * (a * a)) * b * b * (b * b - a * a) +
         3465 * (a * a * a * (a * a) * (a * a) * (a * a) * (a * a) * (a * a)) * (b * b)) : ℕ) : ℝ) ≤
        (((lnTab256 j).toNat * (45045 * (b * b * b * (b * b) * (b * b) * (b * b) * (b * b) * (b * b)) * (b * b - a * a)) : ℕ) : ℝ)) := by
      exact_mod_cast hrow
    push_cast at hr
    rw [hc_sub] at hr
    convert hr using 1 <;> ring
  have htab_nn : 0 ≤ lnTab256 j := by
    by_contra hneg; push Not at hneg
    have htn : (lnTab256 j).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hneg)
    rw [htn, Nat.cast_zero, zero_mul] at hrow_r
    rcases eq_or_lt_of_le (Nat.zero_le a) with ha0 | hapos
    · have hj0 : j = 0 := ha0.symm; rw [hj0] at hneg; revert hneg; decide
    · have : (0 : ℝ) < a := by exact_mod_cast hapos
      have : (0 : ℝ) < 1000000 * (2 * (
        45045 * (a : ℝ) * (b : ℝ) ^ 11 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
        15015 * (a : ℝ) ^ 3 * (b : ℝ) ^ 9 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
         9009 * (a : ℝ) ^ 5 * (b : ℝ) ^ 7 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
         6435 * (a : ℝ) ^ 7 * (b : ℝ) ^ 5 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
         5005 * (a : ℝ) ^ 9 * (b : ℝ) ^ 3 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
         4095 * (a : ℝ) ^ 11 * b * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
         3465 * (a : ℝ) ^ 13 * (b : ℝ) ^ 2)) := by positivity
      linarith
  have hcast : ((lnTab256 j).toNat : ℝ) = (lnTab256 j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg htab_nn
  rw [hcast] at hrow_r
  refine le_trans hy_le ?_
  have hden_pos : (0 : ℝ) < 1000000 * (45045 * (b : ℝ) ^ 13 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) := by positivity
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
  have halg : 2 * ((a : ℝ) / b + ((a : ℝ) / b) ^ 3 / 3 + ((a : ℝ) / b) ^ 5 / 5 + ((a : ℝ) / b) ^ 7 / 7 +
      ((a : ℝ) / b) ^ 9 / 9 + ((a : ℝ) / b) ^ 11 / 11 + ((a : ℝ) / b) ^ 13 / (13 * (1 - ((a : ℝ) / b) ^ 2))) *
      (45045 * (b : ℝ) ^ 13 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) =
      2 * (45045 * (a : ℝ) * (b : ℝ) ^ 11 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
      15015 * (a : ℝ) ^ 3 * (b : ℝ) ^ 9 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       9009 * (a : ℝ) ^ 5 * (b : ℝ) ^ 7 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       6435 * (a : ℝ) ^ 7 * (b : ℝ) ^ 5 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       5005 * (a : ℝ) ^ 9 * (b : ℝ) ^ 3 * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       4095 * (a : ℝ) ^ 11 * b * b * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
       3465 * (a : ℝ) ^ 13 * (b : ℝ) ^ 2) := by
    field_simp [ne_of_gt hb_pos, ne_of_gt hc_pos, show (1 : ℝ) - ((a : ℝ) / b) ^ 2 ≠ 0 by
      have : (1 : ℝ) - ((a : ℝ) / b) ^ 2 = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / (b : ℝ) ^ 2 := by field_simp [ne_of_gt hb_pos]
      rw [this]; exact ne_of_gt (div_pos hc_pos (sq_pos_of_pos hb_pos))]
    ring
  have hd_pos : 0 < 45045 * (b : ℝ) ^ 13 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by positivity
  nlinarith

private lemma lnTab256_sound {j : ℕ} (hj : j < 256) :
    Real.log (1 + (j : ℝ) / 256) ≤ (lnTab256 j : ℝ) / 1000000 :=
  lnTab256_sound_aux checkLnTab256_ok hj

/-- Core mantissa bound: for any `p ≥ q > 0`, `ln(p/q) ≤ (lnTab256 j + rem_ub) / 10^6`. -/
private lemma log_mantissa_le {p q : ℕ} (hq : 0 < q) (hpq : q ≤ p) :
    let j := min 255 ((256 * (p - q)) / q)
    let rem_num := 256 * p - (256 + j) * q
    let rem_den := (256 + j) * q
    let rem_ub : ℤ := Int.ofNat ((1000000 * rem_num + rem_den - 1) / rem_den)
    Real.log ((p : ℝ) / (q : ℝ)) ≤ ((lnTab256 j + rem_ub : ℤ) : ℝ) / 1000000 := by
  intro j rem_num rem_den rem_ub
  have hj_lt : j < 256 := lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hj_mul : j * q ≤ 256 * (p - q) :=
    le_trans (Nat.mul_le_mul_right q (min_le_right _ _)) (Nat.div_mul_le_self _ q)
  have hge_nat : (256 + j) * q ≤ 256 * p := by
    have h1 : (256 + j) * q = 256 * q + j * q := by ring
    have h2 : 256 * (p - q) + 256 * q = 256 * p := by rw [← Nat.mul_add, Nat.sub_add_cancel hpq]
    linarith [hj_mul, h1, h2]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le hq hpq)
  have hden_pos_n : 0 < rem_den := Nat.mul_pos (Nat.add_pos_left (by norm_num) j) hq
  have hden_pos : (0 : ℝ) < rem_den := by exact_mod_cast hden_pos_n
  have h1j_pos : (0 : ℝ) < 1 + (j : ℝ) / 256 := by positivity
  have hsplit : (p : ℝ) / (q : ℝ) = (1 + (j : ℝ) / 256) * ((256 * (p : ℝ)) / ((256 + (j : ℝ)) * (q : ℝ))) := by
    field_simp [ne_of_gt hq_pos, show (256 : ℝ) + j ≠ 0 by positivity]
  rw [hsplit, Real.log_mul (ne_of_gt h1j_pos) (ne_of_gt (by positivity))]
  have htab := lnTab256_sound hj_lt
  have hrem_log : Real.log ((256 * (p : ℝ)) / ((256 + (j : ℝ)) * (q : ℝ))) ≤ (rem_num : ℝ) / (rem_den : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (256 * (p : ℝ)) / ((256 + (j : ℝ)) * (q : ℝ)))
    have heq : (256 * (p : ℝ)) / ((256 + (j : ℝ)) * (q : ℝ)) - 1 = (rem_num : ℝ) / (rem_den : ℝ) := by
      have hnum_r : (rem_num : ℝ) = 256 * (p : ℝ) - (256 + (j : ℝ)) * (q : ℝ) := by
        dsimp only [rem_num]; rw [Nat.cast_sub hge_nat]; push_cast; ring
      have hden_r : (rem_den : ℝ) = (256 + (j : ℝ)) * (q : ℝ) := by
        dsimp only [rem_den]; push_cast; ring
      rw [hnum_r, hden_r]; field_simp [show (256 : ℝ) + j ≠ 0 by positivity, ne_of_gt hq_pos]
    rwa [heq] at h1
  have hceil : (rem_num : ℝ) / (rem_den : ℝ) ≤ (rem_ub : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 1000000)]
    have hnat : 1000000 * rem_num ≤ ((1000000 * rem_num + rem_den - 1) / rem_den) * rem_den := by
      have hdiv := Nat.div_add_mod (1000000 * rem_num + rem_den - 1) rem_den
      have hmod := Nat.mod_lt (1000000 * rem_num + rem_den - 1) hden_pos_n
      rw [mul_comm] at hdiv; omega
    have hr : ((1000000 * rem_num : ℕ) : ℝ) ≤ (((1000000 * rem_num + rem_den - 1) / rem_den * rem_den : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    dsimp only [rem_ub]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; linarith
  push_cast; linarith

/-- Complete soundness of `logUBInt num den`: for `0 < num, 0 < den` with `den ≤ num * 2^256`,
      `Real.log (num / den) ≤ (logUBInt num den : ℝ) / 1000000`. -/
private lemma logUBInt_sound {num den : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (hlo : den ≤ num * 2 ^ 256) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logUBInt num den : ℝ) / 1000000 := by
  unfold logUBInt
  have hnum_r : (0 : ℝ) < num := by exact_mod_cast hnum
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  split_ifs with hge
  · set e := findExpPos num den
    have hpq : den * 2 ^ e ≤ num := findExpPos_sound hge
    have hq_pos : 0 < den * 2 ^ e := Nat.mul_pos hden (by positivity)
    have hmant := log_mantissa_le hq_pos hpq
    have hsplit : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ e * ((num : ℝ) / ((den * 2 ^ e : ℕ) : ℝ)) := by
      push_cast; field_simp [ne_of_gt hden_r, ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) e)]
    rw [hsplit, Real.log_mul (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) e)) (ne_of_gt (by positivity)),
        Real.log_pow]
    have hln2 := log_two_bounds.2
    have he_le : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (693148 / 1000000) :=
      mul_le_mul_of_nonneg_left hln2 (Nat.cast_nonneg e)
    dsimp only [LN2_HI]; push_cast at hmant ⊢; linarith
  · set k := findExpNeg num den
    have hpq : den ≤ num * 2 ^ k := findExpNeg_sound hlo
    have hmant := log_mantissa_le hden hpq
    have hsplit : (num : ℝ) / (den : ℝ) = ((num * 2 ^ k : ℕ) : ℝ) / (den : ℝ) / ((2 : ℝ) ^ k) := by
      push_cast; field_simp [ne_of_gt hden_r, ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
    rw [hsplit, Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) k)),
        Real.log_pow]
    have hln2 := log_two_bounds.1
    have hk_le : (k : ℝ) * (693147 / 1000000) ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hln2 (Nat.cast_nonneg k)
    dsimp only [LN2_LO]; push_cast at hmant ⊢; linarith

/-! ### Part 4: Moment Inequality Helpers (`b3`, `b4`, `P3` Lower/Upper Bounds) -/

/-- `U₄ ≥ 3 U₂ - 2 S` on `[0, 1]^k` (`u_j^4 - 3 u_j^2 + 2 u_j = u_j (1 - u_j)^2 (2 + u_j) ≥ 0`). -/
private lemma u4_ge_three_u2_sub_two_s {k : ℕ} {u : Fin k → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    3 * (∑ j : Fin k, (u j) ^ 2) - 2 * (∑ j : Fin k, u j) ≤ ∑ j : Fin k, (u j) ^ 4 := by
  have hpt : ∀ j : Fin k, 3 * (u j) ^ 2 - 2 * u j ≤ (u j) ^ 4 := fun j => by
    have h1 := hu0 j; have h2 := hu1 j
    have : (u j) ^ 4 - 3 * (u j) ^ 2 + 2 * u j = u j * (1 - u j) ^ 2 * (2 + u j) := by ring
    nlinarith [sq_nonneg (1 - u j)]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum

/-- Zero-wrapping algebraic corner lower bound `b4` for `U₄` when `Y₂ = k - 2S + U₂ ≤ 1`:
    uses `(t (2 - t))^2 = 4 t^2 - 4 t^3 + t^4` (increasing on `[0, 1]`, zero calculus!). -/
private lemma u4_ge_shifted_corner {k : ℕ} {u : Fin k → ℝ}
    (_hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    {sh ul rHi : ℝ}
    (hS : ∑ j : Fin k, u j ≤ sh) (hU2 : ul ≤ ∑ j : Fin k, (u j) ^ 2)
    (hy2_le1 : (k : ℝ) - 2 * (∑ j : Fin k, u j) + (∑ j : Fin k, (u j) ^ 2) ≤ 1)
    (hr_sq : max 0 ((k : ℝ) - 2 * sh + ul) ≤ rHi ^ 2) (hr0 : 0 ≤ rHi) :
    3 * (k : ℝ) - 8 * sh + 6 * ul - 4 * (max 0 ((k : ℝ) - 2 * sh + ul)) * rHi +
      (max 0 ((k : ℝ) - 2 * sh + ul)) ^ 2 ≤ ∑ j : Fin k, (u j) ^ 4 := by
  set S := ∑ j : Fin k, u j
  set U2 := ∑ j : Fin k, (u j) ^ 2
  set Y2 := ∑ j : Fin k, (1 - u j) ^ 2
  have hY2_eq : Y2 = (k : ℝ) - 2 * S + U2 := by
    have h1 : ∀ j : Fin k, (1 - u j) ^ 2 = 1 - 2 * u j + (u j) ^ 2 := fun _ => by ring
    simp only [Y2, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; rfl
  have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY2_le1 : Y2 ≤ 1 := hY2_eq ▸ hy2_le1
  set t := Real.sqrt Y2
  have ht0 : 0 ≤ t := Real.sqrt_nonneg Y2
  have ht1 : t ≤ 1 := by rw [Real.sqrt_le_one]; exact hY2_le1
  have ht2 : t ^ 2 = Y2 := Real.sq_sqrt hY2_nn
  -- Pointwise: `u_j^4 = 1 - 4 y_j + 6 y_j^2 - y_j^2 (4 y_j - y_j^2)` with `0 ≤ y_j ≤ t ≤ 1`
  have hU4_ge_f : 3 * (k : ℝ) - 8 * S + 6 * U2 - 4 * t ^ 3 + t ^ 4 ≤ ∑ j : Fin k, (u j) ^ 4 := by
    have hpt : ∀ j : Fin k, (1 - u j) ^ 2 * (4 * (1 - u j) - (1 - u j) ^ 2) ≤ (1 - u j) ^ 2 * (4 * t - t ^ 2) := fun j => by
      have hyj0 : 0 ≤ 1 - u j := sub_nonneg.mpr (hu1 j)
      have hyj_sq : (1 - u j) ^ 2 ≤ Y2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (1 - u i)) (Finset.mem_univ j)
      have hyj_le_t : 1 - u j ≤ t := by
        rw [← Real.sqrt_sq hyj0]; exact Real.sqrt_le_sqrt hyj_sq
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [hyj0, hyj_le_t, ht1]
    have hsum_rem : ∑ j : Fin k, (1 - u j) ^ 2 * (4 * (1 - u j) - (1 - u j) ^ 2) ≤ Y2 * (4 * t - t ^ 2) := by
      calc _ ≤ ∑ j : Fin k, (1 - u j) ^ 2 * (4 * t - t ^ 2) := Finset.sum_le_sum fun j _ => hpt j
        _ = Y2 * (4 * t - t ^ 2) := (Finset.sum_mul _ _ _).symm
    have hexp : ∑ j : Fin k, (u j) ^ 4 = (k : ℝ) - 4 * ((k : ℝ) - S) + 6 * Y2 -
        ∑ j : Fin k, (1 - u j) ^ 2 * (4 * (1 - u j) - (1 - u j) ^ 2) := by
      have h1 : ∀ j : Fin k, (u j) ^ 4 = 1 - 4 * (1 - u j) + 6 * (1 - u j) ^ 2 -
          (1 - u j) ^ 2 * (4 * (1 - u j) - (1 - u j) ^ 2) := fun _ => by ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rfl
    rw [hexp, hY2_eq]
    have hprod_eq : Y2 * (4 * t - t ^ 2) = 4 * t ^ 3 - t ^ 4 := by rw [← ht2]; ring
    linarith
  -- Pure algebraic monotonicity using `(t (2 - t))^2 = 4 t^2 - 4 t^3 + t^4`!
  set y0 := max 0 ((k : ℝ) - 2 * sh + ul)
  have hy0_nn : 0 ≤ y0 := le_max_left _ _
  have hy0_le : y0 ≤ Y2 := max_le hY2_nn (by rw [hY2_eq]; linarith)
  set t0 := Real.sqrt y0
  have ht0_nn : 0 ≤ t0 := Real.sqrt_nonneg y0
  have ht0_le_t : t0 ≤ t := Real.sqrt_le_sqrt hy0_le
  have ht0_sq : t0 ^ 2 = y0 := Real.sq_sqrt hy0_nn
  have ht0_le_r : t0 ≤ rHi := by rw [← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hr_sq
  have hgap : 4 * (t ^ 2 - t0 ^ 2) ≤ 8 * (sh - S) + 6 * (U2 - ul) := by
    rw [ht2, ht0_sq, hY2_eq]
    have hy0_ge : (k : ℝ) - 2 * sh + ul ≤ y0 := le_max_right _ _
    linarith
  have hsq_mono : 4 * t0 ^ 2 - 4 * t0 ^ 3 + t0 ^ 4 ≤ 4 * t ^ 2 - 4 * t ^ 3 + t ^ 4 := by
    have hdiff : (4 * t ^ 2 - 4 * t ^ 3 + t ^ 4) - (4 * t0 ^ 2 - 4 * t0 ^ 3 + t0 ^ 4) =
        (t - t0) * (2 - t - t0) * (t * (2 - t) + t0 * (2 - t0)) := by ring
    have h1 : 0 ≤ t - t0 := sub_nonneg.mpr ht0_le_t
    have h2 : 0 ≤ 2 - t - t0 := by linarith
    have h3 : 0 ≤ t * (2 - t) + t0 * (2 - t0) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg h1 h2) h3]
  have hr_term : 4 * t0 ^ 3 ≤ 4 * y0 * rHi := by
    rw [← ht0_sq]; nlinarith [sq_nonneg t0]
  have hy0_sq : y0 ^ 2 = t0 ^ 4 := by rw [← ht0_sq]; ring
  linarith

/-- Lower bound for `15 U₂³ - 30 U₂ U₄ + 16 U₆` via Cauchy–Schwarz `U₄² ≤ U₂ U₆`. -/
private lemma p3_poly_lower_bound {U2 U4 U6 ul uh gap : ℝ}
    (hul0 : 0 < ul) (hU2l : ul ≤ U2) (hU2h : U2 ≤ uh) (huh_pos : 0 < uh)
    (hcs : U4 ^ 2 ≤ U2 * U6) (hgap0 : 0 ≤ gap) (hgap : gap ≤ |15 * U2 ^ 2 - 16 * U4|) :
    (15 * ul ^ 3 * uh + gap ^ 2) / (16 * uh) ≤ 15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6 := by
  have hU2pos : 0 < U2 := lt_of_lt_of_le hul0 hU2l
  have h16 : 15 * U2 ^ 4 + (15 * U2 ^ 2 - 16 * U4) ^ 2 ≤ 16 * U2 * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) := by
    nlinarith
  have hgap_sq : gap ^ 2 ≤ (15 * U2 ^ 2 - 16 * U4) ^ 2 := by
    rw [← sq_abs (15 * U2 ^ 2 - 16 * U4)]
    exact pow_le_pow_left₀ hgap0 hgap 2
  have hul3 : ul ^ 3 ≤ U2 ^ 3 := pow_le_pow_left₀ (le_of_lt hul0) hU2l 3
  rw [div_le_iff₀ (by positivity)]
  have h1 : 15 * ul ^ 3 * uh ≤ 15 * U2 ^ 3 * uh := by nlinarith
  have h2 : 15 * U2 ^ 3 * U2 + gap ^ 2 ≤ 16 * U2 * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) := by
    have : U2 ^ 4 = U2 ^ 3 * U2 := by ring
    linarith
  have h3 : 15 * U2 ^ 3 + gap ^ 2 / U2 ≤ 16 * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) := by
    have hdiv := (div_le_iff₀ hU2pos).mpr (by linarith : 15 * U2 ^ 3 * U2 + gap ^ 2 ≤ (16 * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6)) * U2)
    have hsplit : (15 * U2 ^ 3 * U2 + gap ^ 2) / U2 = 15 * U2 ^ 3 + gap ^ 2 / U2 := by
      field_simp [ne_of_gt hU2pos]
    rwa [hsplit] at hdiv
  have h4 : gap ^ 2 / uh ≤ gap ^ 2 / U2 :=
    div_le_div_of_nonneg_left (sq_nonneg gap) hU2pos hU2h
  have h5 : 15 * ul ^ 3 + gap ^ 2 / uh ≤ 16 * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) := by
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (le_of_lt huh_pos)
  have hmul_lhs : (15 * ul ^ 3 + gap ^ 2 / uh) * uh = 15 * ul ^ 3 * uh + gap ^ 2 := by
    field_simp [ne_of_gt huh_pos]
  rw [hmul_lhs] at h6
  linarith

/-! ### Part 5: Soundness of `checkBox3` and `checkTree3` -/

private lemma max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma min_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma divFloor_le_div {a b : ℤ} (hb : 0 < b) :
    ((divFloor a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r]
  have h := Int.ediv_mul_le a (ne_of_gt hb)
  have hr : ((a.ediv b * b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  push_cast at hr; exact hr

private lemma div_le_divCeil {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r]
  have h1 := Int.mul_ediv_add_emod (a + b - 1) b
  have h2 := Int.emod_lt_of_pos (a + b - 1) hb
  have h3 : a ≤ (a + b - 1).ediv b * b := by
    have h1' : (a + b - 1).ediv b * b + (a + b - 1).emod b = a + b - 1 := by rw [mul_comm]; exact h1
    have h2' : (a + b - 1).emod b < b := h2
    linarith only [h1', h2']
  have hr : (a : ℝ) ≤ (((a + b - 1).ediv b * b : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at hr; exact hr

private lemma corner_prod_le {x y xl xh yl yh : ℝ}
    (hx1 : xl ≤ x) (hx2 : x ≤ xh) (hy1 : yl ≤ y) (hy2 : y ≤ yh) :
    x * y ≤ max (max (xl * yl) (xl * yh)) (max (xh * yl) (xh * yh)) := by
  have h1 : x * y ≤ max (xl * y) (xh * y) := by
    rcases le_total 0 y with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 hy) (le_max_left _ _)
  have h2 : xl * y ≤ max (xl * yl) (xl * yh) := by
    rcases le_total 0 xl with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)
  have h3 : xh * y ≤ max (xh * yl) (xh * yh) := by
    rcases le_total 0 xh with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)
  exact le_trans h1 (max_le (le_trans h2 (le_max_left _ _)) (le_trans h3 (le_max_right _ _)))

/-- Complete soundness of `checkBox3` for `k = m + 1 ∈ {4, 5, 6, 7}`, `D = 4096`, slab `jSlab ∈ [1, k - 1]`. -/
private lemma checkBox3_sound {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    {jSlab sl sh u2l u2h v2l v2h lamNum lamDen a1Num a2Num a3Num aDen targetLn : ℤ}
    (hj1 : 1 ≤ jSlab) (hjk : jSlab < (m + 1 : ℤ))
    (hsl_ge : jSlab * 4096 ≤ sl) (hsh_le : sh ≤ (jSlab + 1) * 4096) (hslh : sl ≤ sh)
    (hH : IsValidHermite lamNum lamDen a1Num a2Num a3Num aDen)
    (_hlam_le : lamNum ≤ lamDen) (_haden_le : aDen ≤ 100000) (hlamd_le : lamDen ≤ 10000)
    (hchk : checkBox3 (m + 1 : ℤ) jSlab 4096 sl sh u2l u2h v2l v2h lamNum lamDen a1Num a2Num a3Num aDen targetLn = true)
    {u v : Fin (m + 1) → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS_eq : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j)
    (hUV : ∑ j : Fin (m + 1), (u j) ^ 2 ≤ ∑ j : Fin (m + 1), (v j) ^ 2)
    (hSl : (sl : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), u j) (hSh : ∑ j : Fin (m + 1), u j ≤ (sh : ℝ) / 4096)
    (hU2l : (u2l : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), (u j) ^ 2) (hU2h : ∑ j : Fin (m + 1), (u j) ^ 2 ≤ (u2h : ℝ) / 4096)
    (hV2l : (v2l : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), (v j) ^ 2) (hV2h : ∑ j : Fin (m + 1), (v j) ^ 2 ≤ (v2h : ℝ) / 4096) :
    phiNormProd u v ≤ Real.exp ((targetLn : ℝ) / 1000000) := by
  rcases eq_or_lt_of_le (phiNormProd_nonneg hu0 hv0 hS_eq) with hPhi0 | hPhi_pos
  · rw [← hPhi0]; exact le_of_lt (Real.exp_pos _)
  set S := ∑ j : Fin (m + 1), u j
  set U2 := ∑ j : Fin (m + 1), (u j) ^ 2
  set U4 := ∑ j : Fin (m + 1), (u j) ^ 4
  set U6 := ∑ j : Fin (m + 1), (u j) ^ 6
  set V2 := ∑ j : Fin (m + 1), (v j) ^ 2
  set V4 := ∑ j : Fin (m + 1), (v j) ^ 4
  set V6 := ∑ j : Fin (m + 1), (v j) ^ 6
  set k : ℤ := (m + 1 : ℤ)
  set D : ℤ := 4096
  have hD_eq : (D : ℝ) = 4096 := by norm_num [D]
  rw [← hD_eq] at hSl hSh hU2l hU2h hV2l hV2h
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
  have hsl_pos : 0 < sl := by omega
  have hsh_pos : 0 < sh := by omega
  have hrem_nn : 0 ≤ sh - jSlab * D := by omega
  have hrem_le : sh - jSlab * D ≤ D := by omega
  have hS_slab1 : ((jSlab.toNat : ℕ) : ℝ) ≤ S := by
    have hj_eq : ((jSlab.toNat : ℕ) : ℤ) = jSlab := Int.toNat_of_nonneg (by omega)
    have : (jSlab : ℝ) ≤ (sl : ℝ) / 4096 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hsl_ge
    have : ((jSlab.toNat : ℕ) : ℝ) = (jSlab : ℝ) := by exact_mod_cast hj_eq
    linarith
  have hS_slab2 : S ≤ ((jSlab.toNat : ℕ) : ℝ) + 1 := by
    have hj_eq : ((jSlab.toNat : ℕ) : ℤ) = jSlab := Int.toNat_of_nonneg (by omega)
    have : (sh : ℝ) / 4096 ≤ (jSlab : ℝ) + 1 := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : sh ≤ (jSlab + 1) * 4096)
    have : ((jSlab.toNat : ℕ) : ℝ) = (jSlab : ℝ) := by exact_mod_cast hj_eq
    linarith
  have hj_cast : ((jSlab.toNat : ℕ) : ℝ) = (jSlab : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  -- Hypersimplex upper bounds for U2, V2, U4, V4, U6, V6
  have hrem_le_r : S - (jSlab : ℝ) ≤ ((sh - jSlab * D : ℤ) : ℝ) / (D : ℝ) := by
    push_cast; rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hD_pos)]; linarith
  have hrem_nn_r : 0 ≤ S - (jSlab : ℝ) := by linarith
  have hg2_u : U2 ≤ (jSlab : ℝ) + (((sh - jSlab * D : ℤ) : ℝ) / (D : ℝ)) ^ 2 := by
    have h1 := hypersimplex_pow_sum_le (p := 2) (by omega) hu0 hu1
    rw [gHypP_slab_eq (by omega) hS_slab1 hS_slab2, hj_cast] at h1
    exact le_trans h1 (add_le_add le_rfl (pow_le_pow_left₀ hrem_nn_r hrem_le_r 2))
  have hg2_v : V2 ≤ (jSlab : ℝ) + (((sh - jSlab * D : ℤ) : ℝ) / (D : ℝ)) ^ 2 := by
    have h1 := hypersimplex_pow_sum_le (p := 2) (by omega) hv0 hv1
    rw [← hS_eq, gHypP_slab_eq (by omega) hS_slab1 hS_slab2, hj_cast] at h1
    exact le_trans h1 (add_le_add le_rfl (pow_le_pow_left₀ hrem_nn_r hrem_le_r 2))
  have hcs_u : (sl : ℝ) ^ 2 / ((k : ℝ) * (D : ℝ) ^ 2) ≤ U2 := by
    have h1 : S ^ 2 ≤ (k : ℝ) * U2 := by
      have hc := cauchy_s_sq_le_k_u2 u
      have hk_eq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by dsimp only [k]; push_cast; ring
      rwa [hk_eq] at hc
    have h2 : (sl : ℝ) ^ 2 / (D : ℝ) ^ 2 ≤ S ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hSl 2
    have hmul := mul_le_mul_of_nonneg_right (le_trans h2 h1) (sq_nonneg (D : ℝ))
    have heq : (sl : ℝ) ^ 2 / (D : ℝ) ^ 2 * (D : ℝ) ^ 2 = (sl : ℝ) ^ 2 := by field_simp [ne_of_gt hD_pos]
    rw [div_le_iff₀ (by positivity)]
    rw [heq] at hmul
    exact le_trans hmul (le_of_eq (by ring))
  have hcs_v : (sl : ℝ) ^ 2 / ((k : ℝ) * (D : ℝ) ^ 2) ≤ V2 := by
    have h1 : S ^ 2 ≤ (k : ℝ) * V2 := by
      have hc := cauchy_s_sq_le_k_u2 v
      rw [← hS_eq] at hc
      have hk_eq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by dsimp only [k]; push_cast; ring
      rwa [hk_eq] at hc
    have h2 : (sl : ℝ) ^ 2 / (D : ℝ) ^ 2 ≤ S ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hSl 2
    have hmul := mul_le_mul_of_nonneg_right (le_trans h2 h1) (sq_nonneg (D : ℝ))
    have heq : (sl : ℝ) ^ 2 / (D : ℝ) ^ 2 * (D : ℝ) ^ 2 = (sl : ℝ) ^ 2 := by field_simp [ne_of_gt hD_pos]
    rw [div_le_iff₀ (by positivity)]
    rw [heq] at hmul
    exact le_trans hmul (le_of_eq (by ring))
  -- Early-exit guards (kept separate so `hchk` stays folded until the final comparison!)
  have hn1 : ¬ (u2l > v2h) := by
    intro h; have : (v2h : ℝ) < (u2l : ℝ) := by exact_mod_cast h
    have hle : (u2l : ℝ) / (D : ℝ) ≤ (v2h : ℝ) / (D : ℝ) := le_trans hU2l (le_trans hUV hV2h)
    rw [div_le_div_iff_of_pos_right hD_pos] at hle; linarith
  have hn2 : ¬ (u2h * k * D < sl * sl ∨ v2h * k * D < sl * sl) := by
    rintro (h | h)
    · have hr : (u2h : ℝ) * (k : ℝ) * (D : ℝ) < (sl : ℝ) ^ 2 := by
        have : ((u2h * k * D : ℤ) : ℝ) < ((sl * sl : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
      have h1 : (sl : ℝ) ^ 2 ≤ U2 * ((k : ℝ) * (D : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp hcs_u
      have h2 : U2 * ((k : ℝ) * (D : ℝ) ^ 2) ≤ (u2h : ℝ) * (k : ℝ) * (D : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hU2h (by positivity : 0 ≤ (k : ℝ) * (D : ℝ) ^ 2)
        have heq : ((u2h : ℝ) / (D : ℝ)) * ((k : ℝ) * (D : ℝ) ^ 2) = (u2h : ℝ) * (k : ℝ) * (D : ℝ) := by field_simp [ne_of_gt hD_pos]
        rwa [heq] at hm
      linarith only [hr, h1, h2]
    · have hr : (v2h : ℝ) * (k : ℝ) * (D : ℝ) < (sl : ℝ) ^ 2 := by
        have : ((v2h * k * D : ℤ) : ℝ) < ((sl * sl : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
      have h1 : (sl : ℝ) ^ 2 ≤ V2 * ((k : ℝ) * (D : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp hcs_v
      have h2 : V2 * ((k : ℝ) * (D : ℝ) ^ 2) ≤ (v2h : ℝ) * (k : ℝ) * (D : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hV2h (by positivity : 0 ≤ (k : ℝ) * (D : ℝ) ^ 2)
        have heq : ((v2h : ℝ) / (D : ℝ)) * ((k : ℝ) * (D : ℝ) ^ 2) = (v2h : ℝ) * (k : ℝ) * (D : ℝ) := by field_simp [ne_of_gt hD_pos]
        rwa [heq] at hm
      linarith only [hr, h1, h2]
  set remS : ℤ := sh - jSlab * D
  set g2HiD2 : ℤ := jSlab * D * D + remS * remS
  have hg2_D2_u : U2 * (D : ℝ) ^ 2 ≤ (g2HiD2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hg2_u (sq_nonneg (D : ℝ))
    have heq : ((jSlab : ℝ) + (((sh - jSlab * D : ℤ) : ℝ) / (D : ℝ)) ^ 2) * (D : ℝ) ^ 2 = (g2HiD2 : ℝ) := by
      dsimp only [g2HiD2, remS]; push_cast; field_simp [ne_of_gt hD_pos]
    rwa [heq] at h
  have hg2_D2_v : V2 * (D : ℝ) ^ 2 ≤ (g2HiD2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hg2_v (sq_nonneg (D : ℝ))
    have heq : ((jSlab : ℝ) + (((sh - jSlab * D : ℤ) : ℝ) / (D : ℝ)) ^ 2) * (D : ℝ) ^ 2 = (g2HiD2 : ℝ) := by
      dsimp only [g2HiD2, remS]; push_cast; field_simp [ne_of_gt hD_pos]
    rwa [heq] at h
  have hn3 : (decide (u2l * D > g2HiD2) || decide (v2l * D > g2HiD2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> intro h
    · have hr : (g2HiD2 : ℝ) < (u2l : ℝ) * (D : ℝ) := by exact_mod_cast h
      have h1 : (u2l : ℝ) * (D : ℝ) ≤ U2 * (D : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hU2l (sq_nonneg (D : ℝ))
        have heq : ((u2l : ℝ) / (D : ℝ)) * (D : ℝ) ^ 2 = (u2l : ℝ) * (D : ℝ) := by field_simp [ne_of_gt hD_pos]
        rwa [heq] at hm
      linarith only [hr, h1, hg2_D2_u]
    · have hr : (g2HiD2 : ℝ) < (v2l : ℝ) * (D : ℝ) := by exact_mod_cast h
      have h1 : (v2l : ℝ) * (D : ℝ) ≤ V2 * (D : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hV2l (sq_nonneg (D : ℝ))
        have heq : ((v2l : ℝ) / (D : ℝ)) * (D : ℝ) ^ 2 = (v2l : ℝ) * (D : ℝ) := by field_simp [ne_of_gt hD_pos]
        rwa [heq] at hm
      linarith only [hr, h1, hg2_D2_v]
  -- Tightened box coordinates `(ul, uh, vl, vh)`:
  set uMin : ℤ := divFloor (sl * sl) (k * D)
  set uMax : ℤ := divCeil g2HiD2 D
  set ul : ℤ := max u2l uMin
  set vl : ℤ := max (max v2l uMin) ul
  set uh : ℤ := min (min u2h uMax) v2h
  set vh : ℤ := min v2h uMax
  have huMin_le : (uMin : ℝ) / (D : ℝ) ≤ (sl : ℝ) ^ 2 / ((k : ℝ) * (D : ℝ) ^ 2) := by
    have h := divFloor_le_div (a := sl * sl) (b := k * D) (by positivity)
    push_cast at h
    have := div_le_div_of_nonneg_right h (le_of_lt hD_pos)
    convert this using 1; ring
  have huMax_ge : (g2HiD2 : ℝ) / (D : ℝ) ^ 2 ≤ (uMax : ℝ) / (D : ℝ) := by
    have h := div_le_divCeil (a := g2HiD2) (b := D) (by omega)
    have := div_le_div_of_nonneg_right h (le_of_lt hD_pos)
    convert this using 1; ring
  have hU2_ul : (ul : ℝ) / (D : ℝ) ≤ U2 := by
    dsimp only [ul]; push_cast
    rcases le_total u2l uMin with h | h
    · rw [max_eq_right (by exact_mod_cast h : (u2l : ℝ) ≤ uMin)]; linarith
    · rw [max_eq_left (by exact_mod_cast h : (uMin : ℝ) ≤ u2l)]; exact hU2l
  have hU2_uh : U2 ≤ (uh : ℝ) / (D : ℝ) := by
    dsimp only [uh]; push_cast
    have h1 : U2 ≤ (uMax : ℝ) / (D : ℝ) := by
      have : U2 ≤ (g2HiD2 : ℝ) / (D : ℝ) ^ 2 := (le_div_iff₀ (sq_pos_of_pos hD_pos)).mpr hg2_D2_u
      linarith
    have h2 : U2 ≤ (v2h : ℝ) / (D : ℝ) := le_trans hUV hV2h
    rw [le_div_iff₀ hD_pos] at hU2h h1 h2 ⊢
    exact le_min (le_min hU2h h1) h2
  have hV2_vl : (vl : ℝ) / (D : ℝ) ≤ V2 := by
    dsimp only [vl]; push_cast
    rw [div_le_iff₀ hD_pos] at hV2l hU2_ul ⊢
    have h1 : (uMin : ℝ) ≤ V2 * (D : ℝ) := by
      have := le_trans huMin_le hcs_v; rwa [div_le_iff₀ hD_pos] at this
    exact max_le (max_le hV2l h1) (le_trans hU2_ul (mul_le_mul_of_nonneg_right hUV (le_of_lt hD_pos)))
  have hV2_vh : V2 ≤ (vh : ℝ) / (D : ℝ) := by
    dsimp only [vh]; push_cast
    have h1 : V2 ≤ (uMax : ℝ) / (D : ℝ) := by
      have : V2 ≤ (g2HiD2 : ℝ) / (D : ℝ) ^ 2 := (le_div_iff₀ (sq_pos_of_pos hD_pos)).mpr hg2_D2_v
      linarith
    rw [le_div_iff₀ hD_pos] at hV2h h1 ⊢
    exact le_min hV2h h1
  have hul_le_uh : ul ≤ uh := by
    have h := le_trans hU2_ul hU2_uh
    rw [div_le_div_iff_of_pos_right hD_pos] at h
    exact_mod_cast h
  have hvl_le_vh : vl ≤ vh := by
    have h := le_trans hV2_vl hV2_vh
    rw [div_le_div_iff_of_pos_right hD_pos] at h
    exact_mod_cast h
  have hn4 : (decide (ul > uh) || decide (vl > vh)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hul_pos : 0 < ul := by
    have h1 : 1 ≤ uMin := by
      dsimp only [uMin, divFloor]
      have : k * D ≤ sl * sl := by
        have hkm : k ≤ 7 := by omega
        have hsd : D ≤ sl := by omega
        nlinarith
      exact Int.le_ediv_of_mul_le (by omega) (by linarith)
    omega
  have huh_pos : 0 < uh := by omega
  have hvl_pos : 0 < vl := by omega
  have hvh_pos : 0 < vh := by omega
  -- Invoke `parseval6_log_master`!
  obtain ⟨hSpos, hU2lt, hV2lt, hWun_pos, hP1_nn, hP2_nn, hP3_nn, hQ1_nn, hQ2_nn, hQ3_nn, hM3_nn, hlog_master⟩ :=
    parseval6_log_master hm1 hu0 hv0 hS_eq hPhi_pos hH
  set Nz : ℤ := ((2 ^ (k.toNat - 1) : ℕ) : ℤ)
  have hNz_eq : (Nz : ℝ) = (2 : ℝ) ^ m := by
    have hk_nat : k.toNat - 1 = m := by dsimp only [k]; omega
    dsimp only [Nz]; rw [hk_nat]; push_cast; rfl
  set Nm1z : ℤ := Nz - 1
  set Qz : ℤ := Nm1z * Nm1z
  have hNm1z_eq : (Nm1z : ℝ) = (2 : ℝ) ^ m - 1 := by dsimp only [Nm1z]; push_cast; rw [hNz_eq]
  have hQz_eq : (Qz : ℝ) = ((2 : ℝ) ^ m - 1) ^ 2 := by dsimp only [Qz]; push_cast; rw [hNm1z_eq]; ring
  have hNm1z_pos : 0 < Nm1z := by
    have : (2 : ℤ) ≤ Nz := by
      have : (2 : ℝ) ≤ (Nz : ℝ) := by rw [hNz_eq]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm1)
      exact_mod_cast this
    omega
  set rcUNum : ℤ := Nz * (sh * sh - ul * D)
  set rcVNum : ℤ := Nz * (sh * sh - vl * D)
  have hrcU_ge : (2 : ℝ) ^ m * (S ^ 2 - U2) / ((2 : ℝ) ^ m - 1) ≤ (rcUNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) := by
    have hnum : S ^ 2 - U2 ≤ ((sh * sh - ul * D : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      push_cast
      have hS2 : S ^ 2 ≤ ((sh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hSpos) hSh 2
      have hsplit : ((sh : ℝ) * (sh : ℝ) - (ul : ℝ) * (D : ℝ)) / (D : ℝ) ^ 2 =
          ((sh : ℝ) / (D : ℝ)) ^ 2 - (ul : ℝ) / (D : ℝ) := by field_simp [ne_of_gt hD_pos]
      rw [hsplit]; linarith
    dsimp only [rcUNum]; push_cast; rw [hNz_eq, hNm1z_eq]
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hNm1r)
    refine le_trans hdiv (le_of_eq ?_); push_cast; field_simp [ne_of_gt hD_pos, ne_of_gt hNm1r]
  have hrcV_ge : (2 : ℝ) ^ m * (S ^ 2 - V2) / ((2 : ℝ) ^ m - 1) ≤ (rcVNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) := by
    have hnum : S ^ 2 - V2 ≤ ((sh * sh - vl * D : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      push_cast
      have hS2 : S ^ 2 ≤ ((sh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hSpos) hSh 2
      have hsplit : ((sh : ℝ) * (sh : ℝ) - (vl : ℝ) * (D : ℝ)) / (D : ℝ) ^ 2 =
          ((sh : ℝ) / (D : ℝ)) ^ 2 - (vl : ℝ) / (D : ℝ) := by field_simp [ne_of_gt hD_pos]
      rw [hsplit]; linarith
    dsimp only [rcVNum]; push_cast; rw [hNz_eq, hNm1z_eq]
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hNm1r)
    refine le_trans hdiv (le_of_eq ?_); push_cast; field_simp [ne_of_gt hD_pos, ne_of_gt hNm1r]
  have hrcU_pos_z : 0 < rcUNum := by
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hpos : (0 : ℝ) < (rcUNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos (by positivity) (sub_pos.mpr hU2lt)) hNm1r) hrcU_ge
    have hden : (0 : ℝ) < ((Nm1z * (D * D) : ℤ) : ℝ) := by exact_mod_cast (mul_pos hNm1z_pos (by positivity : (0 : ℤ) < D * D))
    have : (0 : ℝ) < (rcUNum : ℝ) := (div_pos_iff_of_pos_right hden).mp hpos
    exact_mod_cast this
  have hrcV_pos_z : 0 < rcVNum := by
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hpos : (0 : ℝ) < (rcVNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos (by positivity) (sub_pos.mpr hV2lt)) hNm1r) hrcV_ge
    have hden : (0 : ℝ) < ((Nm1z * (D * D) : ℤ) : ℝ) := by exact_mod_cast (mul_pos hNm1z_pos (by positivity : (0 : ℤ) < D * D))
    have : (0 : ℝ) < (rcVNum : ℝ) := (div_pos_iff_of_pos_right hden).mp hpos
    exact_mod_cast this
  have hn5 : (decide (rcUNum ≤ 0) || decide (rcVNum ≤ 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  -- 4th- and 6th-moment hypersimplex bounds `g4HiD`, `g6HiD`
  set g4HiD : ℤ := jSlab * D + divCeil (remS * remS * remS * remS) (D * D * D)
  set g6HiD : ℤ := jSlab * D + divCeil (remS * remS * remS * remS * remS * remS) (D * D * D * D * D)
  have hg4_le : ∀ w : Fin (m + 1) → ℝ, (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) → (∑ j, w j = S) →
      ∑ j, (w j) ^ 4 ≤ (g4HiD : ℝ) / (D : ℝ) := fun w hw0 hw1 hwS => by
    have h1 := hypersimplex_pow_sum_le (p := 4) (by omega) hw0 hw1
    rw [hwS, gHypP_slab_eq (by omega) hS_slab1 hS_slab2, hj_cast] at h1
    have h2 : (S - (jSlab : ℝ)) ^ 4 ≤ ((remS : ℝ) / (D : ℝ)) ^ 4 := pow_le_pow_left₀ hrem_nn_r hrem_le_r 4
    have h3 := div_le_divCeil (a := remS * remS * remS * remS) (b := D * D * D) (by positivity)
    dsimp only [g4HiD]; push_cast at h3 ⊢
    have h4 : ((remS : ℝ) / (D : ℝ)) ^ 4 = ((remS : ℝ) * remS * remS * remS / ((D : ℝ) * D * D)) / (D : ℝ) := by ring
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hD_pos)]
    have h5 := div_le_div_of_nonneg_right h3 (le_of_lt hD_pos)
    linarith
  have hg6_le : ∀ w : Fin (m + 1) → ℝ, (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) → (∑ j, w j = S) →
      ∑ j, (w j) ^ 6 ≤ (g6HiD : ℝ) / (D : ℝ) := fun w hw0 hw1 hwS => by
    have h1 := hypersimplex_pow_sum_le (p := 6) (by omega) hw0 hw1
    rw [hwS, gHypP_slab_eq (by omega) hS_slab1 hS_slab2, hj_cast] at h1
    have h2 : (S - (jSlab : ℝ)) ^ 6 ≤ ((remS : ℝ) / (D : ℝ)) ^ 6 := pow_le_pow_left₀ hrem_nn_r hrem_le_r 6
    have h3 := div_le_divCeil (a := remS * remS * remS * remS * remS * remS) (b := D * D * D * D * D) (by positivity)
    dsimp only [g6HiD]; push_cast at h3 ⊢
    have h4 : ((remS : ℝ) / (D : ℝ)) ^ 6 = ((remS : ℝ) * remS * remS * remS * remS * remS / ((D : ℝ) * D * D * D * D)) / (D : ℝ) := by ring
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hD_pos)]
    have h5 := div_le_div_of_nonneg_right h3 (le_of_lt hD_pos)
    linarith
  -- Soundness of `u4Bounds` helper for any vector `w` with sum `S` and `W2 ∈ [wl/D, wh/D]`:
  have hu4_sound : ∀ (w : Fin (m + 1) → ℝ) (wl wh : ℤ),
      (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) → (∑ j, w j = S) →
      (0 < wl) → ((wl : ℝ) / (D : ℝ) ≤ ∑ j, (w j) ^ 2) → (∑ j, (w j) ^ 2 ≤ (wh : ℝ) / (D : ℝ)) →
      let b1 := divFloor (wl * wl) k
      let b2 := divFloor (wl * wl * wl * D) (sh * sh)
      let b3 := 3 * wl * D - 2 * sh * D
      let y2Hi := k * D - 2 * sl + wh
      let y2Corner := max 0 (k * D - 2 * sh + wl)
      let b4 :=
        if y2Hi ≤ D && y2Corner ≤ D then
          let rHi : ℤ := (isqrtCeil12 (y2Corner * D).toNat : ℤ)
          3 * k * D * D - 8 * sh * D + 6 * wl * D - 4 * y2Corner * rHi + y2Corner * y2Corner
        else 0
      let x4l := max 0 (max b1 (max b2 (max b3 b4)))
      let x4h := min (wh * D) (g4HiD * D)
      (x4l : ℝ) / (D : ℝ) ^ 2 ≤ ∑ j, (w j) ^ 4 ∧ ∑ j, (w j) ^ 4 ≤ (x4h : ℝ) / (D : ℝ) ^ 2 := by
    intro w wl wh hw0 hw1 hwS hwl_pos hW2l hW2h b1 b2 b3 y2Hi y2Corner b4 x4l x4h
    set W2 := ∑ j, (w j) ^ 2
    set W4 := ∑ j, (w j) ^ 4
    have hW4_nn : 0 ≤ W4 := Finset.sum_nonneg fun j _ => pow_nonneg (hw0 j) 4
    have hb1 : (b1 : ℝ) / (D : ℝ) ^ 2 ≤ W4 := by
      have h1 := cauchy_u2_sq_le_k_u4 w
      have hk_eq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by dsimp only [k]; push_cast; ring
      rw [hk_eq] at h1
      have h2 := divFloor_le_div (a := wl * wl) (b := k) (by omega)
      have h3 : ((wl : ℝ) / (D : ℝ)) ^ 2 ≤ W2 ^ 2 := pow_le_pow_left₀ (by positivity) hW2l 2
      push_cast at h2; rw [div_pow] at h3
      have h4 : (b1 : ℝ) / (D : ℝ) ^ 2 ≤ (wl : ℝ) ^ 2 / ((k : ℝ) * (D : ℝ) ^ 2) := by
        have := div_le_div_of_nonneg_right h2 (sq_nonneg (D : ℝ)); convert this using 1; ring
      have h5 : (wl : ℝ) ^ 2 / ((k : ℝ) * (D : ℝ) ^ 2) ≤ W4 := by
        have h1' : (wl : ℝ) ^ 2 / (D : ℝ) ^ 2 ≤ (k : ℝ) * W4 := le_trans h3 h1
        have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg (D : ℝ))
        have heq : (wl : ℝ) ^ 2 / (D : ℝ) ^ 2 * (D : ℝ) ^ 2 = (wl : ℝ) ^ 2 := by field_simp [ne_of_gt hD_pos]
        rw [div_le_iff₀ (by positivity)]
        rw [heq] at hmul
        linarith only [hmul, show (k : ℝ) * W4 * (D : ℝ) ^ 2 = W4 * ((k : ℝ) * (D : ℝ) ^ 2) by ring]
      exact le_trans h4 h5
    have hb2 : (b2 : ℝ) / (D : ℝ) ^ 2 ≤ W4 := by
      have h1 := holder_u4_ge_u2_cube_div_s_sq hw0
      rw [hwS] at h1
      have h2 := divFloor_le_div (a := wl * wl * wl * D) (b := sh * sh) (by positivity)
      have h3 : ((wl : ℝ) / (D : ℝ)) ^ 3 ≤ W2 ^ 3 := pow_le_pow_left₀ (by positivity) hW2l 3
      have h4 : S ^ 2 ≤ ((sh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hSpos) hSh 2
      push_cast at h2; rw [div_pow] at h3 h4
      have h5 : (b2 : ℝ) / (D : ℝ) ^ 2 ≤ (wl : ℝ) ^ 3 / ((sh : ℝ) ^ 2 * (D : ℝ)) := by
        have := div_le_div_of_nonneg_right h2 (sq_nonneg (D : ℝ))
        refine le_trans this (le_of_eq ?_); field_simp [ne_of_gt hD_pos, show (sh : ℝ) ≠ 0 by positivity]
      have h6 : (wl : ℝ) ^ 3 / ((sh : ℝ) ^ 2 * (D : ℝ)) ≤ W4 := by
        rw [div_le_iff₀ (by positivity)]
        have hw4s : S ^ 2 * W4 ≤ ((sh : ℝ) ^ 2 / (D : ℝ) ^ 2) * W4 := mul_le_mul_of_nonneg_right h4 hW4_nn
        have : (wl : ℝ) ^ 3 / (D : ℝ) ^ 3 ≤ ((sh : ℝ) ^ 2 / (D : ℝ) ^ 2) * W4 := le_trans (le_trans h3 h1) hw4s
        have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg (le_of_lt hD_pos) 3)
        have hlhs : (wl : ℝ) ^ 3 / (D : ℝ) ^ 3 * (D : ℝ) ^ 3 = (wl : ℝ) ^ 3 := by field_simp [ne_of_gt hD_pos]
        have hrhs : ((sh : ℝ) ^ 2 / (D : ℝ) ^ 2) * W4 * (D : ℝ) ^ 3 = W4 * ((sh : ℝ) ^ 2 * (D : ℝ)) := by
          field_simp [ne_of_gt hD_pos]
        rw [hlhs, hrhs] at hmul; exact hmul
      exact le_trans h5 h6
    have hb3 : (b3 : ℝ) / (D : ℝ) ^ 2 ≤ W4 := by
      have h1 := u4_ge_three_u2_sub_two_s hw0 hw1
      rw [hwS] at h1
      have h2 : (b3 : ℝ) / (D : ℝ) ^ 2 = 3 * ((wl : ℝ) / (D : ℝ)) - 2 * ((sh : ℝ) / (D : ℝ)) := by
        dsimp only [b3]; push_cast; field_simp [ne_of_gt hD_pos]
      linarith
    have hb4 : (b4 : ℝ) / (D : ℝ) ^ 2 ≤ W4 := by
      dsimp only [b4]
      split_ifs with hcnd
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
        have hy2_le1 : ((m + 1 : ℕ) : ℝ) - 2 * S + W2 ≤ 1 := by
          have hk_eq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by dsimp only [k]; push_cast; ring
          rw [hk_eq]
          have hhi : (k : ℝ) * (D : ℝ) - 2 * (sl : ℝ) + (wh : ℝ) ≤ (D : ℝ) := by
            have : ((k * D - 2 * sl + wh : ℤ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcnd.1
            push_cast at this; exact this
          have hdiv := div_le_div_of_nonneg_right hhi (le_of_lt hD_pos)
          have h1 : ((k : ℝ) * (D : ℝ) - 2 * (sl : ℝ) + (wh : ℝ)) / (D : ℝ) =
              (k : ℝ) - 2 * ((sl : ℝ) / (D : ℝ)) + (wh : ℝ) / (D : ℝ) := by field_simp [ne_of_gt hD_pos]
          rw [h1, div_self (ne_of_gt hD_pos)] at hdiv
          linarith
        have hyc_nn : 0 ≤ y2Corner := le_max_left _ _
        have hyc_le : y2Corner ≤ D := hcnd.2
        have hn_le : (y2Corner * D).toNat ≤ 4096 * 4096 := by
          have : y2Corner * D ≤ 4096 * 4096 := by dsimp only [D] at hyc_le ⊢; nlinarith
          omega
        have hr_nat := isqrtCeil12_sound hn_le
        set rHi_z : ℤ := (isqrtCeil12 (y2Corner * D).toNat : ℤ)
        have hr_sq : max 0 (((m + 1 : ℕ) : ℝ) - 2 * ((sh : ℝ) / (D : ℝ)) + (wl : ℝ) / (D : ℝ)) ≤
            ((rHi_z : ℝ) / (D : ℝ)) ^ 2 := by
          have h1 : max 0 (((m + 1 : ℕ) : ℝ) - 2 * ((sh : ℝ) / (D : ℝ)) + (wl : ℝ) / (D : ℝ)) =
              (y2Corner : ℝ) / (D : ℝ) := by
            dsimp only [y2Corner, k]; push_cast
            rw [max_div_of_nonneg _ _ (le_of_lt hD_pos), zero_div]
            congr 1; field_simp [ne_of_gt hD_pos]
          rw [h1, div_pow, div_le_div_iff₀ hD_pos (sq_pos_of_pos hD_pos)]
          have hcast_n : ((y2Corner * D).toNat : ℝ) = (y2Corner : ℝ) * (D : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (mul_nonneg hyc_nn (by omega))
          have hr_r : ((y2Corner * D).toNat : ℝ) ≤ ((isqrtCeil12 (y2Corner * D).toNat : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hr_nat
          rw [hcast_n] at hr_r
          have h2 : (rHi_z : ℝ) = ((isqrtCeil12 (y2Corner * D).toNat : ℕ) : ℝ) := by dsimp only [rHi_z]; push_cast; rfl
          rw [h2]
          have hmul := mul_le_mul_of_nonneg_right hr_r (le_of_lt hD_pos)
          linarith [show (y2Corner : ℝ) * (D : ℝ) ^ 2 = (y2Corner : ℝ) * (D : ℝ) * (D : ℝ) by ring]
        have hcor := u4_ge_shifted_corner hw0 hw1 (hwS.symm ▸ hSh) hW2l (hwS.symm ▸ hy2_le1) hr_sq
          (div_nonneg (by dsimp only [rHi_z]; positivity) (le_of_lt hD_pos))
        have h1 : max 0 (((m + 1 : ℕ) : ℝ) - 2 * ((sh : ℝ) / (D : ℝ)) + (wl : ℝ) / (D : ℝ)) =
            (y2Corner : ℝ) / (D : ℝ) := by
          dsimp only [y2Corner, k]; push_cast
          rw [max_div_of_nonneg _ _ (le_of_lt hD_pos), zero_div]
          congr 1; field_simp [ne_of_gt hD_pos]
        rw [h1] at hcor
        have heq_b4 : ((3 * k * D * D - 8 * sh * D + 6 * wl * D - 4 * y2Corner * rHi_z + y2Corner * y2Corner : ℤ) : ℝ) / (D : ℝ) ^ 2 =
            3 * ((m + 1 : ℕ) : ℝ) - 8 * ((sh : ℝ) / (D : ℝ)) + 6 * ((wl : ℝ) / (D : ℝ)) -
            4 * ((y2Corner : ℝ) / (D : ℝ)) * ((rHi_z : ℝ) / (D : ℝ)) + ((y2Corner : ℝ) / (D : ℝ)) ^ 2 := by
          dsimp only [k]; push_cast; field_simp [ne_of_gt hD_pos]
        rw [heq_b4]; exact hcor
      · simp [hW4_nn]
    constructor
    · dsimp only [x4l]; push_cast
      rw [div_le_iff₀ (sq_pos_of_pos hD_pos)] at hb1 hb2 hb3 hb4 ⊢
      exact max_le (by positivity) (max_le hb1 (max_le hb2 (max_le hb3 hb4)))
    · have hu4_u2 : W4 ≤ W2 := (moment_chain_unit hw0 hw1).2.1
      have hu4_wh : W4 ≤ ((wh * D : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
        push_cast; rw [mul_div_assoc, show (D : ℝ) / (D : ℝ) ^ 2 = 1 / (D : ℝ) by field_simp [ne_of_gt hD_pos]]
        linarith [show (wh : ℝ) * (1 / (D : ℝ)) = (wh : ℝ) / (D : ℝ) by ring]
      have hu4_g4 : W4 ≤ ((g4HiD * D : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
        have hg := hg4_le w hw0 hw1 hwS
        push_cast; rw [mul_div_assoc, show (D : ℝ) / (D : ℝ) ^ 2 = 1 / (D : ℝ) by field_simp [ne_of_gt hD_pos]]
        linarith [show (g4HiD : ℝ) * (1 / (D : ℝ)) = (g4HiD : ℝ) / (D : ℝ) by ring]
      dsimp only [x4h]; push_cast
      rw [le_div_iff₀ (sq_pos_of_pos hD_pos)] at hu4_wh hu4_g4 ⊢
      push_cast at hu4_wh hu4_g4
      exact le_min hu4_wh hu4_g4
  have hu4_bd := hu4_sound u ul uh hu0 hu1 rfl hul_pos hU2_ul hU2_uh
  have hv4_bd := hu4_sound v vl vh hv0 hv1 hS_eq.symm hvl_pos hV2_vl hV2_vh
  -- Extract `u4l, u4h, v4l, v4h` from `hchk`
  let u4Bounds_fn (wl wh : ℤ) : ℤ × ℤ :=
    let b1 := divFloor (wl * wl) k
    let b2 := divFloor (wl * wl * wl * D) (sh * sh)
    let b3 := 3 * wl * D - 2 * sh * D
    let y2Hi := k * D - 2 * sl + wh
    let y2Corner := max 0 (k * D - 2 * sh + wl)
    let b4 :=
      if y2Hi ≤ D && y2Corner ≤ D then
        let rHi : ℤ := (isqrtCeil12 (y2Corner * D).toNat : ℤ)
        3 * k * D * D - 8 * sh * D + 6 * wl * D - 4 * y2Corner * rHi + y2Corner * y2Corner
      else 0
    (max 0 (max b1 (max b2 (max b3 b4))), min (wh * D) (g4HiD * D))
  set u4l := (u4Bounds_fn ul uh).1
  set u4h := (u4Bounds_fn ul uh).2
  set v4l := (u4Bounds_fn vl vh).1
  set v4h := (u4Bounds_fn vl vh).2
  have hn6 : (decide (u4l > u4h) || decide (v4l > v4h)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> intro h
    · have : (u4h : ℝ) < (u4l : ℝ) := by exact_mod_cast h
      have h1 := hu4_bd.1; have h2 := hu4_bd.2
      have : (u4l : ℝ) / (D : ℝ) ^ 2 ≤ (u4h : ℝ) / (D : ℝ) ^ 2 := le_trans h1 h2
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hD_pos)] at this; linarith
    · have : (v4h : ℝ) < (v4l : ℝ) := by exact_mod_cast h
      have h1 := hv4_bd.1; have h2 := hv4_bd.2
      have : (v4l : ℝ) / (D : ℝ) ^ 2 ≤ (v4h : ℝ) / (D : ℝ) ^ 2 := le_trans h1 h2
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hD_pos)] at this; linarith
  -- Unnormalized moment intervals `P1, P2, P3, Q1, Q2, Q3`:
  set sl2 := sl * sl; set sh2 := sh * sh
  set sl4 := sl2 * sl2; set sh4 := sh2 * sh2
  set sl6 := sl4 * sl2; set sh6 := sh4 * sh2
  set D2 := D * D; set D3 := D2 * D; set D4 := D2 * D2
  set P1l := max 0 (Nz * ul * D - sh2); set P1h := max 0 (Nz * uh * D - sl2)
  set Q1l := max 0 (Nz * vl * D - sh2); set Q1h := max 0 (Nz * vh * D - sl2)
  set P2l := max 0 (Nz * (3 * ul * ul - 2 * u4h) * D2 - sh4)
  set P2h := max 0 (Nz * (3 * uh * uh - 2 * u4l) * D2 - sl4)
  set Q2l := max 0 (Nz * (3 * vl * vl - 2 * v4h) * D2 - sh4)
  set Q2h := max 0 (Nz * (3 * vh * vh - 2 * v4l) * D2 - sl4)
  have hS2_bd : (sl2 : ℝ) / (D : ℝ) ^ 2 ≤ S ^ 2 ∧ S ^ 2 ≤ (sh2 : ℝ) / (D : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hSl 2
    have h2 := pow_le_pow_left₀ (le_of_lt hSpos) hSh 2
    rw [div_pow] at h1 h2; dsimp only [sl2, sh2]; push_cast; exact ⟨by linarith, by linarith⟩
  have hS4_bd : (sl4 : ℝ) / (D : ℝ) ^ 4 ≤ S ^ 4 ∧ S ^ 4 ≤ (sh4 : ℝ) / (D : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hS2_bd.1 2
    have h2 := pow_le_pow_left₀ (sq_nonneg S) hS2_bd.2 2
    rw [div_pow] at h1 h2; dsimp only [sl4, sh4]; push_cast
    exact ⟨by convert h1 using 1 <;> ring, by convert h2 using 1 <;> ring⟩
  have hS6_bd : (sl6 : ℝ) / (D : ℝ) ^ 6 ≤ S ^ 6 ∧ S ^ 6 ≤ (sh6 : ℝ) / (D : ℝ) ^ 6 := by
    have h1 := mul_le_mul hS4_bd.1 hS2_bd.1 (by positivity) (by positivity)
    have h2 := mul_le_mul hS4_bd.2 hS2_bd.2 (sq_nonneg S) (by positivity)
    dsimp only [sl6, sh6]; push_cast
    exact ⟨by convert h1 using 1 <;> ring, by convert h2 using 1 <;> ring⟩
  have hP1_bd : (P1l : ℝ) / (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ m * U2 - S ^ 2 ∧
      (2 : ℝ) ^ m * U2 - S ^ 2 ≤ (P1h : ℝ) / (D : ℝ) ^ 2 := by
    constructor
    · dsimp only [P1l]; push_cast; rw [max_div_of_nonneg _ _ (sq_nonneg _), zero_div]
      refine max_le hP1_nn ?_
      have heq : ((Nz : ℝ) * (ul : ℝ) * (D : ℝ) - (sh2 : ℝ)) / (D : ℝ) ^ 2 =
          (2 : ℝ) ^ m * ((ul : ℝ) / (D : ℝ)) - (sh2 : ℝ) / (D : ℝ) ^ 2 := by
        rw [hNz_eq]; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have h1 : (2 : ℝ) ^ m * ((ul : ℝ) / (D : ℝ)) ≤ (2 : ℝ) ^ m * U2 := mul_le_mul_of_nonneg_left hU2_ul (by positivity)
      linarith only [h1, hS2_bd.2]
    · have hmax : ((Nz * uh * D - sl2 : ℤ) : ℝ) ≤ (P1h : ℝ) := by
        dsimp only [P1h]; exact_mod_cast le_max_right 0 (Nz * uh * D - sl2)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmax (sq_nonneg _))
      have heq : ((Nz * uh * D - sl2 : ℤ) : ℝ) / (D : ℝ) ^ 2 =
          (2 : ℝ) ^ m * ((uh : ℝ) / (D : ℝ)) - (sl2 : ℝ) / (D : ℝ) ^ 2 := by
        push_cast; rw [hNz_eq]; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have h1 : (2 : ℝ) ^ m * U2 ≤ (2 : ℝ) ^ m * ((uh : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left hU2_uh (by positivity)
      linarith only [h1, hS2_bd.1]
  have hQ1_bd : (Q1l : ℝ) / (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ m * V2 - S ^ 2 ∧
      (2 : ℝ) ^ m * V2 - S ^ 2 ≤ (Q1h : ℝ) / (D : ℝ) ^ 2 := by
    constructor
    · dsimp only [Q1l]; push_cast; rw [max_div_of_nonneg _ _ (sq_nonneg _), zero_div]
      refine max_le hQ1_nn ?_
      have heq : ((Nz : ℝ) * (vl : ℝ) * (D : ℝ) - (sh2 : ℝ)) / (D : ℝ) ^ 2 =
          (2 : ℝ) ^ m * ((vl : ℝ) / (D : ℝ)) - (sh2 : ℝ) / (D : ℝ) ^ 2 := by
        rw [hNz_eq]; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have h1 : (2 : ℝ) ^ m * ((vl : ℝ) / (D : ℝ)) ≤ (2 : ℝ) ^ m * V2 := mul_le_mul_of_nonneg_left hV2_vl (by positivity)
      linarith only [h1, hS2_bd.2]
    · have hmax : ((Nz * vh * D - sl2 : ℤ) : ℝ) ≤ (Q1h : ℝ) := by
        dsimp only [Q1h]; exact_mod_cast le_max_right 0 (Nz * vh * D - sl2)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmax (sq_nonneg _))
      have heq : ((Nz * vh * D - sl2 : ℤ) : ℝ) / (D : ℝ) ^ 2 =
          (2 : ℝ) ^ m * ((vh : ℝ) / (D : ℝ)) - (sl2 : ℝ) / (D : ℝ) ^ 2 := by
        push_cast; rw [hNz_eq]; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have h1 : (2 : ℝ) ^ m * V2 ≤ (2 : ℝ) ^ m * ((vh : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left hV2_vh (by positivity)
      linarith only [h1, hS2_bd.1]
  have hP2_bd : (P2l : ℝ) / (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ m * (3 * U2 ^ 2 - 2 * U4) - S ^ 4 ∧
      (2 : ℝ) ^ m * (3 * U2 ^ 2 - 2 * U4) - S ^ 4 ≤ (P2h : ℝ) / (D : ℝ) ^ 4 := by
    have hU2sq1 : ((ul : ℝ) / (D : ℝ)) ^ 2 ≤ U2 ^ 2 := pow_le_pow_left₀ (by positivity) hU2_ul 2
    have hU2sq2 : U2 ^ 2 ≤ ((uh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hU2_uh 2
    constructor
    · dsimp only [P2l]; push_cast; rw [max_div_of_nonneg _ _ (pow_nonneg (le_of_lt hD_pos) 4), zero_div]
      refine max_le hP2_nn ?_
      have heq : ((Nz : ℝ) * (3 * (ul : ℝ) * ul - 2 * u4h) * (D2 : ℝ) - (sh4 : ℝ)) / (D : ℝ) ^ 4 =
          (2 : ℝ) ^ m * (3 * ((ul : ℝ) / (D : ℝ)) ^ 2 - 2 * ((u4h : ℝ) / (D : ℝ) ^ 2)) - (sh4 : ℝ) / (D : ℝ) ^ 4 := by
        rw [hNz_eq]; dsimp only [D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have hU4h : U4 ≤ (u4h : ℝ) / (D : ℝ) ^ 2 := hu4_bd.2
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith only [hU2sq1, hU4h] : 3 * ((ul : ℝ) / (D : ℝ)) ^ 2 - 2 * ((u4h : ℝ) / (D : ℝ) ^ 2) ≤ 3 * U2 ^ 2 - 2 * U4)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      linarith only [h1, hS4_bd.2]
    · have hmax : ((Nz * (3 * uh * uh - 2 * u4l) * D2 - sl4 : ℤ) : ℝ) ≤ (P2h : ℝ) := by
        dsimp only [P2h]; exact_mod_cast le_max_right 0 (Nz * (3 * uh * uh - 2 * u4l) * D2 - sl4)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmax (pow_nonneg (le_of_lt hD_pos) 4))
      have heq : ((Nz * (3 * uh * uh - 2 * u4l) * D2 - sl4 : ℤ) : ℝ) / (D : ℝ) ^ 4 =
          (2 : ℝ) ^ m * (3 * ((uh : ℝ) / (D : ℝ)) ^ 2 - 2 * ((u4l : ℝ) / (D : ℝ) ^ 2)) - (sl4 : ℝ) / (D : ℝ) ^ 4 := by
        push_cast; rw [hNz_eq]; dsimp only [D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have hU4l : (u4l : ℝ) / (D : ℝ) ^ 2 ≤ U4 := hu4_bd.1
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith only [hU2sq2, hU4l] : 3 * U2 ^ 2 - 2 * U4 ≤ 3 * ((uh : ℝ) / (D : ℝ)) ^ 2 - 2 * ((u4l : ℝ) / (D : ℝ) ^ 2))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      linarith only [h1, hS4_bd.1]
  have hQ2_bd : (Q2l : ℝ) / (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ m * (3 * V2 ^ 2 - 2 * V4) - S ^ 4 ∧
      (2 : ℝ) ^ m * (3 * V2 ^ 2 - 2 * V4) - S ^ 4 ≤ (Q2h : ℝ) / (D : ℝ) ^ 4 := by
    have hV2sq1 : ((vl : ℝ) / (D : ℝ)) ^ 2 ≤ V2 ^ 2 := pow_le_pow_left₀ (by positivity) hV2_vl 2
    have hV2sq2 : V2 ^ 2 ≤ ((vh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hV2_vh 2
    constructor
    · dsimp only [Q2l]; push_cast; rw [max_div_of_nonneg _ _ (pow_nonneg (le_of_lt hD_pos) 4), zero_div]
      refine max_le hQ2_nn ?_
      have heq : ((Nz : ℝ) * (3 * (vl : ℝ) * vl - 2 * v4h) * (D2 : ℝ) - (sh4 : ℝ)) / (D : ℝ) ^ 4 =
          (2 : ℝ) ^ m * (3 * ((vl : ℝ) / (D : ℝ)) ^ 2 - 2 * ((v4h : ℝ) / (D : ℝ) ^ 2)) - (sh4 : ℝ) / (D : ℝ) ^ 4 := by
        rw [hNz_eq]; dsimp only [D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have hV4h : V4 ≤ (v4h : ℝ) / (D : ℝ) ^ 2 := hv4_bd.2
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith only [hV2sq1, hV4h] : 3 * ((vl : ℝ) / (D : ℝ)) ^ 2 - 2 * ((v4h : ℝ) / (D : ℝ) ^ 2) ≤ 3 * V2 ^ 2 - 2 * V4)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      linarith only [h1, hS4_bd.2]
    · have hmax : ((Nz * (3 * vh * vh - 2 * v4l) * D2 - sl4 : ℤ) : ℝ) ≤ (Q2h : ℝ) := by
        dsimp only [Q2h]; exact_mod_cast le_max_right 0 (Nz * (3 * vh * vh - 2 * v4l) * D2 - sl4)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmax (pow_nonneg (le_of_lt hD_pos) 4))
      have heq : ((Nz * (3 * vh * vh - 2 * v4l) * D2 - sl4 : ℤ) : ℝ) / (D : ℝ) ^ 4 =
          (2 : ℝ) ^ m * (3 * ((vh : ℝ) / (D : ℝ)) ^ 2 - 2 * ((v4l : ℝ) / (D : ℝ) ^ 2)) - (sl4 : ℝ) / (D : ℝ) ^ 4 := by
        push_cast; rw [hNz_eq]; dsimp only [D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [heq]
      have hV4l : (v4l : ℝ) / (D : ℝ) ^ 2 ≤ V4 := hv4_bd.1
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith only [hV2sq2, hV4l] : 3 * V2 ^ 2 - 2 * V4 ≤ 3 * ((vh : ℝ) / (D : ℝ)) ^ 2 - 2 * ((v4l : ℝ) / (D : ℝ) ^ 2))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      linarith only [h1, hS4_bd.1]
  -- Soundness of `p3Bounds` helper:
  have hp3_sound : ∀ (w : Fin (m + 1) → ℝ) (wl wh x4l x4h : ℤ),
      (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) → (∑ j, w j = S) →
      (0 < wl) → (0 < wh) →
      ((wl : ℝ) / (D : ℝ) ≤ ∑ j, (w j) ^ 2) → (∑ j, (w j) ^ 2 ≤ (wh : ℝ) / (D : ℝ)) →
      ((x4l : ℝ) / (D : ℝ) ^ 2 ≤ ∑ j, (w j) ^ 4) → (∑ j, (w j) ^ 4 ≤ (x4h : ℝ) / (D : ℝ) ^ 2) →
      (0 ≤ (2 : ℝ) ^ m * (15 * (∑ j, (w j) ^ 2) ^ 3 - 30 * (∑ j, (w j) ^ 2) * (∑ j, (w j) ^ 4) + 16 * ∑ j, (w j) ^ 6) - S ^ 6) →
      let gap :=
        if 16 * x4h < 15 * wl * wl then 15 * wl * wl - 16 * x4h
        else if 16 * x4l > 15 * wh * wh then 16 * x4l - 15 * wh * wh
        else 0
      let lbD3 := if wh > 0 then divFloor (15 * wl * wl * wl * wh + gap * gap) (16 * wh) else 0
      let p3l := max 0 (Nz * lbD3 * D3 - sh6)
      let ubA :=
        if 30 * wl ≥ 16 * D then 15 * wh * wh * wh - (30 * wl - 16 * D) * x4l
        else 15 * wh * wh * wh + (16 * D - 30 * wl) * x4h
      let ubB := 15 * wh * wh * wh - 30 * wl * x4l + 16 * g6HiD * D2
      let p3h := max 0 (Nz * (min ubA ubB) * D3 - sl6)
      (p3l : ℝ) / (D : ℝ) ^ 6 ≤ (2 : ℝ) ^ m * (15 * (∑ j, (w j) ^ 2) ^ 3 - 30 * (∑ j, (w j) ^ 2) * (∑ j, (w j) ^ 4) + 16 * ∑ j, (w j) ^ 6) - S ^ 6 ∧
      (2 : ℝ) ^ m * (15 * (∑ j, (w j) ^ 2) ^ 3 - 30 * (∑ j, (w j) ^ 2) * (∑ j, (w j) ^ 4) + 16 * ∑ j, (w j) ^ 6) - S ^ 6 ≤ (p3h : ℝ) / (D : ℝ) ^ 6 := by
    intro w wl wh x4l x4h hw0 hw1 hwS hwl_pos hwh_pos hW2l hW2h hW4l hW4h hP3w_nn gap lbD3 p3l ubA ubB p3h
    set W2 := ∑ j, (w j) ^ 2; set W4 := ∑ j, (w j) ^ 4; set W6 := ∑ j, (w j) ^ 6
    have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW4_nn : 0 ≤ W4 := Finset.sum_nonneg fun j _ => pow_nonneg (hw0 j) 4
    have hgap0 : 0 ≤ (gap : ℝ) := by
      dsimp only [gap]; split_ifs <;> [exact_mod_cast (by omega : 0 ≤ 15 * wl * wl - 16 * x4h);
        exact_mod_cast (by omega : 0 ≤ 16 * x4l - 15 * wh * wh); norm_num]
    have hgap_le : (gap : ℝ) / (D : ℝ) ^ 2 ≤ |15 * W2 ^ 2 - 16 * W4| := by
      have hW2sq1 : ((wl : ℝ) / (D : ℝ)) ^ 2 ≤ W2 ^ 2 := pow_le_pow_left₀ (by positivity) hW2l 2
      have hW2sq2 : W2 ^ 2 ≤ ((wh : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ hW2_nn hW2h 2
      rw [div_pow] at hW2sq1 hW2sq2
      dsimp only [gap]; split_ifs with hc1 hc2
      · push_cast
        have h1 : (15 * (wl : ℝ) * wl - 16 * x4h) / (D : ℝ) ^ 2 ≤ 15 * W2 ^ 2 - 16 * W4 := by
          rw [sub_div]; linarith [show 15 * (wl : ℝ) * wl / (D : ℝ) ^ 2 = 15 * ((wl : ℝ) ^ 2 / (D : ℝ) ^ 2) by ring,
            show 16 * (x4h : ℝ) / (D : ℝ) ^ 2 = 16 * ((x4h : ℝ) / (D : ℝ) ^ 2) by ring]
        exact le_trans h1 (le_abs_self _)
      · push_cast
        have h1 : (16 * (x4l : ℝ) - 15 * wh * wh) / (D : ℝ) ^ 2 ≤ -(15 * W2 ^ 2 - 16 * W4) := by
          rw [sub_div]; linarith [show 15 * (wh : ℝ) * wh / (D : ℝ) ^ 2 = 15 * ((wh : ℝ) ^ 2 / (D : ℝ) ^ 2) by ring,
            show 16 * (x4l : ℝ) / (D : ℝ) ^ 2 = 16 * ((x4l : ℝ) / (D : ℝ) ^ 2) by ring]
        exact le_trans h1 (neg_le_abs _)
      · simp [abs_nonneg]
    constructor
    · dsimp only [p3l]; push_cast; rw [max_div_of_nonneg _ _ (pow_nonneg (le_of_lt hD_pos) 6), zero_div]
      refine max_le hP3w_nn ?_
      have hlb_eq : lbD3 = divFloor (15 * wl * wl * wl * wh + gap * gap) (16 * wh) := by
        dsimp only [lbD3]; split_ifs; rfl; omega
      have hfl := divFloor_le_div (a := 15 * wl * wl * wl * wh + gap * gap) (b := 16 * wh) (by omega)
      have hpoly := p3_poly_lower_bound (ul := (wl : ℝ) / (D : ℝ)) (uh := (wh : ℝ) / (D : ℝ))
        (gap := (gap : ℝ) / (D : ℝ) ^ 2) (by positivity) hW2l hW2h (by positivity)
        (cauchy_u4_sq_le_u2_u6 hw0) (div_nonneg hgap0 (sq_nonneg _)) hgap_le
      have hlb_le : (lbD3 : ℝ) / (D : ℝ) ^ 3 ≤
          (15 * ((wl : ℝ) / (D : ℝ)) ^ 3 * ((wh : ℝ) / (D : ℝ)) + ((gap : ℝ) / (D : ℝ) ^ 2) ^ 2) /
          (16 * ((wh : ℝ) / (D : ℝ))) := by
        rw [hlb_eq]
        have hd := div_le_div_of_nonneg_right hfl (pow_nonneg (le_of_lt hD_pos) 3)
        refine le_trans hd (le_of_eq ?_)
        push_cast; field_simp [ne_of_gt hD_pos, show (wh : ℝ) ≠ 0 by positivity]
      have hstep : ((Nz : ℝ) * (lbD3 : ℝ) * (D3 : ℝ) - (sh6 : ℝ)) / (D : ℝ) ^ 6 =
          (2 : ℝ) ^ m * ((lbD3 : ℝ) / (D : ℝ) ^ 3) - (sh6 : ℝ) / (D : ℝ) ^ 6 := by
        rw [hNz_eq]; dsimp only [D3, D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [hstep]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left (le_trans hlb_le hpoly) (le_of_lt h2m_pos)
      linarith only [hmul, hS6_bd.2]
    · have hmax : ((Nz * (min ubA ubB) * D3 - sl6 : ℤ) : ℝ) ≤ (p3h : ℝ) := by
        dsimp only [p3h]; exact_mod_cast le_max_right 0 (Nz * (min ubA ubB) * D3 - sl6)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmax (pow_nonneg (le_of_lt hD_pos) 6))
      have hstep : ((Nz * (min ubA ubB) * D3 - sl6 : ℤ) : ℝ) / (D : ℝ) ^ 6 =
          (2 : ℝ) ^ m * (min ((ubA : ℝ) / (D : ℝ) ^ 3) ((ubB : ℝ) / (D : ℝ) ^ 3)) - (sl6 : ℝ) / (D : ℝ) ^ 6 := by
        rw [← min_div_of_nonneg _ _ (pow_nonneg (le_of_lt hD_pos) 3)]
        push_cast; rw [hNz_eq]; dsimp only [D3, D2]; push_cast; field_simp [ne_of_gt hD_pos]
      rw [hstep]
      have hW2cube : W2 ^ 3 ≤ ((wh : ℝ) / (D : ℝ)) ^ 3 := pow_le_pow_left₀ hW2_nn hW2h 3
      have hW6_W4 : W6 ≤ W4 := (moment_chain_unit hw0 hw1).1
      have hubA : 15 * W2 ^ 3 - 30 * W2 * W4 + 16 * W6 ≤ (ubA : ℝ) / (D : ℝ) ^ 3 := by
        have h1 : 15 * W2 ^ 3 - 30 * W2 * W4 + 16 * W6 ≤ 15 * ((wh : ℝ) / (D : ℝ)) ^ 3 - (30 * ((wl : ℝ) / (D : ℝ)) - 16) * W4 := by
          have hw24 := mul_le_mul_of_nonneg_right hW2l hW4_nn
          linarith only [hW2cube, hw24, hW6_W4]
        dsimp only [ubA]; split_ifs with hc
        · have hc_r : 0 ≤ 30 * ((wl : ℝ) / (D : ℝ)) - 16 := by
            have : 16 * (D : ℝ) ≤ 30 * (wl : ℝ) := by exact_mod_cast hc
            rw [sub_nonneg, ← mul_div_assoc, le_div_iff₀ hD_pos]; linarith
          have heq : ((15 * wh * wh * wh - (30 * wl - 16 * D) * x4l : ℤ) : ℝ) / (D : ℝ) ^ 3 =
              15 * ((wh : ℝ) / (D : ℝ)) ^ 3 - (30 * ((wl : ℝ) / (D : ℝ)) - 16) * ((x4l : ℝ) / (D : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hD_pos]
          rw [heq]; have hm := mul_le_mul_of_nonneg_left hW4l hc_r; linarith only [h1, hm]
        · have hc_r : 0 ≤ 16 - 30 * ((wl : ℝ) / (D : ℝ)) := by
            have : 30 * (wl : ℝ) ≤ 16 * (D : ℝ) := by exact_mod_cast (by omega : 30 * wl ≤ 16 * D)
            rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hD_pos]; linarith
          have heq : ((15 * wh * wh * wh + (16 * D - 30 * wl) * x4h : ℤ) : ℝ) / (D : ℝ) ^ 3 =
              15 * ((wh : ℝ) / (D : ℝ)) ^ 3 + (16 - 30 * ((wl : ℝ) / (D : ℝ))) * ((x4h : ℝ) / (D : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hD_pos]
          rw [heq]; have hm := mul_le_mul_of_nonneg_left hW4h hc_r; linarith only [h1, hm]
      have hubB : 15 * W2 ^ 3 - 30 * W2 * W4 + 16 * W6 ≤ (ubB : ℝ) / (D : ℝ) ^ 3 := by
        have hg6 := hg6_le w hw0 hw1 hwS
        have heq : (ubB : ℝ) / (D : ℝ) ^ 3 =
            15 * ((wh : ℝ) / (D : ℝ)) ^ 3 - 30 * ((wl : ℝ) / (D : ℝ)) * ((x4l : ℝ) / (D : ℝ) ^ 2) + 16 * ((g6HiD : ℝ) / (D : ℝ)) := by
          dsimp only [ubB, D2]; push_cast; field_simp [ne_of_gt hD_pos]
        rw [heq]
        have hwl_nn : 0 ≤ (wl : ℝ) / (D : ℝ) := by positivity
        have hmul : ((wl : ℝ) / (D : ℝ)) * ((x4l : ℝ) / (D : ℝ) ^ 2) ≤ W2 * W4 := by
          rcases le_total 0 ((x4l : ℝ) / (D : ℝ) ^ 2) with hx | hx
          · exact mul_le_mul hW2l hW4l hx hW2_nn
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hwl_nn hx) (mul_nonneg hW2_nn hW4_nn)
        linarith only [hW2cube, hmul, hg6]
      have hmin := le_min hubA hubB
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt h2m_pos)
      linarith only [hmul, hS6_bd.1]
  have hP3_bd := hp3_sound u ul uh u4l u4h hu0 hu1 rfl hul_pos huh_pos hU2_ul hU2_uh hu4_bd.1 hu4_bd.2 hP3_nn
  have hQ3_bd := hp3_sound v vl vh v4l v4h hv0 hv1 hS_eq.symm hvl_pos hvh_pos hV2_vl hV2_vh hv4_bd.1 hv4_bd.2 hQ3_nn
  let p3Bounds_fn (wl wh x4l x4h : ℤ) : ℤ × ℤ :=
    let gap :=
      if 16 * x4h < 15 * wl * wl then 15 * wl * wl - 16 * x4h
      else if 16 * x4l > 15 * wh * wh then 16 * x4l - 15 * wh * wh
      else 0
    let lbD3 := if wh > 0 then divFloor (15 * wl * wl * wl * wh + gap * gap) (16 * wh) else 0
    let p3l := max 0 (Nz * lbD3 * D3 - sh6)
    let ubA :=
      if 30 * wl ≥ 16 * D then 15 * wh * wh * wh - (30 * wl - 16 * D) * x4l
      else 15 * wh * wh * wh + (16 * D - 30 * wl) * x4h
    let ubB := 15 * wh * wh * wh - 30 * wl * x4l + 16 * g6HiD * D2
    (p3l, max 0 (Nz * (min ubA ubB) * D3 - sl6))
  set P3l := (p3Bounds_fn ul uh u4l u4h).1; set P3h := (p3Bounds_fn ul uh u4l u4h).2
  set Q3l := (p3Bounds_fn vl vh v4l v4h).1; set Q3h := (p3Bounds_fn vl vh v4l v4h).2
  -- Bound `Wun`:
  set P1r := (2 : ℝ) ^ m * U2 - S ^ 2; set P2r := (2 : ℝ) ^ m * (3 * U2 ^ 2 - 2 * U4) - S ^ 4
  set P3r := (2 : ℝ) ^ m * (15 * U2 ^ 3 - 30 * U2 * U4 + 16 * U6) - S ^ 6
  set Q1r := (2 : ℝ) ^ m * V2 - S ^ 2; set Q2r := (2 : ℝ) ^ m * (3 * V2 ^ 2 - 2 * V4) - S ^ 4
  set Q3r := (2 : ℝ) ^ m * (15 * V2 ^ 3 - 30 * V2 * V4 + 16 * V6) - S ^ 6
  set M3lo := max 0 (Nm1z * (P3l + Q3l) - P2h * Q1h - P1h * Q2h)
  set Wden := 2 * lamDen * sh2 * D4
  set Wnum := 2 * lamDen * sh2 * (Nm1z * (P2h + Q2h) - 2 * P1l * Q1l) - lamNum * M3lo
  have hM3_ge : (M3lo : ℝ) / (D : ℝ) ^ 6 ≤ ((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r := by
    dsimp only [M3lo]; push_cast; rw [max_div_of_nonneg _ _ (pow_nonneg (le_of_lt hD_pos) 6), zero_div]
    refine max_le hM3_nn ?_
    have hP2Q1 : P2r * Q1r ≤ ((P2h * Q1h : ℤ) : ℝ) / (D : ℝ) ^ 6 := by
      have hm := mul_le_mul hP2_bd.2 hQ1_bd.2 hQ1_nn (div_nonneg (by dsimp only [P2h]; exact_mod_cast le_max_left 0 _) (pow_nonneg (le_of_lt hD_pos) 4))
      refine le_trans hm (le_of_eq ?_); push_cast; ring
    have hP1Q2 : P1r * Q2r ≤ ((P1h * Q2h : ℤ) : ℝ) / (D : ℝ) ^ 6 := by
      have hm := mul_le_mul hP1_bd.2 hQ2_bd.2 hQ2_nn (div_nonneg (by dsimp only [P1h]; exact_mod_cast le_max_left 0 _) (sq_nonneg _))
      refine le_trans hm (le_of_eq ?_); push_cast; ring
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hP3_bd.1 hQ3_bd.1) (le_of_lt hNm1r)
    have hsum' : ((2 : ℝ) ^ m - 1) * ((P3l : ℝ) / (D : ℝ) ^ 6 + (Q3l : ℝ) / (D : ℝ) ^ 6) ≤
        ((2 : ℝ) ^ m - 1) * (P3r + Q3r) := hsum
    rw [hNm1z_eq, sub_div, sub_div, mul_div_assoc, add_div]; push_cast at hP2Q1 hP1Q2; linarith only [hsum', hP2Q1, hP1Q2]
  have hWun_le : ((2 : ℝ) ^ m - 1) * (P2r + Q2r) - 2 * P1r * Q1r -
      (((lamNum : ℝ) / (lamDen : ℝ)) / (2 * S ^ 2)) * (((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r) ≤
      (Wnum : ℝ) / (Wden : ℝ) := by
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have hP1Q1 : ((P1l * Q1l : ℤ) : ℝ) / (D : ℝ) ^ 4 ≤ P1r * Q1r := by
      have hm := mul_le_mul hP1_bd.1 hQ1_bd.1 (div_nonneg (by dsimp only [Q1l]; exact_mod_cast le_max_left 0 _) (sq_nonneg _)) hP1_nn
      refine le_trans (le_of_eq ?_) hm; push_cast; ring
    have hM2_le : ((2 : ℝ) ^ m - 1) * (P2r + Q2r) - 2 * P1r * Q1r ≤
        ((Nm1z * (P2h + Q2h) - 2 * P1l * Q1l : ℤ) : ℝ) / (D : ℝ) ^ 4 := by
      have h1 : ((2 : ℝ) ^ m - 1) * (P2r + Q2r) ≤ ((2 : ℝ) ^ m - 1) * ((P2h : ℝ) / (D : ℝ) ^ 4 + (Q2h : ℝ) / (D : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hP2_bd.2 hQ2_bd.2) (le_of_lt hNm1r)
      push_cast at hP1Q1 ⊢; rw [hNm1z_eq, sub_div, mul_div_assoc, add_div]
      have hmul2 : (2 : ℝ) * (P1l : ℝ) * (Q1l : ℝ) / (D : ℝ) ^ 4 = 2 * ((P1l : ℝ) * (Q1l : ℝ) / (D : ℝ) ^ 4) := by ring
      linarith only [h1, hP1Q1, hmul2]
    have hlam_nn : 0 ≤ (lamNum : ℝ) / (lamDen : ℝ) :=
      div_nonneg (by exact_mod_cast hH.2.2.1) (le_of_lt (by exact_mod_cast hH.1))
    have hM3_term : ((lamNum : ℝ) / (lamDen : ℝ)) * ((M3lo : ℝ) / (D : ℝ) ^ 6) / (2 * ((sh2 : ℝ) / (D : ℝ) ^ 2)) ≤
        (((lamNum : ℝ) / (lamDen : ℝ)) / (2 * S ^ 2)) * (((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r) := by
      have h1 : (M3lo : ℝ) / (D : ℝ) ^ 6 / (2 * ((sh2 : ℝ) / (D : ℝ) ^ 2)) ≤
          (((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r) / (2 * S ^ 2) :=
        div_le_div₀ hM3_nn hM3_ge (by positivity) (by linarith [hS2_bd.2])
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_nn
      convert h2 using 1 <;> ring
    have hW_eq : (Wnum : ℝ) / (Wden : ℝ) =
        ((Nm1z * (P2h + Q2h) - 2 * P1l * Q1l : ℤ) : ℝ) / (D : ℝ) ^ 4 -
        ((lamNum : ℝ) / (lamDen : ℝ)) * ((M3lo : ℝ) / (D : ℝ) ^ 6) / (2 * ((sh2 : ℝ) / (D : ℝ) ^ 2)) := by
      dsimp only [Wnum, Wden, D4, D2]; push_cast
      have hld : (lamDen : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hH.1)
      have hsh2 : (sh2 : ℝ) ≠ 0 := by dsimp only [sh2]; positivity
      field_simp [ne_of_gt hD_pos, hld, hsh2]
    rw [hW_eq]; linarith
  have hWden_pos : 0 < Wden := by
    dsimp only [Wden, D4, D2, sh2]; have := hH.1; positivity
  have hWnum_pos : 0 < Wnum := by
    have hpos : (0 : ℝ) < (Wnum : ℝ) / (Wden : ℝ) := lt_of_lt_of_le hWun_pos hWun_le
    have hden : (0 : ℝ) < (Wden : ℝ) := by exact_mod_cast hWden_pos
    exact_mod_cast (div_pos_iff_of_pos_right hden).mp hpos
  have hn7 : ¬ (Wnum ≤ 0) := by omega
  -- Normalized moments `p1, q1, p2, q2, p3, q3` with scale `M = 1000000`:
  set M : ℤ := 1000000
  have hM_pos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  set p1l := divFloor (M * P1l) sh2; set p1h := min (Nm1z * M) (divCeil (M * P1h) sl2)
  set q1l := divFloor (M * Q1l) sh2; set q1h := min (Nm1z * M) (divCeil (M * Q1h) sl2)
  set p2l := divFloor (M * P2l) sh4; set p2h := min (Nm1z * M) (divCeil (M * P2h) sl4)
  set q2l := divFloor (M * Q2l) sh4; set q2h := min (Nm1z * M) (divCeil (M * Q2h) sl4)
  set p3h := min (Nm1z * M) (divCeil (M * P3h) sl6)
  set q3h := min (Nm1z * M) (divCeil (M * Q3h) sl6)
  -- Helper proving `divFloor (M * Xl) sh^r / M ≤ X / S^r ≤ min (Nm1*M) (divCeil (M*Xh) sl^r) / M`:
  have hnorm_bd : ∀ (X : ℝ) (Xl Xh slr shr : ℤ) (r : ℕ),
      0 < slr → 0 < shr → 0 ≤ Xl → 0 ≤ X → X ≤ ((2 : ℝ) ^ m - 1) * S ^ r →
      (Xl : ℝ) / (D : ℝ) ^ r ≤ X → X ≤ (Xh : ℝ) / (D : ℝ) ^ r →
      (slr : ℝ) / (D : ℝ) ^ r ≤ S ^ r → S ^ r ≤ (shr : ℝ) / (D : ℝ) ^ r →
      ((divFloor (M * Xl) shr : ℤ) : ℝ) / (M : ℝ) ≤ X / S ^ r ∧
      X / S ^ r ≤ ((min (Nm1z * M) (divCeil (M * Xh) slr) : ℤ) : ℝ) / (M : ℝ) := by
    intro X Xl Xh slr shr r hslr hshr hXl_nn hX_nn hX_top hXl hXh hSr1 hSr2
    have hSr_pos : 0 < S ^ r := pow_pos hSpos r
    have hDr_pos : 0 < (D : ℝ) ^ r := pow_pos hD_pos r
    constructor
    · have h1 := divFloor_le_div (a := M * Xl) (b := shr) hshr
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)
      have h3 : ((M * Xl : ℤ) : ℝ) / (shr : ℝ) / (M : ℝ) = ((Xl : ℝ) / (D : ℝ) ^ r) / ((shr : ℝ) / (D : ℝ) ^ r) := by
        push_cast; field_simp [ne_of_gt hM_pos, ne_of_gt hDr_pos, show (shr : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hshr)]
      rw [h3] at h2
      exact le_trans h2 (div_le_div₀ hX_nn hXl hSr_pos hSr2)
    · push_cast; rw [min_div_of_nonneg _ _ (le_of_lt hM_pos)]
      refine le_min ?_ ?_
      · rw [mul_div_cancel_right₀ _ (ne_of_gt hM_pos), hNm1z_eq, div_le_iff₀ hSr_pos]; exact hX_top
      · have h1 := div_le_divCeil (a := M * Xh) (b := slr) hslr
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)
        have h3 : ((M * Xh : ℤ) : ℝ) / (slr : ℝ) / (M : ℝ) = ((Xh : ℝ) / (D : ℝ) ^ r) / ((slr : ℝ) / (D : ℝ) ^ r) := by
          push_cast; field_simp [ne_of_gt hM_pos, ne_of_gt hDr_pos, show (slr : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hslr)]
        rw [h3] at h2
        exact le_trans (div_le_div₀ (le_trans hX_nn hXh) hXh (by positivity) hSr1) h2
  -- Show `P1r ≤ Nm1 * S^2`, `P2r ≤ Nm1 * S^4`, `P3r ≤ Nm1 * S^6` (and same for `Q`):
  have hP_top : ∀ (w : Fin (m + 1) → ℝ) (r : ℕ), (∀ j, 0 ≤ w j) → (∑ j, w j = S) →
      (∑ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), (halfSignSum τ w) ^ (2 * r)) ≤
      ((2 : ℝ) ^ m - 1) * S ^ (2 * r) := fun w r hw0 hwS => by
    have h1 := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)) =>
      pow_le_pow_left₀ (sq_nonneg (halfSignSum τ w)) (hwS ▸ halfSignSum_sq_le_sum_sq τ hw0) r
    simp only [Finset.sum_const, nsmul_eq_mul, card_I_eq m] at h1
    have hcard_r : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [Nat.cast_sub h2m, Nat.cast_pow]; norm_num
    rw [hcard_r] at h1
    convert h1 using 1
    · apply Finset.sum_congr rfl; intro τ _; rw [pow_mul]
    · rw [pow_mul]
  have hp1_bd := hnorm_bd P1r P1l P1h sl2 sh2 2 (by positivity) (by positivity) (le_max_left _ _) hP1_nn
    (by have h := hP_top u 1 hu0 rfl; rw [sum_I_even_pow 2 u, parseval_2nd_half_sign_sum] at h; exact h)
    hP1_bd.1 hP1_bd.2 hS2_bd.1 hS2_bd.2
  have hq1_bd := hnorm_bd Q1r Q1l Q1h sl2 sh2 2 (by positivity) (by positivity) (le_max_left _ _) hQ1_nn
    (by have h := hP_top v 1 hv0 hS_eq.symm; rw [sum_I_even_pow 2 v, parseval_2nd_half_sign_sum, ← hS_eq] at h; exact h)
    hQ1_bd.1 hQ1_bd.2 hS2_bd.1 hS2_bd.2
  have hp2_bd := hnorm_bd P2r P2l P2h sl4 sh4 4 (by positivity) (by positivity) (le_max_left _ _) hP2_nn
    (by have h := hP_top u 2 hu0 rfl; rw [sum_I_even_pow 4 u, parseval_4th_half_sign_sum] at h; exact h)
    hP2_bd.1 hP2_bd.2 hS4_bd.1 hS4_bd.2
  have hq2_bd := hnorm_bd Q2r Q2l Q2h sl4 sh4 4 (by positivity) (by positivity) (le_max_left _ _) hQ2_nn
    (by have h := hP_top v 2 hv0 hS_eq.symm; rw [sum_I_even_pow 4 v, parseval_4th_half_sign_sum, ← hS_eq] at h; exact h)
    hQ2_bd.1 hQ2_bd.2 hS4_bd.1 hS4_bd.2
  have hp3_bd := (hnorm_bd P3r P3l P3h sl6 sh6 6 (by positivity) (by positivity) (le_max_left _ _) hP3_nn
    (by have h := hP_top u 3 hu0 rfl; rw [sum_I_even_pow 6 u, parseval_6th_half_sign_sum] at h; exact h)
    hP3_bd.1 hP3_bd.2 hS6_bd.1 hS6_bd.2).2
  have hq3_bd := (hnorm_bd Q3r Q3l Q3h sl6 sh6 6 (by positivity) (by positivity) (le_max_left _ _) hQ3_nn
    (by have h := hP_top v 3 hv0 hS_eq.symm; rw [sum_I_even_pow 6 v, parseval_6th_half_sign_sum, ← hS_eq] at h; exact h)
    hQ3_bd.1 hQ3_bd.2 hS6_bd.1 hS6_bd.2).2
  -- Variance lower bound `varLb / 10^6 ≤ ((p2 - p1^2/Nm1) + (q2 - q1^2/Nm1)) / 2`:
  set varP := max 0 (Nm1z * M * p2l - p1h * p1h)
  set varQ := max 0 (Nm1z * M * q2l - q1h * q1h)
  set varLb := divFloor (SCALE * (varP + varQ)) (2 * Nm1z * M * M)
  have hvarP_le : (varP : ℝ) / ((Nm1z : ℝ) * (M : ℝ) ^ 2) ≤ P2r / S ^ 4 - (P1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1) := by
    have hcs_var : 0 ≤ P2r / S ^ 4 - (P1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1) := by
      let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
      have hcard : (I.card : ℝ) = (2 : ℝ) ^ m - 1 := by
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [card_I_eq m, Nat.cast_sub h2m, Nat.cast_pow]; norm_num
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun τ => (halfSignSum τ u) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
      have h1 : ∑ τ ∈ I, (halfSignSum τ u) ^ 2 = P1r := by rw [sum_I_even_pow 2 u, parseval_2nd_half_sign_sum]
      have h2 : ∑ τ ∈ I, ((halfSignSum τ u) ^ 2) ^ 2 = P2r := by
        have hsq : ∀ τ, ((halfSignSum τ u) ^ 2) ^ 2 = (halfSignSum τ u) ^ 4 := fun _ => by ring
        rw [Finset.sum_congr rfl fun τ _ => hsq τ, sum_I_even_pow 4 u, parseval_4th_half_sign_sum]
      rw [h1, h2] at hcs
      have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
      rw [sub_nonneg, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hS4 : (S ^ 2) ^ 2 = S ^ 4 := by ring
      rw [hS4]
      nlinarith only [hcs, pow_pos hSpos 4]
    dsimp only [varP]; push_cast
    rw [max_div_of_nonneg _ _ (by positivity), zero_div]
    refine max_le hcs_var ?_
    have hp1_sq : (P1r / S ^ 2) ^ 2 ≤ ((p1h : ℝ) / (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hP1_nn (sq_nonneg _)) hp1_bd.2 2
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have heq : ((Nm1z : ℝ) * (M : ℝ) * (p2l : ℝ) - (p1h : ℝ) * (p1h : ℝ)) / ((Nm1z : ℝ) * (M : ℝ) ^ 2) =
        (p2l : ℝ) / (M : ℝ) - ((p1h : ℝ) / (M : ℝ)) ^ 2 / ((2 : ℝ) ^ m - 1) := by
      rw [hNm1z_eq]; field_simp [ne_of_gt hNm1r, ne_of_gt hM_pos]
    rw [heq]; have hdiv := div_le_div_of_nonneg_right hp1_sq (le_of_lt hNm1r); linarith only [hp2_bd.1, hdiv]
  have hvarQ_le : (varQ : ℝ) / ((Nm1z : ℝ) * (M : ℝ) ^ 2) ≤ Q2r / S ^ 4 - (Q1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1) := by
    have hcs_var : 0 ≤ Q2r / S ^ 4 - (Q1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1) := by
      let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
      have hcard : (I.card : ℝ) = (2 : ℝ) ^ m - 1 := by
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [card_I_eq m, Nat.cast_sub h2m, Nat.cast_pow]; norm_num
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun σ => (halfSignSum σ v) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
      have h1 : ∑ σ ∈ I, (halfSignSum σ v) ^ 2 = Q1r := by rw [sum_I_even_pow 2 v, parseval_2nd_half_sign_sum, ← hS_eq]
      have h2 : ∑ σ ∈ I, ((halfSignSum σ v) ^ 2) ^ 2 = Q2r := by
        have hsq : ∀ σ, ((halfSignSum σ v) ^ 2) ^ 2 = (halfSignSum σ v) ^ 4 := fun _ => by ring
        rw [Finset.sum_congr rfl fun σ _ => hsq σ, sum_I_even_pow 4 v, parseval_4th_half_sign_sum, ← hS_eq]
      rw [h1, h2] at hcs
      have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
      rw [sub_nonneg, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hS4 : (S ^ 2) ^ 2 = S ^ 4 := by ring
      rw [hS4]
      nlinarith only [hcs, pow_pos hSpos 4]
    dsimp only [varQ]; push_cast
    rw [max_div_of_nonneg _ _ (by positivity), zero_div]
    refine max_le hcs_var ?_
    have hq1_sq : (Q1r / S ^ 2) ^ 2 ≤ ((q1h : ℝ) / (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hQ1_nn (sq_nonneg _)) hq1_bd.2 2
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have heq : ((Nm1z : ℝ) * (M : ℝ) * (q2l : ℝ) - (q1h : ℝ) * (q1h : ℝ)) / ((Nm1z : ℝ) * (M : ℝ) ^ 2) =
        (q2l : ℝ) / (M : ℝ) - ((q1h : ℝ) / (M : ℝ)) ^ 2 / ((2 : ℝ) ^ m - 1) := by
      rw [hNm1z_eq]; field_simp [ne_of_gt hNm1r, ne_of_gt hM_pos]
    rw [heq]; have hdiv := div_le_div_of_nonneg_right hq1_sq (le_of_lt hNm1r); linarith only [hq2_bd.1, hdiv]
  have hvarLb_le : (varLb : ℝ) / 1000000 ≤
      ((P2r / S ^ 4 - (P1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1)) +
       (Q2r / S ^ 4 - (Q1r / S ^ 2) ^ 2 / ((2 : ℝ) ^ m - 1))) / 2 := by
    have hfl := divFloor_le_div (a := SCALE * (varP + varQ)) (b := 2 * Nm1z * M * M) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : ((SCALE * (varP + varQ) : ℤ) : ℝ) / ((2 * Nm1z * M * M : ℤ) : ℝ) / 1000000 =
        ((varP : ℝ) / ((Nm1z : ℝ) * (M : ℝ) ^ 2) + (varQ : ℝ) / ((Nm1z : ℝ) * (M : ℝ) ^ 2)) / 2 := by
      dsimp only [SCALE]; push_cast
      have hNm1r : (Nm1z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNm1z_pos)
      field_simp [hNm1r, ne_of_gt hM_pos]
    rw [heq] at hdiv; linarith
  -- `A_half` upper bound:
  set cp2Lo := 2 * a2Num * Nm1z * M + 3 * a3Num * q1l
  set cp2Hi := 2 * a2Num * Nm1z * M + 3 * a3Num * q1h
  set t3 := max (max (cp2Lo * p2l) (cp2Lo * p2h)) (max (cp2Hi * p2l) (cp2Hi * p2h))
  set cq2Lo := 2 * a2Num * Nm1z * M + 3 * a3Num * p1l
  set cq2Hi := 2 * a2Num * Nm1z * M + 3 * a3Num * p1h
  set t4 := max (max (cq2Lo * q2l) (cq2Lo * q2h)) (max (cq2Hi * q2l) (cq2Hi * q2h))
  set t1 := 4 * a1Num * Nm1z * M * (p1h + q1h)
  set t2 := 4 * a2Num * (if a2Num ≥ 0 then p1h * q1h else p1l * q1l)
  set t5 := a3Num * Nm1z * M * (p3h + q3h)
  set AhalfUb := divCeil (SCALE * (t1 + t2 + t3 + t4 + t5)) (16 * aDen * M * M)
  have hAhalf_le : (4 * ((a1Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) * (P1r / S ^ 2 + Q1r / S ^ 2) +
      4 * ((a2Num : ℝ) / (aDen : ℝ)) * (P1r / S ^ 2) * (Q1r / S ^ 2) +
      (2 * ((a2Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) + 3 * ((a3Num : ℝ) / (aDen : ℝ)) * (Q1r / S ^ 2)) * (P2r / S ^ 4) +
      (2 * ((a2Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) + 3 * ((a3Num : ℝ) / (aDen : ℝ)) * (P1r / S ^ 2)) * (Q2r / S ^ 4) +
      ((a3Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) * (P3r / S ^ 6 + Q3r / S ^ 6)) / 16 ≤
      (AhalfUb : ℝ) / 1000000 := by
    have haDen_pos : (0 : ℝ) < (aDen : ℝ) := by exact_mod_cast hH.2.1
    have ha1_nn : (0 : ℝ) ≤ (a1Num : ℝ) := by exact_mod_cast hH.2.2.2.1
    have ha3_nn : (0 : ℝ) ≤ (a3Num : ℝ) := by exact_mod_cast hH.2.2.2.2.1
    have hNm1r : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos
    have ht1 : 4 * (a1Num : ℝ) * ((2 : ℝ) ^ m - 1) * (P1r / S ^ 2 + Q1r / S ^ 2) ≤ (t1 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp only [t1]; push_cast; rw [hNm1z_eq]
      have h := mul_le_mul_of_nonneg_left (add_le_add hp1_bd.2 hq1_bd.2) (by positivity : 0 ≤ 4 * (a1Num : ℝ) * ((2 : ℝ) ^ m - 1))
      refine le_trans h (le_of_eq ?_); field_simp [ne_of_gt hM_pos]; ring
    have ht2 : 4 * (a2Num : ℝ) * (P1r / S ^ 2) * (Q1r / S ^ 2) ≤ (t2 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp only [t2]; split_ifs with ha2
      · have ha2r : (0 : ℝ) ≤ (a2Num : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a2Num from ha2)
        have hmul := mul_le_mul hp1_bd.2 hq1_bd.2 (div_nonneg hQ1_nn (sq_nonneg _)) (le_trans (div_nonneg hP1_nn (sq_nonneg _)) hp1_bd.2)
        have h := mul_le_mul_of_nonneg_left hmul (by linarith only [ha2r] : 0 ≤ 4 * (a2Num : ℝ))
        refine le_trans (by linarith only) (le_trans h (le_of_eq ?_)); dsimp only [p1h, q1h]; push_cast; ring
      · have ha2r : (a2Num : ℝ) ≤ 0 := by exact_mod_cast (by omega : a2Num ≤ 0)
        have hp1l_nn : 0 ≤ (p1l : ℝ) / (M : ℝ) := div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg (by omega) (le_max_left 0 _)) (by positivity)) (le_of_lt hM_pos)
        have hq1l_nn : 0 ≤ (q1l : ℝ) / (M : ℝ) := div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg (by omega) (le_max_left 0 _)) (by positivity)) (le_of_lt hM_pos)
        have hmul := mul_le_mul hp1_bd.1 hq1_bd.1 hq1l_nn (div_nonneg hP1_nn (sq_nonneg _))
        have h := mul_le_mul_of_nonpos_left hmul (by linarith only [ha2r] : 4 * (a2Num : ℝ) ≤ 0)
        refine le_trans (by linarith only) (le_trans h (le_of_eq ?_)); dsimp only [p1l, q1l]; push_cast; ring
    have ht3 : (2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (Q1r / S ^ 2)) * (P2r / S ^ 4) ≤ (t3 : ℝ) / (M : ℝ) ^ 2 := by
      have hc := corner_prod_le (x := 2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (Q1r / S ^ 2))
        (y := P2r / S ^ 4) (xl := (cp2Lo : ℝ) / (M : ℝ)) (xh := (cp2Hi : ℝ) / (M : ℝ))
        (yl := (p2l : ℝ) / (M : ℝ)) (yh := (p2h : ℝ) / (M : ℝ))
        (by dsimp only [cp2Lo]; push_cast; rw [hNm1z_eq, add_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos), mul_div_assoc]; have := mul_le_mul_of_nonneg_left hq1_bd.1 (by linarith only [ha3_nn] : 0 ≤ 3 * (a3Num : ℝ)); linarith only [this])
        (by dsimp only [cp2Hi]; push_cast; rw [hNm1z_eq, add_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos), mul_div_assoc]; have := mul_le_mul_of_nonneg_left hq1_bd.2 (by linarith only [ha3_nn] : 0 ≤ 3 * (a3Num : ℝ)); linarith only [this])
        hp2_bd.1 hp2_bd.2
      refine le_trans hc (le_of_eq ?_)
      dsimp only [t3]; push_cast
      simp only [max_div_of_nonneg _ _ (sq_nonneg (M : ℝ))]
      congr 1 <;> congr 1 <;> ring
    have ht4 : (2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (P1r / S ^ 2)) * (Q2r / S ^ 4) ≤ (t4 : ℝ) / (M : ℝ) ^ 2 := by
      have hc := corner_prod_le (x := 2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (P1r / S ^ 2))
        (y := Q2r / S ^ 4) (xl := (cq2Lo : ℝ) / (M : ℝ)) (xh := (cq2Hi : ℝ) / (M : ℝ))
        (yl := (q2l : ℝ) / (M : ℝ)) (yh := (q2h : ℝ) / (M : ℝ))
        (by dsimp only [cq2Lo]; push_cast; rw [hNm1z_eq, add_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos), mul_div_assoc]; have := mul_le_mul_of_nonneg_left hp1_bd.1 (by linarith only [ha3_nn] : 0 ≤ 3 * (a3Num : ℝ)); linarith only [this])
        (by dsimp only [cq2Hi]; push_cast; rw [hNm1z_eq, add_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos), mul_div_assoc]; have := mul_le_mul_of_nonneg_left hp1_bd.2 (by linarith only [ha3_nn] : 0 ≤ 3 * (a3Num : ℝ)); linarith only [this])
        hq2_bd.1 hq2_bd.2
      refine le_trans hc (le_of_eq ?_)
      dsimp only [t4]; push_cast
      simp only [max_div_of_nonneg _ _ (sq_nonneg (M : ℝ))]
      congr 1 <;> congr 1 <;> ring
    have ht5 : (a3Num : ℝ) * ((2 : ℝ) ^ m - 1) * (P3r / S ^ 6 + Q3r / S ^ 6) ≤ (t5 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp only [t5]; push_cast; rw [hNm1z_eq]
      have h := mul_le_mul_of_nonneg_left (add_le_add hp3_bd hq3_bd) (by positivity : 0 ≤ (a3Num : ℝ) * ((2 : ℝ) ^ m - 1))
      refine le_trans h (le_of_eq ?_); field_simp [ne_of_gt hM_pos]; ring
    have hsum_t : (4 * ((a1Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) * (P1r / S ^ 2 + Q1r / S ^ 2) +
        4 * ((a2Num : ℝ) / (aDen : ℝ)) * (P1r / S ^ 2) * (Q1r / S ^ 2) +
        (2 * ((a2Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) + 3 * ((a3Num : ℝ) / (aDen : ℝ)) * (Q1r / S ^ 2)) * (P2r / S ^ 4) +
        (2 * ((a2Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) + 3 * ((a3Num : ℝ) / (aDen : ℝ)) * (P1r / S ^ 2)) * (Q2r / S ^ 4) +
        ((a3Num : ℝ) / (aDen : ℝ)) * ((2 : ℝ) ^ m - 1) * (P3r / S ^ 6 + Q3r / S ^ 6)) / 16 ≤
        ((t1 + t2 + t3 + t4 + t5 : ℤ) : ℝ) / (16 * (aDen : ℝ) * (M : ℝ) ^ 2) := by
      have hnum_le : 4 * (a1Num : ℝ) * ((2 : ℝ) ^ m - 1) * (P1r / S ^ 2 + Q1r / S ^ 2) +
          4 * (a2Num : ℝ) * (P1r / S ^ 2) * (Q1r / S ^ 2) +
          (2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (Q1r / S ^ 2)) * (P2r / S ^ 4) +
          (2 * (a2Num : ℝ) * ((2 : ℝ) ^ m - 1) + 3 * (a3Num : ℝ) * (P1r / S ^ 2)) * (Q2r / S ^ 4) +
          (a3Num : ℝ) * ((2 : ℝ) ^ m - 1) * (P3r / S ^ 6 + Q3r / S ^ 6) ≤
          ((t1 + t2 + t3 + t4 + t5 : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
        push_cast; simp only [add_div]; linarith
      have hd := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ 16 * (aDen : ℝ))
      convert hd using 1 <;> field_simp [ne_of_gt haDen_pos, ne_of_gt hM_pos]
    have hceil := div_le_divCeil (a := SCALE * (t1 + t2 + t3 + t4 + t5)) (b := 16 * aDen * M * M) (by have := hH.2.1; positivity)
    have hdiv := div_le_div_of_nonneg_right hceil (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : ((SCALE * (t1 + t2 + t3 + t4 + t5) : ℤ) : ℝ) / ((16 * aDen * M * M : ℤ) : ℝ) / 1000000 =
        ((t1 + t2 + t3 + t4 + t5 : ℤ) : ℝ) / (16 * (aDen : ℝ) * (M : ℝ) ^ 2) := by
      dsimp only [SCALE]; push_cast; field_simp [ne_of_gt haDen_pos, ne_of_gt hM_pos]
    rw [heq] at hdiv; exact le_trans hsum_t hdiv
  -- Log upper bounds via `logUBInt_sound` (all denominators `< 2^120 < 2^256`!)
  have h2sh_log : Real.log (2 * S) ≤ (logUBInt (2 * sh).toNat D.toNat : ℝ) / 1000000 := by
    have h1 : ((2 * sh).toNat : ℤ) = 2 * sh := Int.toNat_of_nonneg (by omega)
    have h2 : (D.toNat : ℤ) = D := rfl
    have h1r : ((2 * sh).toNat : ℝ) = 2 * (sh : ℝ) := by exact_mod_cast h1
    have h2r : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast h2
    have hle_val : 2 * S ≤ ((2 * sh).toNat : ℝ) / (D.toNat : ℝ) := by
      rw [h1r, h2r, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hSh (by norm_num)
    have hle := Real.log_le_log (by linarith only [hSpos]) hle_val
    have hlo : D.toNat ≤ (2 * sh).toNat * 2 ^ 256 := by omega
    exact le_trans hle (logUBInt_sound (by omega) (by decide) hlo)
  have hrcU_log : Real.log ((2 : ℝ) ^ m * (S ^ 2 - U2) / ((2 : ℝ) ^ m - 1)) ≤
      (logUBInt rcUNum.toNat (Nm1z * D2).toNat : ℝ) / 1000000 := by
    have h1 : (rcUNum.toNat : ℤ) = rcUNum := Int.toNat_of_nonneg (le_of_lt hrcU_pos_z)
    have h2 : ((Nm1z * D2).toNat : ℤ) = Nm1z * D2 := Int.toNat_of_nonneg (by positivity)
    have hNm1_le : Nm1z ≤ 63 := by
      have : (Nz : ℝ) ≤ (2 : ℝ) ^ 6 := by rw [hNz_eq]; exact pow_le_pow_right₀ (by norm_num) hm6
      have : Nz ≤ 64 := by exact_mod_cast this
      omega
    have hlo : (Nm1z * D2).toNat ≤ rcUNum.toNat * 2 ^ 256 := by
      have hrc1 : 1 ≤ rcUNum.toNat := by omega
      have hden_le : (Nm1z * D2).toNat ≤ 63 * 4096 * 4096 := by dsimp only [D2, D]; omega
      have : 63 * 4096 * 4096 ≤ 1 * 2 ^ 256 := by norm_num
      exact le_trans hden_le (le_trans this (Nat.mul_le_mul_right _ hrc1))
    have hle := Real.log_le_log (div_pos (mul_pos (by positivity) (sub_pos.mpr hU2lt)) (by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos)) hrcU_ge
    refine le_trans hle ?_
    have hcast : (rcUNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) = (rcUNum.toNat : ℝ) / ((Nm1z * D2).toNat : ℝ) := by
      rw [show (rcUNum.toNat : ℝ) = (rcUNum : ℝ) by exact_mod_cast h1,
          show ((Nm1z * D2).toNat : ℝ) = ((Nm1z * (D * D) : ℤ) : ℝ) by exact_mod_cast h2]
    rw [hcast]
    exact logUBInt_sound (by omega) (by omega) hlo
  have hrcV_log : Real.log ((2 : ℝ) ^ m * (S ^ 2 - V2) / ((2 : ℝ) ^ m - 1)) ≤
      (logUBInt rcVNum.toNat (Nm1z * D2).toNat : ℝ) / 1000000 := by
    have h1 : (rcVNum.toNat : ℤ) = rcVNum := Int.toNat_of_nonneg (le_of_lt hrcV_pos_z)
    have h2 : ((Nm1z * D2).toNat : ℤ) = Nm1z * D2 := Int.toNat_of_nonneg (by positivity)
    have hNm1_le : Nm1z ≤ 63 := by
      have : (Nz : ℝ) ≤ (2 : ℝ) ^ 6 := by rw [hNz_eq]; exact pow_le_pow_right₀ (by norm_num) hm6
      have : Nz ≤ 64 := by exact_mod_cast this
      omega
    have hlo : (Nm1z * D2).toNat ≤ rcVNum.toNat * 2 ^ 256 := by
      have hrc1 : 1 ≤ rcVNum.toNat := by omega
      have hden_le : (Nm1z * D2).toNat ≤ 63 * 4096 * 4096 := by dsimp only [D2, D]; omega
      have : 63 * 4096 * 4096 ≤ 1 * 2 ^ 256 := by norm_num
      exact le_trans hden_le (le_trans this (Nat.mul_le_mul_right _ hrc1))
    have hle := Real.log_le_log (div_pos (mul_pos (by positivity) (sub_pos.mpr hV2lt)) (by rw [← hNm1z_eq]; exact_mod_cast hNm1z_pos)) hrcV_ge
    refine le_trans hle ?_
    have hcast : (rcVNum : ℝ) / ((Nm1z * (D * D) : ℤ) : ℝ) = (rcVNum.toNat : ℝ) / ((Nm1z * D2).toNat : ℝ) := by
      rw [show (rcVNum.toNat : ℝ) = (rcVNum : ℝ) by exact_mod_cast h1,
          show ((Nm1z * D2).toNat : ℝ) = ((Nm1z * (D * D) : ℤ) : ℝ) by exact_mod_cast h2]
    rw [hcast]
    exact logUBInt_sound (by omega) (by omega) hlo
  have hWQ_log : Real.log ((((2 : ℝ) ^ m - 1) * (P2r + Q2r) - 2 * P1r * Q1r -
      (((lamNum : ℝ) / (lamDen : ℝ)) / (2 * S ^ 2)) * (((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r)) /
      ((2 : ℝ) ^ m - 1) ^ 2) ≤ (logUBInt Wnum.toNat (Qz * Wden).toNat : ℝ) / 1000000 := by
    have hQr_pos : (0 : ℝ) < ((2 : ℝ) ^ m - 1) ^ 2 := by
      rw [← hQz_eq]; exact_mod_cast (mul_pos hNm1z_pos hNm1z_pos)
    have hdiv_le : (((2 : ℝ) ^ m - 1) * (P2r + Q2r) - 2 * P1r * Q1r -
        (((lamNum : ℝ) / (lamDen : ℝ)) / (2 * S ^ 2)) * (((2 : ℝ) ^ m - 1) * (P3r + Q3r) - P2r * Q1r - P1r * Q2r)) /
        ((2 : ℝ) ^ m - 1) ^ 2 ≤ (Wnum : ℝ) / ((Qz * Wden : ℤ) : ℝ) := by
      have h := div_le_div_of_nonneg_right hWun_le (le_of_lt hQr_pos)
      refine le_trans h (le_of_eq ?_); push_cast; rw [hQz_eq, div_div, mul_comm]
    have h1 : (Wnum.toNat : ℤ) = Wnum := Int.toNat_of_nonneg (le_of_lt hWnum_pos)
    have h2 : ((Qz * Wden).toNat : ℤ) = Qz * Wden := Int.toNat_of_nonneg (by positivity)
    have hNm1_le : Nm1z ≤ 63 := by
      have : (Nz : ℝ) ≤ (2 : ℝ) ^ 6 := by rw [hNz_eq]; exact pow_le_pow_right₀ (by norm_num) hm6
      have : Nz ≤ 64 := by exact_mod_cast this
      omega
    have hlo : (Qz * Wden).toNat ≤ Wnum.toNat * 2 ^ 256 := by
      have hw1 : 1 ≤ Wnum.toNat := by omega
      have hsh_le7 : sh ≤ 7 * 4096 := by omega
      have hQ_le : Qz ≤ 63 * 63 := by dsimp only [Qz]; nlinarith only [hNm1_le, hNm1z_pos]
      have hsh2_le : sh2 ≤ (7 * 4096) ^ 2 := by dsimp only [sh2]; nlinarith only [hsh_le7, hsh_pos]
      have hWden_le : Wden ≤ 2 * 10000 * (7 * 4096) ^ 2 * 4096 ^ 4 := by
        dsimp only [Wden, D4, D2, D]
        have h1 : lamDen * sh2 ≤ 10000 * (7 * 4096) ^ 2 := mul_le_mul hlamd_le hsh2_le (by dsimp only [sh2]; positivity) (by omega)
        linarith only [h1]
      have hprod_le : Qz * Wden ≤ (63 * 63) * (2 * 10000 * (7 * 4096) ^ 2 * 4096 ^ 4) :=
        mul_le_mul hQ_le hWden_le (le_of_lt hWden_pos) (by norm_num)
      have hden_le : (Qz * Wden).toNat ≤ (63 * 63) * (2 * 10000 * (7 * 4096) ^ 2 * 4096 ^ 4) := by omega
      have hbig : (63 * 63) * (2 * 10000 * (7 * 4096) ^ 2 * 4096 ^ 4) ≤ 1 * 2 ^ 256 := by norm_num
      exact le_trans hden_le (le_trans hbig (Nat.mul_le_mul_right _ hw1))
    have hle := Real.log_le_log (div_pos hWun_pos hQr_pos) hdiv_le
    refine le_trans hle ?_
    have hcast : (Wnum : ℝ) / ((Qz * Wden : ℤ) : ℝ) = (Wnum.toNat : ℝ) / ((Qz * Wden).toNat : ℝ) := by
      rw [show (Wnum.toNat : ℝ) = (Wnum : ℝ) by exact_mod_cast h1,
          show ((Qz * Wden).toNat : ℝ) = ((Qz * Wden : ℤ) : ℝ) by exact_mod_cast h2]
    rw [hcast]
    have hQW_pos : 0 < Qz * Wden := mul_pos (mul_pos hNm1z_pos hNm1z_pos) hWden_pos
    exact logUBInt_sound (by omega) (by omega) hlo
  -- Reduce `hchk` cleanly by definitional equality with the already-named `set` bindings!
  have hchk_step : (if u2l > v2h then true
    else if u2h * k * D < sl * sl || v2h * k * D < sl * sl then true
    else if u2l * D > g2HiD2 || v2l * D > g2HiD2 then true
    else if ul > uh || vl > vh then true
    else if rcUNum ≤ 0 || rcVNum ≤ 0 then true
    else if u4l > u4h || v4l > v4h then true
    else if Wnum ≤ 0 then true
    else decide (2 * (logUBInt (2 * sh).toNat D.toNat +
      (Nm1z * logUBInt rcUNum.toNat (Nm1z * D2).toNat + Nm1z * logUBInt rcVNum.toNat (Nm1z * D2).toNat) -
      varLb + AhalfUb) + Qz * logUBInt Wnum.toNat (Qz * Wden).toNat < 2 * targetLn)) = true := hchk
  simp only [hn1, hn3, hn4, hn5, hn6, hn7, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk_step
  split_ifs at hchk_step with hc2
  · exact absurd hc2 hn2
  simp only [decide_eq_true_eq] at hchk_step
  have hchk_r : (2 : ℝ) * ((logUBInt (2 * sh).toNat D.toNat : ℝ) +
      ((Nm1z : ℝ) * (logUBInt rcUNum.toNat (Nm1z * D2).toNat : ℝ) +
       (Nm1z : ℝ) * (logUBInt rcVNum.toNat (Nm1z * D2).toNat : ℝ)) -
      (varLb : ℝ) + (AhalfUb : ℝ)) +
      (Qz : ℝ) * (logUBInt Wnum.toNat (Qz * Wden).toNat : ℝ) <
      2 * (targetLn : ℝ) := by
    have hr : ((2 * (logUBInt (2 * sh).toNat D.toNat +
        (Nm1z * logUBInt rcUNum.toNat (Nm1z * D2).toNat + Nm1z * logUBInt rcVNum.toNat (Nm1z * D2).toNat) -
        varLb + AhalfUb) + Qz * logUBInt Wnum.toNat (Qz * Wden).toNat : ℤ) : ℝ) < ((2 * targetLn : ℤ) : ℝ) := by
      exact_mod_cast hchk_step
    push_cast at hr; exact hr
  have hNm1r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by rw [← hNm1z_eq]; exact_mod_cast (le_of_lt hNm1z_pos)
  have hQr_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ m - 1) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hrcU_log hNm1r_nn
  have h2 := mul_le_mul_of_nonneg_left hrcV_log hNm1r_nn
  have h3 := mul_le_mul_of_nonneg_left hWQ_log hQr_nn
  rw [hNm1z_eq, hQz_eq] at hchk_r
  have hlog_lt : Real.log (phiNormProd u v) ≤ (targetLn : ℝ) / 1000000 := by
    have hdiv_chk := div_lt_div_of_pos_right hchk_r (by norm_num : (0 : ℝ) < 1000000)
    linarith [hlog_master, h2sh_log, h1, h2, h3, hvarLb_le, hAhalf_le]
  calc phiNormProd u v = Real.exp (Real.log (phiNormProd u v)) := (Real.exp_log hPhi_pos).symm
    _ ≤ Real.exp ((targetLn : ℝ) / 1000000) := Real.exp_le_exp.mpr hlog_lt

/-- Structural induction proving soundness of `checkTree3` on any `SplitTree3`. -/
private lemma checkTree3_sound {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    {jSlab lamNum lamDen a1Num a2Num a3Num aDen targetLn : ℤ}
    (hj1 : 1 ≤ jSlab) (hjk : jSlab < (m + 1 : ℤ))
    (hH : IsValidHermite lamNum lamDen a1Num a2Num a3Num aDen)
    (hlam_le : lamNum ≤ lamDen) (haden_le : aDen ≤ 100000) (hlamd_le : lamDen ≤ 10000)
    {u v : Fin (m + 1) → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS_eq : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j)
    (hUV : ∑ j : Fin (m + 1), (u j) ^ 2 ≤ ∑ j : Fin (m + 1), (v j) ^ 2) :
    ∀ (t : SplitTree3) (sl sh u2l u2h v2l v2h : ℤ),
      jSlab * 4096 ≤ sl → sh ≤ (jSlab + 1) * 4096 → sl ≤ sh →
      checkTree3 (m + 1 : ℤ) jSlab 4096 lamNum lamDen a1Num a2Num a3Num aDen targetLn t sl sh u2l u2h v2l v2h = true →
      (sl : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), u j → ∑ j : Fin (m + 1), u j ≤ (sh : ℝ) / 4096 →
      (u2l : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), (u j) ^ 2 → ∑ j : Fin (m + 1), (u j) ^ 2 ≤ (u2h : ℝ) / 4096 →
      (v2l : ℝ) / 4096 ≤ ∑ j : Fin (m + 1), (v j) ^ 2 → ∑ j : Fin (m + 1), (v j) ^ 2 ≤ (v2h : ℝ) / 4096 →
      phiNormProd u v ≤ Real.exp ((targetLn : ℝ) / 1000000)
  | .L, sl, sh, u2l, u2h, v2l, v2h, h1, h2, h3, hchk, hSl, hSh, hUl, hUh, hVl, hVh =>
      checkBox3_sound hm1 hm6 hj1 hjk h1 h2 h3 hH hlam_le haden_le hlamd_le hchk
        hu0 hu1 hv0 hv1 hS_eq hUV hSl hSh hUl hUh hVl hVh
  | .S mid lo hi, sl, sh, u2l, u2h, v2l, v2h, h1, h2, _, hchk, hSl, hSh, hUl, hUh, hVl, hVh => by
      unfold checkTree3 at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hm_lo, hm_hi⟩, hlo⟩, hhi⟩
      rcases le_total (∑ j : Fin (m + 1), u j) ((mid : ℝ) / 4096) with hle | hge
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          lo sl mid u2l u2h v2l v2h h1 (by omega) hm_lo hlo hSl hle hUl hUh hVl hVh
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          hi mid sh u2l u2h v2l v2h (by omega) h2 hm_hi hhi hge hSh hUl hUh hVl hVh
  | .U mid lo hi, sl, sh, u2l, u2h, v2l, v2h, h1, h2, h3, hchk, hSl, hSh, hUl, hUh, hVl, hVh => by
      unfold checkTree3 at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hlo⟩, hhi⟩
      rcases le_total (∑ j : Fin (m + 1), (u j) ^ 2) ((mid : ℝ) / 4096) with hle | hge
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          lo sl sh u2l mid v2l v2h h1 h2 h3 hlo hSl hSh hUl hle hVl hVh
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          hi sl sh mid u2h v2l v2h h1 h2 h3 hhi hSl hSh hge hUh hVl hVh
  | .V mid lo hi, sl, sh, u2l, u2h, v2l, v2h, h1, h2, h3, hchk, hSl, hSh, hUl, hUh, hVl, hVh => by
      unfold checkTree3 at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hlo⟩, hhi⟩
      rcases le_total (∑ j : Fin (m + 1), (v j) ^ 2) ((mid : ℝ) / 4096) with hle | hge
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          lo sl sh u2l u2h v2l mid h1 h2 h3 hlo hSl hSh hUl hUh hVl hle
      · exact checkTree3_sound hm1 hm6 hj1 hjk hH hlam_le haden_le hlamd_le hu0 hu1 hv0 hv1 hS_eq hUV
          hi sl sh u2l u2h mid v2h h1 h2 h3 hhi hSl hSh hUl hUh hge hVh

/-! ### Part 6: Symmetry, Slab `[0, 1]` Analytic Cap, Log Target Bridges & Headline Theorems -/

private lemma phiNormProd_symm {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j) :
    phiNormProd u v = phiNormProd v u := by
  dsimp only [phiNormProd]
  rw [hS]
  have hint : ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
      ∏ σ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
        |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| =
      ∏ σ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
      ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
        |(halfSignSum σ v) ^ 2 - (halfSignSum τ u) ^ 2| := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl; intro σ _
    apply Finset.prod_congr rfl; intro τ _
    exact abs_sub_comm _ _
  rw [hint]; ring

/-- Analytic slab `[0, 1]` bound: whenever `S = ∑ u_j ≤ 1`, `Φ_k(u, v) ≤ 2` for ALL `k ≥ 1`! -/
private lemma phiNormProd_le_two_of_sum_le_one {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j)
    (hS1 : ∑ j : Fin (m + 1), u j ≤ 1) :
    phiNormProd u v ≤ 2 := by
  dsimp only [phiNormProd]
  set S := ∑ j : Fin (m + 1), u j
  have hSv : S = ∑ j : Fin (m + 1), v j := hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hu0 j
  have hS2 : S ^ 2 ≤ 1 := by nlinarith
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  have hrow : ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun τ _ => by rw [hSv]; linarith [halfSignSum_sq_le_sum_sq τ hv0])
      (fun τ _ => by nlinarith [sq_nonneg (halfSignSum τ v)])
  have hcol : ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun τ _ => by linarith [halfSignSum_sq_le_sum_sq τ hu0])
      (fun τ _ => by nlinarith [sq_nonneg (halfSignSum τ u)])
  have hint : ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (fun τ _ => Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun σ _ => by
        have h1 := halfSignSum_sq_le_sum_sq τ hu0
        have h2 : (halfSignSum σ v) ^ 2 ≤ S ^ 2 := hSv ▸ halfSignSum_sq_le_sum_sq σ hv0
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (halfSignSum τ u), sq_nonneg (halfSignSum σ v)]))
  have hrow0 : 0 ≤ ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) :=
    Finset.prod_nonneg fun τ _ => by rw [hSv]; linarith [halfSignSum_sq_le_sum_sq τ hv0]
  have hcol0 : 0 ≤ ∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2) :=
    Finset.prod_nonneg fun τ _ => by linarith [halfSignSum_sq_le_sum_sq τ hu0]
  have hint0 : 0 ≤ ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h12 : (2 * S) * (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) ≤ 2 * 1 :=
    mul_le_mul (by linarith) hrow hrow0 (by norm_num)
  have h123 : (2 * S) * (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) *
      (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) ≤ 2 * 1 :=
    mul_le_mul (by linarith) hcol hcol0 (by norm_num)
  have h1234 : (2 * S) * (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) *
      (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) *
      (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|) ≤ 2 * 1 :=
    mul_le_mul (by linarith) hint hint0 (by norm_num)
  linarith

/-- Helper: given `S ∈ [j, j+1]`, automatically bounds `U₂, V₂ ∈ [⌊j²·4096/k⌋/4096, (j+1)]`. -/
private lemma slab_u2_bounds {m : ℕ} {u : Fin (m + 1) → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    {j : ℕ} (hS1 : (j : ℝ) ≤ ∑ i : Fin (m + 1), u i) (hS2 : ∑ i : Fin (m + 1), u i ≤ (j : ℝ) + 1) :
    (((j * j * 4096 / (m + 1) : ℕ) : ℤ) : ℝ) / 4096 ≤ ∑ i : Fin (m + 1), (u i) ^ 2 ∧
    ∑ i : Fin (m + 1), (u i) ^ 2 ≤ (((j + 1) * 4096 : ℤ) : ℝ) / 4096 := by
  constructor
  · have hcs := cauchy_s_sq_le_k_u2 u
    have hsq : (j : ℝ) ^ 2 ≤ (∑ i : Fin (m + 1), u i) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hS1 2
    have hdiv : ((j * j * 4096 / (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 * 4096 := by
      have hn : (j * j * 4096 / (m + 1)) * (m + 1) ≤ j * j * 4096 := Nat.div_mul_le_self _ _
      have hr : (((j * j * 4096 / (m + 1)) * (m + 1) : ℕ) : ℝ) ≤ ((j * j * 4096 : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at hr ⊢; linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [Int.cast_natCast]
    nlinarith only [hcs, hsq, hdiv, hm_pos]
  · have hle : ∑ i : Fin (m + 1), (u i) ^ 2 ≤ ∑ i : Fin (m + 1), u i := (moment_chain_unit hu0 hu1).2.2.1
    push_cast; linarith

private lemma log_two_ge_9 : (69314718055 : ℝ) / 100000000000 ≤ Real.log 2 := by
  have h2 : (2 : ℝ) = ((1 + 1 / 9) / (1 - 1 / 9)) ^ 3 * ((1 + 3 / 253) / (1 - 3 / 253)) := by norm_num
  rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h1 := log_one_add_div_one_sub_ge (y := 1 / 9) (by norm_num) (by norm_num)
  have h2' := log_one_add_div_one_sub_ge (y := 3 / 253) (by norm_num) (by norm_num)
  norm_num at h1 h2' ⊢; linarith

/-- Exact 10-digit lower bound on `Real.log 10` (`23025850929 / 10^10 < Real.log 10`). -/
private lemma log_ten_ge : (23025850929 : ℝ) / 10000000000 ≤ Real.log 10 := by
  have h10 : (10 : ℝ) = 2 ^ 3 * ((1 + 1 / 9) / (1 - 1 / 9)) := by norm_num
  rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := log_two_ge_9
  have h54 := log_one_add_div_one_sub_ge (y := 1 / 9) (by norm_num) (by norm_num)
  norm_num at h54 ⊢; linarith

private lemma exp_target_le_mant_rpow {targetLn : ℤ} {mant : ℝ} {exp10 : ℝ}
    (hmant : 0 < mant) (hlog : (targetLn : ℝ) / 1000000 ≤ Real.log mant + exp10 * Real.log 10) :
    Real.exp ((targetLn : ℝ) / 1000000) ≤ mant * (10 : ℝ) ^ exp10 := by
  have hrhs : Real.log (mant * (10 : ℝ) ^ exp10) = Real.log mant + exp10 * Real.log 10 := by
    rw [Real.log_mul (ne_of_gt hmant) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) exp10)),
        Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
  rw [← hrhs] at hlog
  calc Real.exp ((targetLn : ℝ) / 1000000) ≤ Real.exp (Real.log (mant * (10 : ℝ) ^ exp10)) := Real.exp_le_exp.mpr hlog
    _ = mant * (10 : ℝ) ^ exp10 := Real.exp_log (mul_pos hmant (Real.rpow_pos_of_pos (by norm_num) exp10))

private lemma log_892_ge : (6793466 : ℝ) / 1000000 ≤ Real.log 892 := by
  have h : (892 : ℝ) = 2 ^ 9 * ((1 + 95 / 351) / (1 - 95 / 351)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := log_two_ge_9
  have hr := log_one_add_div_one_sub_ge (y := 95 / 351) (by norm_num) (by norm_num)
  norm_num at hr ⊢; linarith

private lemma log_113_ge : (4727387 : ℝ) / 1000000 ≤ Real.log 113 := by
  have h : (113 : ℝ) = 2 ^ 6 * ((1 + 49 / 177) / (1 - 49 / 177)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := log_two_ge_9
  have hr := log_one_add_div_one_sub_ge (y := 49 / 177) (by norm_num) (by norm_num)
  norm_num at hr ⊢; linarith

private lemma log_142_ge : (4955827 : ℝ) / 1000000 ≤ Real.log 142 := by
  have h : (142 : ℝ) = 2 ^ 7 * ((1 + 7 / 135) / (1 - 7 / 135)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := log_two_ge_9
  have hr := log_one_add_div_one_sub_ge (y := 7 / 135) (by norm_num) (by norm_num)
  norm_num at hr ⊢; linarith

private lemma log_355_ge : (5872117 : ℝ) / 1000000 ≤ Real.log 355 := by
  have h : (355 : ℝ) = 2 ^ 8 * ((1 + 99 / 611) / (1 - 99 / 611)) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h2 := log_two_ge_9
  have hr := log_one_add_div_one_sub_ge (y := 99 / 611) (by norm_num) (by norm_num)
  norm_num at hr ⊢; linarith

/-- **PILLAR 4A-1 (`Φ₄` Sharp 6th-Moment Parseval Bound: `Φ₄ ≤ 8.92 × 10^38`)**:
    1,177× tighter than the 4th-moment Parseval ceiling (`1.05 × 10^42`). -/
theorem phi4_parseval6_le {u v : Fin 4 → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 4, u j = ∑ j : Fin 4, v j) :
    phiNormProd u v ≤ (892 : ℝ) * (10 : ℝ) ^ (36 : ℝ) := by
  have hmain : ∀ x y : Fin 4 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
      (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) → (∑ j, x j = ∑ j, y j) →
      (∑ j, (x j) ^ 2 ≤ ∑ j, (y j) ^ 2) → phiNormProd x y ≤ (892 : ℝ) * (10 : ℝ) ^ (36 : ℝ) := by
    intro x y hx0 hx1 hy0 hy1 hSxy hUV
    have htarget : Real.exp ((targetLn_k4 : ℝ) / 1000000) ≤ (892 : ℝ) * (10 : ℝ) ^ (36 : ℝ) :=
      exp_target_le_mant_rpow (by norm_num) (by
        have h1 := log_892_ge; have h2 := log_ten_ge
        dsimp only [targetLn_k4]; norm_num at h1 h2 ⊢; linarith)
    set S := ∑ j : Fin 4, x j
    have hS_le4 : S ≤ 4 := by
      have := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hx1 j
      simpa using this
    by_cases h1 : S ≤ 1
    · have h2 := phiNormProd_le_two_of_sum_le_one hx0 hy0 hSxy h1
      have hge2 : (2 : ℝ) ≤ (892 : ℝ) * (10 : ℝ) ^ (36 : ℝ) := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ (36 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        linarith
      exact le_trans h2 hge2
    · refine le_trans ?_ htarget
      push Not at h1
      by_cases h2 : S ≤ 2
      · have hu := slab_u2_bounds hx0 hx1 (j := 1) (by norm_num; linarith) (by norm_num; linarith)
        have hv := slab_u2_bounds hy0 hy1 (j := 1) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
        exact checkTree3_sound (m := 3) (by omega) (by omega) (jSlab := 1) (by omega) (by omega)
          isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
          tree_k4_j1 4096 8192 1024 8192 1024 8192 (by omega) (by omega) (by omega) tree_k4_j1_ok
          (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
          (by simpa using hv.1) (by simpa using hv.2)
      · push Not at h2
        by_cases h3 : S ≤ 3
        · have hu := slab_u2_bounds hx0 hx1 (j := 2) (by norm_num; linarith) (by norm_num; linarith)
          have hv := slab_u2_bounds hy0 hy1 (j := 2) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
          have hrun := fun (t : SplitTree3) (s0 s1 : ℤ) (hs0 : 8192 ≤ s0) (hs1 : s1 ≤ 12288) (h01 : s0 ≤ s1)
              (hok : checkTree3 4 2 4096 700 1000 7079 1775 3227 10000 targetLn_k4 t s0 s1 4096 12288 4096 12288 = true)
              (hl : (s0 : ℝ) / 4096 ≤ S) (hr : S ≤ (s1 : ℝ) / 4096) =>
            checkTree3_sound (m := 3) (by omega) (by omega) (jSlab := 2) (by omega) (by omega)
              isValidHermite_k4 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              t s0 s1 4096 12288 4096 12288 hs0 hs1 h01 hok hl hr
              (by simpa using hu.1) (by simpa using hu.2) (by simpa using hv.1) (by simpa using hv.2)
          by_cases c0 : S ≤ 8704 / 4096
          · exact hrun tree_k4_j2_c0 8192 8704 (by omega) (by omega) (by omega) tree_k4_j2_c0_ok (by norm_num; linarith) (by norm_num; linarith)
          · by_cases c1 : S ≤ 9216 / 4096
            · exact hrun tree_k4_j2_c1 8704 9216 (by omega) (by omega) (by omega) tree_k4_j2_c1_ok (by norm_num; linarith) (by norm_num; linarith)
            · by_cases c2 : S ≤ 9728 / 4096
              · exact hrun tree_k4_j2_c2 9216 9728 (by omega) (by omega) (by omega) tree_k4_j2_c2_ok (by norm_num; linarith) (by norm_num; linarith)
              · by_cases c3 : S ≤ 10240 / 4096
                · exact hrun tree_k4_j2_c3 9728 10240 (by omega) (by omega) (by omega) tree_k4_j2_c3_ok (by norm_num; linarith) (by norm_num; linarith)
                · by_cases c4 : S ≤ 10752 / 4096
                  · exact hrun tree_k4_j2_c4 10240 10752 (by omega) (by omega) (by omega) tree_k4_j2_c4_ok (by norm_num; linarith) (by norm_num; linarith)
                  · by_cases c5 : S ≤ 11264 / 4096
                    · exact hrun tree_k4_j2_c5 10752 11264 (by omega) (by omega) (by omega) tree_k4_j2_c5_ok (by norm_num; linarith) (by norm_num; linarith)
                    · by_cases c6 : S ≤ 11776 / 4096
                      · exact hrun tree_k4_j2_c6 11264 11776 (by omega) (by omega) (by omega) tree_k4_j2_c6_ok (by norm_num; linarith) (by norm_num; linarith)
                      · exact hrun tree_k4_j2_c7 11776 12288 (by omega) (by omega) (by omega) tree_k4_j2_c7_ok (by norm_num; linarith) (by norm_num; linarith)
        · push Not at h3
          have hu := slab_u2_bounds hx0 hx1 (j := 3) (by norm_num; linarith) (by norm_num; linarith)
          have hv := slab_u2_bounds hy0 hy1 (j := 3) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
          have hrun := fun (t : SplitTree3) (s0 s1 : ℤ) (hs0 : 12288 ≤ s0) (hs1 : s1 ≤ 16384) (h01 : s0 ≤ s1)
              (hok : checkTree3 4 3 4096 700 1000 7079 1775 3227 10000 targetLn_k4 t s0 s1 9216 16384 9216 16384 = true)
              (hl : (s0 : ℝ) / 4096 ≤ S) (hr : S ≤ (s1 : ℝ) / 4096) =>
            checkTree3_sound (m := 3) (by omega) (by omega) (jSlab := 3) (by omega) (by omega)
              isValidHermite_k4 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              t s0 s1 9216 16384 9216 16384 hs0 hs1 h01 hok hl hr
              (by simpa using hu.1) (by simpa using hu.2) (by simpa using hv.1) (by simpa using hv.2)
          by_cases c0 : S ≤ 12544 / 4096
          · exact hrun tree_k4_j3_c0 12288 12544 (by omega) (by omega) (by omega) tree_k4_j3_c0_ok (by norm_num; linarith) (by norm_num; linarith)
          · by_cases c1 : S ≤ 12800 / 4096
            · exact hrun tree_k4_j3_c1 12544 12800 (by omega) (by omega) (by omega) tree_k4_j3_c1_ok (by norm_num; linarith) (by norm_num; linarith)
            · by_cases c2 : S ≤ 13056 / 4096
              · exact hrun tree_k4_j3_c2 12800 13056 (by omega) (by omega) (by omega) tree_k4_j3_c2_ok (by norm_num; linarith) (by norm_num; linarith)
              · by_cases c3 : S ≤ 13312 / 4096
                · exact hrun tree_k4_j3_c3 13056 13312 (by omega) (by omega) (by omega) tree_k4_j3_c3_ok (by norm_num; linarith) (by norm_num; linarith)
                · by_cases c4 : S ≤ 13568 / 4096
                  · exact hrun tree_k4_j3_c4 13312 13568 (by omega) (by omega) (by omega) tree_k4_j3_c4_ok (by norm_num; linarith) (by norm_num; linarith)
                  · by_cases c5 : S ≤ 13824 / 4096
                    · exact hrun tree_k4_j3_c5 13568 13824 (by omega) (by omega) (by omega) tree_k4_j3_c5_ok (by norm_num; linarith) (by norm_num; linarith)
                    · by_cases c6 : S ≤ 14080 / 4096
                      · exact hrun tree_k4_j3_c6 13824 14080 (by omega) (by omega) (by omega) tree_k4_j3_c6_ok (by norm_num; linarith) (by norm_num; linarith)
                      · by_cases c7 : S ≤ 14336 / 4096
                        · exact hrun tree_k4_j3_c7 14080 14336 (by omega) (by omega) (by omega) tree_k4_j3_c7_ok (by norm_num; linarith) (by norm_num; linarith)
                        · by_cases c8 : S ≤ 14592 / 4096
                          · exact hrun tree_k4_j3_c8 14336 14592 (by omega) (by omega) (by omega) tree_k4_j3_c8_ok (by norm_num; linarith) (by norm_num; linarith)
                          · by_cases c9 : S ≤ 14848 / 4096
                            · exact hrun tree_k4_j3_c9 14592 14848 (by omega) (by omega) (by omega) tree_k4_j3_c9_ok (by norm_num; linarith) (by norm_num; linarith)
                            · by_cases c10 : S ≤ 15104 / 4096
                              · exact hrun tree_k4_j3_c10 14848 15104 (by omega) (by omega) (by omega) tree_k4_j3_c10_ok (by norm_num; linarith) (by norm_num; linarith)
                              · by_cases c11 : S ≤ 15360 / 4096
                                · exact hrun tree_k4_j3_c11 15104 15360 (by omega) (by omega) (by omega) tree_k4_j3_c11_ok (by norm_num; linarith) (by norm_num; linarith)
                                · by_cases c12 : S ≤ 15616 / 4096
                                  · exact hrun tree_k4_j3_c12 15360 15616 (by omega) (by omega) (by omega) tree_k4_j3_c12_ok (by norm_num; linarith) (by norm_num; linarith)
                                  · by_cases c13 : S ≤ 15872 / 4096
                                    · exact hrun tree_k4_j3_c13 15616 15872 (by omega) (by omega) (by omega) tree_k4_j3_c13_ok (by norm_num; linarith) (by norm_num; linarith)
                                    · by_cases c14 : S ≤ 16128 / 4096
                                      · exact hrun tree_k4_j3_c14 15872 16128 (by omega) (by omega) (by omega) tree_k4_j3_c14_ok (by norm_num; linarith) (by norm_num; linarith)
                                      · exact hrun tree_k4_j3_c15 16128 16384 (by omega) (by omega) (by omega) tree_k4_j3_c15_ok (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total (∑ j : Fin 4, (u j) ^ 2) (∑ j : Fin 4, (v j) ^ 2) with h | h
  · exact hmain u v hu0 hu1 hv0 hv1 hS h
  · rw [phiNormProd_symm hS]; exact hmain v u hv0 hv1 hu0 hu1 hS.symm h

/-- **PILLAR 4A-2 (`Φ₅` Sharp 6th-Moment Parseval Bound: `Φ₅ ≤ 1.13 × 10^202`)**:
    5.0 × 10^9× tighter than the 4th-moment Parseval ceiling (`5.71 × 10^211`). -/
theorem phi5_parseval6_le {u v : Fin 5 → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 5, u j = ∑ j : Fin 5, v j) :
    phiNormProd u v ≤ (113 : ℝ) * (10 : ℝ) ^ (200 : ℝ) := by
  have hmain : ∀ x y : Fin 5 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
      (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) → (∑ j, x j = ∑ j, y j) →
      (∑ j, (x j) ^ 2 ≤ ∑ j, (y j) ^ 2) → phiNormProd x y ≤ (113 : ℝ) * (10 : ℝ) ^ (200 : ℝ) := by
    intro x y hx0 hx1 hy0 hy1 hSxy hUV
    have htarget : Real.exp ((targetLn_k5 : ℝ) / 1000000) ≤ (113 : ℝ) * (10 : ℝ) ^ (200 : ℝ) :=
      exp_target_le_mant_rpow (by norm_num) (by
        have h1 := log_113_ge; have h2 := log_ten_ge
        dsimp only [targetLn_k5]; norm_num at h1 h2 ⊢; linarith)
    set S := ∑ j : Fin 5, x j
    have hS_le5 : S ≤ 5 := by
      have := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hx1 j
      simpa using this
    by_cases h1 : S ≤ 1
    · have h2 := phiNormProd_le_two_of_sum_le_one hx0 hy0 hSxy h1
      have hge2 : (2 : ℝ) ≤ (113 : ℝ) * (10 : ℝ) ^ (200 : ℝ) := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ (200 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        linarith
      exact le_trans h2 hge2
    · refine le_trans ?_ htarget
      push Not at h1
      by_cases h2 : S ≤ 2
      · have hu := slab_u2_bounds hx0 hx1 (j := 1) (by norm_num; linarith) (by norm_num; linarith)
        have hv := slab_u2_bounds hy0 hy1 (j := 1) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
        exact checkTree3_sound (m := 4) (by omega) (by omega) (jSlab := 1) (by omega) (by omega)
          isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
          tree_k5_j1 4096 8192 819 8192 819 8192 (by omega) (by omega) (by omega) tree_k5_j1_ok
          (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
          (by simpa using hv.1) (by simpa using hv.2)
      · push Not at h2
        by_cases h3 : S ≤ 3
        · have hu := slab_u2_bounds hx0 hx1 (j := 2) (by norm_num; linarith) (by norm_num; linarith)
          have hv := slab_u2_bounds hy0 hy1 (j := 2) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
          exact checkTree3_sound (m := 4) (by omega) (by omega) (jSlab := 2) (by omega) (by omega)
            isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
            tree_k5_j2 8192 12288 3276 12288 3276 12288 (by omega) (by omega) (by omega) tree_k5_j2_ok
            (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
            (by simpa using hv.1) (by simpa using hv.2)
        · push Not at h3
          by_cases h4 : S ≤ 4
          · have hu := slab_u2_bounds hx0 hx1 (j := 3) (by norm_num; linarith) (by norm_num; linarith)
            have hv := slab_u2_bounds hy0 hy1 (j := 3) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
            exact checkTree3_sound (m := 4) (by omega) (by omega) (jSlab := 3) (by omega) (by omega)
              isValidHermite_k5 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              tree_k5_j3 12288 16384 7372 16384 7372 16384 (by omega) (by omega) (by omega) tree_k5_j3_ok
              (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
              (by simpa using hv.1) (by simpa using hv.2)
          · push Not at h4
            have hu := slab_u2_bounds hx0 hx1 (j := 4) (by norm_num; linarith) (by norm_num; linarith)
            have hv := slab_u2_bounds hy0 hy1 (j := 4) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
            exact checkTree3_sound (m := 4) (by omega) (by omega) (jSlab := 4) (by omega) (by omega)
              isValidHermite_k5 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              tree_k5_j4 16384 20480 13107 20480 13107 20480 (by omega) (by omega) (by omega) tree_k5_j4_ok
              (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
              (by simpa using hv.1) (by simpa using hv.2)
  rcases le_total (∑ j : Fin 5, (u j) ^ 2) (∑ j : Fin 5, (v j) ^ 2) with h | h
  · exact hmain u v hu0 hu1 hv0 hv1 hS h
  · rw [phiNormProd_symm hS]; exact hmain v u hv0 hv1 hu0 hu1 hS.symm h

/-- **PILLAR 4A-3 (`Φ₆` Sharp 6th-Moment Parseval Bound: `Φ₆ ≤ 1.42 × 10^941`)**:
    1.1 × 10^58× tighter than the 4th-moment Parseval ceiling (`1.53 × 10^999`). -/
theorem phi6_parseval6_le {u v : Fin 6 → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 6, u j = ∑ j : Fin 6, v j) :
    phiNormProd u v ≤ (142 : ℝ) * (10 : ℝ) ^ (939 : ℝ) := by
  have hmain : ∀ x y : Fin 6 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
      (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) → (∑ j, x j = ∑ j, y j) →
      (∑ j, (x j) ^ 2 ≤ ∑ j, (y j) ^ 2) → phiNormProd x y ≤ (142 : ℝ) * (10 : ℝ) ^ (939 : ℝ) := by
    intro x y hx0 hx1 hy0 hy1 hSxy hUV
    have htarget : Real.exp ((targetLn_k6 : ℝ) / 1000000) ≤ (142 : ℝ) * (10 : ℝ) ^ (939 : ℝ) :=
      exp_target_le_mant_rpow (by norm_num) (by
        have h1 := log_142_ge; have h2 := log_ten_ge
        dsimp only [targetLn_k6]; norm_num at h1 h2 ⊢; linarith)
    set S := ∑ j : Fin 6, x j
    have hS_le6 : S ≤ 6 := by
      have := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) => hx1 j
      simpa using this
    by_cases h1 : S ≤ 1
    · have h2 := phiNormProd_le_two_of_sum_le_one hx0 hy0 hSxy h1
      have hge2 : (2 : ℝ) ≤ (142 : ℝ) * (10 : ℝ) ^ (939 : ℝ) :=
        calc (2 : ℝ) ≤ 142 * 1 := by norm_num
          _ ≤ 142 * (10 : ℝ) ^ (939 : ℝ) := mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num) (by norm_num)) (by norm_num)
      exact le_trans h2 hge2
    · refine le_trans ?_ htarget
      push Not at h1
      by_cases h2 : S ≤ 2
      · have hu := slab_u2_bounds hx0 hx1 (j := 1) (by norm_num; linarith) (by norm_num; linarith)
        have hv := slab_u2_bounds hy0 hy1 (j := 1) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
        exact checkTree3_sound (m := 5) (by omega) (by omega) (jSlab := 1) (by omega) (by omega)
          isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
          tree_k6_j1 4096 8192 682 8192 682 8192 (by omega) (by omega) (by omega) tree_k6_j1_ok
          (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
          (by simpa using hv.1) (by simpa using hv.2)
      · push Not at h2
        by_cases h3 : S ≤ 3
        · have hu := slab_u2_bounds hx0 hx1 (j := 2) (by norm_num; linarith) (by norm_num; linarith)
          have hv := slab_u2_bounds hy0 hy1 (j := 2) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
          exact checkTree3_sound (m := 5) (by omega) (by omega) (jSlab := 2) (by omega) (by omega)
            isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
            tree_k6_j2 8192 12288 2730 12288 2730 12288 (by omega) (by omega) (by omega) tree_k6_j2_ok
            (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
            (by simpa using hv.1) (by simpa using hv.2)
        · push Not at h3
          by_cases h4 : S ≤ 4
          · have hu := slab_u2_bounds hx0 hx1 (j := 3) (by norm_num; linarith) (by norm_num; linarith)
            have hv := slab_u2_bounds hy0 hy1 (j := 3) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
            exact checkTree3_sound (m := 5) (by omega) (by omega) (jSlab := 3) (by omega) (by omega)
              isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              tree_k6_j3 12288 16384 6144 16384 6144 16384 (by omega) (by omega) (by omega) tree_k6_j3_ok
              (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
              (by simpa using hv.1) (by simpa using hv.2)
          · push Not at h4
            by_cases h5 : S ≤ 5
            · have hu := slab_u2_bounds hx0 hx1 (j := 4) (by norm_num; linarith) (by norm_num; linarith)
              have hv := slab_u2_bounds hy0 hy1 (j := 4) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
              exact checkTree3_sound (m := 5) (by omega) (by omega) (jSlab := 4) (by omega) (by omega)
                isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
                tree_k6_j4 16384 20480 10922 20480 10922 20480 (by omega) (by omega) (by omega) tree_k6_j4_ok
                (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
                (by simpa using hv.1) (by simpa using hv.2)
            · push Not at h5
              have hu := slab_u2_bounds hx0 hx1 (j := 5) (by norm_num; linarith) (by norm_num; linarith)
              have hv := slab_u2_bounds hy0 hy1 (j := 5) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
              exact checkTree3_sound (m := 5) (by omega) (by omega) (jSlab := 5) (by omega) (by omega)
                isValidHermite_k67 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
                tree_k6_j5 20480 24576 17066 24576 17066 24576 (by omega) (by omega) (by omega) tree_k6_j5_ok
                (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
                (by simpa using hv.1) (by simpa using hv.2)
  rcases le_total (∑ j : Fin 6, (u j) ^ 2) (∑ j : Fin 6, (v j) ^ 2) with h | h
  · exact hmain u v hu0 hu1 hv0 hv1 hS h
  · rw [phiNormProd_symm hS]; exact hmain v u hv0 hv1 hu0 hu1 hS.symm h

/-- **PILLAR 4A-4 (`Φ₇` First-Ever Formal 6th-Moment Parseval Bound: `Φ₇ ≤ 3.55 × 10^4179`)**:
    First-ever machine-verified global upper bound on the 8,191-factor Galois norm product `Φ₇`. -/
theorem phi7_parseval6_le {u v : Fin 7 → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 7, u j = ∑ j : Fin 7, v j) :
    phiNormProd u v ≤ (355 : ℝ) * (10 : ℝ) ^ (4177 : ℝ) := by
  have hmain : ∀ x y : Fin 7 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
      (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) → (∑ j, x j = ∑ j, y j) →
      (∑ j, (x j) ^ 2 ≤ ∑ j, (y j) ^ 2) → phiNormProd x y ≤ (355 : ℝ) * (10 : ℝ) ^ (4177 : ℝ) := by
    intro x y hx0 hx1 hy0 hy1 hSxy hUV
    have htarget : Real.exp ((targetLn_k7 : ℝ) / 1000000) ≤ (355 : ℝ) * (10 : ℝ) ^ (4177 : ℝ) :=
      exp_target_le_mant_rpow (by norm_num) (by
        have h1 := log_355_ge; have h2 := log_ten_ge
        dsimp only [targetLn_k7]; norm_num at h1 h2 ⊢; linarith)
    set S := ∑ j : Fin 7, x j
    have hS_le7 : S ≤ 7 := by
      have := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) => hx1 j
      simpa using this
    by_cases h1 : S ≤ 1
    · have h2 := phiNormProd_le_two_of_sum_le_one hx0 hy0 hSxy h1
      have hge2 : (2 : ℝ) ≤ (355 : ℝ) * (10 : ℝ) ^ (4177 : ℝ) :=
        calc (2 : ℝ) ≤ 355 * 1 := by norm_num
          _ ≤ 355 * (10 : ℝ) ^ (4177 : ℝ) := mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num) (by norm_num)) (by norm_num)
      exact le_trans h2 hge2
    · refine le_trans ?_ htarget
      push Not at h1
      by_cases h2 : S ≤ 2
      · have hu := slab_u2_bounds hx0 hx1 (j := 1) (by norm_num; linarith) (by norm_num; linarith)
        have hv := slab_u2_bounds hy0 hy1 (j := 1) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
        exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 1) (by omega) (by omega)
          isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
          tree_k7_j1 4096 8192 585 8192 585 8192 (by omega) (by omega) (by omega) tree_k7_j1_ok
          (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
          (by simpa using hv.1) (by simpa using hv.2)
      · push Not at h2
        by_cases h3 : S ≤ 3
        · have hu := slab_u2_bounds hx0 hx1 (j := 2) (by norm_num; linarith) (by norm_num; linarith)
          have hv := slab_u2_bounds hy0 hy1 (j := 2) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
          exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 2) (by omega) (by omega)
            isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
            tree_k7_j2 8192 12288 2340 12288 2340 12288 (by omega) (by omega) (by omega) tree_k7_j2_ok
            (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
            (by simpa using hv.1) (by simpa using hv.2)
        · push Not at h3
          by_cases h4 : S ≤ 4
          · have hu := slab_u2_bounds hx0 hx1 (j := 3) (by norm_num; linarith) (by norm_num; linarith)
            have hv := slab_u2_bounds hy0 hy1 (j := 3) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
            exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 3) (by omega) (by omega)
              isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
              tree_k7_j3 12288 16384 5266 16384 5266 16384 (by omega) (by omega) (by omega) tree_k7_j3_ok
              (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
              (by simpa using hv.1) (by simpa using hv.2)
          · push Not at h4
            by_cases h5 : S ≤ 5
            · have hu := slab_u2_bounds hx0 hx1 (j := 4) (by norm_num; linarith) (by norm_num; linarith)
              have hv := slab_u2_bounds hy0 hy1 (j := 4) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
              exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 4) (by omega) (by omega)
                isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
                tree_k7_j4 16384 20480 9362 20480 9362 20480 (by omega) (by omega) (by omega) tree_k7_j4_ok
                (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
                (by simpa using hv.1) (by simpa using hv.2)
            · push Not at h5
              by_cases h6 : S ≤ 6
              · have hu := slab_u2_bounds hx0 hx1 (j := 5) (by norm_num; linarith) (by norm_num; linarith)
                have hv := slab_u2_bounds hy0 hy1 (j := 5) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
                exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 5) (by omega) (by omega)
                  isValidHermite_zero (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
                  tree_k7_j5 20480 24576 14628 24576 14628 24576 (by omega) (by omega) (by omega) tree_k7_j5_ok
                  (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
                  (by simpa using hv.1) (by simpa using hv.2)
              · push Not at h6
                have hu := slab_u2_bounds hx0 hx1 (j := 6) (by norm_num; linarith) (by norm_num; linarith)
                have hv := slab_u2_bounds hy0 hy1 (j := 6) (by rw [← hSxy]; norm_num; linarith) (by rw [← hSxy]; norm_num; linarith)
                exact checkTree3_sound (m := 6) (by omega) (by omega) (jSlab := 6) (by omega) (by omega)
                  isValidHermite_k67 (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1 hSxy hUV
                  tree_k7_j6 24576 28672 21065 28672 21065 28672 (by omega) (by omega) (by omega) tree_k7_j6_ok
                  (by norm_num; linarith) (by norm_num; linarith) (by simpa using hu.1) (by simpa using hu.2)
                  (by simpa using hv.1) (by simpa using hv.2)
  rcases le_total (∑ j : Fin 7, (u j) ^ 2) (∑ j : Fin 7, (v j) ^ 2) with h | h
  · exact hmain u v hu0 hu1 hv0 hv1 hS h
  · rw [phiNormProd_symm hS]; exact hmain v u hv0 hv1 hu0 hu1 hS.symm h

end SSRV5
