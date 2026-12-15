/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/K3NormBridge.lean
=======================
Pillar 1 (continued): Unconditional All-`n` Sharp Norm-Method Lower Bounds for `k = 3`:
  - `r_k3_sharp_5980`              : `1 / (5980 * n^15 * √n) ≤ |diff3 a1 a2 a3 b1 b2 b3|`
  - `r_k3_even_parity_sharp_5980`  : `16384 / (1495 * n^15 * √n) ≤ |diff3 a1 a2 a3 b1 b2 b3|`
    when `(a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2` (`16384 / 1495 = 65536 / 5980`).

Proof ingredients (100% kernel-verified, 0 `sorry`, 0 `native_decide`):
  1. Integrality of the 16-factor conjugate norm `M3` (`M3_is_int`) and exact
     even-parity `65536 = 2^16` boost (`M3_even_parity_div_65536`).
  2. Complete degeneracy elimination via Hamming-distance halving (`k3_degenerate_lower_bound`).
  3. Exact perturbation stability of `Phi3_unconstrained` (`|ΔΦ₃| ≤ 1.3 × 10¹¹ · ε`) combined
     with the strict margin theorem `phi3_exact_global_le_597995_100` (`Φ₃ ≤ 5979.95`),
     clearing EVERY `n ≥ 7` even with the `65536` boost (`65536 · 1.3e11 / (5980 · 7^16) < 0.043 < 0.05`).
  4. Exact algebraic norm lower bounds in `ℤ[√2, √3]` (`2 ≤ n ≤ 4`: `|diff3| ≥ 1/1728`) and
     `ℤ[√2, √3, √5]` (`5 ≤ n ≤ 6`: `|diff3| ≥ 1/15^7`) via `ℤ`-linear independence of
     `{1, √2, √3, √6, √5}`, clearing EVERY small `n ∈ {1..6}` with huge margin.
-/

import SSRV5.Phi3Exact5980

namespace SSRV5

set_option maxHeartbeats 500000

/-- The `k = 3` sum-of-square-roots difference `√a1 + √a2 + √a3 - (√b1 + √b2 + √b3)`. -/
noncomputable def diff3 (a1 a2 a3 b1 b2 b3 : ℕ) : ℝ :=
  Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 -
  (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3)

/-- The four signed sums `A_ε = x1 + ε₂ x2 + ε₃ x3`. -/
def A0 (x1 x2 x3 : ℝ) : ℝ := x1 + x2 + x3
def A1 (x1 x2 x3 : ℝ) : ℝ := x1 + x2 - x3
def A2 (x1 x2 x3 : ℝ) : ℝ := x1 - x2 + x3
def A3 (x1 x2 x3 : ℝ) : ℝ := x1 - x2 - x3

/-- The 16-factor conjugate norm `M3 = ∏_{i,j ∈ {0,1,2,3}} (A_i² - B_j²)`. -/
def M3_real (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  ((A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) *
  ((A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) *
  (((A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2)) *
  (((A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2)) *
  (((A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2))

noncomputable def M3 (a1 a2 a3 b1 b2 b3 : ℕ) : ℝ :=
  M3_real (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3)
          (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3)

/-- Unconstrained 16-factor conjugate product `Φ₃_unc(u, v) = |M3(u, v)| / |A0(u) - A0(v)|`. -/
def Phi3Unc (u1 u2 u3 v1 v2 v3 : ℝ) : ℝ :=
  (A0 u1 u2 u3 + A0 v1 v2 v3) *
  (|(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| * |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| *
   |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|) *
  (|(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| *
   |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) *
  (|(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| *
   |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) *
  (|(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| *
   |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|)

/-! ### Part 1: Algebraic Identities for `M3` and `Phi3Unc` -/

lemma abs_M3_real_eq (x1 x2 x3 y1 y2 y3 : ℝ) (hsum : 0 ≤ A0 x1 x2 x3 + A0 y1 y2 y3) :
    |M3_real x1 x2 x3 y1 y2 y3| =
    |A0 x1 x2 x3 - A0 y1 y2 y3| * Phi3Unc x1 x2 x3 y1 y2 y3 := by
  unfold M3_real Phi3Unc
  have hdiff : (A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2 =
      (A0 x1 x2 x3 - A0 y1 y2 y3) * (A0 x1 x2 x3 + A0 y1 y2 y3) := by ring
  rw [hdiff]
  simp only [abs_mul, abs_of_nonneg hsum]
  ring

lemma Phi3Unc_nonneg {u1 u2 u3 v1 v2 v3 : ℝ} (hsum : 0 ≤ A0 u1 u2 u3 + A0 v1 v2 v3) :
    0 ≤ Phi3Unc u1 u2 u3 v1 v2 v3 := by
  unfold Phi3Unc; positivity

lemma Phi3Unc_scale {c : ℝ} (_hc : 0 ≤ c) (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3Unc (c * u1) (c * u2) (c * u3) (c * v1) (c * v2) (c * v3) =
    c ^ 31 * Phi3Unc u1 u2 u3 v1 v2 v3 := by
  unfold Phi3Unc A0 A1 A2 A3
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have h1 : ∀ a b : ℝ, (c * a)^2 - (c * b)^2 = c^2 * (a^2 - b^2) := fun a b => by ring
  have hadd : c * u1 + c * u2 + c * u3 + (c * v1 + c * v2 + c * v3) =
      c * (u1 + u2 + u3 + (v1 + v2 + v3)) := by ring
  have hsub : ∀ s1 s2 s3 t1 t2 t3 : ℝ,
      |(c * s1 + c * s2 + c * s3)^2 - (c * t1 + c * t2 + c * t3)^2| =
      c^2 * |(s1 + s2 + s3)^2 - (t1 + t2 + t3)^2| := by
    intro s1 s2 s3 t1 t2 t3
    have : (c * s1 + c * s2 + c * s3)^2 - (c * t1 + c * t2 + c * t3)^2 =
        c^2 * ((s1 + s2 + s3)^2 - (t1 + t2 + t3)^2) := by ring
    rw [this, abs_mul, abs_of_nonneg hc2]
  have h_eq : ∀ a b c' d e f : ℝ,
      |(c * a + c * b - c * c')^2 - (c * d + c * e + c * f)^2| =
      c^2 * |(a + b - c')^2 - (d + e + f)^2| := fun a b c' d e f => by
    have : (c * a + c * b - c * c')^2 - (c * d + c * e + c * f)^2 =
        c^2 * ((a + b - c')^2 - (d + e + f)^2) := by ring
    rw [this, abs_mul, abs_of_nonneg hc2]
  have h_gen : ∀ P Q : ℝ, |(c * P)^2 - (c * Q)^2| = c^2 * |P^2 - Q^2| := fun P Q => by
    rw [h1, abs_mul, abs_of_nonneg hc2]
  have f0 : c * u1 + c * u2 + c * u3 = c * (u1 + u2 + u3) := by ring
  have f1 : c * u1 + c * u2 - c * u3 = c * (u1 + u2 - u3) := by ring
  have f2 : c * u1 - c * u2 + c * u3 = c * (u1 - u2 + u3) := by ring
  have f3 : c * u1 - c * u2 - c * u3 = c * (u1 - u2 - u3) := by ring
  have g0 : c * v1 + c * v2 + c * v3 = c * (v1 + v2 + v3) := by ring
  have g1 : c * v1 + c * v2 - c * v3 = c * (v1 + v2 - v3) := by ring
  have g2 : c * v1 - c * v2 + c * v3 = c * (v1 - v2 + v3) := by ring
  have g3 : c * v1 - c * v2 - c * v3 = c * (v1 - v2 - v3) := by ring
  rw [hadd, f0, f1, f2, f3, g0, g1, g2, g3]
  simp only [h_gen]
  ring

lemma Phi3Unc_swap (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3Unc u1 u2 u3 v1 v2 v3 = Phi3Unc v1 v2 v3 u1 u2 u3 := by
  unfold Phi3Unc
  have hab : ∀ a b : ℝ, |a - b| = |b - a| := abs_sub_comm
  rw [add_comm (A0 u1 u2 u3) (A0 v1 v2 v3)]
  simp only [hab ((A1 u1 u2 u3)^2) ((A0 v1 v2 v3)^2),
             hab ((A2 u1 u2 u3)^2) ((A0 v1 v2 v3)^2),
             hab ((A3 u1 u2 u3)^2) ((A0 v1 v2 v3)^2),
             hab ((A0 u1 u2 u3)^2) ((A1 v1 v2 v3)^2),
             hab ((A1 u1 u2 u3)^2) ((A1 v1 v2 v3)^2),
             hab ((A2 u1 u2 u3)^2) ((A1 v1 v2 v3)^2),
             hab ((A3 u1 u2 u3)^2) ((A1 v1 v2 v3)^2),
             hab ((A0 u1 u2 u3)^2) ((A2 v1 v2 v3)^2),
             hab ((A1 u1 u2 u3)^2) ((A2 v1 v2 v3)^2),
             hab ((A2 u1 u2 u3)^2) ((A2 v1 v2 v3)^2),
             hab ((A3 u1 u2 u3)^2) ((A2 v1 v2 v3)^2),
             hab ((A0 u1 u2 u3)^2) ((A3 v1 v2 v3)^2),
             hab ((A1 u1 u2 u3)^2) ((A3 v1 v2 v3)^2),
             hab ((A2 u1 u2 u3)^2) ((A3 v1 v2 v3)^2),
             hab ((A3 u1 u2 u3)^2) ((A3 v1 v2 v3)^2)]
  ring

lemma Phi3Unc_perm_u_12 (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3Unc u2 u1 u3 v1 v2 v3 = Phi3Unc u1 u2 u3 v1 v2 v3 := by
  unfold Phi3Unc A0 A1 A2 A3
  have e0 : u2 + u1 + u3 = u1 + u2 + u3 := by ring
  have e1 : u2 + u1 - u3 = u1 + u2 - u3 := by ring
  have e2 : (u2 - u1 + u3)^2 = (u1 - u2 - u3)^2 := by ring
  have e3 : (u2 - u1 - u3)^2 = (u1 - u2 + u3)^2 := by ring
  rw [e0, e1, e2, e3]; ring

lemma Phi3Unc_perm_u_23 (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3Unc u1 u3 u2 v1 v2 v3 = Phi3Unc u1 u2 u3 v1 v2 v3 := by
  unfold Phi3Unc A0 A1 A2 A3
  have e0 : u1 + u3 + u2 = u1 + u2 + u3 := by ring
  have e1 : u1 + u3 - u2 = u1 - u2 + u3 := by ring
  have e2 : u1 - u3 + u2 = u1 + u2 - u3 := by ring
  have e3 : u1 - u3 - u2 = u1 - u2 - u3 := by ring
  rw [e0, e1, e2, e3]; ring

private lemma exists_sorted_u_unc (u1 u2 u3 v1 v2 v3 : ℝ)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1) (hu3 : 0 ≤ u3) (hu3' : u3 ≤ 1) :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ 1 ∧
      x1 + x2 + x3 = u1 + u2 + u3 ∧ Phi3Unc x1 x2 x3 v1 v2 v3 = Phi3Unc u1 u2 u3 v1 v2 v3 := by
  rcases le_total u1 u2 with h12 | h21
  · rcases le_total u2 u3 with h23 | h32
    · exact ⟨u1, u2, u3, hu1, h12, h23, hu3', rfl, rfl⟩
    · rcases le_total u1 u3 with h13 | h31
      · exact ⟨u1, u3, u2, hu1, h13, h32, hu2', by ring, Phi3Unc_perm_u_23 u1 u2 u3 v1 v2 v3⟩
      · refine ⟨u3, u1, u2, hu3, h31, h12, hu2', by ring, ?_⟩
        rw [Phi3Unc_perm_u_12 u1 u3 u2 v1 v2 v3, Phi3Unc_perm_u_23 u1 u2 u3 v1 v2 v3]
  · rcases le_total u1 u3 with h13 | h31
    · exact ⟨u2, u1, u3, hu2, h21, h13, hu3', by ring, Phi3Unc_perm_u_12 u1 u2 u3 v1 v2 v3⟩
    · rcases le_total u2 u3 with h23 | h32
      · refine ⟨u2, u3, u1, hu2, h23, h31, hu1', by ring, ?_⟩
        rw [Phi3Unc_perm_u_23 u2 u1 u3 v1 v2 v3, Phi3Unc_perm_u_12 u1 u2 u3 v1 v2 v3]
      · refine ⟨u3, u2, u1, hu3, h32, h21, hu1', by ring, ?_⟩
        rw [Phi3Unc_perm_u_12 u2 u3 u1 v1 v2 v3, Phi3Unc_perm_u_23 u2 u1 u3 v1 v2 v3,
            Phi3Unc_perm_u_12 u1 u2 u3 v1 v2 v3]

/-- On the equal-sum locus `u0 + u1 + u2 = v0 + v1 + v2`, `Phi3Unc` coincides identically with `phi3Factored`. -/
lemma Phi3Unc_eq_phi3Factored {u0 u1 u2 v0 v1 v2 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hS : u0 + u1 + u2 = v0 + v1 + v2) :
    Phi3Unc u0 u1 u2 v0 v1 v2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  unfold Phi3Unc phi3Factored A0 A1 A2 A3
  set S := u0 + u1 + u2
  have hSu : S = u0 + u1 + u2 := rfl
  have hSv : S = v0 + v1 + v2 := hS
  have hsum : S + (v0 + v1 + v2) = 2 * S := by linarith
  have hSu0 : 0 ≤ S - u0 := by linarith
  have hSu1 : 0 ≤ S - u1 := by linarith
  have hSu2 : 0 ≤ S - u2 := by linarith
  have hSv0 : 0 ≤ S - v0 := by linarith
  have hSv1 : 0 ≤ S - v1 := by linarith
  have hSv2 : 0 ≤ S - v2 := by linarith
  have ha10 : |(u0 + u1 - u2)^2 - (v0 + v1 + v2)^2| = 4 * u2 * (S - u2) := by
    have heq : (u0 + u1 - u2)^2 - (v0 + v1 + v2)^2 = -(4 * u2 * (S - u2)) := by rw [← hSv, hSu]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have ha20 : |(u0 - u1 + u2)^2 - (v0 + v1 + v2)^2| = 4 * u1 * (S - u1) := by
    have heq : (u0 - u1 + u2)^2 - (v0 + v1 + v2)^2 = -(4 * u1 * (S - u1)) := by rw [← hSv, hSu]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have ha30 : |(u0 - u1 - u2)^2 - (v0 + v1 + v2)^2| = 4 * u0 * (S - u0) := by
    have heq : (u0 - u1 - u2)^2 - (v0 + v1 + v2)^2 = -(4 * u0 * (S - u0)) := by rw [← hSv, hSu]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have ha01 : |S^2 - (v0 + v1 - v2)^2| = 4 * v2 * (S - v2) := by
    have heq : S^2 - (v0 + v1 - v2)^2 = 4 * v2 * (S - v2) := by rw [hSv]; ring
    rw [heq, abs_of_nonneg (by positivity)]
  have ha02 : |S^2 - (v0 - v1 + v2)^2| = 4 * v1 * (S - v1) := by
    have heq : S^2 - (v0 - v1 + v2)^2 = 4 * v1 * (S - v1) := by rw [hSv]; ring
    rw [heq, abs_of_nonneg (by positivity)]
  have ha03 : |S^2 - (v0 - v1 - v2)^2| = 4 * v0 * (S - v0) := by
    have heq : S^2 - (v0 - v1 - v2)^2 = 4 * v0 * (S - v0) := by rw [hSv]; ring
    rw [heq, abs_of_nonneg (by positivity)]
  have hpair : ∀ a b : ℝ, |(S - 2 * a)^2 - (S - 2 * b)^2| = 4 * |b - a| * |S - a - b| := by
    intro a b
    have heq : (S - 2 * a)^2 - (S - 2 * b)^2 = 4 * (b - a) * (S - a - b) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have e_u0 : (u0 - u1 - u2)^2 = (S - 2 * u0)^2 := by rw [hSu]; ring
  have e_u1 : (u0 - u1 + u2)^2 = (S - 2 * u1)^2 := by rw [hSu]; ring
  have e_u2 : (u0 + u1 - u2)^2 = (S - 2 * u2)^2 := by rw [hSu]; ring
  have e_v0 : (v0 - v1 - v2)^2 = (S - 2 * v0)^2 := by rw [hSv]; ring
  have e_v1 : (v0 - v1 + v2)^2 = (S - 2 * v1)^2 := by rw [hSv]; ring
  have e_v2 : (v0 + v1 - v2)^2 = (S - 2 * v2)^2 := by rw [hSv]; ring
  rw [hsum, ha10, ha20, ha30, ha01, ha02, ha03, e_u0, e_u1, e_u2, e_v0, e_v1, e_v2]
  simp only [hpair]
  ring

lemma Phi3Unc_le_597995_100 {u0 u1 u2 v0 v1 v2 : ℝ}
    (hu0 : 0 ≤ u0) (hu0' : u0 ≤ 1) (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1)
    (hv0 : 0 ≤ v0) (hv0' : v0 ≤ 1) (hv1 : 0 ≤ v1) (hv1' : v1 ≤ 1) (hv2 : 0 ≤ v2) (hv2' : v2 ≤ 1)
    (hS : u0 + u1 + u2 = v0 + v1 + v2) :
    Phi3Unc u0 u1 u2 v0 v1 v2 ≤ 597995 / 100 := by
  by_cases hpos : 0 < u0 + u1 + u2
  · rw [Phi3Unc_eq_phi3Factored hu0 hu1 hu2 hv0 hv1 hv2 hS]
    have h := phi3_exact_global_le_597995_100
      (u := ![u0, u1, u2]) (v := ![v0, v1, v2])
      (fun i => by fin_cases i <;> simp [hu0, hu1, hu2])
      (fun i => by fin_cases i <;> simp [hu0', hu1', hu2'])
      (fun i => by fin_cases i <;> simp [hv0, hv1, hv2])
      (fun i => by fin_cases i <;> simp [hv0', hv1', hv2'])
      (by simp [Fin.sum_univ_three]; linarith)
      (by simp [Fin.sum_univ_three]; linarith)
    have hfe := phi3_factored_exact (u := ![u0, u1, u2]) (v := ![v0, v1, v2])
      (by simp [Fin.sum_univ_three]; linarith)
    simpa using hfe ▸ h
  · have h0 : u0 + u1 + u2 = 0 := by linarith
    have h0v : v0 + v1 + v2 = 0 := by linarith
    have : Phi3Unc u0 u1 u2 v0 v1 v2 = 0 := by
      unfold Phi3Unc A0; rw [h0, h0v]; ring
    rw [this]; norm_num

/-! ### Part 2: Integrality of `M3` and Even-Parity `65536 = 2^16` Boost -/

private theorem quartic_A_eq_prod (x1 x2 x3 T : ℝ) :
    ((A0 x1 x2 x3)^2 - T) * ((A1 x1 x2 x3)^2 - T) *
    ((A2 x1 x2 x3)^2 - T) * ((A3 x1 x2 x3)^2 - T) =
    ((T - (x1^2 + x2^2 + x3^2))^2 - 4 * (x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
    64 * (x1^2 * x2^2 * x3^2) * T := by
  unfold A0 A1 A2 A3; ring

theorem biquad_norm_identity (c0 c1 c2 c3 y1 y2 y3 : ℝ) :
    (c0 + c1*(y1*y2) + c2*(y1*y3) + c3*(y2*y3)) *
    (c0 + c1*(y1*y2) - c2*(y1*y3) - c3*(y2*y3)) *
    (c0 - c1*(y1*y2) + c2*(y1*y3) - c3*(y2*y3)) *
    (c0 - c1*(y1*y2) - c2*(y1*y3) + c3*(y2*y3)) =
    (c0^2 + c1^2*(y1^2*y2^2) - c2^2*(y1^2*y3^2) - c3^2*(y2^2*y3^2))^2 -
    4 * (c0*c1 - c2*c3*y3^2)^2 * (y1^2*y2^2) := by
  ring

private theorem biquad_unit_pow (y1 y2 y3 d2 d3 : ℝ)
    (hd2 : d2^2 = 1) (hd3 : d3^2 = 1) :
    let v := d2 * (y1*y2) + d3 * (y1*y3) + d2*d3 * (y2*y3)
    let q := y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2
    let p := y1^2*y2^2*y3^2
    (v^2 = q + 2*y3^2*(d2*(y1*y2)) + 2*y2^2*(d3*(y1*y3)) + 2*y1^2*(d2*d3*(y2*y3))) ∧
    (v^3 = 6*p +
      (3*q - 2*y1^2*y2^2)*(d2*(y1*y2)) +
      (3*q - 2*y1^2*y3^2)*(d3*(y1*y3)) +
      (3*q - 2*y2^2*y3^2)*(d2*d3*(y2*y3))) ∧
    (v^4 = (q^2 + 4*p*(y1^2 + y2^2 + y3^2)) +
      (4*y3^2*(q + 2*y1^2*y2^2))*(d2*(y1*y2)) +
      (4*y2^2*(q + 2*y1^2*y3^2))*(d3*(y1*y3)) +
      (4*y1^2*(q + 2*y2^2*y3^2))*(d2*d3*(y2*y3))) := by
  dsimp only
  set a := y1*y2; set b := y1*y3; set c := y2*y3
  have hv2 : (d2*a + d3*b + d2*d3*c)^2 =
      (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
      2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c) := by
    calc (d2*a + d3*b + d2*d3*c)^2
        = d2^2*a^2 + d3^2*b^2 + d2^2*d3^2*c^2 +
          2*(d2*d3^2*(b*c) + d2^2*d3*(a*c) + d2*d3*(a*b)) := by ring
      _ = 1*a^2 + 1*b^2 + 1*1*c^2 + 2*(d2*1*(b*c) + 1*d3*(a*c) + d2*d3*(a*b)) := by rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring
  refine ⟨hv2, ?_, ?_⟩
  · have h3 : (d2*a + d3*b + d2*d3*c)^3 = (d2*a + d3*b + d2*d3*c)^2 * (d2*a + d3*b + d2*d3*c) := by ring
    rw [h3, hv2]
    calc ((y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
          2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c)) * (d2*a + d3*b + d2*d3*c)
        = 2*(d2^2*y3^2*a^2 + d3^2*y2^2*b^2 + d2^2*d3^2*y1^2*c^2) +
          (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(d2*a + d3*b + d2*d3*c) +
          2*(d2*d3^2*(y2^2 + y1^2)*(b*c) + d2^2*d3*(y3^2 + y1^2)*(a*c) + d2*d3*(y3^2 + y2^2)*(a*b)) := by ring
      _ = 2*(1*y3^2*a^2 + 1*y2^2*b^2 + 1*1*y1^2*c^2) +
          (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(d2*a + d3*b + d2*d3*c) +
          2*(d2*1*(y2^2 + y1^2)*(b*c) + 1*d3*(y3^2 + y1^2)*(a*c) + d2*d3*(y3^2 + y2^2)*(a*b)) := by rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring
  · have h4 : (d2*a + d3*b + d2*d3*c)^4 = ((d2*a + d3*b + d2*d3*c)^2)^2 := by ring
    rw [h4, hv2]
    calc ((y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
          2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c))^2
        = (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)^2 +
          4*(d2^2*y3^4*a^2 + d3^2*y2^4*b^2 + d2^2*d3^2*y1^4*c^2) +
          4*(y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(y3^2*(d2*a) + y2^2*(d3*b) + y1^2*(d2*d3*c)) +
          8*(d2*d3^2*y1^2*y2^2*(b*c) + d2^2*d3*y1^2*y3^2*(a*c) + d2*d3*y2^2*y3^2*(a*b)) := by ring
      _ = (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)^2 +
          4*(1*y3^4*a^2 + 1*y2^4*b^2 + 1*1*y1^4*c^2) +
          4*(y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(y3^2*(d2*a) + y2^2*(d3*b) + y1^2*(d2*d3*c)) +
          8*(d2*1*y1^2*y2^2*(b*c) + 1*d3*y1^2*y3^2*(a*c) + d2*d3*y2^2*y3^2*(a*b)) := by rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring

/-- `M3(a1, a2, a3, b1, b2, b3)` is always an integer. -/
theorem M3_is_int (a1 a2 a3 b1 b2 b3 : ℕ) :
    ∃ m : ℤ, M3 a1 a2 a3 b1 b2 b3 = (m : ℝ) := by
  unfold M3 M3_real
  set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
  set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
  have hx1 : x1^2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
  have hx2 : x2^2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
  have hx3 : x3^2 = (a3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a3)
  have hy1 : y1^2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
  have hy2 : y2^2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
  have hy3 : y3^2 = (b3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b3)
  rw [quartic_A_eq_prod x1 x2 x3 ((A0 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A1 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A2 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A3 y1 y2 y3)^2)]
  set sa : ℤ := (a1 : ℤ) + a2 + a3
  set qa : ℤ := (a1 : ℤ)*a2 + a1*a3 + a2*a3
  set pa : ℤ := (a1 : ℤ)*a2*a3
  set sb : ℤ := (b1 : ℤ) + b2 + b3
  set qb : ℤ := (b1 : ℤ)*b2 + b1*b3 + b2*b3
  set pb : ℤ := (b1 : ℤ)*b2*b3
  set Δs : ℤ := sb - sa
  set k0 : ℤ := (Δs^2 - 4*qa)^2 - 64*pa*sb
  set k1 : ℤ := 8*Δs*(Δs^2 - 4*qa) - 128*pa
  set k2 : ℤ := 24*Δs^2 - 32*qa
  set k3 : ℤ := 32*Δs
  set C0 : ℤ := k0 + k2*qb + 6*k3*pb + 16*(qb^2 + 4*pb*sb)
  set C1 : ℤ := k1 + 2*k2*b3 + k3*(3*qb - 2*(b1:ℤ)*b2) + 64*(b3:ℤ)*(qb + 2*(b1:ℤ)*b2)
  set C2 : ℤ := k1 + 2*k2*b2 + k3*(3*qb - 2*(b1:ℤ)*b3) + 64*(b2:ℤ)*(qb + 2*(b1:ℤ)*b3)
  set C3 : ℤ := k1 + 2*k2*b1 + k3*(3*qb - 2*(b2:ℤ)*b3) + 64*(b1:ℤ)*(qb + 2*(b2:ℤ)*b3)
  have hcol : ∀ d2 d3 : ℝ, d2^2 = 1 → d3^2 = 1 →
      let T := (y1 + d2*y2 + d3*y3)^2
      ((T - (x1^2 + x2^2 + x3^2))^2 - 4*(x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
      64*(x1^2*x2^2*x3^2)*T =
      (C0:ℝ) + (C1:ℝ)*(d2*(y1*y2)) + (C2:ℝ)*(d3*(y1*y3)) + (C3:ℝ)*(d2*d3*(y2*y3)) := by
    intro d2 d3 hd2 hd3; dsimp only
    set v := d2*(y1*y2) + d3*(y1*y3) + d2*d3*(y2*y3)
    have hT : (y1 + d2*y2 + d3*y3)^2 = (sb : ℝ) + 2*v := by
      calc (y1 + d2*y2 + d3*y3)^2
          = y1^2 + d2^2*y2^2 + d3^2*y3^2 + 2*v := by simp only [v]; ring
        _ = y1^2 + 1*y2^2 + 1*y3^2 + 2*v := by rw [hd2, hd3]
        _ = (sb : ℝ) + 2*v := by rw [hy1, hy2, hy3]; simp only [sb]; push_cast; ring
    rw [hT, hx1, hx2, hx3]
    have hstep : (((sb:ℝ) + 2*v - ((a1:ℝ) + a2 + a3))^2 - 4*((a1:ℝ)*a2 + a1*a3 + a2*a3))^2 -
        64*((a1:ℝ)*a2*a3)*((sb:ℝ) + 2*v) =
        (k0:ℝ) + (k1:ℝ)*v + (k2:ℝ)*v^2 + (k3:ℝ)*v^3 + 16*v^4 := by
      simp only [k0, k1, k2, k3, Δs, sa, qa, pa, sb]; push_cast; ring
    rw [hstep]
    rcases biquad_unit_pow y1 y2 y3 d2 d3 hd2 hd3 with ⟨hv2, hv3, hv4⟩
    rw [hv2, hv3, hv4, hy1, hy2, hy3]
    simp only [C0, C1, C2, C3, sb, qb, pb, v]; push_cast; ring
  have h0 := hcol 1 1 (by norm_num) (by norm_num)
  have h1 := hcol 1 (-1) (by norm_num) (by norm_num)
  have h2 := hcol (-1) 1 (by norm_num) (by norm_num)
  have h3 := hcol (-1) (-1) (by norm_num) (by norm_num)
  unfold A0 A1 A2 A3
  have e0 : (y1 + y2 + y3)^2 = (y1 + (1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e1 : (y1 + y2 - y3)^2 = (y1 + (1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  have e2 : (y1 - y2 + y3)^2 = (y1 + (-1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e3 : (y1 - y2 - y3)^2 = (y1 + (-1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  rw [e0, e1, e2, e3, h0, h1, h2, h3]
  refine ⟨(C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
      4 * (C0*C1 - C2*C3*(b3:ℤ))^2 * ((b1:ℤ)*b2), ?_⟩
  have hbn := biquad_norm_identity (C0 : ℝ) (C1 : ℝ) (C2 : ℝ) (C3 : ℝ) y1 y2 y3
  have hrhs : ((C0:ℝ)^2 + (C1:ℝ)^2*(y1^2*y2^2) - (C2:ℝ)^2*(y1^2*y3^2) - (C3:ℝ)^2*(y2^2*y3^2))^2 -
      4*((C0:ℝ)*(C1:ℝ) - (C2:ℝ)*(C3:ℝ)*y3^2)^2*(y1^2*y2^2) =
      (((C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
        4*(C0*C1 - C2*C3*(b3:ℤ))^2*((b1:ℤ)*b2) : ℤ) : ℝ) := by
    rw [hy1, hy2, hy3]; push_cast; ring
  calc _ = ((C0:ℝ) + (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) + (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) - (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) - (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) := by ring
    _ = _ := by rw [hbn, hrhs]

/-- Exact Even-Parity `65536 = 2^16` Divisibility Boost:
    whenever `a1 + a2 + a3 ≡ b1 + b2 + b3 (mod 2)`, `65536 ∣ M3`. -/
theorem M3_even_parity_div_65536 (a1 a2 a3 b1 b2 b3 : ℕ)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2) :
    ∃ m : ℤ, M3 a1 a2 a3 b1 b2 b3 = 65536 * (m : ℝ) := by
  unfold M3 M3_real
  set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
  set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
  have hx1 : x1^2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
  have hx2 : x2^2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
  have hx3 : x3^2 = (a3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a3)
  have hy1 : y1^2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
  have hy2 : y2^2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
  have hy3 : y3^2 = (b3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b3)
  rw [quartic_A_eq_prod x1 x2 x3 ((A0 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A1 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A2 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A3 y1 y2 y3)^2)]
  set sa : ℤ := (a1 : ℤ) + a2 + a3
  set qa : ℤ := (a1 : ℤ)*a2 + a1*a3 + a2*a3
  set pa : ℤ := (a1 : ℤ)*a2*a3
  set sb : ℤ := (b1 : ℤ) + b2 + b3
  set qb : ℤ := (b1 : ℤ)*b2 + b1*b3 + b2*b3
  set pb : ℤ := (b1 : ℤ)*b2*b3
  have heven : ∃ r : ℤ, sb - sa = 2 * r := by
    refine ⟨(sb - sa) / 2, ?_⟩
    have : (sb - sa) % 2 = 0 := by simp only [sa, sb]; omega
    omega
  rcases heven with ⟨r, hr⟩
  set f0 : ℤ := r^4 - 2*qa*r^2 - 8*pa*r + qa^2 - 4*pa*sa
  set f1 : ℤ := 4*r^3 - 4*qa*r - 8*pa
  set f2 : ℤ := 6*r^2 - 2*qa
  set f3 : ℤ := 4*r
  set C0 : ℤ := f0 + f2*qb + 6*f3*pb + (qb^2 + 4*pb*sb)
  set C1 : ℤ := f1 + 2*f2*b3 + f3*(3*qb - 2*(b1:ℤ)*b2) + 4*(b3:ℤ)*(qb + 2*(b1:ℤ)*b2)
  set C2 : ℤ := f1 + 2*f2*b2 + f3*(3*qb - 2*(b1:ℤ)*b3) + 4*(b2:ℤ)*(qb + 2*(b1:ℤ)*b3)
  set C3 : ℤ := f1 + 2*f2*b1 + f3*(3*qb - 2*(b2:ℤ)*b3) + 4*(b1:ℤ)*(qb + 2*(b2:ℤ)*b3)
  have hcol16 : ∀ d2 d3 : ℝ, d2^2 = 1 → d3^2 = 1 →
      let T := (y1 + d2*y2 + d3*y3)^2
      ((T - (x1^2 + x2^2 + x3^2))^2 - 4*(x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
      64*(x1^2*x2^2*x3^2)*T =
      16 * ((C0:ℝ) + (C1:ℝ)*(d2*(y1*y2)) + (C2:ℝ)*(d3*(y1*y3)) + (C3:ℝ)*(d2*d3*(y2*y3))) := by
    intro d2 d3 hd2 hd3; dsimp only
    set v := d2*(y1*y2) + d3*(y1*y3) + d2*d3*(y2*y3)
    have hT : (y1 + d2*y2 + d3*y3)^2 = (sa : ℝ) + 2*((r : ℝ) + v) := by
      have hsb_sa : (sb : ℝ) = (sa : ℝ) + 2*(r : ℝ) := by exact_mod_cast (by linarith [hr] : sb = sa + 2*r)
      calc (y1 + d2*y2 + d3*y3)^2
          = y1^2 + d2^2*y2^2 + d3^2*y3^2 + 2*v := by simp only [v]; ring
        _ = y1^2 + 1*y2^2 + 1*y3^2 + 2*v := by rw [hd2, hd3]
        _ = (sb : ℝ) + 2*v := by rw [hy1, hy2, hy3]; simp only [sb]; push_cast; ring
        _ = (sa : ℝ) + 2*((r : ℝ) + v) := by rw [hsb_sa]; ring
    rw [hT, hx1, hx2, hx3]
    have hstep : (((sa:ℝ) + 2*((r:ℝ) + v) - ((a1:ℝ) + a2 + a3))^2 -
        4*((a1:ℝ)*a2 + a1*a3 + a2*a3))^2 -
        64*((a1:ℝ)*a2*a3)*((sa:ℝ) + 2*((r:ℝ) + v)) =
        16 * ((f0:ℝ) + (f1:ℝ)*v + (f2:ℝ)*v^2 + (f3:ℝ)*v^3 + v^4) := by
      simp only [f0, f1, f2, f3, sa, qa, pa]; push_cast; ring
    rw [hstep]
    rcases biquad_unit_pow y1 y2 y3 d2 d3 hd2 hd3 with ⟨hv2, hv3, hv4⟩
    rw [hv2, hv3, hv4, hy1, hy2, hy3]
    simp only [C0, C1, C2, C3, sb, qb, pb, v]; push_cast; ring
  have h0 := hcol16 1 1 (by norm_num) (by norm_num)
  have h1 := hcol16 1 (-1) (by norm_num) (by norm_num)
  have h2 := hcol16 (-1) 1 (by norm_num) (by norm_num)
  have h3 := hcol16 (-1) (-1) (by norm_num) (by norm_num)
  unfold A0 A1 A2 A3
  have e0 : (y1 + y2 + y3)^2 = (y1 + (1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e1 : (y1 + y2 - y3)^2 = (y1 + (1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  have e2 : (y1 - y2 + y3)^2 = (y1 + (-1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e3 : (y1 - y2 - y3)^2 = (y1 + (-1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  rw [e0, e1, e2, e3, h0, h1, h2, h3]
  refine ⟨(C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
      4 * (C0*C1 - C2*C3*(b3:ℤ))^2 * ((b1:ℤ)*b2), ?_⟩
  have hbn := biquad_norm_identity (C0 : ℝ) (C1 : ℝ) (C2 : ℝ) (C3 : ℝ) y1 y2 y3
  have hrhs : ((C0:ℝ)^2 + (C1:ℝ)^2*(y1^2*y2^2) - (C2:ℝ)^2*(y1^2*y3^2) - (C3:ℝ)^2*(y2^2*y3^2))^2 -
      4*((C0:ℝ)*(C1:ℝ) - (C2:ℝ)*(C3:ℝ)*y3^2)^2*(y1^2*y2^2) =
      (((C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
        4*(C0*C1 - C2*C3*(b3:ℤ))^2*((b1:ℤ)*b2) : ℤ) : ℝ) := by
    rw [hy1, hy2, hy3]; push_cast; ring
  calc _ = 65536 * (((C0:ℝ) + (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) + (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) - (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) - (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3))) := by ring
    _ = 65536 * _ := by rw [hbn, hrhs]

/-! ### Part 3: Degeneracy Elimination (`M3 = 0 ⇒ |diff3| ≥ 1 / (2 n √n)`) -/

private theorem two_sqrt_diff_lower (n c1 c2 : ℕ) (hn : 1 ≤ n)
    (h1 : 1 ≤ c1) (h1' : c1 ≤ n) (_h2 : 1 ≤ c2) (h2' : c2 ≤ n)
    (hne : Real.sqrt c1 - Real.sqrt c2 ≠ 0) :
    1 / (2 * Real.sqrt n) ≤ |Real.sqrt c1 - Real.sqrt c2| := by
  have hne_nat : c1 ≠ c2 := by intro h; apply hne; rw [h]; ring
  have hdiff : (1 : ℝ) ≤ |(c1 : ℝ) - c2| := by
    have hne_z : (c1 : ℤ) - c2 ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne_z
  have hprod : |(Real.sqrt c1 - Real.sqrt c2) * (Real.sqrt c1 + Real.sqrt c2)| = |(c1 : ℝ) - c2| := by
    congr 1
    have s1 := Real.sq_sqrt (Nat.cast_nonneg c1)
    have s2 := Real.sq_sqrt (Nat.cast_nonneg c2)
    nlinarith
  have hsum_pos : 0 < Real.sqrt c1 + Real.sqrt c2 := by
    have : (0 : ℝ) < Real.sqrt c1 := Real.sqrt_pos.mpr (by exact_mod_cast h1)
    linarith [Real.sqrt_nonneg (c2 : ℝ)]
  have hsum_le : Real.sqrt c1 + Real.sqrt c2 ≤ 2 * Real.sqrt n := by
    have a : Real.sqrt c1 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h1')
    have b : Real.sqrt c2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h2')
    linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [abs_mul, abs_of_pos hsum_pos] at hprod
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(c1 : ℝ) - c2| := hdiff
    _ = |Real.sqrt c1 - Real.sqrt c2| * (Real.sqrt c1 + Real.sqrt c2) := hprod.symm
    _ ≤ |Real.sqrt c1 - Real.sqrt c2| * (2 * Real.sqrt n) := by gcongr

private theorem three_sqrt_lower (n c1 c2 c3 : ℕ) (hn : 1 ≤ n)
    (h1 : 1 ≤ c1) (h1' : c1 ≤ n) (h2 : 1 ≤ c2) (h2' : c2 ≤ n)
    (_h3 : 1 ≤ c3) (h3' : c3 ≤ n)
    (hne : Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3 ≠ 0) :
    1 / (4 * (n : ℝ) * Real.sqrt n) ≤ |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
  set x1 := Real.sqrt c1; set x2 := Real.sqrt c2; set x3 := Real.sqrt c3
  have sx1 : x1^2 = c1 := Real.sq_sqrt (Nat.cast_nonneg c1)
  have sx2 : x2^2 = c2 := Real.sq_sqrt (Nat.cast_nonneg c2)
  have sx3 : x3^2 = c3 := Real.sq_sqrt (Nat.cast_nonneg c3)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx1_le : x1 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h1')
  have hx2_le : x2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h2')
  have hx3_le : x3 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h3')
  have hx1_nn : 0 ≤ x1 := Real.sqrt_nonneg _
  have hx2_nn : 0 ≤ x2 := Real.sqrt_nonneg _
  have hx3_nn : 0 ≤ x3 := Real.sqrt_nonneg _
  set Mz : ℤ := ((c1 : ℤ) + c2 - c3)^2 - 4 * (c1 : ℤ) * c2
  have hM : (Mz : ℝ) = (x1 + x2 - x3) * (x1 + x2 + x3) * ((x1 - x2)^2 - x3^2) := by
    simp only [Mz]; push_cast; rw [← sx1, ← sx2, ← sx3]; ring
  by_cases hMz : Mz = 0
  · have h0 : (x1 + x2 - x3) * (x1 + x2 + x3) * ((x1 - x2)^2 - x3^2) = 0 := by
      rw [← hM, hMz]; simp
    have hsum_pos : 0 < x1 + x2 + x3 := by
      have : 0 < x1 := Real.sqrt_pos.mpr (by exact_mod_cast h1); linarith
    have hfac : (x1 - x2)^2 - x3^2 = 0 := by
      rcases mul_eq_zero.mp h0 with h0' | h
      · rcases mul_eq_zero.mp h0' with h' | h'
        · exact absurd h' hne
        · linarith
      · exact h
    have hden : (1 : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt n := by
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1sn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1n
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (x1 - x2)^2 = x3^2) with heq | heq
    · have hval : x1 + x2 - x3 = 2 * x2 := by linarith
      have hx2_ge1 : (1 : ℝ) ≤ x2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h2)
      rw [hval, abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]; nlinarith
    · have hval : x1 + x2 - x3 = 2 * x1 := by linarith
      have hx1_ge1 : (1 : ℝ) ≤ x1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
      rw [hval, abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]; nlinarith
  · have hMz_ge : (1 : ℝ) ≤ |(Mz : ℝ)| := by exact_mod_cast Int.one_le_abs hMz
    have hsum_le : |x1 + x2 + x3| ≤ 3 * Real.sqrt n := by rw [abs_of_nonneg (by linarith)]; linarith
    have hdiff_le : |(x1 - x2)^2 - x3^2| ≤ (n : ℝ) := by
      have hsq1_le : (x1 - x2)^2 ≤ (n : ℝ) := by
        have h3 : (x1 - x2)^2 ≤ (Real.sqrt n)^2 := by nlinarith
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h3
      have hsq3_le : x3^2 ≤ (n : ℝ) := by rw [sx3]; exact_mod_cast h3'
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x3, sq_nonneg (x1 - x2)]
    rw [hM, abs_mul, abs_mul] at hMz_ge
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ |x1 + x2 - x3| * |x1 + x2 + x3| * |(x1 - x2)^2 - x3^2| := hMz_ge
      _ ≤ |x1 + x2 - x3| * (3 * Real.sqrt n) * (n : ℝ) := by
          have h12 : |x1 + x2 - x3| * |x1 + x2 + x3| ≤ |x1 + x2 - x3| * (3 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          calc |x1 + x2 - x3| * |x1 + x2 + x3| * |(x1 - x2)^2 - x3^2|
              ≤ (|x1 + x2 - x3| * (3 * Real.sqrt n)) * |(x1 - x2)^2 - x3^2| :=
                mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
            _ ≤ (|x1 + x2 - x3| * (3 * Real.sqrt n)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ ≤ |x1 + x2 - x3| * (4 * (n : ℝ) * Real.sqrt n) := by
          have : 0 ≤ |x1 + x2 - x3| * ((n : ℝ) * Real.sqrt n) := by positivity
          linarith

private def bsign (b : Bool) : ℝ := if b then 1 else -1

private theorem signed_list_lower (n : ℕ) (hn : 1 ≤ n)
    (L : List (Bool × ℕ)) (hlen : L.length ≤ 3)
    (hbounds : ∀ p ∈ L, 1 ≤ p.2 ∧ p.2 ≤ n)
    (hne : (L.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0) :
    1 / (4 * (n : ℝ) * Real.sqrt n) ≤ |(L.map (fun p => bsign p.1 * Real.sqrt p.2)).sum| := by
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1n
  have h1le : 1 / (4 * (n : ℝ) * Real.sqrt n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2to4 : 1 / (4 * (n : ℝ) * Real.sqrt n) ≤ 1 / (2 * Real.sqrt n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  match L with
  | [] => simp at hne
  | [(s1, c1)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign]
    cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | [(s1, c1), (s2, c2)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hc2 := hbounds (s2, c2) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    have hx2 : (1 : ℝ) ≤ Real.sqrt c2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc2.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign] at hne ⊢
    cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hne ⊢
    · rw [abs_of_neg (by linarith)]; linarith
    · have hne' : Real.sqrt c2 - Real.sqrt c1 ≠ 0 := by intro h; apply hne; linarith
      have hb := two_sqrt_diff_lower n c2 c1 hn hc2.1 hc2.2 hc1.1 hc1.2 hne'
      have heq : |-Real.sqrt c1 + Real.sqrt c2| = |Real.sqrt c2 - Real.sqrt c1| := by ring_nf
      linarith
    · have hne' : Real.sqrt c1 - Real.sqrt c2 ≠ 0 := by intro h; apply hne; linarith
      have hb := two_sqrt_diff_lower n c1 c2 hn hc1.1 hc1.2 hc2.1 hc2.2 hne'
      have heq : |Real.sqrt c1 + -Real.sqrt c2| = |Real.sqrt c1 - Real.sqrt c2| := by ring_nf
      linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | [(s1, c1), (s2, c2), (s3, c3)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hc2 := hbounds (s2, c2) (by simp)
    have hc3 := hbounds (s3, c3) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    have hx2 : (1 : ℝ) ≤ Real.sqrt c2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc2.1)
    have hx3 : (1 : ℝ) ≤ Real.sqrt c3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc3.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign] at hne ⊢
    cases s1 <;> cases s2 <;> cases s3 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hne ⊢
    · rw [abs_of_neg (by linarith)]; linarith
    · have hb := three_sqrt_lower n c1 c2 c3 hn hc1.1 hc1.2 hc2.1 hc2.2 hc3.1 hc3.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (-Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c3 c2 hn hc1.1 hc1.2 hc3.1 hc3.2 hc2.1 hc2.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c3 - Real.sqrt c2| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c2 c3 c1 hn hc2.1 hc2.2 hc3.1 hc3.2 hc1.1 hc1.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c2 + Real.sqrt c3 - Real.sqrt c1| := by
        congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c2 c3 c1 hn hc2.1 hc2.2 hc3.1 hc3.2 hc1.1 hc1.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (-Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c2 + Real.sqrt c3 - Real.sqrt c1| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c3 c2 hn hc1.1 hc1.2 hc3.1 hc3.2 hc2.1 hc2.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (-Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c3 - Real.sqrt c2| := by
        congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c2 c3 hn hc1.1 hc1.2 hc2.1 hc2.2 hc3.1 hc3.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
        congr 1; ring
      linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

private theorem hamming_halving_6 (n : ℕ) (hn : 1 ≤ n)
    (items : List (Bool × Bool × ℕ)) (hlen : items.length = 6)
    (hbounds : ∀ p ∈ items, 1 ≤ p.2.2 ∧ p.2.2 ≤ n)
    (hne : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum ≠ 0)
    (hzero : (items.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |(items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum| := by
  have hdiff_id : ∀ (L : List (Bool × Bool × ℕ)),
      (L.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum -
      (L.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum =
      2 * ((L.filter (fun p => p.1 != p.2.1)).map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp [bsign] at ih ⊢ <;> linarith
  have hsum_id : ∀ (L : List (Bool × Bool × ℕ)),
      (L.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum +
      (L.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum =
      2 * ((L.filter (fun p => p.1 == p.2.1)).map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp [bsign] at ih ⊢ <;> linarith
  have hpart : (items.filter (fun p => p.1 != p.2.1)).length +
      (items.filter (fun p => p.1 == p.2.1)).length = items.length := by
    clear hlen hbounds hne hzero
    induction items with
    | nil => simp
    | cons p ps ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp <;> omega
  by_cases hle : (items.filter (fun p => p.1 != p.2.1)).length ≤ 3
  · set sub := (items.filter (fun p => p.1 != p.2.1)).map (fun p => (p.1, p.2.2))
    have hsub_eq : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum =
        2 * (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum := by
      have h1 := hdiff_id items
      rw [hzero, sub_zero] at h1
      rw [h1]; congr 1
      simp only [sub, List.map_map]; rfl
    have hsub_ne : (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0 := by
      intro h; apply hne; rw [hsub_eq, h, mul_zero]
    have hsub_b : ∀ q ∈ sub, 1 ≤ q.2 ∧ q.2 ≤ n := by
      intro q hq
      simp only [sub, List.mem_map, List.mem_filter] at hq
      rcases hq with ⟨p, ⟨hp, _⟩, rfl⟩
      exact hbounds p hp
    have hb := signed_list_lower n hn sub (by simp [sub, hle]) hsub_b hsub_ne
    rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2 * (1 / (4 * (n : ℝ) * Real.sqrt n)) = 1 / (2 * (n : ℝ) * Real.sqrt n) := by ring
    linarith
  · have hle2 : (items.filter (fun p => p.1 == p.2.1)).length ≤ 3 := by omega
    set sub := (items.filter (fun p => p.1 == p.2.1)).map (fun p => (p.1, p.2.2))
    have hsub_eq : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum =
        2 * (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum := by
      have h1 := hsum_id items
      rw [hzero, add_zero] at h1
      rw [h1]; congr 1
      simp only [sub, List.map_map]; rfl
    have hsub_ne : (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0 := by
      intro h; apply hne; rw [hsub_eq, h, mul_zero]
    have hsub_b : ∀ q ∈ sub, 1 ≤ q.2 ∧ q.2 ≤ n := by
      intro q hq
      simp only [sub, List.mem_map, List.mem_filter] at hq
      rcases hq with ⟨p, ⟨hp, _⟩, rfl⟩
      exact hbounds p hp
    have hb := signed_list_lower n hn sub (by simp [sub, hle2]) hsub_b hsub_ne
    rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2 * (1 / (4 * (n : ℝ) * Real.sqrt n)) = 1 / (2 * (n : ℝ) * Real.sqrt n) := by ring
    linarith

private theorem degenerate_from_signs (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0)
    (s1 s2 s3 t1 t2 t3 : Bool)
    (hz : bsign s1 * Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3 +
          bsign t1 * Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3 = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  let items : List (Bool × Bool × ℕ) :=
    [(true, s1, a1), (true, s2, a2), (true, s3, a3),
     (false, t1, b1), (false, t2, b2), (false, t3, b3)]
  have hsum_v : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum = diff3 a1 a2 a3 b1 b2 b3 := by
    simp only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign, diff3]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    ring
  have hsum_s : (items.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum = 0 := by
    simp only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  have hb : ∀ p ∈ items, 1 ≤ p.2.2 ∧ p.2.2 ≤ n := by
    intro p hp
    simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  have res := hamming_halving_6 n hn items rfl hb (by rw [hsum_v]; exact hne) hsum_s
  rwa [hsum_v] at res

/-- Degeneracy Elimination: if `M3 = 0` and `diff3 ≠ 0`, then `|diff3| ≥ 1 / (2 n √n)`. -/
theorem k3_degenerate_lower_bound (n a1 a2 a3 b1 b2 b3 : ℕ)
    (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0)
    (hM0 : M3 a1 a2 a3 b1 b2 b3 = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hstep : ∀ s2 s3 t2 t3 : Bool,
      ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3)^2 -
       (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)^2 = 0) →
      1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
    intro s2 s3 t2 t3 hsq
    have hprod : ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3) +
                  (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)) *
                 ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3) -
                  (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with hz | hz
    · exact degenerate_from_signs n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
        hb1 hb1' hb2 hb2' hb3 hb3' hne true s2 s3 true t2 t3 (by simp [bsign] at hz ⊢; linarith)
    · exact degenerate_from_signs n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
        hb1 hb1' hb2 hb2' hb3 hb3' hne true s2 s3 false (!t2) (!t3)
        (by cases t2 <;> cases t3 <;> simp [bsign] at hz ⊢ <;> linarith)
  unfold M3 M3_real at hM0
  simp only [mul_eq_zero, A0, A1, A2, A3] at hM0
  rcases hM0 with ((((((h|h)|h)|h)|(((h|h)|h)|h))|(((h|h)|h)|h))|(((h|h)|h)|h))
  · exact hstep true true true true (by simp [bsign]; exact h)
  · exact hstep true false true true (by simp [bsign]; convert h using 2)
  · exact hstep false true true true (by simp [bsign]; convert h using 2)
  · exact hstep false false true true (by simp [bsign]; convert h using 2)
  · exact hstep true true true false (by simp [bsign]; convert h using 2)
  · exact hstep true false true false (by simp [bsign]; convert h using 2)
  · exact hstep false true true false (by simp [bsign]; convert h using 2)
  · exact hstep false false true false (by simp [bsign]; convert h using 2)
  · exact hstep true true false true (by simp [bsign]; convert h using 2)
  · exact hstep true false false true (by simp [bsign]; convert h using 2)
  · exact hstep false true false true (by simp [bsign]; convert h using 2)
  · exact hstep false false false true (by simp [bsign]; convert h using 2)
  · exact hstep true true false false (by simp [bsign]; convert h using 2)
  · exact hstep true false false false (by simp [bsign]; convert h using 2)
  · exact hstep false true false false (by simp [bsign]; convert h using 2)
  · exact hstep false false false false (by simp [bsign]; convert h using 2)

/-! ### Part 4: Perturbation Stability of `Phi3Unc` -/

private lemma prod2_lipschitz {x1 x2 y1 y2 B1 B2 d1 d2 : ℝ}
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ B1) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ B2)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ B1) (_hy2 : 0 ≤ y2) (_hy2' : y2 ≤ B2)
    (hd1 : |x1 - y1| ≤ d1) (hd2 : |x2 - y2| ≤ d2) :
    |x1 * x2 - y1 * y2| ≤ d1 * B2 + B1 * d2 := by
  have hB1 : 0 ≤ B1 := le_trans hx1 hx1'
  calc |x1 * x2 - y1 * y2| = |(x1 - y1) * x2 + y1 * (x2 - y2)| := by ring_nf
    _ ≤ |(x1 - y1) * x2| + |y1 * (x2 - y2)| := abs_add_le _ _
    _ = |x1 - y1| * x2 + y1 * |x2 - y2| := by rw [abs_mul, abs_mul, abs_of_nonneg hx2, abs_of_nonneg hy1]
    _ ≤ d1 * B2 + B1 * d2 := by
        have h1 : |x1 - y1| * x2 ≤ d1 * B2 := mul_le_mul hd1 hx2' hx2 (le_trans (abs_nonneg _) hd1)
        have h2 : y1 * |x2 - y2| ≤ B1 * d2 := mul_le_mul hy1' hd2 (abs_nonneg _) hB1
        linarith

private lemma prod4_lipschitz {x1 x2 x3 x4 y1 y2 y3 y4 B1 B2 B3 B4 d1 d2 d3 d4 : ℝ}
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ B1) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ B2)
    (hx3 : 0 ≤ x3) (hx3' : x3 ≤ B3) (hx4 : 0 ≤ x4) (hx4' : x4 ≤ B4)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ B1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ B2)
    (hy3 : 0 ≤ y3) (hy3' : y3 ≤ B3) (hy4 : 0 ≤ y4) (hy4' : y4 ≤ B4)
    (hd1 : |x1 - y1| ≤ d1) (hd2 : |x2 - y2| ≤ d2)
    (hd3 : |x3 - y3| ≤ d3) (hd4 : |x4 - y4| ≤ d4) :
    |x1 * x2 * x3 * x4 - y1 * y2 * y3 * y4| ≤
    (d1 * B2 + B1 * d2) * (B3 * B4) + (B1 * B2) * (d3 * B4 + B3 * d4) := by
  have h12 := prod2_lipschitz hx1 hx1' hx2 hx2' hy1 hy1' hy2 hy2' hd1 hd2
  have h34 := prod2_lipschitz hx3 hx3' hx4 hx4' hy3 hy3' hy4 hy4' hd3 hd4
  have hB1 : 0 ≤ B1 := le_trans hx1 hx1'
  have hB3 : 0 ≤ B3 := le_trans hx3 hx3'
  have h := prod2_lipschitz (mul_nonneg hx1 hx2) (mul_le_mul hx1' hx2' hx2 hB1)
    (mul_nonneg hx3 hx4) (mul_le_mul hx3' hx4' hx4 hB3)
    (mul_nonneg hy1 hy2) (mul_le_mul hy1' hy2' hy2 hB1)
    (mul_nonneg hy3 hy4) (mul_le_mul hy3' hy4' hy4 hB3) h12 h34
  simpa [mul_assoc] using h

private theorem Phi3Unc_perturb_u3 (u1 u2 u3 v1 v2 v3 ε : ℝ)
    (hu1 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv23 : v2 ≤ v3) (hv3 : v3 ≤ 1)
    (hε0 : 0 ≤ ε) (hεu : ε ≤ u3) (hε_small : ε ≤ 1 / 1000) :
    |Phi3Unc u1 u2 u3 v1 v2 v3 - Phi3Unc u1 u2 (u3 - ε) v1 v2 v3| ≤ (130000000000 : ℝ) * ε := by
  set u3' := u3 - ε
  have hdiff_sq : ∀ (a a' b : ℝ), |a - a'| = ε → |a| ≤ 3 → |a'| ≤ 3 →
      abs (|a^2 - b| - |a'^2 - b|) ≤ 6 * ε := by
    intro a a' b hd ha ha'
    calc abs (|a^2 - b| - |a'^2 - b|) ≤ |(a^2 - b) - (a'^2 - b)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(a - a') * (a + a')| := by ring_nf
      _ = |a - a'| * |a + a'| := abs_mul _ _
      _ ≤ ε * (|a| + |a'|) := by rw [hd]; gcongr; exact abs_add_le a a'
      _ ≤ 6 * ε := by nlinarith
  have hA0 : |A0 u1 u2 u3| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hA0' : |A0 u1 u2 u3'| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hA1 : |A1 u1 u2 u3| ≤ 1 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hA1' : |A1 u1 u2 u3'| ≤ 1 + 1/1000 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hA2 : |A2 u1 u2 u3| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hA2' : |A2 u1 u2 u3'| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hA3 : |A3 u1 u2 u3| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hA3' : |A3 u1 u2 u3'| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hB0 : |A0 v1 v2 v3| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hB1 : |A1 v1 v2 v3| ≤ 1 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hB2 : |A2 v1 v2 v3| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hB3 : |A3 v1 v2 v3| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hsq_le : ∀ (x c : ℝ), 0 ≤ c → |x| ≤ c → x^2 ≤ c^2 := by
    intro x c hc h; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  have hsub_le : ∀ (a b M : ℝ), 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a - b| ≤ M := by
    intro a b M ha ha' hb hb'; rw [abs_le]; constructor <;> linarith
  have sA0 : (A0 u1 u2 u3)^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hA0; norm_num at this; exact this
  have sA0' : (A0 u1 u2 u3')^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hA0'; norm_num at this; exact this
  have sA1 : (A1 u1 u2 u3)^2 ≤ 101/100 := by have := hsq_le _ 1 (by norm_num) hA1; rw [one_pow] at this; linarith
  have sA1' : (A1 u1 u2 u3')^2 ≤ 101/100 := by have := hsq_le _ (1+1/1000) (by norm_num) hA1'; norm_num at this; linarith
  have sA2 : (A2 u1 u2 u3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hA2; simpa using this
  have sA2' : (A2 u1 u2 u3')^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hA2'; simpa using this
  have sA3 : (A3 u1 u2 u3)^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hA3; norm_num at this; exact this
  have sA3' : (A3 u1 u2 u3')^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hA3'; norm_num at this; exact this
  have sB0 : (A0 v1 v2 v3)^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hB0; norm_num at this; exact this
  have sB1 : (A1 v1 v2 v3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hB1; simpa using this
  have sB2 : (A2 v1 v2 v3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hB2; simpa using this
  have sB3 : (A3 v1 v2 v3)^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hB3; norm_num at this; exact this
  have dA0 : |A0 u1 u2 u3 - A0 u1 u2 u3'| = ε := by unfold A0; rw [show u1+u2+u3-(u1+u2+u3') = ε by simp [u3'], abs_of_nonneg hε0]
  have dA1 : |A1 u1 u2 u3 - A1 u1 u2 u3'| = ε := by unfold A1; rw [show u1+u2-u3-(u1+u2-u3') = -ε by simp [u3'], abs_neg, abs_of_nonneg hε0]
  have dA2 : |A2 u1 u2 u3 - A2 u1 u2 u3'| = ε := by unfold A2; rw [show u1-u2+u3-(u1-u2+u3') = ε by simp [u3'], abs_of_nonneg hε0]
  have dA3 : |A3 u1 u2 u3 - A3 u1 u2 u3'| = ε := by unfold A3; rw [show u1-u2-u3-(u1-u2-u3') = -ε by simp [u3'], abs_neg, abs_of_nonneg hε0]
  have hC0 := prod4_lipschitz
    (x1 := A0 u1 u2 u3 + A0 v1 v2 v3) (x2 := |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|)
    (y1 := A0 u1 u2 u3' + A0 v1 v2 v3) (y2 := |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|)
    (B1 := 6) (B2 := 9) (B3 := 9) (B4 := 9) (d1 := ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (by unfold A0; rw [show u1+u2+u3+(v1+v2+v3)-(u1+u2+u3'+(v1+v2+v3)) = ε by simp [u3'], abs_of_nonneg hε0])
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC1 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 101/100) (B3 := 1) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC2 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 101/100) (B3 := 1) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC3 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 4) (B3 := 4) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) sB3)
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have b4 : ∀ x1 x2 x3 x4 B1 B2 B3 B4 : ℝ,
      0 ≤ x1 → x1 ≤ B1 → 0 ≤ x2 → x2 ≤ B2 → 0 ≤ x3 → x3 ≤ B3 → 0 ≤ x4 → x4 ≤ B4 →
      0 ≤ x1 * x2 * x3 * x4 ∧ x1 * x2 * x3 * x4 ≤ B1 * B2 * B3 * B4 := by
    intro x1 x2 x3 x4 B1 B2 B3 B4 h1 h1' h2 h2' h3 h3' h4 h4'
    have hB1 : 0 ≤ B1 := le_trans h1 h1'
    have hB2 : 0 ≤ B2 := le_trans h2 h2'
    have hB3 : 0 ≤ B3 := le_trans h3 h3'
    exact ⟨by positivity, mul_le_mul (mul_le_mul (mul_le_mul h1' h2' h2 hB1) h3' h3 (mul_nonneg hB1 hB2)) h4' h4
      (mul_nonneg (mul_nonneg hB1 hB2) hB3)⟩
  have hbC0 := b4 (A0 u1 u2 u3 + A0 v1 v2 v3)
    |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|
    6 9 9 9 (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
  have hbC0' := b4 (A0 u1 u2 u3' + A0 v1 v2 v3)
    |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|
    6 9 9 9 (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
  have hbC1 := b4 |(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
  have hbC1' := b4 |(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
  have hbC2 := b4 |(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
  have hbC2' := b4 |(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
  have hbC3 := b4 |(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| 9 4 4 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) sB3)
  have hbC3' := b4 |(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| 9 4 4 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) sB3)
  have hall := prod4_lipschitz hbC0.1 hbC0.2 hbC1.1 hbC1.2 hbC2.1 hbC2.2 hbC3.1 hbC3.2
    hbC0'.1 hbC0'.2 hbC1'.1 hbC1'.2 hbC2'.1 hbC2'.2 hbC3'.1 hbC3'.2 hC0 hC1 hC2 hC3
  have hphi_eq : Phi3Unc u1 u2 u3 v1 v2 v3 =
      ((A0 u1 u2 u3 + A0 v1 v2 v3) * |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) := by
    unfold Phi3Unc; ring
  have hphi'_eq : Phi3Unc u1 u2 u3' v1 v2 v3 =
      ((A0 u1 u2 u3' + A0 v1 v2 v3) * |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) := by
    unfold Phi3Unc; ring
  rw [hphi_eq, hphi'_eq]
  refine le_trans hall ?_
  linarith

/-- Perturbed global bound: for `u, v ∈ [0, 1]^3` with `|∑ u - ∑ v| ≤ 1/1000`,
    `Phi3Unc u v ≤ 5979.95 + 1.3 × 10¹¹ · |∑ u - ∑ v|`. -/
theorem Phi3Unc_perturbed_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1) (hu3 : 0 ≤ u3) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv1' : v1 ≤ 1) (hv2 : 0 ≤ v2) (hv2' : v2 ≤ 1) (hv3 : 0 ≤ v3) (hv3' : v3 ≤ 1)
    (hsmall : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 1 / 1000) :
    Phi3Unc u1 u2 u3 v1 v2 v3 ≤ 597995 / 100 + (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| := by
  have hge : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 1 → 0 ≤ a3 → a3 ≤ 1 →
      0 ≤ b1 → b1 ≤ 1 → 0 ≤ b2 → b2 ≤ 1 → 0 ≤ b3 → b3 ≤ 1 →
      b1 + b2 + b3 ≤ a1 + a2 + a3 →
      a1 + a2 + a3 - (b1 + b2 + b3) ≤ 1 / 1000 →
      Phi3Unc a1 a2 a3 b1 b2 b3 ≤ 597995 / 100 + (130000000000 : ℝ) * (a1 + a2 + a3 - (b1 + b2 + b3)) := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hle hεs
    rcases exists_sorted_u_unc a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' with
      ⟨x1, x2, x3, hx1, hx12, hx23, hx3, hsumx, hphix⟩
    rw [← hphix, Phi3Unc_swap]
    rcases exists_sorted_u_unc b1 b2 b3 x1 x2 x3 hb1 hb1' hb2 hb2' hb3 hb3' with
      ⟨y1, y2, y3, hy1, hy12, hy23, hy3, hsumy, hphiy⟩
    rw [← hphiy, Phi3Unc_swap]
    set ε := x1 + x2 + x3 - (y1 + y2 + y3)
    have hε0 : 0 ≤ ε := by simp only [ε]; linarith
    have hεs' : ε ≤ 1 / 1000 := by simp only [ε]; linarith
    by_cases hεx3 : ε ≤ x3
    · have hp := Phi3Unc_perturb_u3 x1 x2 x3 y1 y2 y3 ε hx1 hx12 hx23 hx3 hy1 hy12 hy23 hy3 hε0 hεx3 hεs'
      have h0 := Phi3Unc_le_597995_100 (u0 := x1) (u1 := x2) (u2 := x3 - ε) (v0 := y1) (v1 := y2) (v2 := y3)
        hx1 (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) hy1 (by linarith) (by linarith) (by linarith) (by linarith) hy3
        (by simp only [ε]; ring)
      have hdiff := (abs_le.mp hp).2
      have hε_eq : ε = a1 + a2 + a3 - (b1 + b2 + b3) := by simp only [ε]; linarith
      linarith
    · have hx3_tiny : x3 ≤ 1 / 1000 := by linarith
      have hy3_tiny : y3 ≤ 3 / 1000 := by linarith
      have hA0 : A0 x1 x2 x3 + A0 y1 y2 y3 ≤ 1 := by unfold A0; linarith
      have hfac : ∀ p q : ℝ, |p| ≤ 1/100 → |q| ≤ 1/100 → |p^2 - q^2| ≤ 1 := by
        intro p q hp hq
        have hp2 : p^2 ≤ (1/100 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg p) hp 2
        have hq2 : q^2 ≤ (1/100 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
      have bA0 : |A0 x1 x2 x3| ≤ 1/100 := by unfold A0; rw [abs_le]; constructor <;> linarith
      have bA1 : |A1 x1 x2 x3| ≤ 1/100 := by unfold A1; rw [abs_le]; constructor <;> linarith
      have bA2 : |A2 x1 x2 x3| ≤ 1/100 := by unfold A2; rw [abs_le]; constructor <;> linarith
      have bA3 : |A3 x1 x2 x3| ≤ 1/100 := by unfold A3; rw [abs_le]; constructor <;> linarith
      have bB0 : |A0 y1 y2 y3| ≤ 1/100 := by unfold A0; rw [abs_le]; constructor <;> linarith
      have bB1 : |A1 y1 y2 y3| ≤ 1/100 := by unfold A1; rw [abs_le]; constructor <;> linarith
      have bB2 : |A2 y1 y2 y3| ≤ 1/100 := by unfold A2; rw [abs_le]; constructor <;> linarith
      have bB3 : |A3 y1 y2 y3| ≤ 1/100 := by unfold A3; rw [abs_le]; constructor <;> linarith
      have hPhi_le1 : Phi3Unc x1 x2 x3 y1 y2 y3 ≤ 1 := by
        unfold Phi3Unc
        have f1 := hfac _ _ bA1 bB0; have f2 := hfac _ _ bA2 bB0; have f3 := hfac _ _ bA3 bB0
        have f4 := hfac _ _ bA0 bB1; have f5 := hfac _ _ bA1 bB1; have f6 := hfac _ _ bA2 bB1; have f7 := hfac _ _ bA3 bB1
        have f8 := hfac _ _ bA0 bB2; have f9 := hfac _ _ bA1 bB2; have f10 := hfac _ _ bA2 bB2; have f11 := hfac _ _ bA3 bB2
        have f12 := hfac _ _ bA0 bB3; have f13 := hfac _ _ bA1 bB3; have f14 := hfac _ _ bA2 bB3; have f15 := hfac _ _ bA3 bB3
        have h0 : 0 ≤ A0 x1 x2 x3 + A0 y1 y2 y3 := by unfold A0; linarith
        calc (A0 x1 x2 x3 + A0 y1 y2 y3) * (|_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|)
            ≤ 1 * (1 * 1 * 1) * (1 * 1 * 1 * 1) * (1 * 1 * 1 * 1) * (1 * 1 * 1 * 1) := by gcongr
          _ = 1 := by norm_num
      linarith
  by_cases hcmp : v1 + v2 + v3 ≤ u1 + u2 + u3
  · rw [abs_of_nonneg (by linarith)] at hsmall ⊢
    exact hge u1 u2 u3 v1 v2 v3 hu1 hu1' hu2 hu2' hu3 hu3' hv1 hv1' hv2 hv2' hv3 hv3' hcmp hsmall
  · rw [Phi3Unc_swap, abs_sub_comm] at *
    rw [abs_of_nonneg (by linarith)] at hsmall ⊢
    exact hge v1 v2 v3 u1 u2 u3 hv1 hv1' hv2 hv2' hv3 hv3' hu1 hu1' hu2 hu2' hu3 hu3' (le_of_not_ge hcmp) hsmall

/-! ### Part 5: Exact Algebraic Norms in `ℤ[√2, √3]` (`n ≤ 4`) and `ℤ[√2, √3, √5]` (`n ≤ 6`) -/

/-- Descent helper: if `p ∈ {2, 3, 5}` and `a^2 = p * b^2` for `a, b : ℤ`, then `a = 0 ∧ b = 0`. -/
private lemma sq_eq_prime_mul_sq {p : ℤ} (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → a ^ 2 = p * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hle _
    omega
  | succ m ih =>
    intro a b hle hsq
    have hdvd : p ∣ a := by
      rcases hp with rfl | rfl | rfl
      · have hmod : (a % 2) ^ 2 % 2 = 0 := by
          have : (a ^ 2) % 2 = 0 := by rw [hsq]; omega
          simpa [sq, Int.mul_emod] using this
        have : a % 2 = 0 := by
          have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
          have h1 : a % 2 < 2 := Int.emod_lt_of_pos a (by norm_num)
          interval_cases (a % 2) <;> omega
        exact Int.dvd_of_emod_eq_zero this
      · have hmod : (a % 3) ^ 2 % 3 = 0 := by
          have : (a ^ 2) % 3 = 0 := by rw [hsq]; omega
          simpa [sq, Int.mul_emod] using this
        have : a % 3 = 0 := by
          have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
          have h1 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
          interval_cases (a % 3) <;> omega
        exact Int.dvd_of_emod_eq_zero this
      · have hmod : (a % 5) ^ 2 % 5 = 0 := by
          have : (a ^ 2) % 5 = 0 := by rw [hsq]; omega
          simpa [sq, Int.mul_emod] using this
        have : a % 5 = 0 := by
          have h0 : 0 ≤ a % 5 := Int.emod_nonneg a (by norm_num)
          have h1 : a % 5 < 5 := Int.emod_lt_of_pos a (by norm_num)
          interval_cases (a % 5) <;> omega
        exact Int.dvd_of_emod_eq_zero this
    rcases hdvd with ⟨a', rfl⟩
    have hsq' : b ^ 2 = p * a' ^ 2 := by
      have hp0 : p ≠ 0 := by rcases hp with rfl | rfl | rfl <;> norm_num
      have : p * (p * a' ^ 2) = p * b ^ 2 := by linarith
      exact (mul_left_cancel₀ hp0 this).symm
    by_cases h0 : a' = 0 ∧ b = 0
    · exact ⟨by rw [h0.1]; ring, h0.2⟩
    · have hlt : b.natAbs + a'.natAbs ≤ m := by
        have hp2 : 2 ≤ p.natAbs := by rcases hp with rfl | rfl | rfl <;> decide
        have ha : (p * a').natAbs = p.natAbs * a'.natAbs := Int.natAbs_mul p a'
        by_cases ha' : a' = 0
        · subst ha'; have hb0 : b = 0 := by nlinarith
          exact absurd ⟨rfl, hb0⟩ h0
        · have : 1 ≤ a'.natAbs := Int.natAbs_pos.mpr ha'
          nlinarith
      have hres := ih b a' hlt hsq'
      exact ⟨by rw [hres.2]; ring, hres.1⟩

private lemma linindep_sqrt2 (a b : ℤ) (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0) : a = 0 ∧ b = 0 := by
  have hsq_r : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (a : ℝ) = -(b : ℝ) * Real.sqrt 2 := by linarith
    rw [this]; nlinarith [h2]
  have hsq : a ^ 2 = 2 * b ^ 2 := by exact_mod_cast hsq_r
  exact sq_eq_prime_mul_sq (Or.inl rfl) (a.natAbs + b.natAbs) a b le_rfl hsq

private lemma quad3_descent :
    ∀ n : ℕ, ∀ c0 c1 c2 c3 : ℤ,
      c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs ≤ n →
      c0 ^ 2 + 2 * c1 ^ 2 = 3 * (c2 ^ 2 + 2 * c3 ^ 2) →
      c0 * c1 = 3 * (c2 * c3) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  intro n
  induction n with
  | zero => intro c0 c1 c2 c3 hle _ _; omega
  | succ m ih =>
    intro c0 c1 c2 c3 hle hsq hprod
    have hmod3 : ((c0 % 3) ^ 2 + 2 * (c1 % 3) ^ 2) % 3 = 0 := by
      have : (c0 ^ 2 + 2 * c1 ^ 2) % 3 = 0 := by rw [hsq]; omega
      have h1 : (c0 ^ 2 + 2 * c1 ^ 2) % 3 = ((c0 % 3) ^ 2 + 2 * (c1 % 3) ^ 2) % 3 := by
        simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
      linarith
    have hprod3 : ((c0 % 3) * (c1 % 3)) % 3 = 0 := by
      have : (c0 * c1) % 3 = 0 := by rw [hprod]; omega
      rwa [Int.mul_emod] at this
    have hmod_pair : ∀ a b : ℤ, 0 ≤ a → a < 3 → 0 ≤ b → b < 3 →
        (a ^ 2 + 2 * b ^ 2) % 3 = 0 → (a * b) % 3 = 0 → a = 0 ∧ b = 0 := by
      intro a b ha0 ha3 hb0 hb3 h1 h2
      interval_cases a <;> interval_cases b <;> omega
    have ⟨hc0_0, hc1_0⟩ := hmod_pair (c0 % 3) (c1 % 3)
      (Int.emod_nonneg c0 (by norm_num)) (Int.emod_lt_of_pos c0 (by norm_num))
      (Int.emod_nonneg c1 (by norm_num)) (Int.emod_lt_of_pos c1 (by norm_num)) hmod3 hprod3
    have hc0_3 : 3 ∣ c0 := Int.dvd_of_emod_eq_zero hc0_0
    have hc1_3 : 3 ∣ c1 := Int.dvd_of_emod_eq_zero hc1_0
    rcases hc0_3 with ⟨a0, rfl⟩
    rcases hc1_3 with ⟨a1, rfl⟩
    have hsq' : c2 ^ 2 + 2 * c3 ^ 2 = 3 * (a0 ^ 2 + 2 * a1 ^ 2) := by linarith
    have hprod' : c2 * c3 = 3 * (a0 * a1) := by linarith
    by_cases hz : a0 = 0 ∧ a1 = 0
    · rcases hz with ⟨rfl, rfl⟩
      have h23 : c2 ^ 2 + 2 * c3 ^ 2 = 0 := by linarith
      have hc2 : c2 = 0 := by nlinarith
      have hc3 : c3 = 0 := by nlinarith
      exact ⟨rfl, rfl, hc2, hc3⟩
    · have hlt : c2.natAbs + c3.natAbs + a0.natAbs + a1.natAbs ≤ m := by
        have h3a0 : (3 * a0).natAbs = 3 * a0.natAbs := Int.natAbs_mul 3 a0
        have h3a1 : (3 * a1).natAbs = 3 * a1.natAbs := Int.natAbs_mul 3 a1
        have hpos : 1 ≤ a0.natAbs + a1.natAbs := by
          by_contra hc; push Not at hc
          have : a0 = 0 ∧ a1 = 0 := by omega
          exact hz this
        omega
      rcases ih c2 c3 a0 a1 hlt hsq' hprod' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩

private lemma linindep_sqrt2_sqrt3 (c0 c1 c2 c3 : ℤ)
    (h : (c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 + (c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2) ^ 2 = 3 * ((c2 : ℝ) + (c3 : ℝ) * Real.sqrt 2) ^ 2 := by
    have h1 : (c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 = -((c2 : ℝ) + (c3 : ℝ) * Real.sqrt 2) * Real.sqrt 3 := by linarith
    rw [h1, mul_pow, neg_pow_two, h3]; ring
  have hlin : ((c0 ^ 2 + 2 * c1 ^ 2 - 3 * c2 ^ 2 - 6 * c3 ^ 2 : ℤ) : ℝ) +
      ((2 * c0 * c1 - 6 * c2 * c3 : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    have hexp : ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2) ^ 2 - 3 * ((c2 : ℝ) + (c3 : ℝ) * Real.sqrt 2) ^ 2 =
        ((c0 : ℝ) ^ 2 + (c1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - 3 * (c2 : ℝ) ^ 2 - 3 * (c3 : ℝ) ^ 2 * Real.sqrt 2 ^ 2) +
        (2 * (c0 : ℝ) * (c1 : ℝ) - 6 * (c2 : ℝ) * (c3 : ℝ)) * Real.sqrt 2 := by ring
    rw [h2] at hexp; linarith
  have ⟨h0, h1⟩ := linindep_sqrt2 _ _ hlin
  exact quad3_descent (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs) c0 c1 c2 c3 le_rfl (by linarith) (by linarith)

private lemma mul_sq_eq_5_sq {k : ℤ} (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) :
    ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → k * a ^ 2 = 5 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero => intro a b hle _; omega
  | succ m ih =>
    intro a b hle hsq
    have h5a : 5 ∣ a := by
      have hmod : (k * (a % 5) ^ 2) % 5 = 0 := by
        have : (k * a ^ 2) % 5 = 0 := by rw [hsq]; omega
        have h1 : (k * a ^ 2) % 5 = (k * (a % 5) ^ 2) % 5 := by
          simp only [sq, Int.mul_emod, Int.emod_emod]
        linarith
      have h0 : 0 ≤ a % 5 := Int.emod_nonneg a (by norm_num)
      have h1 : a % 5 < 5 := Int.emod_lt_of_pos a (by norm_num)
      have : a % 5 = 0 := by
        rcases hk with rfl | rfl | rfl | rfl <;> interval_cases (a % 5) <;> omega
      exact Int.dvd_of_emod_eq_zero this
    rcases h5a with ⟨a', rfl⟩
    have h5b : 5 ∣ b := by
      have hsq2 : b ^ 2 = 5 * (k * a' ^ 2) := by linarith
      have hmod : (b % 5) ^ 2 % 5 = 0 := by
        have : (b ^ 2) % 5 = 0 := by rw [hsq2]; omega
        simpa [sq, Int.mul_emod] using this
      have h0 : 0 ≤ b % 5 := Int.emod_nonneg b (by norm_num)
      have h1 : b % 5 < 5 := Int.emod_lt_of_pos b (by norm_num)
      have : b % 5 = 0 := by interval_cases (b % 5) <;> omega
      exact Int.dvd_of_emod_eq_zero this
    rcases h5b with ⟨b', rfl⟩
    have hsq' : k * a' ^ 2 = 5 * b' ^ 2 := by linarith
    by_cases hz : a' = 0 ∧ b' = 0
    · exact ⟨by rw [hz.1]; ring, by rw [hz.2]; ring⟩
    · have hlt : a'.natAbs + b'.natAbs ≤ m := by
        have ha : (5 * a').natAbs = 5 * a'.natAbs := Int.natAbs_mul 5 a'
        have hb : (5 * b').natAbs = 5 * b'.natAbs := Int.natAbs_mul 5 b'
        have hpos : 1 ≤ a'.natAbs + b'.natAbs := by
          by_contra hc; push Not at hc
          have : a' = 0 ∧ b' = 0 := by omega
          exact hz this
        omega
      rcases ih a' b' hlt hsq' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma linindep_sqrt2_sqrt3_sqrt5 (c0 c1 c2 c3 c4 : ℤ)
    (h : (c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 +
         (c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) + (c4 : ℝ) * Real.sqrt 5 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 +
      (c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 = 5 * (c4 : ℝ) ^ 2 := by
    have h1 : (c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 +
        (c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = -(c4 : ℝ) * Real.sqrt 5 := by linarith
    rw [h1, mul_pow, neg_pow_two, h5]; ring
  have hlin : ((c0 ^ 2 + 2 * c1 ^ 2 + 3 * c2 ^ 2 + 6 * c3 ^ 2 - 5 * c4 ^ 2 : ℤ) : ℝ) +
      ((2 * c0 * c1 + 6 * c2 * c3 : ℤ) : ℝ) * Real.sqrt 2 +
      ((2 * c0 * c2 + 4 * c1 * c3 : ℤ) : ℝ) * Real.sqrt 3 +
      ((2 * c0 * c3 + 2 * c1 * c2 : ℤ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = 0 := by
    push_cast
    have hexp : ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 +
        (c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 =
        ((c0 : ℝ) ^ 2 + (c1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 + (c2 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 +
         (c3 : ℝ) ^ 2 * (Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2)) +
        (2 * (c0 : ℝ) * (c1 : ℝ) + 2 * (c2 : ℝ) * (c3 : ℝ) * Real.sqrt 3 ^ 2) * Real.sqrt 2 +
        (2 * (c0 : ℝ) * (c2 : ℝ) + 2 * (c1 : ℝ) * (c3 : ℝ) * Real.sqrt 2 ^ 2) * Real.sqrt 3 +
        (2 * (c0 : ℝ) * (c3 : ℝ) + 2 * (c1 : ℝ) * (c2 : ℝ)) * (Real.sqrt 2 * Real.sqrt 3) := by ring
    rw [hexp, h2, h3] at hsq
    linarith
  rcases linindep_sqrt2_sqrt3 _ _ _ _ hlin with ⟨e0, e1, e2, e3⟩
  have hfac2 : 2 * (c1 * (c0 ^ 2 - 3 * c2 ^ 2)) = 0 := by
    linear_combination c0 * e1 - 3 * c2 * e3
  have hfac : c1 * (c0 ^ 2 - 3 * c2 ^ 2) = 0 := by omega
  rcases mul_eq_zero.mp hfac with rfl | h02
  · -- c1 = 0
    have h03 : c0 * c3 = 0 := by linarith
    have h02' : c0 * c2 = 0 := by linarith
    have h23 : c2 * c3 = 0 := by linarith
    rcases mul_eq_zero.mp h03 with rfl | rfl
    · rcases mul_eq_zero.mp h23 with rfl | rfl
      · have ⟨hc3, hc4⟩ := mul_sq_eq_5_sq (Or.inr (Or.inr (Or.inr rfl))) (c3.natAbs + c4.natAbs) c3 c4 le_rfl (by linarith)
        exact ⟨rfl, rfl, rfl, hc3, hc4⟩
      · have ⟨hc2, hc4⟩ := mul_sq_eq_5_sq (Or.inr (Or.inr (Or.inl rfl))) (c2.natAbs + c4.natAbs) c2 c4 le_rfl (by linarith)
        exact ⟨rfl, rfl, hc2, rfl, hc4⟩
    · rcases mul_eq_zero.mp h02' with rfl | rfl
      · have ⟨hc2, hc4⟩ := mul_sq_eq_5_sq (Or.inr (Or.inr (Or.inl rfl))) (c2.natAbs + c4.natAbs) c2 c4 le_rfl (by linarith)
        exact ⟨rfl, rfl, hc2, rfl, hc4⟩
      · have ⟨hc0, hc4⟩ := mul_sq_eq_5_sq (Or.inl rfl) (c0.natAbs + c4.natAbs) c0 c4 le_rfl (by linarith)
        exact ⟨hc0, rfl, rfl, rfl, hc4⟩
  · -- c0^2 = 3 * c2^2 ⇒ c0 = 0 ∧ c2 = 0
    rcases sq_eq_prime_mul_sq (Or.inr (Or.inl rfl)) (c0.natAbs + c2.natAbs) c0 c2 le_rfl (by linarith) with ⟨rfl, rfl⟩
    have h13 : c1 * c3 = 0 := by linarith
    rcases mul_eq_zero.mp h13 with rfl | rfl
    · have ⟨hc3, hc4⟩ := mul_sq_eq_5_sq (Or.inr (Or.inr (Or.inr rfl))) (c3.natAbs + c4.natAbs) c3 c4 le_rfl (by linarith)
      exact ⟨rfl, rfl, rfl, hc3, hc4⟩
    · have ⟨hc1, hc4⟩ := mul_sq_eq_5_sq (Or.inr (Or.inl rfl)) (c1.natAbs + c4.natAbs) c1 c4 le_rfl (by linarith)
      exact ⟨rfl, hc1, rfl, rfl, hc4⟩

/-- Exact degree-4 norm lower bound for `2 ≤ n ≤ 4`: `|diff3| ≥ 1 / 1728`. -/
private theorem k3_n_le4_lower (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ 4) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ 4) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ 4)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ 4) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ 4) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ 4)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    (1 / 1728 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hterm : ∀ c : ℕ, 1 ≤ c → c ≤ 4 → ∃ p q r : ℤ,
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p + q * 2 + r * 2 ≤ 2 ∧
      Real.sqrt c = (p : ℝ) + (q : ℝ) * Real.sqrt 2 + (r : ℝ) * Real.sqrt 3 := by
    intro c hc1 hc2
    interval_cases c
    · exact ⟨1, 0, 0, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨0, 1, 0, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨0, 0, 1, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨2, 0, 0, by omega, by omega, by omega, by omega, by norm_num⟩
  rcases hterm a1 ha1 ha1' with ⟨p1, q1, r1, _, _, _, hb_a1, ea1⟩
  rcases hterm a2 ha2 ha2' with ⟨p2, q2, r2, _, _, _, hb_a2, ea2⟩
  rcases hterm a3 ha3 ha3' with ⟨p3, q3, r3, _, _, _, hb_a3, ea3⟩
  rcases hterm b1 hb1 hb1' with ⟨u1, v1, w1, _, _, _, hb_b1, eb1⟩
  rcases hterm b2 hb2 hb2' with ⟨u2, v2, w2, _, _, _, hb_b2, eb2⟩
  rcases hterm b3 hb3 hb3' with ⟨u3, v3, w3, _, _, _, hb_b3, eb3⟩
  set c0 : ℤ := p1 + p2 + p3 - (u1 + u2 + u3)
  set c1 : ℤ := q1 + q2 + q3 - (v1 + v2 + v3)
  set c2 : ℤ := r1 + r2 + r3 - (w1 + w2 + w3)
  have heq : diff3 a1 a2 a3 b1 b2 b3 = (c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3 := by
    unfold diff3; rw [ea1, ea2, ea3, eb1, eb2, eb3]; simp only [c0, c1, c2]; push_cast; ring
  have hnz : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
    intro ⟨h0, h1, h2⟩; apply hne; rw [heq, h0, h1, h2]; simp
  set N4 : ℤ := (c0 ^ 2 + 2 * c1 ^ 2 - 3 * c2 ^ 2) ^ 2 - 8 * (c0 * c1) ^ 2
  have hN4_eq : (N4 : ℝ) =
      ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3) *
      ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3) *
      ((c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3) *
      ((c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3) := by
    have hbn := biquad_norm_identity (c0 : ℝ) (c1 : ℝ) (c2 : ℝ) 0 1 (Real.sqrt 2) (Real.sqrt 3)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [one_mul, zero_mul, add_zero, sub_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0), h2, h3] at hbn
    simp only [N4]; push_cast; linarith
  have hN4_ne : N4 ≠ 0 := by
    intro h0
    have hr : ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3) *
        ((c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3) *
        ((c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3) *
        ((c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3) = 0 := by rw [← hN4_eq, h0]; simp
    rcases mul_eq_zero.mp hr with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have := linindep_sqrt2_sqrt3 c0 c1 c2 0 (by simpa using h1); exact hnz ⟨this.1, this.2.1, this.2.2.1⟩
        · have := linindep_sqrt2_sqrt3 c0 c1 (-c2) 0 (by push_cast; linarith); exact hnz ⟨this.1, this.2.1, by omega⟩
      · have := linindep_sqrt2_sqrt3 c0 (-c1) c2 0 (by push_cast; linarith); exact hnz ⟨this.1, by omega, this.2.2.1⟩
    · have := linindep_sqrt2_sqrt3 c0 (-c1) (-c2) 0 (by push_cast; linarith); exact hnz ⟨this.1, by omega, by omega⟩
  have hN4_ge : (1 : ℝ) ≤ |(N4 : ℝ)| := by exact_mod_cast Int.one_le_abs hN4_ne
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc_sum : |(c0 : ℝ)| + |(c1 : ℝ)| * 2 + |(c2 : ℝ)| * 2 ≤ 12 := by
    have h0 : |c0| ≤ p1 + p2 + p3 + (u1 + u2 + u3) := by rw [abs_le]; constructor <;> linarith
    have h1 : |c1| ≤ q1 + q2 + q3 + (v1 + v2 + v3) := by rw [abs_le]; constructor <;> linarith
    have h2 : |c2| ≤ r1 + r2 + r3 + (w1 + w2 + w3) := by rw [abs_le]; constructor <;> linarith
    have htot : |c0| + |c1| * 2 + |c2| * 2 ≤ 12 := by linarith
    exact_mod_cast htot
  have hconj : ∀ s1 s2 : ℝ, |s1| = 1 → |s2| = 1 →
      |(c0 : ℝ) + s1 * ((c1 : ℝ) * Real.sqrt 2) + s2 * ((c2 : ℝ) * Real.sqrt 3)| ≤ 12 := by
    intro s1 s2 hs1 hs2'
    calc |(c0 : ℝ) + s1 * ((c1 : ℝ) * Real.sqrt 2) + s2 * ((c2 : ℝ) * Real.sqrt 3)|
        ≤ |(c0 : ℝ) + s1 * ((c1 : ℝ) * Real.sqrt 2)| + |s2 * ((c2 : ℝ) * Real.sqrt 3)| := abs_add_le _ _
      _ ≤ |(c0 : ℝ)| + |s1 * ((c1 : ℝ) * Real.sqrt 2)| + |s2 * ((c2 : ℝ) * Real.sqrt 3)| := by
          linarith [abs_add_le (c0 : ℝ) (s1 * ((c1 : ℝ) * Real.sqrt 2))]
      _ = |(c0 : ℝ)| + |(c1 : ℝ)| * Real.sqrt 2 + |(c2 : ℝ)| * Real.sqrt 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, hs1, hs2', one_mul, one_mul,
              abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.sqrt_nonneg 3)]
      _ ≤ |(c0 : ℝ)| + |(c1 : ℝ)| * 2 + |(c2 : ℝ)| * 2 := by
          have : |(c1 : ℝ)| * Real.sqrt 2 ≤ |(c1 : ℝ)| * 2 := mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
          have : |(c2 : ℝ)| * Real.sqrt 3 ≤ |(c2 : ℝ)| * 2 := mul_le_mul_of_nonneg_left hs3 (abs_nonneg _)
          linarith
      _ ≤ 12 := hc_sum
  have hb1' : |(c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| ≤ 12 := by
    convert hconj 1 (-1) (by norm_num) (by norm_num) using 2; ring
  have hb2' : |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3| ≤ 12 := by
    convert hconj (-1) 1 (by norm_num) (by norm_num) using 2; ring
  have hb3' : |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| ≤ 12 := by
    convert hconj (-1) (-1) (by norm_num) (by norm_num) using 2; ring
  rw [hN4_eq, abs_mul, abs_mul, abs_mul, ← heq] at hN4_ge
  have hprod_le : |diff3 a1 a2 a3 b1 b2 b3| *
      |(c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| *
      |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3| *
      |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| ≤
      |diff3 a1 a2 a3 b1 b2 b3| * 1728 := by
    have h12 : |(c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| *
        |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3| ≤ 12 * 12 :=
      mul_le_mul hb1' hb2' (abs_nonneg _) (by norm_num)
    have h123 : |(c0 : ℝ) + (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| *
        |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 + (c2 : ℝ) * Real.sqrt 3| *
        |(c0 : ℝ) - (c1 : ℝ) * Real.sqrt 2 - (c2 : ℝ) * Real.sqrt 3| ≤ 1728 := by
      calc _ ≤ (12 * 12) * 12 := mul_le_mul h12 hb3' (abs_nonneg _) (by norm_num)
        _ = 1728 := by norm_num
    have := mul_le_mul_of_nonneg_left h123 (abs_nonneg (diff3 a1 a2 a3 b1 b2 b3))
    linarith
  linarith

/-- Exact degree-8 norm lower bound for `5 ≤ n ≤ 6`: `|diff3| ≥ 1 / 15^7`. -/
private theorem k3_n_le6_lower (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ 6) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ 6) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ 6)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ 6) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ 6) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ 6)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    (1 / (15 : ℝ) ^ 7) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hterm : ∀ c : ℕ, 1 ≤ c → c ≤ 6 → ∃ p q r s t : ℤ,
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
      2 * p + 5 * q + 5 * r + 5 * s + 5 * t ≤ 5 ∧
      Real.sqrt c = (p : ℝ) + (q : ℝ) * Real.sqrt 2 + (r : ℝ) * Real.sqrt 3 +
        (s : ℝ) * (Real.sqrt 2 * Real.sqrt 3) + (t : ℝ) * Real.sqrt 5 := by
    intro c hc1 hc2
    interval_cases c
    · exact ⟨1, 0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨0, 1, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨0, 0, 1, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
    · exact ⟨2, 0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
    · exact ⟨0, 0, 0, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
    · refine ⟨0, 0, 0, 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rcases hterm a1 ha1 ha1' with ⟨p1, q1, r1, s1, t1, _, _, _, _, _, hba1, ea1⟩
  rcases hterm a2 ha2 ha2' with ⟨p2, q2, r2, s2, t2, _, _, _, _, _, hba2, ea2⟩
  rcases hterm a3 ha3 ha3' with ⟨p3, q3, r3, s3, t3, _, _, _, _, _, hba3, ea3⟩
  rcases hterm b1 hb1 hb1' with ⟨u1, v1, w1, x1, y1, _, _, _, _, _, hbb1, eb1⟩
  rcases hterm b2 hb2 hb2' with ⟨u2, v2, w2, x2, y2, _, _, _, _, _, hbb2, eb2⟩
  rcases hterm b3 hb3 hb3' with ⟨u3, v3, w3, x3, y3, _, _, _, _, _, hbb3, eb3⟩
  set c0 : ℤ := p1 + p2 + p3 - (u1 + u2 + u3)
  set c1 : ℤ := q1 + q2 + q3 - (v1 + v2 + v3)
  set c2 : ℤ := r1 + r2 + r3 - (w1 + w2 + w3)
  set c3 : ℤ := s1 + s2 + s3 - (x1 + x2 + x3)
  set c4 : ℤ := t1 + t2 + t3 - (y1 + y2 + y3)
  let eval : ℝ → ℝ → ℝ → ℝ := fun e2 e3 e5 =>
    (c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3) +
    e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) + e5 * ((c4 : ℝ) * Real.sqrt 5)
  have heq : diff3 a1 a2 a3 b1 b2 b3 = eval 1 1 1 := by
    unfold diff3; dsimp only [eval]
    rw [ea1, ea2, ea3, eb1, eb2, eb3]; simp only [c0, c1, c2, c3, c4]; push_cast; ring
  have hnz : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) := by
    intro ⟨h0, h1, h2, h3, h4⟩; apply hne; rw [heq]; dsimp only [eval]; rw [h0, h1, h2, h3, h4]; simp
  set d0 : ℤ := c0 ^ 2 + 2 * c1 ^ 2 + 3 * c2 ^ 2 + 6 * c3 ^ 2 - 5 * c4 ^ 2
  set d1 : ℤ := 2 * c0 * c1 + 6 * c2 * c3
  set d2 : ℤ := 2 * c0 * c2 + 4 * c1 * c3
  set d3 : ℤ := 2 * c0 * c3 + 2 * c1 * c2
  set N8 : ℤ := (d0 ^ 2 + 2 * d1 ^ 2 - 3 * d2 ^ 2 - 6 * d3 ^ 2) ^ 2 - 8 * (d0 * d1 - 3 * d2 * d3) ^ 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpair5 : ∀ e2 e3 : ℝ, e2 ^ 2 = 1 → e3 ^ 2 = 1 →
      eval e2 e3 1 * eval e2 e3 (-1) =
      (d0 : ℝ) + e2 * ((d1 : ℝ) * Real.sqrt 2) + e3 * ((d2 : ℝ) * Real.sqrt 3) +
      e2 * e3 * ((d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) := by
    intro e2 e3 he2 he3; dsimp only [eval]
    have hdiff : ((c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3) +
        e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) + 1 * ((c4 : ℝ) * Real.sqrt 5)) *
        ((c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3) +
        e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) + (-1) * ((c4 : ℝ) * Real.sqrt 5)) =
        ((c0 : ℝ) ^ 2 + e2 ^ 2 * (c1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 + e3 ^ 2 * (c2 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 +
         e2 ^ 2 * e3 ^ 2 * (c3 : ℝ) ^ 2 * (Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2) - (c4 : ℝ) ^ 2 * Real.sqrt 5 ^ 2) +
        e2 * (2 * (c0 : ℝ) * (c1 : ℝ) + 2 * e3 ^ 2 * (c2 : ℝ) * (c3 : ℝ) * Real.sqrt 3 ^ 2) * Real.sqrt 2 +
        e3 * (2 * (c0 : ℝ) * (c2 : ℝ) + 2 * e2 ^ 2 * (c1 : ℝ) * (c3 : ℝ) * Real.sqrt 2 ^ 2) * Real.sqrt 3 +
        e2 * e3 * (2 * (c0 : ℝ) * (c3 : ℝ) + 2 * (c1 : ℝ) * (c2 : ℝ)) * (Real.sqrt 2 * Real.sqrt 3) := by ring
    rw [hdiff, he2, he3, h2, h3, h5]
    simp only [d0, d1, d2, d3]; push_cast
    generalize (c0 : ℝ) = y0; generalize (c1 : ℝ) = y1; generalize (c2 : ℝ) = y2
    generalize (c3 : ℝ) = y3; generalize (c4 : ℝ) = y4
    ring
  have hN8_eq : (N8 : ℝ) =
      (eval 1 1 1 * eval 1 1 (-1)) * (eval 1 (-1) 1 * eval 1 (-1) (-1)) *
      (eval (-1) 1 1 * eval (-1) 1 (-1)) * (eval (-1) (-1) 1 * eval (-1) (-1) (-1)) := by
    rw [hpair5 1 1 (by norm_num) (by norm_num), hpair5 1 (-1) (by norm_num) (by norm_num),
        hpair5 (-1) 1 (by norm_num) (by norm_num), hpair5 (-1) (-1) (by norm_num) (by norm_num)]
    have hbn := biquad_norm_identity (d0 : ℝ) (d1 : ℝ) (d2 : ℝ) (d3 : ℝ) 1 (Real.sqrt 2) (Real.sqrt 3)
    simp only [one_mul, one_pow, h2, h3] at hbn
    have hfac : ((d0 : ℝ) + 1 * ((d1 : ℝ) * Real.sqrt 2) + 1 * ((d2 : ℝ) * Real.sqrt 3) +
        1 * 1 * ((d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))) *
        ((d0 : ℝ) + 1 * ((d1 : ℝ) * Real.sqrt 2) + (-1) * ((d2 : ℝ) * Real.sqrt 3) +
        1 * (-1) * ((d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))) *
        ((d0 : ℝ) + (-1) * ((d1 : ℝ) * Real.sqrt 2) + 1 * ((d2 : ℝ) * Real.sqrt 3) +
        (-1) * 1 * ((d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))) *
        ((d0 : ℝ) + (-1) * ((d1 : ℝ) * Real.sqrt 2) + (-1) * ((d2 : ℝ) * Real.sqrt 3) +
        (-1) * (-1) * ((d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))) =
        ((d0 : ℝ) + (d1 : ℝ) * Real.sqrt 2 + (d2 : ℝ) * Real.sqrt 3 + (d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) *
        ((d0 : ℝ) + (d1 : ℝ) * Real.sqrt 2 - (d2 : ℝ) * Real.sqrt 3 - (d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) *
        ((d0 : ℝ) - (d1 : ℝ) * Real.sqrt 2 + (d2 : ℝ) * Real.sqrt 3 - (d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) *
        ((d0 : ℝ) - (d1 : ℝ) * Real.sqrt 2 - (d2 : ℝ) * Real.sqrt 3 + (d3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) := by
      congr 1; congr 1; congr 1
      · ring
      · ring
      · ring
      · ring
    rw [hfac, hbn]
    simp only [N8]; push_cast
    generalize (d0 : ℝ) = x0; generalize (d1 : ℝ) = x1; generalize (d2 : ℝ) = x2; generalize (d3 : ℝ) = x3
    ring
  have heval_ne : ∀ e2 e3 e5 : ℤ, (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) → (e5 = 1 ∨ e5 = -1) →
      eval (e2 : ℝ) (e3 : ℝ) (e5 : ℝ) ≠ 0 := by
    intro e2 e3 e5 h2s h3s h5s hz
    dsimp only [eval] at hz
    have hli := linindep_sqrt2_sqrt3_sqrt5 c0 (e2 * c1) (e3 * c2) (e2 * e3 * c3) (e5 * c4)
      (by push_cast; rw [← hz]; ring)
    apply hnz
    refine ⟨hli.1, ?_, ?_, ?_, ?_⟩
    · rcases h2s with rfl | rfl <;> simpa using hli.2.1
    · rcases h3s with rfl | rfl <;> simpa using hli.2.2.1
    · rcases h2s with rfl | rfl <;> rcases h3s with rfl | rfl <;> simpa using hli.2.2.2.1
    · rcases h5s with rfl | rfl <;> simpa using hli.2.2.2.2
  have hN8_ne : N8 ≠ 0 := by
    intro h0
    have hr : (eval 1 1 1 * eval 1 1 (-1)) * (eval 1 (-1) 1 * eval 1 (-1) (-1)) *
        (eval (-1) 1 1 * eval (-1) 1 (-1)) * (eval (-1) (-1) 1 * eval (-1) (-1) (-1)) = 0 := by
      rw [← hN8_eq, h0]; simp
    have n1 := heval_ne 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have n2 := heval_ne 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    have n3 := heval_ne 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    have n4 := heval_ne 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    have n5 := heval_ne (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    have n6 := heval_ne (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    have n7 := heval_ne (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    have n8 := heval_ne (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    simp only [Int.cast_one, Int.cast_neg] at n1 n2 n3 n4 n5 n6 n7 n8
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n3 n4))
      (mul_ne_zero n5 n6)) (mul_ne_zero n7 n8) hr
  have hN8_ge : (1 : ℝ) ≤ |(N8 : ℝ)| := by exact_mod_cast Int.one_le_abs hN8_ne
  have hs2 : Real.sqrt 2 ≤ 5 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 ≤ 5 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs6 : Real.sqrt 2 * Real.sqrt 3 ≤ 5 / 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_le_left (by norm_num)]; norm_num
  have hs5 : Real.sqrt 5 ≤ 5 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc_sum : |(c0 : ℝ)| + |(c1 : ℝ)| * (5 / 2) + |(c2 : ℝ)| * (5 / 2) +
      |(c3 : ℝ)| * (5 / 2) + |(c4 : ℝ)| * (5 / 2) ≤ 15 := by
    have habs : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → |x - y| ≤ x + y := fun x y hx hy => by
      rw [abs_le]; constructor <;> linarith
    have h0 : |c0| ≤ p1 + p2 + p3 + (u1 + u2 + u3) := habs _ _ (by linarith only [‹0 ≤ p1›, ‹0 ≤ p2›, ‹0 ≤ p3›]) (by linarith only [‹0 ≤ u1›, ‹0 ≤ u2›, ‹0 ≤ u3›])
    have h1 : |c1| ≤ q1 + q2 + q3 + (v1 + v2 + v3) := habs _ _ (by linarith only [‹0 ≤ q1›, ‹0 ≤ q2›, ‹0 ≤ q3›]) (by linarith only [‹0 ≤ v1›, ‹0 ≤ v2›, ‹0 ≤ v3›])
    have h2' : |c2| ≤ r1 + r2 + r3 + (w1 + w2 + w3) := habs _ _ (by linarith only [‹0 ≤ r1›, ‹0 ≤ r2›, ‹0 ≤ r3›]) (by linarith only [‹0 ≤ w1›, ‹0 ≤ w2›, ‹0 ≤ w3›])
    have h3' : |c3| ≤ s1 + s2 + s3 + (x1 + x2 + x3) := habs _ _ (by linarith only [‹0 ≤ s1›, ‹0 ≤ s2›, ‹0 ≤ s3›]) (by linarith only [‹0 ≤ x1›, ‹0 ≤ x2›, ‹0 ≤ x3›])
    have h4' : |c4| ≤ t1 + t2 + t3 + (y1 + y2 + y3) := habs _ _ (by linarith only [‹0 ≤ t1›, ‹0 ≤ t2›, ‹0 ≤ t3›]) (by linarith only [‹0 ≤ y1›, ‹0 ≤ y2›, ‹0 ≤ y3›])
    have htot : 2 * |c0| + 5 * |c1| + 5 * |c2| + 5 * |c3| + 5 * |c4| ≤ 30 := by
      linarith only [h0, h1, h2', h3', h4', hba1, hba2, hba3, hbb1, hbb2, hbb3]
    have htot_r : 2 * |(c0 : ℝ)| + 5 * |(c1 : ℝ)| + 5 * |(c2 : ℝ)| + 5 * |(c3 : ℝ)| + 5 * |(c4 : ℝ)| ≤ 30 := by
      exact_mod_cast htot
    linarith only [htot_r]
  have hconj : ∀ e2 e3 e5 : ℝ, |e2| = 1 → |e3| = 1 → |e5| = 1 → |eval e2 e3 e5| ≤ 15 := by
    intro e2 e3 e5 h2e h3e h5e
    dsimp only [eval]
    have t1 : |e2 * ((c1 : ℝ) * Real.sqrt 2)| = |(c1 : ℝ)| * Real.sqrt 2 := by
      rw [abs_mul, abs_mul, h2e, one_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have t2 : |e3 * ((c2 : ℝ) * Real.sqrt 3)| = |(c2 : ℝ)| * Real.sqrt 3 := by
      rw [abs_mul, abs_mul, h3e, one_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    have t3 : |e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))| = |(c3 : ℝ)| * (Real.sqrt 2 * Real.sqrt 3) := by
      rw [abs_mul, abs_mul, abs_mul, h2e, h3e, one_mul, one_mul,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 3))]
    have t4 : |e5 * ((c4 : ℝ) * Real.sqrt 5)| = |(c4 : ℝ)| * Real.sqrt 5 := by
      rw [abs_mul, abs_mul, h5e, one_mul, abs_of_nonneg (Real.sqrt_nonneg 5)]
    have htri : |(c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3) +
        e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) + e5 * ((c4 : ℝ) * Real.sqrt 5)| ≤
        |(c0 : ℝ)| + |(c1 : ℝ)| * Real.sqrt 2 + |(c2 : ℝ)| * Real.sqrt 3 +
        |(c3 : ℝ)| * (Real.sqrt 2 * Real.sqrt 3) + |(c4 : ℝ)| * Real.sqrt 5 := by
      have a1 := abs_add_le ((c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3) +
        e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3))) (e5 * ((c4 : ℝ) * Real.sqrt 5))
      have a2 := abs_add_le ((c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2) + e3 * ((c2 : ℝ) * Real.sqrt 3))
        (e2 * e3 * ((c3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)))
      have a3 := abs_add_le ((c0 : ℝ) + e2 * ((c1 : ℝ) * Real.sqrt 2)) (e3 * ((c2 : ℝ) * Real.sqrt 3))
      have a4 := abs_add_le (c0 : ℝ) (e2 * ((c1 : ℝ) * Real.sqrt 2))
      linarith only [a1, a2, a3, a4, t1, t2, t3, t4]
    have m1 : |(c1 : ℝ)| * Real.sqrt 2 ≤ |(c1 : ℝ)| * (5 / 2) := mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
    have m2 : |(c2 : ℝ)| * Real.sqrt 3 ≤ |(c2 : ℝ)| * (5 / 2) := mul_le_mul_of_nonneg_left hs3 (abs_nonneg _)
    have m3 : |(c3 : ℝ)| * (Real.sqrt 2 * Real.sqrt 3) ≤ |(c3 : ℝ)| * (5 / 2) := mul_le_mul_of_nonneg_left hs6 (abs_nonneg _)
    have m4 : |(c4 : ℝ)| * Real.sqrt 5 ≤ |(c4 : ℝ)| * (5 / 2) := mul_le_mul_of_nonneg_left hs5 (abs_nonneg _)
    linarith only [htri, m1, m2, m3, m4, hc_sum]
  have hb2_c := hconj 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hb3_c := hconj 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have hb4_c := hconj 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  have hb5_c := hconj (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hb6_c := hconj (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hb7_c := hconj (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have hb8_c := hconj (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  rw [hN8_eq] at hN8_ge
  simp only [abs_mul] at hN8_ge
  rw [← heq] at hN8_ge
  have hprod7 : |eval 1 1 (-1)| * (|eval 1 (-1) 1| * |eval 1 (-1) (-1)|) *
      (|eval (-1) 1 1| * |eval (-1) 1 (-1)|) * (|eval (-1) (-1) 1| * |eval (-1) (-1) (-1)|) ≤ (15 : ℝ) ^ 7 := by
    have p34 : |eval 1 (-1) 1| * |eval 1 (-1) (-1)| ≤ 15 * 15 := mul_le_mul hb3_c hb4_c (abs_nonneg _) (by norm_num)
    have p56 : |eval (-1) 1 1| * |eval (-1) 1 (-1)| ≤ 15 * 15 := mul_le_mul hb5_c hb6_c (abs_nonneg _) (by norm_num)
    have p78 : |eval (-1) (-1) 1| * |eval (-1) (-1) (-1)| ≤ 15 * 15 := mul_le_mul hb7_c hb8_c (abs_nonneg _) (by norm_num)
    have p234 : |eval 1 1 (-1)| * (|eval 1 (-1) 1| * |eval 1 (-1) (-1)|) ≤ 15 * (15 * 15) :=
      mul_le_mul hb2_c p34 (by positivity) (by norm_num)
    have p23456 : |eval 1 1 (-1)| * (|eval 1 (-1) 1| * |eval 1 (-1) (-1)|) *
        (|eval (-1) 1 1| * |eval (-1) 1 (-1)|) ≤ (15 * (15 * 15)) * (15 * 15) :=
      mul_le_mul p234 p56 (by positivity) (by norm_num)
    calc _ ≤ ((15 * (15 * 15)) * (15 * 15)) * (15 * 15) := mul_le_mul p23456 p78 (by positivity) (by norm_num)
      _ = (15 : ℝ) ^ 7 := by norm_num
  have hle : |diff3 a1 a2 a3 b1 b2 b3| * |eval 1 1 (-1)| * (|eval 1 (-1) 1| * |eval 1 (-1) (-1)|) *
      (|eval (-1) 1 1| * |eval (-1) 1 (-1)|) * (|eval (-1) (-1) 1| * |eval (-1) (-1) (-1)|) ≤
      |diff3 a1 a2 a3 b1 b2 b3| * (15 : ℝ) ^ 7 := by
    have h := mul_le_mul_of_nonneg_left hprod7 (abs_nonneg (diff3 a1 a2 a3 b1 b2 b3))
    simpa only [mul_assoc] using h
  have hN8' : (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * |eval 1 1 (-1)| * (|eval 1 (-1) 1| * |eval 1 (-1) (-1)|) *
      (|eval (-1) 1 1| * |eval (-1) 1 (-1)|) * (|eval (-1) (-1) 1| * |eval (-1) (-1) (-1)|) := by
    simpa only [mul_assoc] using hN8_ge
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (15 : ℝ) ^ 7)]
  exact le_trans hN8' hle

/-! ### Part 6: Master All-`n` Unconditional Theorems for `k = 3` -/

/-- Unified norm-method step for `n ≥ 7` with arbitrary integer divisor `K ∈ {1, 65536}` dividing `M3`. -/
private theorem k3_large_n_from_div (n a1 a2 a3 b1 b2 b3 : ℕ) (K : ℝ)
    (hn7 : 7 ≤ n) (hK_pos : 0 < K) (hK_le : K ≤ 65536)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0)
    (hdivK : ∃ m : ℤ, M3 a1 a2 a3 b1 b2 b3 = K * (m : ℝ)) :
    K / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hn1 : 1 ≤ n := by omega
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn7r : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
  · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn1 ha1 ha1' ha2 ha2' ha3 ha3'
      hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
    have hcmp : K / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 1 / (2 * (n : ℝ) * Real.sqrt n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (7 : ℝ) ^ 14 * (n : ℝ) ≤ (n : ℝ) ^ 15 := by
        have h14 : (7 : ℝ) ^ 14 ≤ (n : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hn7r 14
        calc (7 : ℝ) ^ 14 * (n : ℝ) ≤ (n : ℝ) ^ 14 * (n : ℝ) := mul_le_mul_of_nonneg_right h14 (by linarith)
          _ = (n : ℝ) ^ 15 := by ring
      have h7_14 : (65536 : ℝ) * 2 ≤ 5980 * (7 : ℝ) ^ 14 := by norm_num
      have hK_bd : K * (2 * (n : ℝ)) ≤ 5980 * (n : ℝ) ^ 15 := by nlinarith only [hK_le, h7_14, hpow, hn7r]
      nlinarith only [mul_le_mul_of_nonneg_right hK_bd (le_of_lt hsn)]
    exact le_trans hcmp hd
  · rcases hdivK with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
    have hM_ge : K ≤ |M3 a1 a2 a3 b1 b2 b3| := by
      rw [hm, abs_mul, abs_of_pos hK_pos]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      nlinarith only [hK_pos, hm1]
    by_contra hlt
    push Not at hlt
    set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
    set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
    have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := by
      intro c hc
      exact ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
    have hM_eq : |M3 a1 a2 a3 b1 b2 b3| =
        |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3Unc u1 u2 u3 v1 v2 v3 := by
      unfold M3
      rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
      have hsc := Phi3Unc_scale (le_of_lt hsn) u1 u2 u3 v1 v2 v3
      have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := fun c => by field_simp
      simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
      have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
          diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
      have hpow31 : (Real.sqrt n) ^ 31 = (n : ℝ) ^ 15 * Real.sqrt n := by
        have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        calc (Real.sqrt n) ^ 31 = ((Real.sqrt n) ^ 2) ^ 15 * Real.sqrt n := by ring
          _ = (n : ℝ) ^ 15 * Real.sqrt n := by rw [hsq]
      rw [hA, hsc, hpow31]; ring
    have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
      have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
        simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
      rw [this, abs_div, abs_of_pos hsn]
    have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < K / (5980 * (n : ℝ) ^ 16) := by
      rw [hsum_diff, div_lt_iff₀ hsn]
      have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have heq : K / (5980 * (n : ℝ) ^ 16) * Real.sqrt n = K / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) := by
        field_simp; exact hsq
      rw [heq]; exact hlt
    have hn16 : (7 : ℝ) ^ 16 ≤ (n : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hn7r 16
    have hε_tiny : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 65536 / (5980 * (7 : ℝ) ^ 16) := by
      refine le_trans (le_of_lt hε_lt) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : K * (7 : ℝ) ^ 16 ≤ 65536 * (n : ℝ) ^ 16 := mul_le_mul hK_le hn16 (by positivity) (by norm_num)
      linarith
    have hphi_ub := Phi3Unc_perturbed_bound u1 u2 u3 v1 v2 v3
      (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
      (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
      (le_trans hε_tiny (by norm_num))
    have hphi_lt : Phi3Unc u1 u2 u3 v1 v2 v3 < 5980 := by
      have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| ≤
          (130000000000 : ℝ) * (65536 / (5980 * (7 : ℝ) ^ 16)) := by gcongr
      have h2 : (130000000000 : ℝ) * (65536 / (5980 * (7 : ℝ) ^ 16)) < 5 / 100 := by norm_num
      linarith
    rw [hM_eq] at hM_ge
    have hphi_nn : 0 ≤ Phi3Unc u1 u2 u3 v1 v2 v3 := Phi3Unc_nonneg (by
      unfold A0
      have := (hu a1 ha1').1; have := (hu a2 ha2').1; have := (hu a3 ha3').1
      have := (hu b1 hb1').1; have := (hu b2 hb2').1; have := (hu b3 hb3').1; linarith)
    have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) < K / 5980 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5980)]
      have := (lt_div_iff₀ (by positivity : 0 < 5980 * (n : ℝ) ^ 15 * Real.sqrt n)).mp hlt
      linarith
    have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3Unc u1 u2 u3 v1 v2 v3 < K := by
      calc |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3Unc u1 u2 u3 v1 v2 v3
          ≤ (K / 5980) * Phi3Unc u1 u2 u3 v1 v2 v3 := mul_le_mul_of_nonneg_right (le_of_lt hstep1) hphi_nn
        _ < (K / 5980) * 5980 := mul_lt_mul_of_pos_left hphi_lt (by positivity)
        _ = K := by ring
    linarith

/-- **PILLAR 1A (Unconditional Sharp Norm-Method Floor for `k = 3`, All `n ≥ 1`)**:
    For EVERY `n ≥ 1` and all `a1, a2, a3, b1, b2, b3 ∈ {1, ..., n}` with `diff3 ≠ 0`,
      `1 / (5980 · n¹⁵ · √n) ≤ |√a1 + √a2 + √a3 - √b1 - √b2 - √b3|`,
    achieving the exact optimal integer denominator `⌈max Φ₃⌉ = 5980` of the conjugate-norm method! -/
theorem r_k3_sharp_5980 (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  by_cases hn1 : n = 1
  · subst hn1
    have e1 : a1 = 1 := by omega
    have e2 : a2 = 1 := by omega
    have e3 : a3 = 1 := by omega
    have f1 : b1 = 1 := by omega
    have f2 : b2 = 1 := by omega
    have f3 : b3 = 1 := by omega
    subst e1 e2 e3 f1 f2 f3; exfalso; apply hne; unfold diff3; ring
  · by_cases hn4 : n ≤ 4
    · have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hlow := k3_n_le4_lower a1 a2 a3 b1 b2 b3 ha1 (by omega) ha2 (by omega) ha3 (by omega)
        hb1 (by omega) hb2 (by omega) hb3 (by omega) hne
      have hcmp : 1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 1 / 1728 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hpow : (2 : ℝ) ^ 15 ≤ (n : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) h2n 15
        have hc : (1728 : ℝ) ≤ 5980 * (2 : ℝ) ^ 15 := by norm_num
        nlinarith only [hpow, hc, hsn]
      exact le_trans hcmp hlow
    · by_cases hn6 : n ≤ 6
      · have h5n : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
        have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hlow := k3_n_le6_lower a1 a2 a3 b1 b2 b3 ha1 (by omega) ha2 (by omega) ha3 (by omega)
          hb1 (by omega) hb2 (by omega) hb3 (by omega) hne
        have hcmp : 1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 1 / (15 : ℝ) ^ 7 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hpow : (5 : ℝ) ^ 15 ≤ (n : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) h5n 15
          have hc : (15 : ℝ) ^ 7 ≤ 5980 * (5 : ℝ) ^ 15 := by norm_num
          nlinarith only [hpow, hc, hsn]
        exact le_trans hcmp hlow
      · exact k3_large_n_from_div n a1 a2 a3 b1 b2 b3 1 (by omega) (by norm_num) (by norm_num)
          ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
          (by rcases M3_is_int a1 a2 a3 b1 b2 b3 with ⟨m, hm⟩; exact ⟨m, by rw [one_mul]; exact hm⟩)

/-- **PILLAR 1B (Unconditional Even-Parity `65536`-Boosted Sharp Floor for `k = 3`, All `n ≥ 1`)**:
    Whenever `a1 + a2 + a3 ≡ b1 + b2 + b3 (mod 2)` and `diff3 ≠ 0`,
      `16384 / (1495 · n¹⁵ · √n) ≤ |√a1 + √a2 + √a3 - √b1 - √b2 - √b3|`
    (`16384 / 1495 = 65536 / 5980 ≈ 10.9592`). -/
theorem r_k3_even_parity_sharp_5980 (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    16384 / (1495 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hfrac : 16384 / (1495 * (n : ℝ) ^ 15 * Real.sqrt n) = 65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) := by ring
  rw [hfrac]
  by_cases hn1 : n = 1
  · subst hn1
    have e1 : a1 = 1 := by omega
    have e2 : a2 = 1 := by omega
    have e3 : a3 = 1 := by omega
    have f1 : b1 = 1 := by omega
    have f2 : b2 = 1 := by omega
    have f3 : b3 = 1 := by omega
    subst e1 e2 e3 f1 f2 f3; exfalso; apply hne; unfold diff3; ring
  · by_cases hn4 : n ≤ 4
    · have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hlow := k3_n_le4_lower a1 a2 a3 b1 b2 b3 ha1 (by omega) ha2 (by omega) ha3 (by omega)
        hb1 (by omega) hb2 (by omega) hb3 (by omega) hne
      have hcmp : 65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 1 / 1728 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hpow : (2 : ℝ) ^ 15 ≤ (n : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) h2n 15
        have hc : (65536 : ℝ) * 1728 ≤ 5980 * (2 : ℝ) ^ 15 := by norm_num
        nlinarith only [hpow, hc, hsn]
      exact le_trans hcmp hlow
    · by_cases hn6 : n ≤ 6
      · have h5n : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
        have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hlow := k3_n_le6_lower a1 a2 a3 b1 b2 b3 ha1 (by omega) ha2 (by omega) ha3 (by omega)
          hb1 (by omega) hb2 (by omega) hb3 (by omega) hne
        have hcmp : 65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 1 / (15 : ℝ) ^ 7 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hpow : (5 : ℝ) ^ 15 ≤ (n : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) h5n 15
          have hc : (65536 : ℝ) * (15 : ℝ) ^ 7 ≤ 5980 * (5 : ℝ) ^ 15 := by norm_num
          nlinarith only [hpow, hc, hsn]
        exact le_trans hcmp hlow
      · exact k3_large_n_from_div n a1 a2 a3 b1 b2 b3 65536 (by omega) (by norm_num) (by norm_num)
          ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
          (M3_even_parity_div_65536 a1 a2 a3 b1 b2 b3 hpar)

end SSRV5
