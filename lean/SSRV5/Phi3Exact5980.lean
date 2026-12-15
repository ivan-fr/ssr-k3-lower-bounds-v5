import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import SSRV5.Common

/-!
# Pillar 1: Exact Global Pure-Kernel Ceiling `Φ₃(u, v) ≤ 5,980` & Sharp `r(n, 3)` Floors

Author: Ivan Bešević (Independent Researcher, ORCID 0009-0004-4124-1465)

This module proves the crown-jewel Pillar 1 theorems:
1. **`phi3_factored_exact`**: Exact 31-factor identity for `Φ₃(u, v)` on `∑ u = ∑ v`.
2. **`phi3_1D_collapse`** & **`phi3_1D_deriv_eq_Q_crit`**: Along `(a, a, a; 3a-2, 1, 1)`,
   `Φ₃` collapses to `Φ_{3,1D}(a) = 3 · 2³⁸ · a⁷ (2-a)³ (1-a)⁹ (3a-2) (3a-1)² (2a-1)⁶`,
   whose exact critical polynomial is `Q_crit(a) = 504a⁵ - 1920a⁴ + 2491a³ - 1409a² + 344a - 28`.
3. **`phi3_extremal_barrier_5979_85`**: Certified lower bound `5979.85 < Φ₃(w)` at `a = 7809/10000`.
4. **Mean-Based 8-AM–GM Peak Cap on `B₃`**:
   - `phi3_cap_amgm_2d`: 8 three-term AM–GMs collapse 4D → 2D `Φ_{3,2D}(a, v₁)`.
   - `phi3_2d_mono_v1`: Exact 2D monotonicity `Φ_{3,2D}(a, v₁) ≤ Φ_{3,1D}(a)` on `[45/64, 55/64] × [111/128, 1]`,
     certified by a single `1 × 1` pure-`Int` bivariate Bernstein check (`by rfl`).
   - `phi3_1d_bernstein_16_ok` (`≤ 5980`, 16 uniform subintervals) & `phi3_1d_bernstein_32_ok` (`≤ 5979.95`, 32 subintervals).
5. **Exterior Pure-`Nat` Tree (`3,772` leaves, `D = 4096`)**:
   - `phi3_cert_tree_5980_ok` & `phi3_cert_tree_597995_ok` proved purely by kernel `by rfl` (ZERO axioms!).
6. **Global Main Theorems**:
   - **`phi3_exact_global_le_597995_100`**: `∀ u, v ∈ [0, 1]³, ∑ u = ∑ v > 0 → Φ₃(u, v) ≤ 5979.95`.
   - **`phi3_exact_global_le_5980`**: `∀ u, v ∈ [0, 1]³, ∑ u = ∑ v > 0 → Φ₃(u, v) ≤ 5980`.
   - **`phi3_exact_integer_ceiling`**: `5979.85 < max Φ₃ ≤ 5980`, locking `⌈max Φ₃⌉ = 5980`!
-/

namespace SSRV5

/-! ### Part 1: Exact 31-Factor Form, Symmetries & Scaling of `Φ₃` -/

/-- Explicit dependency-free 31-factor form of `Φ₃(u₀, u₁, u₂; v₀, v₁, v₂)` on `∑ u = ∑ v`. -/
def phi3Factored (u0 u1 u2 v0 v1 v2 : ℝ) : ℝ :=
  let S := u0 + u1 + u2
  (2 * S) *
    (4 * u0 * (S - u0)) * (4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) *
    (4 * v0 * (S - v0)) * (4 * v1 * (S - v1)) * (4 * v2 * (S - v2)) *
    ((4 * |v0 - u0| * |S - u0 - v0|) * (4 * |v1 - u0| * |S - u0 - v1|) * (4 * |v2 - u0| * |S - u0 - v2|)) *
    ((4 * |v0 - u1| * |S - u1 - v0|) * (4 * |v1 - u1| * |S - u1 - v1|) * (4 * |v2 - u1| * |S - u1 - v2|)) *
    ((4 * |v0 - u2| * |S - u2 - v0|) * (4 * |v1 - u2| * |S - u2 - v1|) * (4 * |v2 - u2| * |S - u2 - v2|))

private def τ01 : Fin 2 → Bool := ![true, false]
private def τ10 : Fin 2 → Bool := ![false, true]
private def τ00 : Fin 2 → Bool := ![false, false]

private lemma erase_allPlus_fin2 :
    (Finset.univ : Finset (Fin 2 → Bool)).erase (allPlus 2) = {τ01, τ10, τ00} := by decide

private lemma prod_erase_fin2 (f : (Fin 2 → Bool) → ℝ) :
    ∏ τ ∈ (Finset.univ : Finset (Fin 2 → Bool)).erase (allPlus 2), f τ =
      f τ01 * (f τ10 * f τ00) := by
  rw [erase_allPlus_fin2]
  have h1 : τ01 ∉ ({τ10, τ00} : Finset (Fin 2 → Bool)) := by decide
  have h2 : τ10 ∉ ({τ00} : Finset (Fin 2 → Bool)) := by decide
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]

private lemma halfSignSum_fin2_vals (w : Fin 3 → ℝ) :
    halfSignSum τ01 w = w 0 + w 1 - w 2 ∧
    halfSignSum τ10 w = w 0 - w 1 + w 2 ∧
    halfSignSum τ00 w = w 0 - w 1 - w 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [halfSignSum, τ01, τ10, τ00, signVal, Fin.sum_univ_two] <;> ring

private lemma sq_sub_sq_abs (S a b : ℝ) :
    |(S - 2 * a) ^ 2 - (S - 2 * b) ^ 2| = 4 * |b - a| * |S - a - b| := by
  have h : (S - 2 * a) ^ 2 - (S - 2 * b) ^ 2 = 4 * (b - a) * (S - a - b) := by ring
  rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Exact 31-factor representation of `Φ₃(u, v)` on `∑ u_j = ∑ v_j`. -/
theorem phi3_factored_exact (u v : Fin 3 → ℝ)
    (hS : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j) :
    phiNormProd u v = phi3Factored (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  have hSu : ∑ j : Fin 3, u j = u 0 + u 1 + u 2 := by simp [Fin.sum_univ_three]
  have hSv : ∑ j : Fin 3, v j = v 0 + v 1 + v 2 := by simp [Fin.sum_univ_three]
  have hEq : u 0 + u 1 + u 2 = v 0 + v 1 + v 2 := by linarith
  set S := u 0 + u 1 + u 2
  obtain ⟨hu1, hu2, hu3⟩ := halfSignSum_fin2_vals u
  obtain ⟨hv1, hv2, hv3⟩ := halfSignSum_fin2_vals v
  have hA1 : (halfSignSum τ01 u) ^ 2 = (S - 2 * u 2) ^ 2 := by rw [hu1]; dsimp only [S]; ring
  have hA2 : (halfSignSum τ10 u) ^ 2 = (S - 2 * u 1) ^ 2 := by rw [hu2]; dsimp only [S]; ring
  have hA3 : (halfSignSum τ00 u) ^ 2 = (S - 2 * u 0) ^ 2 := by rw [hu3]; dsimp only [S]; ring
  have hB1 : (halfSignSum τ01 v) ^ 2 = (S - 2 * v 2) ^ 2 := by
    have : v 0 + v 1 - v 2 = S - 2 * v 2 := by dsimp only [S]; linarith
    rw [hv1, this]
  have hB2 : (halfSignSum τ10 v) ^ 2 = (S - 2 * v 1) ^ 2 := by
    have : v 0 - v 1 + v 2 = S - 2 * v 1 := by dsimp only [S]; linarith
    rw [hv2, this]
  have hB3 : (halfSignSum τ00 v) ^ 2 = (S - 2 * v 0) ^ 2 := by
    have : v 0 - v 1 - v 2 = -(S - 2 * v 0) := by dsimp only [S]; linarith
    rw [hv3, this]; ring
  dsimp only [phiNormProd, phi3Factored]
  rw [hSu]
  simp_rw [prod_erase_fin2]
  rw [hA1, hA2, hA3, hB1, hB2, hB3]
  simp_rw [sq_sub_sq_abs]
  have hsq : ∀ x : ℝ, S ^ 2 - (S - 2 * x) ^ 2 = 4 * x * (S - x) := fun x => by ring
  rw [hsq (v 2), hsq (v 1), hsq (v 0), hsq (u 2), hsq (u 1), hsq (u 0)]
  ring

private lemma phi3Factored_nonneg {u0 u1 u2 v0 v1 v2 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hS : u0 + u1 + u2 = v0 + v1 + v2) :
    0 ≤ phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]
  have h1 : 0 ≤ u0 + u1 + u2 - u0 := by linarith
  have h2 : 0 ≤ u0 + u1 + u2 - u1 := by linarith
  have h3 : 0 ≤ u0 + u1 + u2 - u2 := by linarith
  have h4 : 0 ≤ u0 + u1 + u2 - v0 := by linarith
  have h5 : 0 ≤ u0 + u1 + u2 - v1 := by linarith
  have h6 : 0 ≤ u0 + u1 + u2 - v2 := by linarith
  positivity

private lemma phi3Factored_swap_u01 (u0 u1 u2 v0 v1 v2 : ℝ) :
    phi3Factored u1 u0 u2 v0 v1 v2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]; rw [show u1 + u0 + u2 = u0 + u1 + u2 by ring]; ring

private lemma phi3Factored_swap_u12 (u0 u1 u2 v0 v1 v2 : ℝ) :
    phi3Factored u0 u2 u1 v0 v1 v2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]; rw [show u0 + u2 + u1 = u0 + u1 + u2 by ring]; ring

private lemma phi3Factored_swap_v01 (u0 u1 u2 v0 v1 v2 : ℝ) :
    phi3Factored u0 u1 u2 v1 v0 v2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]; ring

private lemma phi3Factored_swap_v12 (u0 u1 u2 v0 v1 v2 : ℝ) :
    phi3Factored u0 u1 u2 v0 v2 v1 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]; ring

private lemma phi3Factored_swap_uv {u0 u1 u2 v0 v1 v2 : ℝ}
    (hS : u0 + u1 + u2 = v0 + v1 + v2) :
    phi3Factored v0 v1 v2 u0 u1 u2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]
  rw [← hS]
  have hab : ∀ a b : ℝ, |a - b| = |b - a| := abs_sub_comm
  have hsub : ∀ a b : ℝ, u0 + u1 + u2 - a - b = u0 + u1 + u2 - b - a := fun a b => by ring
  rw [hab u0 v0, hab u1 v0, hab u2 v0, hab u0 v1, hab u1 v1, hab u2 v1, hab u0 v2, hab u1 v2, hab u2 v2]
  rw [hsub v0 u0, hsub v0 u1, hsub v0 u2, hsub v1 u0, hsub v1 u1, hsub v1 u2, hsub v2 u0, hsub v2 u1, hsub v2 u2]
  ring

private lemma phi3Factored_scale {c : ℝ} (hc : 0 < c) (u0 u1 u2 v0 v1 v2 : ℝ) :
    phi3Factored (c * u0) (c * u1) (c * u2) (c * v0) (c * v1) (c * v2) =
      c ^ 31 * phi3Factored u0 u1 u2 v0 v1 v2 := by
  dsimp only [phi3Factored]
  have hc_abs : |c| = c := abs_of_pos hc
  have hlin : ∀ a b : ℝ, |c * a - c * b| = c * |a - b| := fun a b => by
    rw [show c * a - c * b = c * (a - b) by ring, abs_mul, hc_abs]
  have hlin3 : ∀ a b : ℝ, |c * u0 + c * u1 + c * u2 - c * a - c * b| = c * |u0 + u1 + u2 - a - b| := fun a b => by
    rw [show c * u0 + c * u1 + c * u2 - c * a - c * b = c * (u0 + u1 + u2 - a - b) by ring, abs_mul, hc_abs]
  simp_rw [hlin, hlin3]
  ring

private lemma exists_sorted3_u (u0 u1 u2 v0 v1 v2 : ℝ) :
    ∃ a0 a1 a2 : ℝ, a0 ≤ a1 ∧ a1 ≤ a2 ∧
      (a0 = u0 ∨ a0 = u1 ∨ a0 = u2) ∧ (a1 = u0 ∨ a1 = u1 ∨ a1 = u2) ∧ (a2 = u0 ∨ a2 = u1 ∨ a2 = u2) ∧
      a0 + a1 + a2 = u0 + u1 + u2 ∧
      phi3Factored a0 a1 a2 v0 v1 v2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  rcases le_total u0 u1 with h01 | h10
  · rcases le_total u1 u2 with h12 | h21
    · exact ⟨u0, u1, u2, h01, h12, by tauto, by tauto, by tauto, rfl, rfl⟩
    · rcases le_total u0 u2 with h02 | h20
      · exact ⟨u0, u2, u1, h02, h21, by tauto, by tauto, by tauto, by ring, phi3Factored_swap_u12 _ _ _ _ _ _⟩
      · refine ⟨u2, u0, u1, h20, h01, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_u01, phi3Factored_swap_u12]
  · rcases le_total u0 u2 with h02 | h20
    · exact ⟨u1, u0, u2, h10, h02, by tauto, by tauto, by tauto, by ring, phi3Factored_swap_u01 _ _ _ _ _ _⟩
    · rcases le_total u1 u2 with h12 | h21
      · refine ⟨u1, u2, u0, h12, h20, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_u12, phi3Factored_swap_u01]
      · refine ⟨u2, u1, u0, h21, h10, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_u01, phi3Factored_swap_u12, phi3Factored_swap_u01]

private lemma exists_sorted3_v (u0 u1 u2 v0 v1 v2 : ℝ) :
    ∃ b0 b1 b2 : ℝ, b0 ≤ b1 ∧ b1 ≤ b2 ∧
      (b0 = v0 ∨ b0 = v1 ∨ b0 = v2) ∧ (b1 = v0 ∨ b1 = v1 ∨ b1 = v2) ∧ (b2 = v0 ∨ b2 = v1 ∨ b2 = v2) ∧
      b0 + b1 + b2 = v0 + v1 + v2 ∧
      phi3Factored u0 u1 u2 b0 b1 b2 = phi3Factored u0 u1 u2 v0 v1 v2 := by
  rcases le_total v0 v1 with h01 | h10
  · rcases le_total v1 v2 with h12 | h21
    · exact ⟨v0, v1, v2, h01, h12, by tauto, by tauto, by tauto, rfl, rfl⟩
    · rcases le_total v0 v2 with h02 | h20
      · exact ⟨v0, v2, v1, h02, h21, by tauto, by tauto, by tauto, by ring, phi3Factored_swap_v12 _ _ _ _ _ _⟩
      · refine ⟨v2, v0, v1, h20, h01, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_v01, phi3Factored_swap_v12]
  · rcases le_total v0 v2 with h02 | h20
    · exact ⟨v1, v0, v2, h10, h02, by tauto, by tauto, by tauto, by ring, phi3Factored_swap_v01 _ _ _ _ _ _⟩
    · rcases le_total v1 v2 with h12 | h21
      · refine ⟨v1, v2, v0, h12, h20, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_v12, phi3Factored_swap_v01]
      · refine ⟨v2, v1, v0, h21, h10, by tauto, by tauto, by tauto, by ring, ?_⟩
        rw [phi3Factored_swap_v01, phi3Factored_swap_v12, phi3Factored_swap_v01]

/-! ### Part 2: Exact 1D Extremizer, Degree-5 Minimal Polynomial `Q_crit` & Certified Barrier -/

/-- Exact 1D canonical extremizer polynomial `Φ_{3,1D}(a)` on `a ∈ [2/3, 1]`. -/
def phi3_1D (a : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ 38 * a ^ 7 * (2 - a) ^ 3 * (1 - a) ^ 9 * (3 * a - 2) * (3 * a - 1) ^ 2 * (2 * a - 1) ^ 6

/-- Exact degree-5 critical minimal polynomial shared by both `Φ₃` and `Φ_{4,2}`! -/
def Q_crit (a : ℝ) : ℝ :=
  504 * a ^ 5 - 1920 * a ^ 4 + 2491 * a ^ 3 - 1409 * a ^ 2 + 344 * a - 28

/-- Exact 31-factor collapse along `(a, a, a; 3a - 2, 1, 1)` for `a ∈ [2/3, 1]`. -/
theorem phi3_1D_collapse {a : ℝ} (ha0 : 2 / 3 ≤ a) (ha1 : a ≤ 1) :
    phi3Factored a a a (3 * a - 2) 1 1 = phi3_1D a := by
  dsimp only [phi3Factored, phi3_1D]
  rw [show a + a + a = 3 * a by ring,
      show 3 * a - (3 * a - 2) = 2 by ring,
      show (3 * a - 2) - a = -(2 * (1 - a)) by ring,
      show 3 * a - a - (3 * a - 2) = 2 - a by ring,
      show 3 * a - a - 1 = 2 * a - 1 by ring,
      abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - a)),
      abs_of_nonneg (by linarith : 0 ≤ 2 - a),
      abs_of_nonneg (by linarith : 0 ≤ 1 - a),
      abs_of_nonneg (by linarith : 0 ≤ 2 * a - 1)]
  ring

private lemma hasDerivAt_lin (c m a : ℝ) :
    HasDerivAt (fun x : ℝ => c + m * x) m a := by
  have h := (hasDerivAt_const a c).add ((hasDerivAt_id a).const_mul m)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
  simp

private lemma hasDerivAt_lin_pow (c m a : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => (c + m * x) ^ n) ((n : ℝ) * (c + m * a) ^ (n - 1) * m) a :=
  (hasDerivAt_lin c m a).pow n

/-- Exact derivative identity linking `Φ'_{3,1D}(a)` to `Q_crit(a)`. -/
theorem phi3_1D_deriv_eq_Q_crit (a : ℝ) :
    HasDerivAt phi3_1D
      (3 * (2 : ℝ) ^ 38 * a ^ 6 * (2 - a) ^ 2 * (1 - a) ^ 8 * (3 * a - 1) * (2 * a - 1) ^ 5 *
        Q_crit a) a := by
  have d1 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * a ^ 6) a := by
    simpa using hasDerivAt_pow 7 a
  have d2 : HasDerivAt (fun x : ℝ => (2 - x) ^ 3) (-(3 * (2 - a) ^ 2)) a :=
    (hasDerivAt_lin_pow 2 (-1) a 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      |>.congr_deriv (by norm_num; ring)
  have d3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 9) (-(9 * (1 - a) ^ 8)) a :=
    (hasDerivAt_lin_pow 1 (-1) a 9).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      |>.congr_deriv (by norm_num; ring)
  have d4 : HasDerivAt (fun x : ℝ => 3 * x - 2) 3 a :=
    (hasDerivAt_lin (-2) 3 a).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have d5 : HasDerivAt (fun x : ℝ => (3 * x - 1) ^ 2) (6 * (3 * a - 1)) a :=
    (hasDerivAt_lin_pow (-1) 3 a 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      |>.congr_deriv (by norm_num; ring)
  have d6 : HasDerivAt (fun x : ℝ => (2 * x - 1) ^ 6) (12 * (2 * a - 1) ^ 5) a :=
    (hasDerivAt_lin_pow (-1) 2 a 6).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      |>.congr_deriv (by norm_num; ring)
  have dall := (((((d1.const_mul (3 * (2 : ℝ) ^ 38)).mul d2).mul d3).mul d4).mul d5).mul d6
  refine dall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · simp only [Pi.mul_apply, phi3_1D]
  · simp only [Pi.mul_apply, Q_crit]; ring

/-- Certified extremal lower barrier: `5979.85 < Φ₃(w)` at `a = 7809 / 10000`. -/
theorem phi3_extremal_barrier_5979_85 :
    (597985 / 100 : ℝ) <
      phiNormProd (fun _ : Fin 3 => (7809 / 10000 : ℝ)) ![3 * (7809 / 10000 : ℝ) - 2, 1, 1] := by
  have hS : ∑ j : Fin 3, (fun _ : Fin 3 => (7809 / 10000 : ℝ)) j =
      ∑ j : Fin 3, (![3 * (7809 / 10000 : ℝ) - 2, 1, 1] : Fin 3 → ℝ) j := by
    simp [Fin.sum_univ_three]; ring
  rw [phi3_factored_exact _ _ hS]
  change (597985 / 100 : ℝ) < phi3Factored (7809 / 10000) (7809 / 10000) (7809 / 10000) (3 * (7809 / 10000) - 2) 1 1
  rw [phi3_1D_collapse (by norm_num) (by norm_num)]
  dsimp only [phi3_1D]; norm_num

/-! ### Part 3: Mean-Based 8-AM–GM Peak Cap on `B₃` (4D → 2D → 1D → Pure-`Int` Bernstein) -/

/-- Three-variable AM–GM: `27 x y z ≤ (x + y + z)³` for `x, y, z ≥ 0`. -/
private lemma amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have h : (x + y + z) ^ 3 - 27 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
      3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  have h2 : 0 ≤ 3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by positivity
  linarith

private lemma am3_div {x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : x + y + z = 3 * m) : x * y * z ≤ m ^ 3 := by
  have h := amgm3 hx hy hz
  rw [hm] at h
  have h27 : (3 * m) ^ 3 = 27 * m ^ 3 := by ring
  linarith only [h, h27]

/-- Reduced 2D profile `Φ_{3,2D}(a, v₁) = Φ₃(a, a, a; 3a - 1 - v₁, v₁, 1)`. -/
def phi3_2D (a v : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ 34 * a ^ 7 * (1 - a) ^ 3 * (3 * a - 1) * (2 * a - 1) ^ 3 *
    ((3 * a - 1 - v) * (1 + v) * v * (3 * a - v) *
     (1 + v - 2 * a) ^ 3 * (1 + v - a) ^ 3 * (v - a) ^ 3 * (2 * a - v) ^ 3)

/-- **STEP 3a (4D → 2D via 8 three-term AM–GMs)**:
    On the peak cap `B₃`, `phi3Factored u0 u1 u2 v0 v1 1 ≤ phi3_2D ((u0+u1+u2)/3) v1`. -/
theorem phi3_cap_amgm_2d {u0 u1 u2 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ 1)
    (hv0 : 0 ≤ v0) (hv01 : v0 ≤ v1) (hv1 : v1 ≤ 1)
    (hS : u0 + u1 + u2 = v0 + v1 + 1)
    (hcap1 : 1 ≤ u0 + u1) (_hcap2 : u1 + u2 ≤ 1 + v1) (hcap3 : u2 ≤ v1) :
    phi3Factored u0 u1 u2 v0 v1 1 ≤ phi3_2D ((u0 + u1 + u2) / 3) v1 := by
  set a := (u0 + u1 + u2) / 3
  have hS3a : u0 + u1 + u2 = 3 * a := by dsimp only [a]; ring
  have hv0_eq : v0 = 3 * a - 1 - v1 := by linarith
  have hu1 : 0 ≤ u1 := by linarith
  have hu2_nn : 0 ≤ u2 := by linarith
  -- Resolve all 18 absolute values using the peak cap sign inequalities!
  have h_u0_v0 : 0 ≤ u0 - v0 := by linarith
  have h_u1_v0 : 0 ≤ u1 - v0 := by linarith
  have h_u2_v0 : 0 ≤ u2 - v0 := by linarith
  have h_su0_v0 : 0 ≤ 3 * a - u0 - v0 := by linarith
  have h_su1_v0 : 0 ≤ 3 * a - u1 - v0 := by linarith
  have h_su2_v0 : 0 ≤ 3 * a - u2 - v0 := by linarith
  have h_v1_u0 : 0 ≤ v1 - u0 := by linarith
  have h_v1_u1 : 0 ≤ v1 - u1 := by linarith
  have h_v1_u2 : 0 ≤ v1 - u2 := by linarith
  have h_su0_v1 : 0 ≤ 3 * a - u0 - v1 := by linarith
  have h_su1_v1 : 0 ≤ 3 * a - u1 - v1 := by linarith
  have h_su2_v1 : 0 ≤ 3 * a - u2 - v1 := by linarith
  have h_1_u0 : 0 ≤ 1 - u0 := by linarith
  have h_1_u1 : 0 ≤ 1 - u1 := by linarith
  have h_1_u2 : 0 ≤ 1 - u2 := by linarith
  have h_su0_1 : 0 ≤ 3 * a - u0 - 1 := by linarith
  have h_su1_1 : 0 ≤ 3 * a - u1 - 1 := by linarith
  have h_su2_1 : 0 ≤ 3 * a - u2 - 1 := by linarith
  have h_su0 : 0 ≤ 3 * a - u0 := by linarith
  have h_su1 : 0 ≤ 3 * a - u1 := by linarith
  have h_su2 : 0 ≤ 3 * a - u2 := by linarith
  -- Rewrite `phi3Factored` grouping the 8 symmetric triplets
  have hphi_eq : phi3Factored u0 u1 u2 v0 v1 1 =
      (2 * (3 * a) * (4 * v0 * (3 * a - v0)) * (4 * v1 * (3 * a - v1)) * (4 * 1 * (3 * a - 1)) * (4 : ℝ) ^ 12) *
      (u0 * u1 * u2) *
      ((3 * a - u0) * (3 * a - u1) * (3 * a - u2)) *
      ((u0 - v0) * (u1 - v0) * (u2 - v0)) *
      ((3 * a - u0 - v0) * (3 * a - u1 - v0) * (3 * a - u2 - v0)) *
      ((v1 - u0) * (v1 - u1) * (v1 - u2)) *
      ((3 * a - u0 - v1) * (3 * a - u1 - v1) * (3 * a - u2 - v1)) *
      ((1 - u0) * (1 - u1) * (1 - u2)) *
      ((3 * a - u0 - 1) * (3 * a - u1 - 1) * (3 * a - u2 - 1)) := by
    dsimp only [phi3Factored]
    rw [hS3a,
        show |v0 - u0| = u0 - v0 by rw [abs_sub_comm, abs_of_nonneg h_u0_v0],
        show |v0 - u1| = u1 - v0 by rw [abs_sub_comm, abs_of_nonneg h_u1_v0],
        show |v0 - u2| = u2 - v0 by rw [abs_sub_comm, abs_of_nonneg h_u2_v0],
        abs_of_nonneg h_su0_v0, abs_of_nonneg h_su1_v0, abs_of_nonneg h_su2_v0,
        abs_of_nonneg h_v1_u0, abs_of_nonneg h_v1_u1, abs_of_nonneg h_v1_u2,
        abs_of_nonneg h_su0_v1, abs_of_nonneg h_su1_v1, abs_of_nonneg h_su2_v1,
        abs_of_nonneg h_1_u0, abs_of_nonneg h_1_u1, abs_of_nonneg h_1_u2,
        abs_of_nonneg h_su0_1, abs_of_nonneg h_su1_1, abs_of_nonneg h_su2_1]
    generalize 3 * a - u0 = b0; generalize 3 * a - u1 = b1; generalize 3 * a - u2 = b2
    generalize u0 - v0 = c0; generalize u1 - v0 = c1; generalize u2 - v0 = c2
    generalize 3 * a - u0 - v0 = d0; generalize 3 * a - u1 - v0 = d1; generalize 3 * a - u2 - v0 = d2
    generalize v1 - u0 = e0; generalize v1 - u1 = e1; generalize v1 - u2 = e2
    generalize 3 * a - u0 - v1 = f0; generalize 3 * a - u1 - v1 = f1; generalize 3 * a - u2 - v1 = f2
    generalize 1 - u0 = g0; generalize 1 - u1 = g1; generalize 1 - u2 = g2
    generalize 3 * a - u0 - 1 = h0; generalize 3 * a - u1 - 1 = h1; generalize 3 * a - u2 - 1 = h2
    generalize 2 * (3 * a) = pA; generalize 4 * v0 * (3 * a - v0) = pB
    generalize 4 * v1 * (3 * a - v1) = pC; generalize 4 * 1 * (3 * a - 1) = pD
    ring
  -- 8 exact three-term AM–GMs!
  have g1 : u0 * u1 * u2 ≤ a ^ 3 := am3_div hu0 hu1 hu2_nn hS3a
  have g2 : (3 * a - u0) * (3 * a - u1) * (3 * a - u2) ≤ (2 * a) ^ 3 :=
    am3_div h_su0 h_su1 h_su2 (by linarith only [hS3a])
  have g3 : (u0 - v0) * (u1 - v0) * (u2 - v0) ≤ (1 + v1 - 2 * a) ^ 3 :=
    am3_div h_u0_v0 h_u1_v0 h_u2_v0 (by linarith only [hS3a, hv0_eq])
  have g4 : (3 * a - u0 - v0) * (3 * a - u1 - v0) * (3 * a - u2 - v0) ≤ (1 + v1 - a) ^ 3 :=
    am3_div h_su0_v0 h_su1_v0 h_su2_v0 (by linarith only [hS3a, hv0_eq])
  have g5 : (v1 - u0) * (v1 - u1) * (v1 - u2) ≤ (v1 - a) ^ 3 :=
    am3_div h_v1_u0 h_v1_u1 h_v1_u2 (by linarith only [hS3a])
  have g6 : (3 * a - u0 - v1) * (3 * a - u1 - v1) * (3 * a - u2 - v1) ≤ (2 * a - v1) ^ 3 :=
    am3_div h_su0_v1 h_su1_v1 h_su2_v1 (by linarith only [hS3a])
  have g7 : (1 - u0) * (1 - u1) * (1 - u2) ≤ (1 - a) ^ 3 :=
    am3_div h_1_u0 h_1_u1 h_1_u2 (by linarith only [hS3a])
  have g8 : (3 * a - u0 - 1) * (3 * a - u1 - 1) * (3 * a - u2 - 1) ≤ (2 * a - 1) ^ 3 :=
    am3_div h_su0_1 h_su1_1 h_su2_1 (by linarith only [hS3a])
  have hpre_nn : 0 ≤ 2 * (3 * a) * (4 * v0 * (3 * a - v0)) * (4 * v1 * (3 * a - v1)) * (4 * 1 * (3 * a - 1)) * (4 : ℝ) ^ 12 := by
    have h3a_v0 : 0 ≤ 3 * a - v0 := by linarith only [hS, hS3a, hv0, hv01, hv1]
    have h3a_v1 : 0 ≤ 3 * a - v1 := by linarith only [hS, hS3a, hv0, hv01, hv1]
    have h3a_1 : 0 ≤ 3 * a - 1 := by linarith only [hS, hS3a, hv0, hv01]
    have ha_nn : 0 ≤ a := by linarith only [hu0, hu01, hu12, hS3a]
    have hv1_nn : 0 ≤ v1 := by linarith only [hv0, hv01]
    positivity
  have hprod_le :
      (2 * (3 * a) * (4 * v0 * (3 * a - v0)) * (4 * v1 * (3 * a - v1)) * (4 * 1 * (3 * a - 1)) * (4 : ℝ) ^ 12) *
      (u0 * u1 * u2) * ((3 * a - u0) * (3 * a - u1) * (3 * a - u2)) *
      ((u0 - v0) * (u1 - v0) * (u2 - v0)) * ((3 * a - u0 - v0) * (3 * a - u1 - v0) * (3 * a - u2 - v0)) *
      ((v1 - u0) * (v1 - u1) * (v1 - u2)) * ((3 * a - u0 - v1) * (3 * a - u1 - v1) * (3 * a - u2 - v1)) *
      ((1 - u0) * (1 - u1) * (1 - u2)) * ((3 * a - u0 - 1) * (3 * a - u1 - 1) * (3 * a - u2 - 1)) ≤
      (2 * (3 * a) * (4 * v0 * (3 * a - v0)) * (4 * v1 * (3 * a - v1)) * (4 * 1 * (3 * a - 1)) * (4 : ℝ) ^ 12) *
      a ^ 3 * (2 * a) ^ 3 * (1 + v1 - 2 * a) ^ 3 * (1 + v1 - a) ^ 3 *
      (v1 - a) ^ 3 * (2 * a - v1) ^ 3 * (1 - a) ^ 3 * (2 * a - 1) ^ 3 := by
    have step : ∀ {A B x y : ℝ}, 0 ≤ A → 0 ≤ x → A ≤ B → x ≤ y → A * x ≤ B * y :=
      fun hA hx hAB hxy => mul_le_mul hAB hxy hx (le_trans hA hAB)
    have nn1 : 0 ≤ u0 * u1 * u2 := mul_nonneg (mul_nonneg hu0 hu1) hu2_nn
    have nn2 : 0 ≤ (3 * a - u0) * (3 * a - u1) * (3 * a - u2) := mul_nonneg (mul_nonneg h_su0 h_su1) h_su2
    have nn3 : 0 ≤ (u0 - v0) * (u1 - v0) * (u2 - v0) := mul_nonneg (mul_nonneg h_u0_v0 h_u1_v0) h_u2_v0
    have nn4 : 0 ≤ (3 * a - u0 - v0) * (3 * a - u1 - v0) * (3 * a - u2 - v0) := mul_nonneg (mul_nonneg h_su0_v0 h_su1_v0) h_su2_v0
    have nn5 : 0 ≤ (v1 - u0) * (v1 - u1) * (v1 - u2) := mul_nonneg (mul_nonneg h_v1_u0 h_v1_u1) h_v1_u2
    have nn6 : 0 ≤ (3 * a - u0 - v1) * (3 * a - u1 - v1) * (3 * a - u2 - v1) := mul_nonneg (mul_nonneg h_su0_v1 h_su1_v1) h_su2_v1
    have nn7 : 0 ≤ (1 - u0) * (1 - u1) * (1 - u2) := mul_nonneg (mul_nonneg h_1_u0 h_1_u1) h_1_u2
    have nn8 : 0 ≤ (3 * a - u0 - 1) * (3 * a - u1 - 1) * (3 * a - u2 - 1) := mul_nonneg (mul_nonneg h_su0_1 h_su1_1) h_su2_1
    have s1 := step hpre_nn nn1 le_rfl g1
    have s2 := step (mul_nonneg hpre_nn nn1) nn2 s1 g2
    have s3 := step (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3 s2 g3
    have s4 := step (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3) nn4 s3 g4
    have s5 := step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3) nn4) nn5 s4 g5
    have s6 := step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3) nn4) nn5) nn6 s5 g6
    have s7 := step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3) nn4) nn5) nn6) nn7 s6 g7
    exact step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn nn1) nn2) nn3) nn4) nn5) nn6) nn7) nn8 s7 g8
  rw [hphi_eq]
  refine le_trans hprod_le (le_of_eq ?_)
  dsimp only [phi3_2D]
  rw [hv0_eq]
  have hsv0 : 3 * a - (3 * a - 1 - v1) = 1 + v1 := by ring
  rw [hsv0]
  generalize 3 * a - 1 - v1 = t0; generalize 1 + v1 = t1; generalize 3 * a - v1 = t2
  generalize 3 * a - 1 = t3; generalize 1 + v1 - 2 * a = t4; generalize 1 + v1 - a = t5
  generalize v1 - a = t6; generalize 2 * a - v1 = t7; generalize 1 - a = t8; generalize 2 * a - 1 = t9
  ring

/-! #### Step 3b: Exact 2D Monotonicity `∂_v Φ_{3,2D}(a, v) ≥ 0` via Single `1 × 1` 2D Bernstein (`by rfl`) -/

/-- The 8 scaled linear factors `128 * L_k(a, v)` on `a = (90 + 20x)/128`, `v = (111 + 17y)/128`. -/
private def p3L0 : List (List ℤ) := [[31, -17], [60]]      -- 128*(3a - 1 - v)
private def p3L1 : List (List ℤ) := [[239, 17]]            -- 128*(1 + v)
private def p3L2 : List (List ℤ) := [[111, 17]]            -- 128*v
private def p3L3 : List (List ℤ) := [[159, -17], [60]]     -- 128*(3a - v)
private def p3L4 : List (List ℤ) := [[59, 17], [-40]]      -- 128*(1 + v - 2a)
private def p3L5 : List (List ℤ) := [[149, 17], [-20]]     -- 128*(1 + v - a)
private def p3L6 : List (List ℤ) := [[21, 17], [-20]]      -- 128*(v - a)
private def p3L7 : List (List ℤ) := [[69, -17], [40]]      -- 128*(2a - v)

private def p2Mul7 (a b c d e f g : List (List ℤ)) : List (List ℤ) :=
  poly2DMul (poly2DMul (poly2DMul (poly2DMul (poly2DMul (poly2DMul a b) c) d) e) f) g

/-- Cleared-denominator numerator of `128^7 * (∂_v ln g_a(v)) * ∏ L_k` on `[0, 1]^2`. -/
private def phi3MonoPoly2D : List (List ℤ) :=
  poly2DAdd (poly2DScale (-1) (p2Mul7 p3L1 p3L2 p3L3 p3L4 p3L5 p3L6 p3L7))
  (poly2DAdd (poly2DScale 1 (p2Mul7 p3L0 p3L2 p3L3 p3L4 p3L5 p3L6 p3L7))
  (poly2DAdd (poly2DScale 1 (p2Mul7 p3L0 p3L1 p3L3 p3L4 p3L5 p3L6 p3L7))
  (poly2DAdd (poly2DScale (-1) (p2Mul7 p3L0 p3L1 p3L2 p3L4 p3L5 p3L6 p3L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7 p3L0 p3L1 p3L2 p3L3 p3L5 p3L6 p3L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7 p3L0 p3L1 p3L2 p3L3 p3L4 p3L6 p3L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7 p3L0 p3L1 p3L2 p3L3 p3L4 p3L5 p3L7))
             (poly2DScale (-3) (p2Mul7 p3L0 p3L1 p3L2 p3L3 p3L4 p3L5 p3L6))))))))

private lemma phi3MonoPoly2D_lenX : phi3MonoPoly2D.length ≤ 6 + 1 := by decide
private lemma phi3MonoPoly2D_lenY : ∀ r ∈ phi3MonoPoly2D, r.length ≤ 7 + 1 := by decide

/-- Pure-`Int` 2D Bernstein certificate for `∂_v Φ_{3,2D} > 0` on `[45/64, 55/64] × [111/128, 1]`. -/
theorem phi3_mono_2d_bern_ok : checkBern2DNonneg phi3MonoPoly2D 6 7 = true := by rfl

/-- **STEP 3b (2D → 1D Monotonicity)**:
    For all `a ∈ [45/64, 55/64]` and `v ∈ [111/128, 1]`, `phi3_2D a v ≤ phi3_1D a`. -/
theorem phi3_2d_mono_v1 {a v : ℝ}
    (ha0 : 45 / 64 ≤ a) (ha1 : a ≤ 55 / 64)
    (hv0 : 111 / 128 ≤ v) (hv1 : v ≤ 1) :
    phi3_2D a v ≤ phi3_1D a := by
  let g : ℝ → ℝ := fun t =>
    (3 * a - 1 - t) * (1 + t) * t * (3 * a - t) *
    (1 + t - 2 * a) ^ 3 * (1 + t - a) ^ 3 * (t - a) ^ 3 * (2 * a - t) ^ 3
  let N : ℝ → ℝ := fun t =>
    let l0 := 3 * a - 1 - t; let l1 := 1 + t; let l2 := t; let l3 := 3 * a - t
    let l4 := 1 + t - 2 * a; let l5 := 1 + t - a; let l6 := t - a; let l7 := 2 * a - t
    (-1) * (l1 * l2 * l3 * l4 * l5 * l6 * l7) +
     (1) * (l0 * l2 * l3 * l4 * l5 * l6 * l7) +
     (1) * (l0 * l1 * l3 * l4 * l5 * l6 * l7) +
    (-1) * (l0 * l1 * l2 * l4 * l5 * l6 * l7) +
     (3) * (l0 * l1 * l2 * l3 * l5 * l6 * l7) +
     (3) * (l0 * l1 * l2 * l3 * l4 * l6 * l7) +
     (3) * (l0 * l1 * l2 * l3 * l4 * l5 * l7) +
    (-3) * (l0 * l1 * l2 * l3 * l4 * l5 * l6)
  let g' : ℝ → ℝ := fun t =>
    ((1 + t - 2 * a) ^ 2 * (1 + t - a) ^ 2 * (t - a) ^ 2 * (2 * a - t) ^ 2) * N t
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have d0 : HasDerivAt (fun x : ℝ => 3 * a - 1 - x) (-1) t :=
      (hasDerivAt_lin (3 * a - 1) (-1) t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
    have d1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
      (hasDerivAt_lin 1 1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
    have d2 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have d3 : HasDerivAt (fun x : ℝ => 3 * a - x) (-1) t :=
      (hasDerivAt_lin (3 * a) (-1) t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
    have d4 : HasDerivAt (fun x : ℝ => (1 + x - 2 * a) ^ 3) (3 * (1 + t - 2 * a) ^ 2) t :=
      (hasDerivAt_lin_pow (1 - 2 * a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
        |>.congr_deriv (by norm_num; ring)
    have d5 : HasDerivAt (fun x : ℝ => (1 + x - a) ^ 3) (3 * (1 + t - a) ^ 2) t :=
      (hasDerivAt_lin_pow (1 - a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
        |>.congr_deriv (by norm_num; ring)
    have d6 : HasDerivAt (fun x : ℝ => (x - a) ^ 3) (3 * (t - a) ^ 2) t :=
      (hasDerivAt_lin_pow (-a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
        |>.congr_deriv (by norm_num; ring)
    have d7 : HasDerivAt (fun x : ℝ => (2 * a - x) ^ 3) (-(3 * (2 * a - t) ^ 2)) t :=
      (hasDerivAt_lin_pow (2 * a) (-1) t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
        |>.congr_deriv (by norm_num; ring)
    have dall := ((((((d0.mul d1).mul d2).mul d3).mul d4).mul d5).mul d6).mul d7
    refine dall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    simp only [Pi.mul_apply]; dsimp only [g', N]
    generalize 1 + t - 2 * a = l4; generalize 1 + t - a = l5
    generalize 3 * a - 1 - t = l0; generalize 1 + t = l1; generalize 3 * a - t = l3
    generalize t - a = l6; generalize 2 * a - t = l7
    ring
  have hg'_nn : ∀ t ∈ Set.Icc (111 / 128 : ℝ) 1, 0 ≤ g' t := by
    intro t ⟨ht0, ht1⟩
    set x := (128 * a - 90) / 20
    set y := (128 * t - 111) / 17
    have hx0 : 0 ≤ x := by dsimp only [x]; linarith
    have hx1 : x ≤ 1 := by dsimp only [x]; linarith
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hy1 : y ≤ 1 := by dsimp only [y]; linarith
    have ha_eq : 128 * a = 90 + 20 * x := by dsimp only [x]; ring
    have ht_eq : 128 * t = 111 + 17 * y := by dsimp only [y]; ring
    have hbern := evalPoly2D_nonneg_of_checkBern2DNonneg phi3MonoPoly2D_lenX phi3MonoPoly2D_lenY
      phi3_mono_2d_bern_ok hx0 hx1 hy0 hy1
    have hN_nn : 0 ≤ N t := by
      have h0 : evalPoly2D p3L0 x y = 128 * (3 * a - 1 - t) := by simp [p3L0, evalPoly2D, evalPoly]; linarith
      have h1 : evalPoly2D p3L1 x y = 128 * (1 + t) := by simp [p3L1, evalPoly2D, evalPoly]; linarith
      have h2 : evalPoly2D p3L2 x y = 128 * t := by simp [p3L2, evalPoly2D, evalPoly]; linarith
      have h3 : evalPoly2D p3L3 x y = 128 * (3 * a - t) := by simp [p3L3, evalPoly2D, evalPoly]; linarith
      have h4 : evalPoly2D p3L4 x y = 128 * (1 + t - 2 * a) := by simp [p3L4, evalPoly2D, evalPoly]; linarith
      have h5 : evalPoly2D p3L5 x y = 128 * (1 + t - a) := by simp [p3L5, evalPoly2D, evalPoly]; linarith
      have h6 : evalPoly2D p3L6 x y = 128 * (t - a) := by simp [p3L6, evalPoly2D, evalPoly]; linarith
      have h7 : evalPoly2D p3L7 x y = 128 * (2 * a - t) := by simp [p3L7, evalPoly2D, evalPoly]; linarith
      have heval' : evalPoly2D phi3MonoPoly2D x y = (128 : ℝ) ^ 7 * N t := by
        dsimp only [phi3MonoPoly2D, p2Mul7]
        simp only [evalPoly2D_add, evalPoly2D_scale, evalPoly2D_mul]
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
        push_cast; dsimp only [N]
        generalize 1 + t - 2 * a = l4; generalize 1 + t - a = l5
        generalize 3 * a - 1 - t = l0; generalize 1 + t = l1; generalize 3 * a - t = l3
        generalize t - a = l6; generalize 2 * a - t = l7
        ring
      rw [heval'] at hbern
      nlinarith
    dsimp only [g']
    positivity
  have hmono : MonotoneOn g (Set.Icc (111 / 128 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t _; exact (hderiv t).continuousAt.continuousWithinAt
    · intro t _; exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      exact hg'_nn t (interior_subset ht)
  have hgle : g v ≤ g 1 := hmono ⟨hv0, hv1⟩ ⟨by norm_num, le_rfl⟩ hv1
  have hpref_nn : 0 ≤ 3 * (2 : ℝ) ^ 34 * a ^ 7 * (1 - a) ^ 3 * (3 * a - 1) * (2 * a - 1) ^ 3 := by
    have : 0 ≤ a := by linarith
    have : 0 ≤ 1 - a := by linarith
    have : 0 ≤ 3 * a - 1 := by linarith
    have : 0 ≤ 2 * a - 1 := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hgle hpref_nn
  refine le_trans (le_of_eq rfl) (le_trans hmul (le_of_eq ?_))
  dsimp only [g, phi3_1D]; ring

/-! #### Step 3c: 1D Exact Pure-`Int` Bernstein Positivity on `[45/64, 55/64]` -/

/-- Exact integer polynomial `(Cden * D^28) * (Cnum/Cden - Φ_{3,1D}((b + step*t)/D))` for `t ∈ [0, 1]`. -/
def phi3SubPoly (Cnum Cden D b step : ℤ) : List ℤ :=
  let p_a := [b, step]
  let p_2ma := [2 * D - b, -step]
  let p_1ma := [D - b, -step]
  let p_3am2 := [3 * b - 2 * D, 3 * step]
  let p_3am1 := [3 * b - D, 3 * step]
  let p_2am1 := [2 * b - D, 2 * step]
  let phiP := polyScale (3 * (2 ^ 38) * Cden)
    (polyMul (polyPow p_a 7)
      (polyMul (polyPow p_2ma 3)
        (polyMul (polyPow p_1ma 9)
          (polyMul p_3am2
            (polyMul (polyPow p_3am1 2) (polyPow p_2am1 6))))))
  polySub [Cnum * D ^ 28] phiP

private lemma evalPoly_phi3SubPoly (Cnum Cden D b step : ℤ)
    (hD : (D : ℝ) ≠ 0) (hCd : (Cden : ℝ) ≠ 0) (t : ℝ) :
    evalPoly (phi3SubPoly Cnum Cden D b step) t =
      (Cden : ℝ) * (D : ℝ) ^ 28 * ((Cnum : ℝ) / (Cden : ℝ) - phi3_1D (((b : ℝ) + (step : ℝ) * t) / (D : ℝ))) := by
  dsimp only [phi3SubPoly, phi3_1D]
  simp only [evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly]
  push_cast
  field_simp [hD, hCd]
  ring

set_option maxHeartbeats 800000 in
/-- **16-SUBINTERVAL EXACT RATIONAL BERNSTEIN CERTIFICATE FOR `5980 - Φ_{3,1D}(a) > 0` (`by rfl`)**. -/
theorem phi3_1d_bernstein_16_ok :
    (List.range 16).all (fun k =>
      let p := phi3SubPoly 5980 1 512 (360 + 5 * (k : ℤ)) 5
      decide (p.length ≤ 29) && checkBernPos p 28) = true := by rfl

def checkPoly28 (p : List ℤ) : Bool :=
  decide (p.length ≤ 29) && checkBernPos p 28

set_option maxHeartbeats 1200000 in
/-- **32-SUBINTERVAL EXACT RATIONAL BERNSTEIN CERTIFICATE FOR `5979.95 - Φ_{3,1D}(a) > 0` (`by rfl`)**. -/
theorem phi3_1d_bernstein_32_ok :
    (List.range 32).all (fun k => checkPoly28 (phi3SubPoly 597995 100 1024 (720 + 5 * (k : ℤ)) 5)) = true := by rfl

private lemma checkPoly28_pos {p : List ℤ} (h : checkPoly28 p = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalPoly p t := by
  unfold checkPoly28 at h
  have h1 : decide (p.length ≤ 29) = true := (Bool.and_eq_true _ _ |>.mp h).1
  have h2 : checkBernPos p 28 = true := (Bool.and_eq_true _ _ |>.mp h).2
  exact evalPoly_pos_of_checkBernPos (of_decide_eq_true h1) h2 ht0 ht1

private lemma phi3SubPoly_lt {Cnum Cden D b step : ℤ} {a t : ℝ}
    (hDpos : (0 : ℝ) < (D : ℝ)) (hCdpos : (0 : ℝ) < (Cden : ℝ))
    (ha_eq : a = ((b : ℝ) + (step : ℝ) * t) / (D : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hchk : checkPoly28 (phi3SubPoly Cnum Cden D b step) = true) :
    phi3_1D a < (Cnum : ℝ) / (Cden : ℝ) := by
  have hev := evalPoly_phi3SubPoly Cnum Cden D b step (ne_of_gt hDpos) (ne_of_gt hCdpos) t
  generalize phi3SubPoly Cnum Cden D b step = p at hchk hev
  have hpos := checkPoly28_pos hchk ht0 ht1
  rw [hev, ← ha_eq] at hpos
  have hfac : 0 < (Cden : ℝ) * (D : ℝ) ^ 28 := mul_pos hCdpos (pow_pos hDpos 28)
  have hdiff : 0 < (Cnum : ℝ) / (Cden : ℝ) - phi3_1D a := pos_of_mul_pos_right hpos (le_of_lt hfac)
  linarith

/-- **STEP 3c**: For all `a ∈ [45/64, 55/64]`, `phi3_1D a < 5979.95` (and hence `< 5980`). -/
theorem phi3_1d_lt_597995_100 {a : ℝ} (ha0 : 45 / 64 ≤ a) (ha1 : a ≤ 55 / 64) :
    phi3_1D a < 597995 / 100 := by
  have hscaled_lo : (0 : ℝ) ≤ (1024 * a - 720) / 5 := by linarith
  have hscaled_hi : (1024 * a - 720) / 5 ≤ 32 := by linarith
  set k : ℕ := min 31 (Nat.floor ((1024 * a - 720) / 5))
  have hk_lt : k < 32 := by dsimp only [k]; omega
  have ht0 : 0 ≤ (1024 * a - 720) / 5 - (k : ℝ) := by
    have hk_le : k ≤ Nat.floor ((1024 * a - 720) / 5) := Nat.min_le_right _ _
    have hfl : (Nat.floor ((1024 * a - 720) / 5) : ℝ) ≤ (1024 * a - 720) / 5 := Nat.floor_le hscaled_lo
    have hkr : (k : ℝ) ≤ (Nat.floor ((1024 * a - 720) / 5) : ℝ) := by exact_mod_cast hk_le
    linarith
  have ht1 : (1024 * a - 720) / 5 - (k : ℝ) ≤ 1 := by
    by_cases h31 : Nat.floor ((1024 * a - 720) / 5) ≤ 31
    · have hk_eq : k = Nat.floor ((1024 * a - 720) / 5) := by dsimp only [k]; omega
      rw [hk_eq]
      have hlt : (1024 * a - 720) / 5 < (Nat.floor ((1024 * a - 720) / 5) : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    · have hk_eq : k = 31 := by dsimp only [k]; omega
      rw [hk_eq]; push_cast; linarith
  set t := (1024 * a - 720) / 5 - (k : ℝ)
  have ha_eq : a = (((720 + 5 * (k : ℤ) : ℤ) : ℝ) + ((5 : ℤ) : ℝ) * t) / ((1024 : ℤ) : ℝ) := by
    dsimp only [t]; push_cast; ring
  have hchk : checkPoly28 (phi3SubPoly 597995 100 1024 (720 + 5 * (k : ℤ)) 5) = true :=
    (List.all_eq_true.mp phi3_1d_bernstein_32_ok) k (List.mem_range.mpr hk_lt)
  have hlt := phi3SubPoly_lt (Cnum := 597995) (Cden := 100) (D := 1024) (b := 720 + 5 * (k : ℤ)) (step := 5)
    (by norm_num) (by norm_num) ha_eq ht0 ht1 hchk
  simpa using hlt

/-- Combining Steps 3a–3c: on the peak cap `B₃`, `phi3Factored u0 u1 u2 v0 v1 1 ≤ 5979.95`. -/
theorem phi3_cap_le_597995_100 {u0 u1 u2 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ 1)
    (hv0 : 0 ≤ v0) (hv01 : v0 ≤ v1) (hv1 : v1 ≤ 1)
    (hS : u0 + u1 + u2 = v0 + v1 + 1)
    (hcap1 : 1 ≤ u0 + u1) (hcap2 : u1 + u2 ≤ 1 + v1) (hcap3 : u2 ≤ v1)
    (ha0 : 45 / 64 ≤ (u0 + u1 + u2) / 3) (ha1 : (u0 + u1 + u2) / 3 ≤ 55 / 64)
    (hv1_lo : 111 / 128 ≤ v1) :
    phi3Factored u0 u1 u2 v0 v1 1 ≤ 597995 / 100 :=
  le_trans (phi3_cap_amgm_2d hu0 hu01 hu12 hu2 hv0 hv01 hv1 hS hcap1 hcap2 hcap3)
    (le_trans (phi3_2d_mono_v1 ha0 ha1 hv1_lo hv1) (le_of_lt (phi3_1d_lt_597995_100 ha0 ha1)))

/-! ### Part 4: Pure-`Nat` 3,772-Leaf Exterior Tree (`D = 4096`) & Soundness over `ℝ` -/

/-- Scaled integer target `597995 * 4096^31` (representing `5979.95 * 4096^31` with factor `100` on LHS). -/
def phi3ScaledTarget100 : Nat := 597995 * (4096 ^ 31)

/-- Pure-`Nat` leaf check for the exterior of `B₃` at `D = 4096` (with peak cap exclusion!). -/
def checkLeaf3Ext (u0l u0h u1l u1h u2l u2h v0l v0h : Nat) : Bool :=
  let suL := Nat.add (Nat.add u0l u1l) u2l
  let suH := Nat.add (Nat.add u0h u1h) u2h
  let v0lD := Nat.add v0l 4096
  match Nat.ble v0lD suH with
  | false => true
  | true =>
    let v1l := nMax v0l (Nat.sub suL (Nat.add v0h 4096))
    let v1h := nMin 4096 (Nat.sub suH v0lD)
    match Nat.ble v1l v1h with
    | false => true
    | true =>
      let sl := nMax suL (Nat.add (Nat.add v0l v1l) 4096)
      let sh := nMin suH (Nat.add (Nat.add v0h v1h) 4096)
      match Nat.ble sl sh with
      | false => true
      | true =>
        -- Peak cap `B₃` check: if entire box lies inside `B₃`, closed analytically by `phi3_cap_le_597995_100`!
        let inCap :=
          Nat.ble 4096 (Nat.add u0l u1l) &&
          Nat.ble (Nat.add u1h u2h) (Nat.add 4096 v1l) &&
          Nat.ble u2h v1l &&
          Nat.ble 8640 sl &&
          Nat.ble sh 10560 &&
          Nat.ble 3552 v1l
        match inCap with
        | true => true
        | false =>
          let uc0l := nMax (Nat.add u1l u2l) (Nat.sub sl u0h)
          let uc0h := nMin (Nat.add u1h u2h) (Nat.sub sh u0l)
          let uc1l := nMax (Nat.add u0l u2l) (Nat.sub sl u1h)
          let uc1h := nMin (Nat.add u0h u2h) (Nat.sub sh u1l)
          let uc2l := nMax (Nat.add u0l u1l) (Nat.sub sl u2h)
          let uc2h := nMin (Nat.add u0h u1h) (Nat.sub sh u2l)
          let vc0l := nMax (Nat.add v1l 4096) (Nat.sub sl v0h)
          let vc0h := nMin (Nat.add v1h 4096) (Nat.sub sh v0l)
          let vc1l := nMax (Nat.add v0l 4096) (Nat.sub sl v1h)
          let vc1h := nMin (Nat.add v0h 4096) (Nat.sub sh v1l)
          let vc2l := nMax (Nat.add v0l v1l) (Nat.sub sl 4096)
          let vc2h := nMin (Nat.add v0h v1h) (Nat.sub sh 4096)
          match nGt uc0l uc0h || nGt uc1l uc1h || nGt uc2l uc2h ||
                nGt vc0l vc0h || nGt vc1l vc1h || nGt vc2l vc2h with
          | true => true
          | false =>
            let p0 := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 sh)
              (Nat.mul 4 (Nat.mul u0h uc0h))) (Nat.mul 4 (Nat.mul u1h uc1h))) (Nat.mul 4 (Nat.mul u2h uc2h)))
              (Nat.mul 4 (Nat.mul v0h vc0h))) (Nat.mul 4 (Nat.mul v1h vc1h))) (Nat.mul 16384 vc2h)
            let q00 := Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (nMin (absUB uc0l uc0h v0l v0h) (absUB vc0l vc0h u0l u0h)))
            let q01 := Nat.mul 4 (Nat.mul (absUB v1l v1h u0l u0h) (nMin (absUB uc0l uc0h v1l v1h) (absUB vc1l vc1h u0l u0h)))
            let q02 := Nat.mul 4 (Nat.mul (absUB 4096 4096 u0l u0h) (nMin (absUB uc0l uc0h 4096 4096) (absUB vc2l vc2h u0l u0h)))
            let q10 := Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (nMin (absUB uc1l uc1h v0l v0h) (absUB vc0l vc0h u1l u1h)))
            let q11 := Nat.mul 4 (Nat.mul (absUB v1l v1h u1l u1h) (nMin (absUB uc1l uc1h v1l v1h) (absUB vc1l vc1h u1l u1h)))
            let q12 := Nat.mul 4 (Nat.mul (absUB 4096 4096 u1l u1h) (nMin (absUB uc1l uc1h 4096 4096) (absUB vc2l vc2h u1l u1h)))
            let q20 := Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (nMin (absUB uc2l uc2h v0l v0h) (absUB vc0l vc0h u2l u2h)))
            let q21 := Nat.mul 4 (Nat.mul (absUB v1l v1h u2l u2h) (nMin (absUB uc2l uc2h v1l v1h) (absUB vc1l vc1h u2l u2h)))
            let q22 := Nat.mul 4 (Nat.mul (absUB 4096 4096 u2l u2h) (nMin (absUB uc2l uc2h 4096 4096) (absUB vc2l vc2h u2l u2h)))
            let prod := Nat.mul (Nat.mul (Nat.mul p0 (Nat.mul (Nat.mul q00 q01) q02))
              (Nat.mul (Nat.mul q10 q11) q12)) (Nat.mul (Nat.mul q20 q21) q22)
            Nat.ble (Nat.mul 100 prod) phi3ScaledTarget100

def withTighten3 (u0l u0h u1l u1h u2l u2h v0l v0h : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let u1l := nMax u1l u0l
  let u0h := nMin u0h u1h
  let u2l := nMax u2l u1l
  let u1h := nMin u1h u2h
  let sh := Nat.add (Nat.add u0h u1h) u2h
  let sl := Nat.add (Nat.add u0l u1l) u2l
  match Nat.ble 4096 sh with
  | false => true
  | true =>
    let v0h := nMin v0h (Nat.div (Nat.add (Nat.sub sh 4096) 1) 2)
    let v0l := nMax v0l (Nat.sub sl 8192)
    let u2l := nMax u2l (Nat.sub 4096 (Nat.add u0h u1h))
    match nGt u0l u0h || nGt u1l u1h || nGt u2l u2h || nGt v0l v0h with
    | true => true
    | false => k u0l u0h u1l u1h u2l u2h v0l v0h

def checkTree3Ext : SplitTree4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .L, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h checkLeaf3Ext
  | .s0 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u0l u0h) 2
      checkTree3Ext l u0l m u1l u1h u2l u2h v0l v0h && checkTree3Ext r m u0h u1l u1h u2l u2h v0l v0h
  | .s1 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u1l u1h) 2
      checkTree3Ext l u0l u0h u1l m u2l u2h v0l v0h && checkTree3Ext r u0l u0h m u1h u2l u2h v0l v0h
  | .s2 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u2l u2h) 2
      checkTree3Ext l u0l u0h u1l u1h u2l m v0l v0h && checkTree3Ext r u0l u0h u1l u1h m u2h v0l v0h
  | .s3 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add v0l v0h) 2
      checkTree3Ext l u0l u0h u1l u1h u2l u2h v0l m && checkTree3Ext r u0l u0h u1l u1h u2l u2h m v0h

private lemma interior_fac_le3 {S u v : ℝ} {ul uh uc_l uc_h vl vh vc_l vc_h : Nat}
    (hu0 : (ul : ℝ) ≤ u) (hu1 : u ≤ (uh : ℝ))
    (huc0 : (uc_l : ℝ) ≤ S - u) (huc1 : S - u ≤ (uc_h : ℝ))
    (hv0 : (vl : ℝ) ≤ v) (hv1 : v ≤ (vh : ℝ))
    (hvc0 : (vc_l : ℝ) ≤ S - v) (hvc1 : S - v ≤ (vc_h : ℝ)) :
    4 * |v - u| * |S - u - v| ≤
      ((Nat.mul 4 (Nat.mul (absUB vl vh ul uh)
        (nMin (absUB uc_l uc_h vl vh) (absUB vc_l vc_h ul uh))) : Nat) : ℝ) := by
  have h1 := abs_sub_le_absUB hv0 hv1 hu0 hu1
  have h2a : |S - u - v| ≤ ((absUB uc_l uc_h vl vh : Nat) : ℝ) := abs_sub_le_absUB huc0 huc1 hv0 hv1
  have h2b : |S - u - v| ≤ ((absUB vc_l vc_h ul uh : Nat) : ℝ) := by
    rw [show S - u - v = (S - v) - u by ring]; exact abs_sub_le_absUB hvc0 hvc1 hu0 hu1
  have h2 := le_nMin_of_le h2a h2b
  simp only [natMul_cast, Nat.cast_ofNat]
  have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  nlinarith

set_option maxHeartbeats 400000 in
lemma checkLeaf3Ext_sound {x0 x1 x2 y0 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096)
    (hS : x0 + x1 + x2 = y0 + y1 + 4096)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hchk : checkLeaf3Ext u0l u0h u1l u1h u2l u2h v0l v0h = true) :
    100 * phi3Factored x0 x1 x2 y0 y1 4096 ≤ (phi3ScaledTarget100 : ℝ) := by
  dsimp only [checkLeaf3Ext] at hchk
  set suL := Nat.add (Nat.add u0l u1l) u2l
  set suH := Nat.add (Nat.add u0h u1h) u2h
  set v0lD := Nat.add v0l 4096
  set S := x0 + x1 + x2
  have hsuL : (suL : ℝ) ≤ S := by dsimp only [suL, S]; simp only [natAdd_cast]; linarith
  have hsuH : S ≤ (suH : ℝ) := by dsimp only [suH, S]; simp only [natAdd_cast]; linarith
  have hv0lD_le : Nat.ble v0lD suH = true := by
    apply Nat.ble_eq.mpr
    have : (v0lD : ℝ) ≤ (suH : ℝ) := by dsimp only [v0lD]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith
    exact_mod_cast this
  rw [hv0lD_le] at hchk; dsimp only at hchk
  set v1l := nMax v0l (Nat.sub suL (Nat.add v0h 4096))
  set v1h := nMin 4096 (Nat.sub suH v0lD)
  have hv1l : (v1l : ℝ) ≤ y1 :=
    nMax_le_of_le (by linarith) (natSub_cast_le (by linarith) (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith))
  have hv1h : y1 ≤ (v1h : ℝ) :=
    le_nMin_of_le hy1 (le_natSub_cast (by dsimp only [v0lD]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (by linarith))
  have hv1_ble : Nat.ble v1l v1h = true := by
    apply Nat.ble_eq.mpr; exact_mod_cast (by linarith : (v1l : ℝ) ≤ v1h)
  rw [hv1_ble] at hchk; dsimp only at hchk
  set sl := nMax suL (Nat.add (Nat.add v0l v1l) 4096)
  set sh := nMin suH (Nat.add (Nat.add v0h v1h) 4096)
  have hsl : (sl : ℝ) ≤ S := nMax_le_of_le hsuL (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith)
  have hsh : S ≤ (sh : ℝ) := le_nMin_of_le hsuH (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith)
  have hs_ble : Nat.ble sl sh = true := by
    apply Nat.ble_eq.mpr; exact_mod_cast (by linarith : (sl : ℝ) ≤ sh)
  rw [hs_ble] at hchk; dsimp only at hchk
  cases hcap : (Nat.ble 4096 (Nat.add u0l u1l) &&
      Nat.ble (Nat.add u1h u2h) (Nat.add 4096 v1l) &&
      Nat.ble u2h v1l &&
      Nat.ble 8640 sl &&
      Nat.ble sh 10560 &&
      Nat.ble 3552 v1l)
  · -- Exterior leaf: pure-`Nat` interval bound
    rw [hcap] at hchk; dsimp only at hchk
    set uc0l := nMax (Nat.add u1l u2l) (Nat.sub sl u0h)
    set uc0h := nMin (Nat.add u1h u2h) (Nat.sub sh u0l)
    set uc1l := nMax (Nat.add u0l u2l) (Nat.sub sl u1h)
    set uc1h := nMin (Nat.add u0h u2h) (Nat.sub sh u1l)
    set uc2l := nMax (Nat.add u0l u1l) (Nat.sub sl u2h)
    set uc2h := nMin (Nat.add u0h u1h) (Nat.sub sh u2l)
    set vc0l := nMax (Nat.add v1l 4096) (Nat.sub sl v0h)
    set vc0h := nMin (Nat.add v1h 4096) (Nat.sub sh v0l)
    set vc1l := nMax (Nat.add v0l 4096) (Nat.sub sl v1h)
    set vc1h := nMin (Nat.add v0h 4096) (Nat.sub sh v1l)
    set vc2l := nMax (Nat.add v0l v1l) (Nat.sub sl 4096)
    set vc2h := nMin (Nat.add v0h v1h) (Nat.sub sh 4096)
    have huc0l : (uc0l : ℝ) ≤ S - x0 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
    have huc0h : S - x0 ≤ (uc0h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
    have huc1l : (uc1l : ℝ) ≤ S - x1 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
    have huc1h : S - x1 ≤ (uc1h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
    have huc2l : (uc2l : ℝ) ≤ S - x2 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
    have huc2h : S - x2 ≤ (uc2h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
    have hvc0l : (vc0l : ℝ) ≤ S - y0 := nMax_le_of_le (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (natSub_cast_le (by linarith) (by linarith))
    have hvc0h : S - y0 ≤ (vc0h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (le_natSub_cast (by linarith) (by linarith))
    have hvc1l : (vc1l : ℝ) ≤ S - y1 := nMax_le_of_le (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (natSub_cast_le (by linarith) (by linarith))
    have hvc1h : S - y1 ≤ (vc1h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (le_natSub_cast (by linarith) (by linarith))
    have hvc2l : (vc2l : ℝ) ≤ S - 4096 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by norm_num; linarith))
    have hvc2h : S - 4096 ≤ (vc2h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by norm_num; linarith) (by linarith))
    rw [nGt_false_of_le (by linarith : (uc0l : ℝ) ≤ uc0h),
        nGt_false_of_le (by linarith : (uc1l : ℝ) ≤ uc1h),
        nGt_false_of_le (by linarith : (uc2l : ℝ) ≤ uc2h),
        nGt_false_of_le (by linarith : (vc0l : ℝ) ≤ vc0h),
        nGt_false_of_le (by linarith : (vc1l : ℝ) ≤ vc1h),
        nGt_false_of_le (by linarith : (vc2l : ℝ) ≤ vc2h)] at hchk
    simp only [Bool.or_self] at hchk
    have hble : Nat.mul 100 (Nat.mul (Nat.mul (Nat.mul
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 sh)
          (Nat.mul 4 (Nat.mul u0h uc0h))) (Nat.mul 4 (Nat.mul u1h uc1h))) (Nat.mul 4 (Nat.mul u2h uc2h)))
          (Nat.mul 4 (Nat.mul v0h vc0h))) (Nat.mul 4 (Nat.mul v1h vc1h))) (Nat.mul 16384 vc2h))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (nMin (absUB uc0l uc0h v0l v0h) (absUB vc0l vc0h u0l u0h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u0l u0h) (nMin (absUB uc0l uc0h v1l v1h) (absUB vc1l vc1h u0l u0h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u0l u0h) (nMin (absUB uc0l uc0h 4096 4096) (absUB vc2l vc2h u0l u0h))))))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (nMin (absUB uc1l uc1h v0l v0h) (absUB vc0l vc0h u1l u1h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u1l u1h) (nMin (absUB uc1l uc1h v1l v1h) (absUB vc1l vc1h u1l u1h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u1l u1h) (nMin (absUB uc1l uc1h 4096 4096) (absUB vc2l vc2h u1l u1h))))))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (nMin (absUB uc2l uc2h v0l v0h) (absUB vc0l vc0h u2l u2h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u2l u2h) (nMin (absUB uc2l uc2h v1l v1h) (absUB vc1l vc1h u2l u2h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u2l u2h) (nMin (absUB uc2l uc2h 4096 4096) (absUB vc2l vc2h u2l u2h)))))) ≤
        phi3ScaledTarget100 := Nat.ble_eq.mp hchk
    have hble_r : ((Nat.mul 100 (Nat.mul (Nat.mul (Nat.mul
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 sh)
          (Nat.mul 4 (Nat.mul u0h uc0h))) (Nat.mul 4 (Nat.mul u1h uc1h))) (Nat.mul 4 (Nat.mul u2h uc2h)))
          (Nat.mul 4 (Nat.mul v0h vc0h))) (Nat.mul 4 (Nat.mul v1h vc1h))) (Nat.mul 16384 vc2h))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (nMin (absUB uc0l uc0h v0l v0h) (absUB vc0l vc0h u0l u0h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u0l u0h) (nMin (absUB uc0l uc0h v1l v1h) (absUB vc1l vc1h u0l u0h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u0l u0h) (nMin (absUB uc0l uc0h 4096 4096) (absUB vc2l vc2h u0l u0h))))))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (nMin (absUB uc1l uc1h v0l v0h) (absUB vc0l vc0h u1l u1h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u1l u1h) (nMin (absUB uc1l uc1h v1l v1h) (absUB vc1l vc1h u1l u1h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u1l u1h) (nMin (absUB uc1l uc1h 4096 4096) (absUB vc2l vc2h u1l u1h))))))
        (Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (nMin (absUB uc2l uc2h v0l v0h) (absUB vc0l vc0h u2l u2h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u2l u2h) (nMin (absUB uc2l uc2h v1l v1h) (absUB vc1l vc1h u2l u2h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u2l u2h) (nMin (absUB uc2l uc2h 4096 4096) (absUB vc2l vc2h u2l u2h)))))) : Nat) : ℝ) ≤
        (phi3ScaledTarget100 : ℝ) := by exact_mod_cast hble
    have hS0 : 0 ≤ S := by dsimp only [S]; linarith
    have hSu0 : 0 ≤ S - x0 := by dsimp only [S]; linarith
    have hSu1 : 0 ≤ S - x1 := by dsimp only [S]; linarith
    have hSu2 : 0 ≤ S - x2 := by dsimp only [S]; linarith
    have hSv0 : 0 ≤ S - y0 := by dsimp only [S]; linarith
    have hSv1 : 0 ≤ S - y1 := by dsimp only [S]; linarith
    have hSv2 : 0 ≤ S - 4096 := by dsimp only [S]; linarith
    have hp0 : (2 * S) * (4 * x0 * (S - x0)) * (4 * x1 * (S - x1)) * (4 * x2 * (S - x2)) *
        (4 * y0 * (S - y0)) * (4 * y1 * (S - y1)) * (4 * 4096 * (S - 4096)) ≤
        ((Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 sh)
          (Nat.mul 4 (Nat.mul u0h uc0h))) (Nat.mul 4 (Nat.mul u1h uc1h))) (Nat.mul 4 (Nat.mul u2h uc2h)))
          (Nat.mul 4 (Nat.mul v0h vc0h))) (Nat.mul 4 (Nat.mul v1h vc1h))) (Nat.mul 16384 vc2h) : Nat) : ℝ) := by
      have ha0 : 2 * S ≤ 2 * (sh : ℝ) := by linarith
      have ha1 : 4 * x0 * (S - x0) ≤ 4 * ((u0h : ℝ) * (uc0h : ℝ)) := by
        have := mul_le_mul h0h huc0h hSu0 (Nat.cast_nonneg u0h); linarith
      have ha2 : 4 * x1 * (S - x1) ≤ 4 * ((u1h : ℝ) * (uc1h : ℝ)) := by
        have := mul_le_mul h1h huc1h hSu1 (Nat.cast_nonneg u1h); linarith
      have ha3 : 4 * x2 * (S - x2) ≤ 4 * ((u2h : ℝ) * (uc2h : ℝ)) := by
        have := mul_le_mul h2h huc2h hSu2 (Nat.cast_nonneg u2h); linarith
      have hb0 : 4 * y0 * (S - y0) ≤ 4 * ((v0h : ℝ) * (vc0h : ℝ)) := by
        have := mul_le_mul hv0h hvc0h hSv0 (Nat.cast_nonneg v0h); linarith
      have hb1 : 4 * y1 * (S - y1) ≤ 4 * ((v1h : ℝ) * (vc1h : ℝ)) := by
        have := mul_le_mul hv1h hvc1h hSv1 (Nat.cast_nonneg v1h); linarith
      have hb2 : 4 * 4096 * (S - 4096) ≤ 16384 * (vc2h : ℝ) := by linarith
      simp only [natMul_cast, Nat.cast_ofNat]
      have hx1 : 0 ≤ x1 := by linarith
      have hx2_nn : 0 ≤ x2 := by linarith
      have hy1_nn : 0 ≤ y1 := by linarith
      have hnn0 : 0 ≤ 2 * S := by positivity
      have hnn1 : 0 ≤ 4 * x0 * (S - x0) := by positivity
      have hnn2 : 0 ≤ 4 * x1 * (S - x1) := by positivity
      have hnn3 : 0 ≤ 4 * x2 * (S - x2) := by positivity
      have hnn4 : 0 ≤ 4 * y0 * (S - y0) := by positivity
      have hnn5 : 0 ≤ 4 * y1 * (S - y1) := by positivity
      have hnn6 : 0 ≤ 4 * 4096 * (S - 4096) := by positivity
      gcongr
    have h4096 : (4096 : ℝ) ≤ ((4096 : Nat) : ℝ) ∧ ((4096 : Nat) : ℝ) ≤ (4096 : ℝ) := by norm_num
    have hq00 := interior_fac_le3 h0l h0h huc0l huc0h hv0l hv0h hvc0l hvc0h
    have hq01 := interior_fac_le3 h0l h0h huc0l huc0h hv1l hv1h hvc1l hvc1h
    have hq02 := interior_fac_le3 h0l h0h huc0l huc0h h4096.2 h4096.1 hvc2l hvc2h
    have hq10 := interior_fac_le3 h1l h1h huc1l huc1h hv0l hv0h hvc0l hvc0h
    have hq11 := interior_fac_le3 h1l h1h huc1l huc1h hv1l hv1h hvc1l hvc1h
    have hq12 := interior_fac_le3 h1l h1h huc1l huc1h h4096.2 h4096.1 hvc2l hvc2h
    have hq20 := interior_fac_le3 h2l h2h huc2l huc2h hv0l hv0h hvc0l hvc0h
    have hq21 := interior_fac_le3 h2l h2h huc2l huc2h hv1l hv1h hvc1l hvc1h
    have hq22 := interior_fac_le3 h2l h2h huc2l huc2h h4096.2 h4096.1 hvc2l hvc2h
    have hrow0 : (4 * |y0 - x0| * |S - x0 - y0|) * (4 * |y1 - x0| * |S - x0 - y1|) * (4 * |4096 - x0| * |S - x0 - 4096|) ≤
        ((Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (nMin (absUB uc0l uc0h v0l v0h) (absUB vc0l vc0h u0l u0h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u0l u0h) (nMin (absUB uc0l uc0h v1l v1h) (absUB vc1l vc1h u0l u0h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u0l u0h) (nMin (absUB uc0l uc0h 4096 4096) (absUB vc2l vc2h u0l u0h)))) : Nat) : ℝ) := by
      rw [natMul_cast, natMul_cast]; gcongr
    have hrow1 : (4 * |y0 - x1| * |S - x1 - y0|) * (4 * |y1 - x1| * |S - x1 - y1|) * (4 * |4096 - x1| * |S - x1 - 4096|) ≤
        ((Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (nMin (absUB uc1l uc1h v0l v0h) (absUB vc0l vc0h u1l u1h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u1l u1h) (nMin (absUB uc1l uc1h v1l v1h) (absUB vc1l vc1h u1l u1h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u1l u1h) (nMin (absUB uc1l uc1h 4096 4096) (absUB vc2l vc2h u1l u1h)))) : Nat) : ℝ) := by
      rw [natMul_cast, natMul_cast]; gcongr
    have hrow2 : (4 * |y0 - x2| * |S - x2 - y0|) * (4 * |y1 - x2| * |S - x2 - y1|) * (4 * |4096 - x2| * |S - x2 - 4096|) ≤
        ((Nat.mul (Nat.mul
          (Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (nMin (absUB uc2l uc2h v0l v0h) (absUB vc0l vc0h u2l u2h))))
          (Nat.mul 4 (Nat.mul (absUB v1l v1h u2l u2h) (nMin (absUB uc2l uc2h v1l v1h) (absUB vc1l vc1h u2l u2h)))))
          (Nat.mul 4 (Nat.mul (absUB 4096 4096 u2l u2h) (nMin (absUB uc2l uc2h 4096 4096) (absUB vc2l vc2h u2l u2h)))) : Nat) : ℝ) := by
      rw [natMul_cast, natMul_cast]; gcongr
    refine le_trans ?_ hble_r
    dsimp only [phi3Factored]
    rw [natMul_cast, natMul_cast, natMul_cast, natMul_cast, Nat.cast_ofNat]
    gcongr
  · -- Peak cap leaf: scale down by `4096` and invoke `phi3_cap_le_597995_100`!
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcap
    obtain ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hcap
    have hc1r : (4096 : ℝ) ≤ x0 + x1 := by
      have : (4096 : ℝ) ≤ (u0l : ℝ) + u1l := by exact_mod_cast hc1
      linarith
    have hc2r : x1 + x2 ≤ 4096 + y1 := by
      have : (u1h : ℝ) + u2h ≤ 4096 + v1l := by exact_mod_cast hc2
      linarith
    have hc3r : x2 ≤ y1 := by
      have : (u2h : ℝ) ≤ v1l := by exact_mod_cast hc3
      linarith
    have hc4r : (8640 : ℝ) ≤ x0 + x1 + x2 := by
      have : (8640 : ℝ) ≤ sl := by exact_mod_cast hc4
      linarith
    have hc5r : x0 + x1 + x2 ≤ 10560 := by
      have : (sh : ℝ) ≤ 10560 := by exact_mod_cast hc5
      linarith
    have hc6r : (3552 : ℝ) ≤ y1 := by
      have : (3552 : ℝ) ≤ v1l := by exact_mod_cast hc6
      linarith
    have hbd := phi3_cap_le_597995_100
      (u0 := x0 / 4096) (u1 := x1 / 4096) (u2 := x2 / 4096) (v0 := y0 / 4096) (v1 := y1 / 4096)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hsc := phi3Factored_scale (c := 4096) (by norm_num) (x0 / 4096) (x1 / 4096) (x2 / 4096) (y0 / 4096) (y1 / 4096) 1
    simp only [mul_div_cancel₀ _ (by norm_num : (4096 : ℝ) ≠ 0), mul_one] at hsc
    rw [hsc]
    have hT : (phi3ScaledTarget100 : ℝ) = 597995 * (4096 : ℝ) ^ 31 := by
      dsimp only [phi3ScaledTarget100]; push_cast; ring
    rw [hT]
    have h4096_nn : (0 : ℝ) ≤ (4096 : ℝ) ^ 31 := by positivity
    nlinarith

lemma withTighten3_sound {x0 x1 x2 y0 y1 : ℝ}
    (_hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (_hx2 : x2 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096)
    (hS : x0 + x1 + x2 = y0 + y1 + 4096)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    {k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (hchk : withTighten3 u0l u0h u1l u1h u2l u2h v0l v0h k = true)
    (hk : ∀ a0l a0h a1l a1h a2l a2h b0l b0h : Nat,
      (a0l : ℝ) ≤ x0 → x0 ≤ (a0h : ℝ) → (a1l : ℝ) ≤ x1 → x1 ≤ (a1h : ℝ) →
      (a2l : ℝ) ≤ x2 → x2 ≤ (a2h : ℝ) → (b0l : ℝ) ≤ y0 → y0 ≤ (b0h : ℝ) →
      k a0l a0h a1l a1h a2l a2h b0l b0h = true →
      100 * phi3Factored x0 x1 x2 y0 y1 4096 ≤ (phi3ScaledTarget100 : ℝ)) :
    100 * phi3Factored x0 x1 x2 y0 y1 4096 ≤ (phi3ScaledTarget100 : ℝ) := by
  dsimp only [withTighten3] at hchk
  set u1l' := nMax u1l u0l; set u0h' := nMin u0h u1h
  set u2l' := nMax u2l u1l'; set u1h' := nMin u1h u2h
  have hu1l' : (u1l' : ℝ) ≤ x1 := nMax_le_of_le h1l (by linarith)
  have hu0h' : x0 ≤ (u0h' : ℝ) := le_nMin_of_le h0h (by linarith)
  have hu2l' : (u2l' : ℝ) ≤ x2 := nMax_le_of_le h2l (by linarith)
  have hu1h' : x1 ≤ (u1h' : ℝ) := le_nMin_of_le h1h (by linarith)
  set sh := Nat.add (Nat.add u0h' u1h') u2h
  set sl := Nat.add (Nat.add u0l u1l') u2l'
  have hsh_ge : Nat.ble 4096 sh = true := by
    apply Nat.ble_eq.mpr
    have : (4096 : ℝ) ≤ (sh : ℝ) := by dsimp only [sh]; simp only [natAdd_cast]; linarith
    exact_mod_cast this
  rw [hsh_ge] at hchk; dsimp only at hchk
  set v0h' := nMin v0h (Nat.div (Nat.add (Nat.sub sh 4096) 1) 2)
  set v0l' := nMax v0l (Nat.sub sl 8192)
  set u2l'' := nMax u2l' (Nat.sub 4096 (Nat.add u0h' u1h'))
  have hsh4096 : 4096 ≤ sh := Nat.ble_eq.mp hsh_ge
  have hv0h' : y0 ≤ (v0h' : ℝ) := by
    apply le_nMin_of_le hv0h
    apply div_ceil2_sound
    change 2 * y0 ≤ ((sh - 4096 : Nat) : ℝ)
    rw [Nat.cast_sub hsh4096]; dsimp only [sh]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith
  have hv0l' : (v0l' : ℝ) ≤ y0 :=
    nMax_le_of_le hv0l (natSub_cast_le hy0 (by dsimp only [sl]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith))
  have hu2l'' : (u2l'' : ℝ) ≤ x2 :=
    nMax_le_of_le hu2l' (natSub_cast_le (by linarith) (by simp only [natAdd_cast, Nat.cast_ofNat]; linarith))
  rw [nGt_false_of_le (by linarith : (u0l : ℝ) ≤ u0h'),
      nGt_false_of_le (by linarith : (u1l' : ℝ) ≤ u1h'),
      nGt_false_of_le (by linarith : (u2l'' : ℝ) ≤ u2h),
      nGt_false_of_le (by linarith : (v0l' : ℝ) ≤ v0h')] at hchk
  simp only [Bool.or_self] at hchk
  exact hk u0l u0h' u1l' u1h' u2l'' u2h v0l' v0h' h0l hu0h' hu1l' hu1h' hu2l'' h2h hv0l' hv0h' hchk

lemma checkTree3Ext_sound (t : SplitTree4) {x0 x1 x2 y0 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096)
    (hS : x0 + x1 + x2 = y0 + y1 + 4096)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hchk : checkTree3Ext t u0l u0h u1l u1h u2l u2h v0l v0h = true) :
    100 * phi3Factored x0 x1 x2 y0 y1 4096 ≤ (phi3ScaledTarget100 : ℝ) := by
  induction t generalizing u0l u0h u1l u1h u2l u2h v0l v0h with
  | L =>
    exact withTighten3_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun _ _ _ _ _ _ _ _ a0l a0h a1l a1h a2l a2h b0l b0h hc =>
        checkLeaf3Ext_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS a0l a0h a1l a1h a2l a2h b0l b0h hc)
  | s0 l r ihl ihr =>
    exact withTighten3_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc
        set m := Nat.div (Nat.add a0l a0h) 2
        rcases le_total x0 (m : ℝ) with hle | hge
        · exact ihl ha0l hle ha1l ha1h ha2l ha2h hb0l hb0h hc.1
        · exact ihr hge ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc.2)
  | s1 l r ihl ihr =>
    exact withTighten3_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc
        set m := Nat.div (Nat.add a1l a1h) 2
        rcases le_total x1 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l hle ha2l ha2h hb0l hb0h hc.1
        · exact ihr ha0l ha0h hge ha1h ha2l ha2h hb0l hb0h hc.2)
  | s2 l r ihl ihr =>
    exact withTighten3_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc
        set m := Nat.div (Nat.add a2l a2h) 2
        rcases le_total x2 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l hle hb0l hb0h hc.1
        · exact ihr ha0l ha0h ha1l ha1h hge ha2h hb0l hb0h hc.2)
  | s3 l r ihl ihr =>
    exact withTighten3_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc
        set m := Nat.div (Nat.add b0l b0h) 2
        rcases le_total y0 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l ha2h hb0l hle hc.1
        · exact ihr ha0l ha0h ha1l ha1h ha2l ha2h hge hb0h hc.2)

/-- Exact 3,772-leaf pure-`Nat` exterior certificate tree for `Φ₃ ≤ 5,979.95 < 5,980` (`D = 4096`). -/
def phi3CertTree5980 : SplitTree4 :=
(.s0 (.s1 (.s0 (.s3 (.s2 .L (.s0 (.s2 .L (.s0 .L .L)) (.s3 (.s2 .L (.s1 .L .L)) (.s2 .L (.s0 .L .L))))) (.s0 .L (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 (.s2 (.s1 .L .L) (.s3 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 .L (.s1 .L (.s2 .L .L))))) (.s1 .L (.s3 (.s2 .L (.s2 .L .L)) .L))) (.s3 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) (.s0 (.s2 .L .L) (.s0 .L .L))))) (.s0 (.s1 (.s0 .L .L) (.s2 .L (.s2 .L .L))) (.s0 (.s2 .L (.s2 .L .L)) (.s2 .L (.s0 .L .L))))))) (.s3 (.s1 (.s3 (.s0 (.s2 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s0 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L (.s3 .L .L))))) (.s2 (.s1 (.s0 (.s2 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s0 .L (.s3 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s1 (.s0 (.s3 .L .L) (.s3 (.s1 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 .L (.s0 .L .L)) (.s1 (.s3 (.s2 .L .L) (.s2 .L (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))))))) (.s1 (.s0 (.s3 (.s1 .L .L) (.s2 .L (.s0 .L .L))) (.s2 (.s3 .L (.s3 .L (.s0 .L .L))) (.s3 .L (.s1 .L (.s0 .L .L))))) (.s0 (.s2 (.s3 .L .L) (.s3 .L .L)) (.s2 (.s1 (.s3 .L (.s0 .L (.s0 .L .L))) (.s0 (.s0 .L .L) (.s3 .L .L))) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)))))))) (.s0 (.s2 (.s0 .L (.s1 .L (.s0 .L .L))) (.s0 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s1 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s1 .L (.s2 .L (.s0 .L .L))))))) (.s2 (.s1 (.s0 .L (.s3 .L .L)) (.s3 (.s0 .L (.s1 .L .L)) (.s0 .L (.s1 .L .L)))) (.s2 (.s3 (.s1 (.s0 .L (.s1 .L .L)) (.s0 (.s0 .L .L) (.s1 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))))) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s1 .L .L)))))) (.s1 (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 .L (.s0 .L .L)))) (.s3 (.s0 (.s2 .L .L) (.s2 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L)))) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) .L))))) (.s2 (.s0 .L (.s1 (.s0 .L .L) (.s0 .L (.s3 .L .L)))) (.s0 .L (.s1 (.s2 .L .L) (.s2 (.s3 (.s0 .L .L) .L) (.s0 .L .L))))))))))) (.s0 (.s2 (.s0 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s0 .L .L) (.s3 .L (.s0 .L .L)))) (.s0 (.s1 (.s3 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s3 (.s0 .L .L) (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s2 (.s3 .L (.s0 .L (.s0 .L .L))) (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))))) (.s2 (.s3 (.s0 (.s1 (.s3 .L (.s0 .L .L)) .L) (.s2 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) (.s1 .L .L))) (.s3 .L (.s1 (.s0 .L (.s3 .L (.s1 .L .L))) (.s2 (.s0 .L .L) .L))))) (.s0 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s1 (.s2 (.s1 .L .L) (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 (.s0 .L .L) (.s3 .L .L)))))) (.s1 (.s0 (.s3 (.s2 (.s1 (.s0 .L .L) .L) (.s0 .L .L)) (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L .L)) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))))) (.s3 (.s2 (.s3 .L (.s0 (.s0 .L .L) (.s0 .L .L))) .L) (.s3 (.s2 (.s0 (.s1 (.s1 .L .L) (.s0 .L .L)) (.s1 (.s2 (.s1 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s1 (.s0 .L .L) .L) (.s2 (.s1 .L .L) .L))) (.s2 (.s1 (.s0 .L (.s3 (.s1 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s3 (.s0 .L (.s1 .L .L)) (.s2 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) .L))))))) (.s0 (.s2 (.s3 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)))) (.s2 (.s2 (.s3 .L (.s0 .L .L)) (.s0 (.s3 .L .L) .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s0 .L .L)))))))) (.s1 (.s0 (.s2 .L (.s2 .L (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s3 (.s0 (.s1 (.s0 .L (.s1 .L .L)) (.s2 .L (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)))) (.s2 .L (.s2 (.s1 .L (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s1 .L (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) (.s1 .L (.s3 (.s1 .L .L) (.s0 .L .L))))))) (.s0 (.s2 .L (.s2 .L .L)) (.s2 .L (.s2 .L (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L)))))))) (.s1 (.s0 (.s0 (.s1 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s3 (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s2 .L .L)))) (.s3 (.s0 (.s2 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s3 (.s2 (.s0 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s0 (.s1 .L .L) (.s1 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s1 .L (.s3 .L .L))) (.s0 (.s2 (.s0 .L .L) .L) (.s1 .L (.s2 (.s0 .L .L) .L)))))) (.s2 (.s1 (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s0 .L (.s0 .L .L))) (.s3 (.s0 .L (.s1 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s3 .L .L))) (.s0 (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 (.s0 .L .L) .L)))) (.s0 (.s3 (.s1 .L .L) (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L))) (.s3 (.s1 (.s0 .L .L) (.s2 .L .L)) (.s1 .L (.s0 .L .L))))))) (.s0 (.s2 .L (.s2 (.s0 .L (.s0 .L .L)) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))))) (.s2 (.s1 (.s0 .L .L) (.s0 .L (.s3 .L .L))) (.s2 (.s3 (.s0 (.s1 .L (.s3 (.s0 .L .L) .L)) (.s1 .L (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L (.s0 .L (.s1 .L .L)))) (.s3 (.s0 (.s2 (.s1 .L (.s3 .L .L)) (.s1 .L (.s0 .L .L))) (.s1 (.s2 .L .L) (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))))))))) (.s3 (.s0 (.s1 (.s3 (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s2 .L .L)))) (.s3 (.s0 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))))) (.s0 (.s2 (.s3 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) (.s0 (.s1 (.s0 .L .L) .L) (.s3 (.s1 .L .L) (.s1 (.s0 .L .L) .L)))) (.s1 (.s3 (.s0 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))))) (.s2 (.s3 (.s0 (.s1 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s1 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)))) (.s2 (.s3 .L (.s0 (.s0 .L .L) .L)) (.s0 (.s3 .L (.s0 .L .L)) (.s1 .L .L))))))) (.s1 (.s0 (.s0 .L .L) (.s0 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L (.s3 .L .L)) (.s0 .L (.s1 .L .L)))) (.s2 (.s1 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L (.s0 .L .L)))) (.s3 (.s0 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s3 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 .L (.s1 .L (.s0 .L .L))) (.s0 .L (.s2 (.s0 .L .L) .L))))))) (.s0 (.s0 .L .L) (.s0 (.s2 (.s0 .L (.s1 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s2 .L .L))) (.s3 (.s2 (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) (.s2 (.s0 .L (.s0 .L .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s2 .L .L)))))))))))) (.s3 (.s1 (.s3 (.s1 (.s2 (.s3 (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 .L .L) (.s2 .L .L))) (.s2 (.s3 (.s0 (.s2 (.s3 .L .L) (.s3 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L))) (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s2 (.s3 .L .L) (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L))))) (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))))) (.s2 (.s3 .L (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))))) (.s2 (.s1 (.s2 (.s3 (.s0 (.s3 .L .L) (.s0 (.s3 .L (.s3 .L .L)) (.s3 .L (.s1 .L (.s2 .L (.s0 .L .L)))))) (.s3 (.s0 .L (.s0 (.s0 .L .L) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L (.s0 .L (.s0 .L .L))))) (.s3 (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L (.s0 .L .L)))) (.s0 (.s2 (.s3 .L (.s3 .L (.s1 .L .L))) (.s3 .L (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s3 .L (.s2 (.s1 .L (.s3 .L (.s0 .L .L))) (.s1 .L .L))))) (.s0 (.s3 (.s2 .L (.s3 (.s0 .L .L) .L)) (.s2 .L .L)) (.s3 (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s2 .L .L) (.s2 .L .L)) (.s0 .L (.s0 .L .L)))) (.s0 (.s3 (.s1 .L (.s2 .L .L)) (.s2 .L (.s1 .L .L))) (.s0 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) (.s2 (.s3 .L (.s0 .L .L)) .L)))) (.s2 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 (.s3 (.s1 .L .L) .L) (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s2 (.s3 .L .L) .L)))))))) (.s0 (.s3 (.s2 (.s0 (.s3 .L (.s1 .L .L)) (.s3 .L (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s0 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L))))) (.s2 (.s3 (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 .L (.s3 (.s1 .L .L) (.s0 .L .L)))) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s3 (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s1 .L .L)) (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s3 (.s0 .L .L) .L)))) (.s1 (.s3 (.s0 .L .L) (.s0 .L (.s2 .L .L))) (.s0 (.s3 .L (.s0 .L .L)) (.s0 (.s3 .L (.s0 .L .L)) .L))))) (.s0 (.s1 .L .L) (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s1 .L (.s0 .L (.s0 .L .L))))))))) (.s3 (.s3 .L (.s1 (.s0 (.s2 (.s2 (.s3 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s1 (.s2 .L .L) .L) .L)) (.s0 (.s3 .L (.s2 (.s0 .L .L) .L)) .L))) (.s1 (.s2 (.s3 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s1 .L .L))) (.s2 .L (.s3 (.s0 .L .L) .L))) (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s0 (.s3 (.s3 .L (.s1 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L)))) .L))) (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s3 (.s0 (.s2 .L (.s3 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)) (.s0 (.s1 .L .L) (.s0 (.s1 .L .L) .L))))) (.s0 (.s3 (.s2 (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 (.s2 .L .L) (.s2 (.s3 .L .L) (.s1 (.s0 .L .L) .L)))) (.s0 (.s3 .L (.s1 (.s0 .L .L) .L)) .L)) (.s2 (.s3 (.s0 .L (.s3 (.s1 .L .L) .L)) (.s0 .L .L)) (.s0 (.s3 (.s1 .L .L) .L) .L))) (.s3 .L (.s1 (.s2 (.s3 .L (.s0 .L .L)) .L) .L)))) (.s0 (.s2 (.s3 (.s0 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s1 (.s3 .L .L) (.s0 .L .L)))) (.s2 (.s0 (.s3 .L (.s1 .L .L)) .L) .L)) (.s3 (.s0 (.s2 .L (.s3 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)) (.s1 (.s0 .L (.s2 .L .L)) (.s0 .L .L)))) (.s0 (.s3 .L (.s2 (.s3 .L (.s0 .L .L)) .L)) .L)) .L))))) (.s2 (.s0 (.s3 (.s3 .L (.s0 (.s1 (.s2 .L .L) (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) .L) .L))) (.s1 (.s2 (.s3 (.s0 (.s0 .L .L) (.s2 (.s3 (.s0 .L .L) (.s1 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s1 .L (.s0 .L .L)) .L) (.s3 (.s2 (.s1 .L .L) (.s0 .L .L)) (.s2 .L (.s0 .L .L)))))) (.s0 (.s3 (.s2 (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) (.s1 .L .L)) (.s2 (.s3 (.s1 .L .L) .L) (.s1 (.s2 .L .L) (.s3 .L (.s0 .L .L))))) (.s2 (.s3 (.s1 (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s0 (.s0 .L .L) .L) .L)) (.s0 (.s2 (.s0 .L .L) .L) .L)) (.s1 (.s3 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s0 (.s2 (.s3 .L .L) .L) .L))) (.s3 .L (.s1 (.s2 (.s0 (.s0 .L .L) .L) (.s0 .L .L)) (.s2 .L .L))))))) (.s1 (.s3 (.s1 (.s3 .L (.s2 (.s0 .L .L) .L)) (.s3 .L (.s2 (.s0 .L .L) .L))) (.s2 (.s0 (.s3 (.s1 (.s2 .L (.s0 .L .L)) (.s2 (.s0 (.s1 .L .L) .L) .L)) (.s2 (.s3 (.s0 .L .L) .L) (.s1 .L .L))) .L) (.s0 (.s3 (.s2 .L .L) (.s1 (.s2 .L .L) (.s2 .L .L))) .L))) (.s2 .L .L))) (.s3 (.s0 .L .L) (.s1 (.s0 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))) .L)) (.s2 (.s0 (.s0 (.s2 (.s0 .L .L) .L) (.s3 .L (.s0 .L .L))) .L) (.s0 (.s0 .L .L) .L))))))) (.s0 (.s2 (.s1 (.s3 (.s0 (.s3 .L .L) (.s1 .L .L)) .L) (.s3 (.s1 (.s0 .L (.s1 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))) (.s1 (.s3 .L .L) (.s0 .L (.s0 .L .L))))) (.s2 (.s3 (.s1 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s1 (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s0 .L (.s1 .L (.s3 (.s2 .L (.s0 .L .L)) .L))) (.s0 (.s0 .L .L) (.s3 (.s1 .L (.s0 .L (.s0 .L .L))) (.s1 .L (.s0 .L .L))))))) (.s1 (.s2 (.s0 .L .L) (.s0 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) .L))))))) (.s0 (.s1 .L (.s3 (.s2 (.s0 .L .L) (.s1 .L .L)) (.s2 .L (.s0 .L .L)))) (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s1 (.s2 .L .L) (.s2 .L (.s0 .L .L))) (.s2 .L (.s0 .L .L)))))) (.s3 (.s1 (.s0 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s0 .L .L))) (.s2 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)))) (.s2 (.s1 (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s1 .L (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s0 .L .L) (.s2 (.s3 (.s0 .L .L) .L) (.s1 .L (.s0 .L .L))))) (.s0 (.s3 (.s2 (.s1 .L .L) (.s1 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s1 .L .L))) (.s3 (.s2 (.s3 (.s1 (.s2 .L .L) (.s0 .L (.s0 .L .L))) (.s1 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s3 .L .L) (.s3 .L (.s0 .L .L)))) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))))))) (.s1 (.s3 (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s0 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 .L (.s3 (.s0 .L .L) .L)))) (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) .L))) (.s3 .L (.s0 .L .L))))))) (.s1 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) .L))) (.s2 (.s1 (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L .L)) (.s3 (.s0 (.s1 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L (.s2 .L (.s0 .L .L))))) (.s1 (.s3 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) (.s3 (.s2 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) .L))) (.s0 .L (.s0 .L (.s1 .L .L)))) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L)))))))))) (.s2 (.s1 (.s3 (.s2 (.s0 .L .L) (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s2 .L .L))) (.s0 .L .L))) (.s2 (.s0 .L .L) (.s3 .L .L))) (.s3 (.s2 (.s1 (.s3 (.s0 .L (.s2 .L (.s3 (.s0 .L .L) .L))) (.s0 .L .L)) (.s3 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L (.s1 .L (.s0 .L (.s0 .L .L)))))) (.s3 (.s0 (.s2 (.s3 (.s1 (.s0 .L .L) (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s1 .L (.s0 .L (.s0 .L .L)))) (.s3 (.s1 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s2 .L (.s0 .L .L)) .L)) (.s1 (.s0 .L .L) (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L)))))) (.s0 (.s2 (.s3 (.s1 (.s0 (.s0 .L .L) .L) .L) (.s1 (.s0 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L)))) (.s1 (.s3 .L (.s0 (.s0 .L .L) .L)) .L)) .L)) (.s0 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s3 (.s0 .L .L) .L))) (.s0 (.s2 (.s1 .L (.s3 (.s0 .L .L) .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 .L .L)))) (.s2 (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s3 .L .L)) (.s3 .L (.s0 (.s2 .L (.s0 .L .L)) .L))))))) (.s0 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L)) (.s0 (.s1 (.s3 (.s0 .L .L) .L) (.s2 .L (.s2 .L .L))) (.s2 (.s0 .L .L) (.s3 (.s2 .L (.s0 .L .L)) .L)))))) (.s2 (.s3 (.s1 (.s3 (.s2 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s3 .L .L) (.s3 .L .L))) (.s0 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s2 .L .L) (.s2 .L (.s0 .L .L))))) (.s0 (.s2 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s2 .L (.s2 .L .L)))) (.s0 (.s3 (.s2 (.s1 (.s2 (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s0 (.s3 .L .L) .L)) (.s0 (.s3 .L (.s2 (.s0 .L .L) .L)) .L)) (.s1 (.s0 (.s3 (.s2 .L .L) (.s2 .L (.s2 .L .L))) (.s2 .L .L)) (.s2 .L .L))) (.s2 (.s2 (.s1 (.s0 .L .L) (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 (.s3 (.s0 .L (.s0 .L .L)) .L) (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) .L)) (.s3 (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s2 .L (.s0 .L .L)) .L)) (.s2 (.s0 .L (.s2 .L .L)) (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L)))))))) (.s3 (.s2 .L .L) (.s2 (.s0 (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s3 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s3 .L .L) .L)) .L) (.s0 (.s1 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 .L .L)) .L))))) (.s0 (.s1 (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 (.s0 .L .L) (.s2 .L .L)) (.s3 (.s2 .L .L) (.s0 .L .L)))) (.s2 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L)))))) (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) (.s1 .L (.s3 (.s0 .L .L) .L))) (.s0 .L .L)) (.s3 (.s2 (.s3 (.s0 .L .L) .L) (.s3 .L (.s0 .L .L))) .L)) (.s3 (.s0 (.s2 (.s1 .L (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s1 (.s0 .L .L) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L))) (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 (.s0 .L .L) .L)))) (.s0 (.s1 (.s0 .L .L) (.s2 .L .L)) (.s2 .L (.s0 .L .L))))))) (.s3 (.s1 (.s2 (.s3 (.s1 (.s0 .L .L) (.s2 (.s0 .L (.s0 .L .L)) .L)) (.s0 (.s2 (.s1 .L .L) (.s1 .L .L)) (.s2 (.s0 .L .L) .L))) (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L (.s2 (.s0 .L .L) .L)))) (.s2 (.s0 (.s3 (.s3 (.s0 .L .L) (.s2 (.s0 (.s1 .L .L) .L) .L)) (.s2 (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s3 (.s0 .L .L) (.s0 .L (.s1 .L .L)))) (.s0 (.s1 .L .L) (.s1 .L .L)))) (.s1 (.s3 (.s1 .L .L) (.s2 (.s0 (.s1 .L .L) .L) .L)) (.s2 .L .L))) (.s2 (.s3 .L (.s1 (.s0 .L .L) .L)) .L))) (.s0 (.s1 (.s2 (.s3 (.s0 (.s1 .L (.s1 .L .L)) (.s2 .L (.s0 .L .L))) (.s0 .L .L)) (.s3 (.s0 (.s2 (.s0 .L .L) .L) (.s2 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s2 (.s1 (.s2 (.s3 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) .L)) (.s0 .L .L))) (.s2 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s2 (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s1 .L (.s0 .L .L)))))) (.s2 (.s3 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s3 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s0 .L .L) .L)) (.s3 (.s2 .L .L) (.s2 (.s0 (.s1 .L .L) .L) .L)))) (.s0 (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) (.s1 .L .L)))) (.s3 (.s1 (.s2 .L .L) (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) .L) (.s2 (.s0 (.s0 .L .L) .L) .L)))))))))) (.s2 (.s2 (.s3 (.s0 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L (.s3 .L (.s0 .L .L))) (.s0 .L (.s0 .L .L)))) (.s1 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s0 .L (.s0 .L .L)) (.s1 .L .L))))) (.s2 (.s0 (.s3 (.s3 .L (.s2 .L .L)) (.s3 (.s1 (.s3 (.s0 .L .L) .L) .L) (.s1 .L .L))) .L) (.s0 (.s3 .L (.s2 (.s3 .L (.s0 .L .L)) .L)) .L))) .L) (.s0 (.s3 (.s3 (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L (.s3 (.s1 .L .L) .L)) (.s1 (.s3 (.s0 (.s0 .L .L) .L) (.s0 .L (.s0 .L (.s1 .L .L)))) (.s0 (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L .L)) .L)))) (.s1 (.s0 .L (.s2 .L (.s0 .L (.s2 .L .L)))) (.s0 .L (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L))))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s1 .L .L) (.s1 .L .L)))) (.s3 (.s0 (.s3 (.s2 (.s0 (.s3 .L (.s1 (.s2 .L (.s0 .L .L)) .L)) .L) .L) (.s2 (.s0 (.s1 (.s0 .L .L) (.s1 .L .L)) (.s1 (.s3 (.s0 (.s0 .L .L) .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s1 (.s0 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s2 .L (.s0 .L .L))) (.s3 .L (.s0 (.s1 (.s0 .L .L) .L) .L))) (.s0 (.s3 .L (.s1 (.s2 .L (.s0 .L .L)) .L)) .L)))) (.s1 (.s3 .L (.s1 (.s2 (.s3 .L (.s0 (.s0 .L .L) .L)) .L) .L)) .L)) (.s1 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s3 (.s0 .L .L) .L))) .L) (.s3 (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s0 (.s0 .L .L) (.s3 .L .L))) (.s0 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) (.s3 .L (.s0 (.s2 .L (.s0 .L .L)) .L)))) (.s2 .L (.s0 .L (.s0 .L .L))))) (.s0 (.s3 (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 .L (.s3 .L .L))) (.s0 .L .L)) (.s3 (.s0 (.s2 (.s3 .L (.s0 .L .L)) .L) .L) (.s0 (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s1 (.s3 .L .L) .L)))))))) (.s0 (.s3 (.s3 (.s0 (.s3 .L (.s0 (.s2 (.s1 .L .L) .L) .L)) .L) (.s0 (.s1 (.s3 (.s0 (.s1 (.s2 (.s0 .L .L) .L) (.s0 (.s1 .L .L) .L)) .L) (.s1 (.s2 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 .L (.s0 (.s2 .L .L) .L))) (.s2 (.s0 .L (.s0 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) .L)))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s2 .L .L)) .L)) (.s2 .L .L))) (.s0 (.s3 (.s1 (.s3 (.s2 (.s1 .L (.s0 .L (.s1 .L .L))) (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L (.s3 (.s0 .L .L) .L)))) (.s0 .L (.s1 .L (.s0 .L .L)))) (.s3 (.s2 (.s1 (.s0 .L (.s3 .L .L)) (.s0 .L .L)) (.s1 (.s0 .L (.s2 .L .L)) (.s0 (.s0 .L .L) .L))) (.s1 (.s2 .L (.s2 .L (.s0 .L .L))) (.s0 .L (.s1 (.s0 .L .L) .L))))) (.s1 (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))))) (.s3 (.s1 (.s3 (.s0 (.s1 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 (.s3 .L .L) .L) .L)) (.s2 .L .L)) (.s0 (.s2 (.s1 .L (.s2 .L (.s0 .L .L))) (.s1 (.s2 .L .L) (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)))) (.s2 (.s1 (.s3 (.s0 .L (.s1 (.s0 .L .L) .L)) (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s1 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 .L .L))))) (.s2 (.s0 (.s3 .L (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L .L))) .L) (.s0 (.s3 .L (.s1 (.s3 .L (.s0 .L .L)) .L)) .L))) (.s1 (.s3 (.s2 (.s0 .L (.s1 .L (.s2 .L (.s0 .L .L)))) (.s0 (.s0 .L .L) (.s1 (.s2 .L .L) (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L))))) (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s3 (.s1 (.s0 .L (.s2 .L (.s3 (.s0 .L .L) .L))) (.s0 .L (.s0 .L .L))) (.s0 .L .L)) (.s3 (.s0 (.s1 (.s1 .L .L) (.s1 (.s1 .L .L) (.s0 .L .L))) (.s1 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L)))))))))) (.s1 (.s3 (.s2 .L .L) (.s0 (.s3 (.s1 (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s2 .L .L) (.s2 .L (.s0 .L .L))) (.s2 .L .L))) (.s2 (.s0 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) .L) (.s2 .L .L))) (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L))) (.s1 (.s0 .L (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s0 (.s2 .L (.s1 .L .L)) (.s3 (.s2 .L .L) (.s2 .L .L)))))) (.s3 (.s2 .L .L) (.s0 (.s2 (.s1 (.s0 (.s2 .L (.s0 .L .L)) (.s3 .L .L)) (.s3 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s0 (.s3 (.s2 .L .L) .L) (.s2 .L .L)) (.s2 .L .L))) (.s2 .L .L))))) (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s2 (.s0 .L .L) .L))) (.s0 (.s3 .L (.s1 (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) .L)) (.s2 .L .L))) .L)) (.s0 .L (.s1 .L .L))))))) (.s1 (.s3 (.s0 (.s2 (.s3 (.s0 (.s3 .L (.s0 (.s0 .L .L) .L)) .L) (.s0 (.s1 (.s3 (.s0 (.s2 (.s1 .L .L) .L) (.s3 .L (.s1 (.s0 .L .L) .L))) (.s1 (.s2 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 .L .L)) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))) (.s0 (.s3 .L (.s1 (.s0 .L .L) .L)) (.s2 .L .L))) (.s3 .L (.s0 (.s1 (.s1 (.s2 (.s2 .L .L) .L) (.s2 .L .L)) .L) .L)))) (.s0 (.s2 (.s3 .L (.s0 (.s0 .L .L) .L)) .L) .L)) (.s1 (.s2 .L .L) .L)) (.s0 (.s0 (.s3 (.s2 (.s1 (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s1 .L (.s2 .L .L)) (.s1 .L .L))) (.s0 (.s1 .L .L) (.s2 (.s0 .L .L) (.s1 .L .L)))) (.s0 (.s2 (.s3 (.s1 .L .L) .L) (.s3 .L (.s0 .L .L))) (.s3 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L))))) (.s0 (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s2 .L .L)) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 (.s3 (.s0 .L .L) (.s1 .L .L)) (.s1 .L .L)) (.s2 (.s0 .L .L) .L)))) (.s2 (.s1 (.s3 (.s0 .L (.s1 .L (.s0 .L .L))) (.s0 .L (.s0 .L .L))) (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s1 .L .L))) (.s0 (.s0 .L .L) (.s1 .L .L)))) (.s1 (.s2 (.s3 (.s0 .L (.s1 .L .L)) (.s0 .L .L)) (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s0 (.s1 .L .L) (.s2 (.s0 .L .L) .L)) (.s2 (.s1 .L .L) (.s0 .L .L)))))) (.s2 (.s3 (.s1 (.s0 (.s3 (.s1 (.s2 (.s3 (.s0 .L (.s2 .L .L)) (.s2 .L .L)) (.s3 .L (.s0 .L .L))) (.s2 (.s0 (.s3 .L (.s1 .L .L)) .L) (.s0 .L .L))) (.s2 (.s1 .L (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L))) (.s1 (.s2 .L .L) (.s3 (.s0 .L .L) .L)))) (.s3 (.s3 (.s2 .L .L) (.s1 (.s2 (.s2 .L .L) (.s0 .L .L)) (.s2 .L .L))) (.s1 (.s2 (.s3 (.s0 (.s2 .L .L) (.s2 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) .L) (.s0 .L (.s1 .L .L)))) (.s2 (.s0 (.s3 .L (.s2 .L (.s0 .L .L))) .L) (.s0 (.s3 .L .L) .L))))) (.s3 (.s2 .L .L) (.s0 (.s1 (.s2 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 .L .L)) (.s2 (.s2 .L .L) .L)) (.s2 .L .L)))) (.s1 (.s3 (.s0 (.s2 (.s1 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s3 (.s1 .L (.s0 .L .L)) .L))) (.s1 (.s2 .L .L) (.s3 (.s0 .L (.s0 .L .L)) (.s2 .L .L))))) (.s0 (.s1 (.s0 .L .L) (.s2 .L .L)) (.s2 (.s1 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))))) (.s0 (.s3 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s3 (.s1 .L .L) .L) .L)) (.s1 (.s2 .L .L) (.s2 .L .L))) (.s3 (.s1 (.s2 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) (.s2 (.s2 .L .L) (.s0 .L .L))) (.s1 (.s2 (.s2 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 .L .L))))))) (.s3 (.s2 (.s0 (.s3 .L (.s1 (.s2 (.s0 .L .L) .L) .L)) (.s3 .L (.s0 .L .L))) (.s3 .L (.s0 .L .L))) (.s1 (.s0 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s1 .L .L) (.s1 .L .L))) (.s2 (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s1 .L .L)))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) .L)))))) (.s2 (.s3 (.s1 (.s3 .L (.s0 (.s3 (.s2 .L .L) (.s0 (.s1 (.s2 (.s2 .L .L) (.s2 .L .L)) (.s2 .L .L)) (.s2 .L .L))) .L)) (.s0 (.s0 .L .L) .L)) (.s1 (.s0 (.s3 (.s0 (.s1 (.s2 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 .L .L))) (.s2 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s2 (.s0 .L .L) .L)))) (.s1 (.s2 (.s3 .L (.s2 (.s0 .L .L) (.s2 .L .L))) (.s3 .L (.s2 (.s0 .L .L) .L))) (.s2 .L .L))) (.s2 (.s1 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s2 .L (.s0 .L .L)) (.s3 (.s2 .L .L) (.s2 .L (.s0 .L .L))))) (.s1 (.s0 (.s0 .L .L) (.s3 (.s2 (.s0 .L .L) .L) .L)) (.s0 (.s3 (.s1 .L .L) .L) (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))))) (.s1 (.s3 (.s2 .L .L) (.s2 (.s0 (.s2 (.s3 .L .L) (.s3 .L .L)) (.s2 .L .L)) (.s3 (.s1 .L .L) (.s0 (.s0 .L .L) .L)))) (.s3 .L (.s0 (.s2 (.s2 .L .L) (.s2 .L .L)) (.s2 .L .L))))) (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s1 (.s2 (.s0 (.s2 (.s3 .L .L) (.s3 .L .L)) (.s2 .L .L)) (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s2 (.s2 .L .L) (.s0 .L .L))) (.s2 .L (.s0 .L .L)))) (.s1 (.s0 (.s2 .L .L) .L) (.s0 .L .L))))) (.s1 (.s2 (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s0 (.s1 (.s2 .L .L) .L) (.s1 .L .L)) (.s1 .L .L))) (.s3 .L (.s1 (.s0 .L .L) .L))) (.s0 (.s0 .L .L) .L))))) (.s2 (.s3 (.s0 (.s0 (.s3 .L (.s2 (.s0 .L .L) .L)) .L) .L) (.s0 (.s0 (.s2 (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s3 .L .L) (.s3 .L .L))) (.s3 (.s2 .L .L) (.s0 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 .L .L)))) (.s0 (.s0 (.s2 (.s0 .L .L) .L) .L) .L))) (.s1 (.s0 (.s3 (.s0 .L .L) (.s0 (.s0 (.s3 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 .L .L))) .L) (.s0 (.s2 (.s0 .L .L) .L) .L)))))) (.s0 (.s1 (.s0 (.s0 (.s3 (.s1 .L (.s2 .L (.s2 .L (.s0 .L .L)))) (.s1 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 .L (.s2 (.s3 (.s2 .L .L) .L) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L))))) (.s0 (.s2 (.s1 .L (.s3 (.s1 .L .L) .L)) (.s2 (.s3 (.s0 (.s1 .L (.s1 .L .L)) (.s2 .L (.s0 .L .L))) .L) (.s2 (.s3 (.s1 (.s0 .L .L) (.s3 (.s1 .L (.s0 .L .L)) .L)) .L) (.s3 (.s1 (.s0 .L .L) (.s3 (.s2 (.s0 .L .L) .L) .L)) .L)))) (.s2 (.s3 (.s2 (.s0 .L .L) (.s3 .L (.s0 .L .L))) .L) (.s3 (.s2 (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s2 (.s0 (.s3 (.s1 .L (.s0 .L .L)) .L) (.s3 (.s2 .L .L) .L)) (.s0 (.s3 (.s2 (.s0 .L .L) .L) .L) (.s3 (.s2 .L .L) .L)))) (.s2 .L (.s0 .L .L)))))) (.s1 (.s3 (.s2 (.s0 (.s1 (.s3 (.s0 (.s0 .L .L) (.s2 .L (.s3 .L .L))) (.s0 .L .L)) (.s3 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s3 (.s0 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 .L .L) (.s1 (.s0 .L (.s0 .L .L)) (.s3 (.s0 .L .L) .L)))) (.s0 (.s0 .L .L) (.s2 .L (.s0 .L (.s0 .L .L))))) (.s3 (.s1 (.s0 (.s3 .L .L) (.s2 (.s0 .L .L) (.s0 .L (.s2 .L (.s0 .L .L))))) (.s0 (.s0 .L .L) (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s3 (.s0 .L .L) .L)))) (.s0 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L .L) (.s0 .L .L)))))) (.s0 (.s2 (.s3 (.s1 (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 (.s3 .L (.s0 .L .L)) (.s3 (.s2 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s0 .L (.s0 .L .L))) (.s3 (.s1 .L .L) (.s0 (.s0 .L .L) .L)))) (.s3 (.s1 (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 (.s2 .L .L) (.s2 (.s1 .L .L) (.s1 .L .L)))) (.s0 (.s2 (.s1 .L (.s3 .L .L)) (.s1 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L))))) (.s3 (.s2 (.s0 (.s1 (.s1 (.s2 .L (.s0 .L .L)) (.s3 (.s2 .L .L) .L)) (.s1 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)))) (.s1 (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 .L .L) (.s0 .L (.s2 .L .L))) (.s0 .L (.s1 .L .L)))) (.s2 (.s1 (.s3 (.s0 .L (.s2 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) .L) (.s3 (.s0 (.s2 .L .L) (.s2 .L .L)) (.s2 .L .L))) (.s3 (.s1 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) (.s0 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 .L .L)))))) (.s0 (.s1 (.s2 (.s1 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s1 .L .L) (.s0 .L .L))) (.s2 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s1 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 (.s3 (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) .L) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) .L)) (.s3 .L .L))))) (.s2 (.s0 (.s1 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s1 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s1 (.s2 .L (.s0 .L .L)) (.s3 (.s0 .L .L) .L)))) (.s1 (.s2 (.s0 .L (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 .L (.s1 .L (.s0 .L .L)))) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))))))))) (.s0 (.s2 (.s0 .L .L) (.s2 (.s0 .L (.s0 .L .L)) (.s2 (.s0 .L (.s0 .L (.s0 .L .L))) (.s0 .L (.s3 (.s0 .L .L) .L))))) (.s3 (.s2 (.s0 .L (.s0 .L .L)) (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s1 .L (.s2 .L (.s0 .L .L)))) (.s0 (.s3 (.s1 .L .L) (.s0 .L .L)) (.s1 .L (.s2 (.s0 .L .L) .L))))) (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L (.s2 .L .L)))))) (.s3 (.s2 (.s0 (.s3 (.s0 (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s1 .L .L))) (.s0 (.s3 (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)))) (.s3 (.s2 (.s0 (.s1 (.s0 .L .L) .L) (.s3 (.s0 (.s1 .L .L) .L) (.s2 .L .L))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s1 (.s0 .L .L) .L))))) (.s0 (.s1 (.s3 (.s0 (.s1 (.s2 .L .L) (.s2 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s3 (.s2 (.s1 .L .L) (.s0 .L .L)) (.s2 (.s0 (.s1 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s1 .L .L) (.s2 (.s1 .L .L) (.s0 .L .L))))) (.s2 (.s3 (.s0 .L .L) (.s0 (.s3 .L (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s1 (.s0 .L .L) .L) (.s1 .L .L))))) (.s3 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L)) (.s1 (.s3 (.s2 .L .L) (.s0 .L .L)) (.s0 .L .L)))))) (.s1 (.s0 (.s2 (.s0 .L (.s1 .L .L)) (.s2 (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)))) (.s3 (.s0 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 .L .L))) (.s2 (.s1 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L))) (.s0 (.s1 .L .L) (.s2 .L (.s0 .L .L))))) (.s0 (.s2 (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s1 (.s0 (.s0 .L .L) (.s3 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s2 (.s0 (.s3 .L .L) .L) (.s0 (.s3 .L (.s0 .L .L)) .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)))))))) (.s1 (.s3 (.s1 (.s2 (.s3 (.s0 (.s2 (.s0 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s3 (.s1 .L (.s2 .L .L)) .L))) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s1 .L .L)) .L))) (.s2 (.s1 .L .L) (.s3 (.s0 .L .L) .L))) (.s3 (.s2 (.s1 (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 (.s2 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s3 .L .L))) .L) (.s3 (.s2 (.s3 (.s0 .L .L) .L) .L) .L)) (.s3 (.s2 (.s3 .L (.s0 (.s0 .L .L) .L)) (.s3 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s3 (.s2 .L .L) (.s2 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))))) (.s2 (.s3 (.s1 (.s0 (.s2 (.s1 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) (.s3 (.s3 .L (.s0 .L .L)) .L)) (.s3 (.s0 (.s2 (.s2 .L .L) (.s2 .L .L)) (.s2 .L .L)) (.s2 (.s0 .L .L) (.s0 .L (.s2 .L .L))))) (.s2 (.s3 .L (.s0 (.s1 .L .L) .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s2 (.s1 .L .L) (.s2 .L .L)) (.s2 .L (.s0 .L .L)))))) (.s0 (.s3 (.s2 .L (.s0 .L (.s0 .L .L))) (.s2 (.s0 (.s1 .L .L) (.s2 .L .L)) (.s0 (.s3 (.s0 .L .L) .L) (.s2 .L (.s0 .L .L))))) (.s3 (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s1 .L .L) .L)) .L) (.s1 (.s2 (.s0 .L (.s1 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s3 .L (.s0 .L .L)) .L))))) (.s0 (.s1 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s0 .L (.s2 .L (.s0 .L .L))))) (.s1 (.s2 .L (.s2 .L (.s0 .L .L))) (.s1 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) (.s0 (.s3 (.s0 .L .L) .L) (.s3 .L .L)))))) (.s3 (.s2 (.s3 (.s0 (.s3 (.s0 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s0 (.s0 .L .L) .L) .L)) .L) (.s0 (.s0 (.s1 (.s2 (.s0 .L .L) .L) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L .L))) (.s1 (.s0 .L .L) .L))) (.s2 (.s0 .L .L) .L)) (.s2 (.s0 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L))) (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) .L)))))) (.s0 (.s1 (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s2 (.s1 .L (.s0 .L .L)) (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s2 .L .L) .L)))) (.s2 (.s0 (.s1 .L (.s0 .L .L)) (.s1 .L .L)) (.s2 (.s3 (.s0 (.s0 .L .L) .L) .L) (.s3 (.s1 .L (.s0 .L .L)) .L))))) (.s3 (.s2 (.s3 (.s3 (.s0 (.s2 (.s0 (.s2 .L .L) .L) .L) .L) (.s0 (.s2 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 .L .L)) (.s0 (.s0 .L .L) .L)) .L)) (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) .L) (.s1 .L .L)))) (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s0 (.s3 (.s0 (.s0 .L .L) .L) (.s0 .L .L)) .L)) (.s2 (.s0 .L .L) .L))) (.s1 (.s0 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s0 (.s1 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))) (.s3 (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s0 .L .L))))))))

/-- **PURE KERNEL REFLECTION (`by rfl`, ZERO AXIOMS)**:
    All 3,772 leaves of `phi3CertTree5980` close the exterior of `B₃` below `5979.95`! -/
theorem phi3_cert_tree_5980_ok :
    checkTree3Ext phi3CertTree5980 0 4096 0 4096 0 4096 0 4096 = true := by rfl

/-! ### Part 5: Global Main Theorems (`Φ₃ ≤ 5979.95`, `Φ₃ ≤ 5980`, Exact Integer Ceiling `5980`) -/

/-- Canonical 4D polytope bound: `phi3Factored u0 u1 u2 v0 v1 1 ≤ 5979.95`. -/
theorem phi3_canonical_le_597995_100 {u0 u1 u2 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ 1)
    (hv0 : 0 ≤ v0) (hv01 : v0 ≤ v1) (hv1 : v1 ≤ 1)
    (hS : u0 + u1 + u2 = v0 + v1 + 1) :
    phi3Factored u0 u1 u2 v0 v1 1 ≤ 597995 / 100 := by
  have htree := checkTree3Ext_sound phi3CertTree5980
    (x0 := 4096 * u0) (x1 := 4096 * u1) (x2 := 4096 * u2) (y0 := 4096 * v0) (y1 := 4096 * v1)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    phi3_cert_tree_5980_ok
  have hsc := phi3Factored_scale (c := 4096) (by norm_num) u0 u1 u2 v0 v1 1
  simp only [mul_one] at hsc
  rw [hsc] at htree
  have hT : (phi3ScaledTarget100 : ℝ) = 597995 * (4096 : ℝ) ^ 31 := by
    dsimp only [phi3ScaledTarget100]; push_cast; ring
  rw [hT] at htree
  have hpos : (0 : ℝ) < (4096 : ℝ) ^ 31 := by positivity
  nlinarith

/-- **SHARP MARGIN GLOBAL BOUND (`Φ₃ ≤ 5979.95`)**:
    For all `u, v ∈ [0, 1]³` with `∑ u = ∑ v > 0`, `Φ₃(u, v) ≤ 5979.95`. -/
theorem phi3_exact_global_le_597995_100 (u v : Fin 3 → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j)
    (hSpos : 0 < ∑ j : Fin 3, u j) :
    phiNormProd u v ≤ 597995 / 100 := by
  rw [phi3_factored_exact u v hS]
  obtain ⟨a0, a1, a2, ha01, ha12, ha0m, ha1m, ha2m, hSa, hfa⟩ :=
    exists_sorted3_u (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  obtain ⟨b0, b1, b2, hb01, hb12, hb0m, hb1m, hb2m, hSb, hfb⟩ :=
    exists_sorted3_v a0 a1 a2 (v 0) (v 1) (v 2)
  rw [← hfa, ← hfb]
  have ha0 : 0 ≤ a0 := by rcases ha0m with rfl | rfl | rfl <;> exact hu0 _
  have ha2_le : a2 ≤ 1 := by rcases ha2m with rfl | rfl | rfl <;> exact hu1 _
  have hb0 : 0 ≤ b0 := by rcases hb0m with rfl | rfl | rfl <;> exact hv0 _
  have hb2_le : b2 ≤ 1 := by rcases hb2m with rfl | rfl | rfl <;> exact hv1 _
  have hSu : ∑ j : Fin 3, u j = u 0 + u 1 + u 2 := by simp [Fin.sum_univ_three]
  have hSv : ∑ j : Fin 3, v j = v 0 + v 1 + v 2 := by simp [Fin.sum_univ_three]
  have hSab : a0 + a1 + a2 = b0 + b1 + b2 := by linarith
  have hSpos' : 0 < a0 + a1 + a2 := by linarith
  -- Swap `(a, b)` if needed so `b2 = max(a2, b2) > 0`
  have hcanon : ∀ x0 x1 x2 y0 y1 y2 : ℝ,
      0 ≤ x0 → x0 ≤ x1 → x1 ≤ x2 → x2 ≤ y2 → 0 ≤ y0 → y0 ≤ y1 → y1 ≤ y2 → y2 ≤ 1 →
      0 < y2 → x0 + x1 + x2 = y0 + y1 + y2 →
      phi3Factored x0 x1 x2 y0 y1 y2 ≤ 597995 / 100 := by
    intro x0 x1 x2 y0 y1 y2 hx0 hx01 hx12 hx2y hy0 hy01 hy12 hy2 hy2pos hSxy
    have hsc := phi3Factored_scale hy2pos (x0 / y2) (x1 / y2) (x2 / y2) (y0 / y2) (y1 / y2) 1
    have hdiv : ∀ z : ℝ, y2 * (z / y2) = z := fun z => mul_div_cancel₀ z (ne_of_gt hy2pos)
    simp only [hdiv, mul_one] at hsc
    rw [hsc]
    have hbd := phi3_canonical_le_597995_100
      (div_nonneg hx0 (le_of_lt hy2pos))
      (div_le_div_of_nonneg_right hx01 (le_of_lt hy2pos))
      (div_le_div_of_nonneg_right hx12 (le_of_lt hy2pos))
      ((div_le_one hy2pos).mpr hx2y)
      (div_nonneg hy0 (le_of_lt hy2pos))
      (div_le_div_of_nonneg_right hy01 (le_of_lt hy2pos))
      ((div_le_one hy2pos).mpr hy12)
      (by field_simp [ne_of_gt hy2pos]; linarith)
    have hy2_pow : y2 ^ 31 ≤ 1 := pow_le_one₀ (le_of_lt hy2pos) hy2
    have hphi_nn : 0 ≤ phi3Factored (x0 / y2) (x1 / y2) (x2 / y2) (y0 / y2) (y1 / y2) 1 :=
      phi3Factored_nonneg (div_nonneg hx0 (le_of_lt hy2pos))
        (div_nonneg (by linarith) (le_of_lt hy2pos)) (div_nonneg (by linarith) (le_of_lt hy2pos))
        (div_nonneg hy0 (le_of_lt hy2pos)) (div_nonneg (by linarith) (le_of_lt hy2pos))
        (by norm_num) (by field_simp [ne_of_gt hy2pos]; linarith)
    calc y2 ^ 31 * phi3Factored (x0 / y2) (x1 / y2) (x2 / y2) (y0 / y2) (y1 / y2) 1
        ≤ 1 * (597995 / 100) := mul_le_mul hy2_pow hbd hphi_nn (by norm_num)
      _ = 597995 / 100 := one_mul _
  rcases le_total a2 b2 with hab | hba
  · exact hcanon a0 a1 a2 b0 b1 b2 ha0 ha01 ha12 hab hb0 hb01 hb12 hb2_le (by linarith) hSab
  · rw [← phi3Factored_swap_uv hSab]
    exact hcanon b0 b1 b2 a0 a1 a2 hb0 hb01 hb12 hba ha0 ha01 ha12 ha2_le (by linarith) hSab.symm

/-- **PILLAR 1 CROWN JEWEL THEOREM (`Φ₃ ≤ 5,980`)**:
    For ALL `u, v ∈ [0, 1]³` with `∑ u = ∑ v > 0`, `Φ₃(u, v) ≤ 5,980` (exact integer ceiling!). -/
theorem phi3_exact_global_le_5980 (u v : Fin 3 → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j)
    (hSpos : 0 < ∑ j : Fin 3, u j) :
    phiNormProd u v ≤ 5980 :=
  le_trans (phi3_exact_global_le_597995_100 u v hu0 hu1 hv0 hv1 hS hSpos) (by norm_num)

/-- **EXACT INTEGER CEILING `⌈max Φ₃⌉ = 5,980`**:
    Combines the certified witness `Φ₃(w) > 5979.85` with the universal pure-kernel bound `Φ₃ ≤ 5980`. -/
theorem phi3_exact_integer_ceiling :
    (∃ u v : Fin 3 → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, u j ≤ 1) ∧ (∀ j, 0 ≤ v j) ∧ (∀ j, v j ≤ 1) ∧
      ∑ j : Fin 3, u j = ∑ j : Fin 3, v j ∧ 0 < ∑ j : Fin 3, u j ∧ (597985 / 100 : ℝ) < phiNormProd u v) ∧
    (∀ u v : Fin 3 → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ 1) →
      ∑ j : Fin 3, u j = ∑ j : Fin 3, v j → 0 < ∑ j : Fin 3, u j → phiNormProd u v ≤ 5980) := by
  refine ⟨⟨fun _ => 7809 / 10000, ![3 * (7809 / 10000 : ℝ) - 2, 1, 1],
    fun _ => by norm_num, fun _ => by norm_num,
    fun j => by fin_cases j <;> norm_num, fun j => by fin_cases j <;> norm_num,
    by simp [Fin.sum_univ_three]; ring, by simp,
    phi3_extremal_barrier_5979_85⟩, phi3_exact_global_le_5980⟩

end SSRV5
