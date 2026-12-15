import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Shared Foundations for `ssr-k3-lower-bounds-v5` (`SSRV5.Common`)

Author: Ivan Bešević (Independent Researcher, ORCID 0009-0004-4124-1465)

This module provides shared definitions and zero-trust kernel engines used across all four pillars:
1. Normalized Galois conjugate norm product `phiNormProd` (`Φ_k`) and half-sign-sums.
2. Exact 2nd-, 4th-, and 6th-moment Walsh–Hadamard Parseval identities for all `k ≥ 1`.
3. Sharp moment inequalities (Cauchy–Schwarz, Hölder `U₂³ ≤ S² U₄`, `U₄² ≤ U₂ U₆`, and
   exact hypersimplex envelopes `gHypP p S = ⌊S⌋ + (S - ⌊S⌋)^p`).
4. Pure-`Nat` 4D dyadic bisection tree `SplitTree4` and interval arithmetic soundness lemmas.
5. Pure-`Int` univariate polynomial & exact integer Bernstein positivity kernel engine
   (proving `P(a) > 0` on `[lo, hi]` via uniform subintervals by pure kernel `by rfl`).
-/

namespace SSRV5

/-! ### Part 1: Sign Sums & Normalized Galois Conjugate Norm Product `Φ_k` -/

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Full signed sum `∑_i signVal (σ i) * z i`. -/
def signedSum {m : ℕ} (σ : Fin m → Bool) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, signVal (σ i) * z i

/-- Half-signed sum fixing `u 0` with `+1`: `u 0 + ∑_i signVal (τ i) * u (i.succ)`. -/
def halfSignSum {m : ℕ} (τ : Fin m → Bool) (u : Fin (m + 1) → ℝ) : ℝ :=
  u 0 + ∑ i : Fin m, signVal (τ i) * u i.succ

/-- All-plus sign vector `τ₀ : Fin m → Bool`. -/
def allPlus (m : ℕ) : Fin m → Bool := fun _ => true

/-- Normalized Galois conjugate norm product `Φ_k(u, v)` on `∑ u_j = ∑ v_j`. -/
def phiNormProd {m : ℕ} (u v : Fin (m + 1) → ℝ) : ℝ :=
  let S := ∑ j : Fin (m + 1), u j
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  (2 * S) *
    (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) *
    (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ u) ^ 2)) *
    (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2|)

lemma halfSignSum_allPlus {m : ℕ} (u : Fin (m + 1) → ℝ) :
    halfSignSum (allPlus m) u = ∑ j : Fin (m + 1), u j := by
  simp [halfSignSum, allPlus, signVal, Fin.sum_univ_succ]

lemma abs_halfSignSum_le {m : ℕ} (τ : Fin m → Bool) {u : Fin (m + 1) → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    |halfSignSum τ u| ≤ ∑ j : Fin (m + 1), u j := by
  rw [halfSignSum, Fin.sum_univ_succ]
  calc |u 0 + ∑ i : Fin m, signVal (τ i) * u i.succ|
      ≤ |u 0| + |∑ i : Fin m, signVal (τ i) * u i.succ| := abs_add_le _ _
    _ ≤ u 0 + ∑ i : Fin m, |signVal (τ i) * u i.succ| := by
        rw [abs_of_nonneg (hu 0)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = u 0 + ∑ i : Fin m, u i.succ := by
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_of_nonneg (hu i.succ)]
        cases τ i <;> simp [signVal]

lemma halfSignSum_sq_le_sum_sq {m : ℕ} (τ : Fin m → Bool) {u : Fin (m + 1) → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    (halfSignSum τ u) ^ 2 ≤ (∑ j : Fin (m + 1), u j) ^ 2 := by
  have h1 := abs_halfSignSum_le τ hu
  have hnn : 0 ≤ ∑ j : Fin (m + 1), u j := Finset.sum_nonneg (fun j _ => hu j)
  rw [← sq_abs (halfSignSum τ u)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma phiNormProd_nonneg {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j) :
    0 ≤ phiNormProd u v := by
  dsimp only [phiNormProd]
  have hSnn : 0 ≤ ∑ j : Fin (m + 1), u j := Finset.sum_nonneg (fun j _ => hu j)
  have h1 : 0 ≤ ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
      ((∑ j, u j) ^ 2 - (halfSignSum τ v) ^ 2) :=
    Finset.prod_nonneg (fun τ _ => by rw [hS]; linarith [halfSignSum_sq_le_sum_sq τ hv])
  have h2 : 0 ≤ ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
      ((∑ j, u j) ^ 2 - (halfSignSum τ u) ^ 2) :=
    Finset.prod_nonneg (fun τ _ => by linarith [halfSignSum_sq_le_sum_sq τ hu])
  have h3 : 0 ≤ ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
      ∏ σ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m),
        |(halfSignSum τ u) ^ 2 - (halfSignSum σ v) ^ 2| :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  positivity

private def finSuccBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv σ := by funext i; refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by rcases p with ⟨b, τ⟩; ext <;> rfl

private def flipBoolEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun τ i := !(τ i)
  invFun τ i := !(τ i)
  left_inv τ := by funext i; cases h : τ i <;> simp [h]
  right_inv τ := by funext i; cases h : τ i <;> simp [h]

/-! ### Part 2: Exact 2nd-, 4th-, and 6th-Moment Walsh–Hadamard Parseval Identities -/

/-- Exact 2nd-moment Walsh–Hadamard Parseval identity over `{±1}^m`. -/
theorem parseval_2nd_sign_sum : ∀ {m : ℕ} (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (signedSum σ z) ^ 2 = (2 : ℝ) ^ m * ∑ i : Fin m, (z i) ^ 2
  | 0, z => by simp [signedSum]
  | m + 1, z => by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * z 0 + signedSum p.2 (fun i => z i.succ)) ^ 2)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hpair : ∀ τ : Fin m → Bool,
          (z 0 + signedSum τ (fun i => z i.succ)) ^ 2 + (-z 0 + signedSum τ (fun i => z i.succ)) ^ 2 =
          2 * (z 0) ^ 2 + 2 * (signedSum τ (fun i => z i.succ)) ^ 2 := fun τ => by ring
      simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, parseval_2nd_sign_sum (fun i : Fin m => z i.succ), Fin.sum_univ_succ]
      push_cast; ring
    · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]

/-- Exact 4th-moment Walsh–Hadamard Parseval identity over `{±1}^m`. -/
theorem parseval_4th_sign_sum : ∀ {m : ℕ} (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (signedSum σ z) ^ 4 =
      (2 : ℝ) ^ m * (3 * (∑ i : Fin m, (z i) ^ 2) ^ 2 - 2 * ∑ i : Fin m, (z i) ^ 4)
  | 0, z => by simp [signedSum]
  | m + 1, z => by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * z 0 + signedSum p.2 (fun i => z i.succ)) ^ 4)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hpair : ∀ τ : Fin m → Bool,
          (z 0 + signedSum τ (fun i => z i.succ)) ^ 4 + (-z 0 + signedSum τ (fun i => z i.succ)) ^ 4 =
          2 * (z 0) ^ 4 + 12 * (z 0) ^ 2 * (signedSum τ (fun i => z i.succ)) ^ 2 +
            2 * (signedSum τ (fun i => z i.succ)) ^ 4 := fun τ => by ring
      simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, parseval_2nd_sign_sum (fun i : Fin m => z i.succ),
        parseval_4th_sign_sum (fun i : Fin m => z i.succ), Fin.sum_univ_succ]
      push_cast; ring
    · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]

/-- Exact 6th-moment Walsh–Hadamard Parseval identity over `{±1}^m`. -/
theorem parseval_6th_sign_sum : ∀ {m : ℕ} (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (signedSum σ z) ^ 6 =
      (2 : ℝ) ^ m * (15 * (∑ i : Fin m, (z i) ^ 2) ^ 3 -
        30 * (∑ i : Fin m, (z i) ^ 2) * (∑ i : Fin m, (z i) ^ 4) +
        16 * ∑ i : Fin m, (z i) ^ 6)
  | 0, z => by simp [signedSum]
  | m + 1, z => by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * z 0 + signedSum p.2 (fun i => z i.succ)) ^ 6)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hpair : ∀ τ : Fin m → Bool,
          (z 0 + signedSum τ (fun i => z i.succ)) ^ 6 + (-z 0 + signedSum τ (fun i => z i.succ)) ^ 6 =
          2 * (z 0) ^ 6 + 30 * (z 0) ^ 4 * (signedSum τ (fun i => z i.succ)) ^ 2 +
            30 * (z 0) ^ 2 * (signedSum τ (fun i => z i.succ)) ^ 4 +
            2 * (signedSum τ (fun i => z i.succ)) ^ 6 := fun τ => by ring
      simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, parseval_2nd_sign_sum (fun i : Fin m => z i.succ),
        parseval_4th_sign_sum (fun i : Fin m => z i.succ),
        parseval_6th_sign_sum (fun i : Fin m => z i.succ), Fin.sum_univ_succ]
      push_cast; ring
    · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]

private lemma half_sign_sum_even_pow {m : ℕ} (r : ℕ) (u : Fin (m + 1) → ℝ) :
    ∑ σ : Fin (m + 1) → Bool, (signedSum σ u) ^ (2 * r) =
      2 * ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ (2 * r) := by
  rw [Fintype.sum_equiv (finSuccBoolEquiv m) _
    (fun p => (signVal p.1 * u 0 + signedSum p.2 (fun i => u i.succ)) ^ (2 * r))]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    have hsym : ∑ τ : Fin m → Bool, (-u 0 + signedSum τ (fun i => u i.succ)) ^ (2 * r) =
        ∑ τ : Fin m → Bool, (u 0 + signedSum τ (fun i => u i.succ)) ^ (2 * r) := by
      rw [Fintype.sum_equiv (flipBoolEquiv m)]
      intro τ
      have hneg : signedSum (flipBoolEquiv m τ) (fun i => u i.succ) = -signedSum τ (fun i => u i.succ) := by
        simp only [signedSum, flipBoolEquiv, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _; cases τ i <;> simp [signVal]
      rw [hneg]
      have hsq : (-u 0 + signedSum τ (fun i => u i.succ)) ^ 2 = (u 0 + -signedSum τ (fun i => u i.succ)) ^ 2 := by ring
      rw [pow_mul, pow_mul, hsq]
    rw [hsym]; simp only [halfSignSum, signedSum]; ring
  · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]

/-- Half-sign-sum 2nd-moment Parseval identity. -/
theorem parseval_2nd_half_sign_sum {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 2 = (2 : ℝ) ^ m * ∑ j : Fin (m + 1), (u j) ^ 2 := by
  have hfull := parseval_2nd_sign_sum u
  have hsplit := half_sign_sum_even_pow 1 u
  norm_num at hsplit
  rw [hsplit, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring] at hfull
  linarith

/-- Half-sign-sum 4th-moment Parseval identity. -/
theorem parseval_4th_half_sign_sum {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 4 =
      (2 : ℝ) ^ m * (3 * (∑ j : Fin (m + 1), (u j) ^ 2) ^ 2 - 2 * ∑ j : Fin (m + 1), (u j) ^ 4) := by
  have hfull := parseval_4th_sign_sum u
  have hsplit := half_sign_sum_even_pow 2 u
  norm_num at hsplit
  rw [hsplit, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring] at hfull
  linarith

/-- Half-sign-sum 6th-moment Parseval identity. -/
theorem parseval_6th_half_sign_sum {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 6 =
      (2 : ℝ) ^ m * (15 * (∑ j : Fin (m + 1), (u j) ^ 2) ^ 3 -
        30 * (∑ j : Fin (m + 1), (u j) ^ 2) * (∑ j : Fin (m + 1), (u j) ^ 4) +
        16 * ∑ j : Fin (m + 1), (u j) ^ 6) := by
  have hfull := parseval_6th_sign_sum u
  have hsplit := half_sign_sum_even_pow 3 u
  norm_num at hsplit
  rw [hsplit, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring] at hfull
  linarith

/-! ### Part 3: Sharp Moment Inequalities & Hypersimplex Envelopes -/

/-- Cauchy–Schwarz: `(∑ u_j)^2 ≤ k · ∑ u_j^2`. -/
theorem cauchy_s_sq_le_k_u2 {k : ℕ} (u : Fin k → ℝ) :
    (∑ j : Fin k, u j) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, (u j) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) u

/-- Cauchy–Schwarz: `(∑ u_j^2)^2 ≤ k · ∑ u_j^4`. -/
theorem cauchy_u2_sq_le_k_u4 {k : ℕ} (u : Fin k → ℝ) :
    (∑ j : Fin k, (u j) ^ 2) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, (u j) ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) (fun j => (u j) ^ 2)
  simpa [show ∀ x : ℝ, ((x ^ 2) ^ 2) = x ^ 4 from fun _ => by ring] using h

/-- Cauchy–Schwarz: `(∑ u_j^2)^2 ≤ (∑ u_j)(∑ u_j^3)` for `u_j ≥ 0`. -/
theorem holder_u2_sq_le_s_u3 {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 ≤ u j) :
    (∑ j : Fin k, (u j) ^ 2) ^ 2 ≤ (∑ j : Fin k, u j) * ∑ j : Fin k, (u j) ^ 3 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (u j) * u j)
  have h1 : ∀ j : Fin k, Real.sqrt (u j) * (Real.sqrt (u j) * u j) = (u j) ^ 2 := fun j => by
    rw [← mul_assoc, Real.mul_self_sqrt (hu j)]; ring
  have h2 : ∀ j : Fin k, (Real.sqrt (u j)) ^ 2 = u j := fun j => Real.sq_sqrt (hu j)
  have h3 : ∀ j : Fin k, (Real.sqrt (u j) * u j) ^ 2 = (u j) ^ 3 := fun j => by
    rw [mul_pow, Real.sq_sqrt (hu j)]; ring
  simpa only [h1, h2, h3] using h

/-- Cauchy–Schwarz: `(∑ u_j^3)^2 ≤ (∑ u_j^2)(∑ u_j^4)`. -/
theorem cauchy_u3_sq_le_u2_u4 {k : ℕ} (u : Fin k → ℝ) :
    (∑ j : Fin k, (u j) ^ 3) ^ 2 ≤ (∑ j : Fin k, (u j) ^ 2) * ∑ j : Fin k, (u j) ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => u j) (fun j => (u j) ^ 2)
  have h1 : ∀ j : Fin k, u j * (u j) ^ 2 = (u j) ^ 3 := fun _ => by ring
  have h2 : ∀ j : Fin k, ((u j) ^ 2) ^ 2 = (u j) ^ 4 := fun _ => by ring
  simpa only [h1, h2] using h

/-- Sharp 4th-moment Hölder inequality: `(∑ u_j^2)^3 ≤ (∑ u_j)^2 (∑ u_j^4)` for `u_j ≥ 0`. -/
theorem holder_u4_ge_u2_cube_div_s_sq {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 ≤ u j) :
    (∑ j : Fin k, (u j) ^ 2) ^ 3 ≤ (∑ j : Fin k, u j) ^ 2 * ∑ j : Fin k, (u j) ^ 4 := by
  set S := ∑ j : Fin k, u j
  set U2 := ∑ j : Fin k, (u j) ^ 2
  set U3 := ∑ j : Fin k, (u j) ^ 3
  set U4 := ∑ j : Fin k, (u j) ^ 4
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hU2_nn with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => pow_nonneg (hu _) 4))
  · have h1 := holder_u2_sq_le_s_u3 hu
    have h2 := cauchy_u3_sq_le_u2_u4 u
    have hsq := pow_le_pow_left₀ (sq_nonneg U2) h1 2
    rw [mul_pow] at hsq
    have h4 : U2 ^ 4 ≤ S ^ 2 * (U2 * U4) := by
      calc U2 ^ 4 = (U2 ^ 2) ^ 2 := by ring
        _ ≤ S ^ 2 * U3 ^ 2 := hsq
        _ ≤ S ^ 2 * (U2 * U4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg S)
    nlinarith [show U2 ^ 4 = U2 * U2 ^ 3 by ring, show S ^ 2 * (U2 * U4) = U2 * (S ^ 2 * U4) by ring]

/-- Cauchy–Schwarz: `(∑ u_j^4)^2 ≤ (∑ u_j^2)(∑ u_j^6)` for `u_j ≥ 0`. -/
theorem cauchy_u4_sq_le_u2_u6 {k : ℕ} {u : Fin k → ℝ} (_hu : ∀ j, 0 ≤ u j) :
    (∑ j : Fin k, (u j) ^ 4) ^ 2 ≤ (∑ j : Fin k, (u j) ^ 2) * ∑ j : Fin k, (u j) ^ 6 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => u j) (fun j => (u j) ^ 3)
  have h1 : ∀ j : Fin k, u j * (u j) ^ 3 = (u j) ^ 4 := fun _ => by ring
  have h2 : ∀ j : Fin k, ((u j) ^ 3) ^ 2 = (u j) ^ 6 := fun _ => by ring
  simpa only [h1, h2] using h

/-- Monotonicity of power sums on `[0, 1]^k`: `U₆ ≤ U₄ ≤ U₂ ≤ S` and `U₂ ≤ S²`. -/
lemma moment_chain_unit {k : ℕ} {u : Fin k → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    ∑ j : Fin k, (u j) ^ 6 ≤ ∑ j : Fin k, (u j) ^ 4 ∧
    ∑ j : Fin k, (u j) ^ 4 ≤ ∑ j : Fin k, (u j) ^ 2 ∧
    ∑ j : Fin k, (u j) ^ 2 ≤ ∑ j : Fin k, u j ∧
    ∑ j : Fin k, (u j) ^ 2 ≤ (∑ j : Fin k, u j) ^ 2 := by
  refine ⟨Finset.sum_le_sum fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_,
          Finset.sum_le_sum fun j _ => ?_, ?_⟩
  · exact pow_le_pow_of_le_one (hu0 j) (hu1 j) (by omega)
  · exact pow_le_pow_of_le_one (hu0 j) (hu1 j) (by omega)
  · have h := hu0 j; have h' := hu1 j; nlinarith
  · have hnonneg : ∀ j : Fin k, 0 ≤ u j := hu0
    have hsub : 0 ≤ (∑ j : Fin k, u j) ^ 2 - ∑ j : Fin k, (u j) ^ 2 := by
      have hdiag : ∑ j : Fin k, (u j) ^ 2 ≤ ∑ j : Fin k, u j * ∑ i : Fin k, u i := by
        apply Finset.sum_le_sum; intro j _
        have hle : u j ≤ ∑ i : Fin k, u i :=
          Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
        nlinarith [hnonneg j]
      rw [← Finset.sum_mul, ← sq] at hdiag
      linarith
    linarith

/-- Generalized hypersimplex envelope `gHypP p x = ⌊x⌋ + (x - ⌊x⌋)^p` (`p ≥ 1`). -/
noncomputable def gHypP (p : ℕ) (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + (x - (⌊x⌋ : ℝ)) ^ p

/-- Quadratic hypersimplex envelope `gHyp(x) = ⌊x⌋ + (x - ⌊x⌋)²`. -/
noncomputable def gHyp (x : ℝ) : ℝ := gHypP 2 x

lemma gHypP_zero {p : ℕ} (hp : 1 ≤ p) : gHypP p 0 = 0 := by
  dsimp only [gHypP]; rw [Int.floor_zero]; simp [Nat.ne_of_gt hp]

lemma gHypP_nonneg {p : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gHypP p x := by
  dsimp only [gHypP]
  have hf : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
  have hr : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
  exact add_nonneg hf (pow_nonneg hr p)

lemma gHypP_le_self {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (_hx : 0 ≤ x) : gHypP p x ≤ x := by
  dsimp only [gHypP]
  have hr0 : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
  have hr1 : x - (⌊x⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hpow : (x - (⌊x⌋ : ℝ)) ^ p ≤ x - (⌊x⌋ : ℝ) := by
    have : (x - (⌊x⌋ : ℝ)) ^ p ≤ (x - (⌊x⌋ : ℝ)) ^ 1 :=
      pow_le_pow_of_le_one hr0 hr1 hp
    simpa using this
  linarith

private lemma pow_add_ge_add_pow {p : ℕ} (hp : 1 ≤ p) {r u : ℝ} (hr0 : 0 ≤ r) (hu0 : 0 ≤ u) :
    r ^ p + u ^ p ≤ (r + u) ^ p := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have h1 : (r + u) ^ (k + 1) = (r + u) ^ k * (r + u) := pow_succ (r + u) k
    have h2 : r ^ (k + 1) = r ^ k * r := pow_succ r k
    have h3 : u ^ (k + 1) = u ^ k * u := pow_succ u k
    have hrr : r ^ k ≤ (r + u) ^ k := pow_le_pow_left₀ hr0 (by linarith) k
    have huu : u ^ k ≤ (r + u) ^ k := pow_le_pow_left₀ hu0 (by linarith) k
    nlinarith [pow_nonneg hr0 k, pow_nonneg hu0 k]

private lemma pow_supermod {p : ℕ} (hp : 1 ≤ p) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (c + b) ^ p + (c + a) ^ p ≤ (c + a + b) ^ p + c ^ p := by
  induction p, hp using Nat.le_induction with
  | base => linarith
  | succ k _ ih =>
    have hcab_a : (c + a) ^ k ≤ (c + a + b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hcab_b : (c + b) ^ k ≤ (c + a + b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hd : (c + a + b) ^ (k + 1) + c ^ (k + 1) - ((c + b) ^ (k + 1) + (c + a) ^ (k + 1)) =
        c * ((c + a + b) ^ k + c ^ k - ((c + b) ^ k + (c + a) ^ k)) +
        a * ((c + a + b) ^ k - (c + a) ^ k) +
        b * ((c + a + b) ^ k - (c + b) ^ k) := by ring
    nlinarith

/-- Superadditivity of `gHypP p` for all `p ≥ 1` and `u ∈ [0, 1]`. -/
lemma gHypP_add_unit_le {p : ℕ} (hp : 1 ≤ p) {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gHypP p x + u ^ p ≤ gHypP p (x + u) := by
  set n : ℤ := ⌊x⌋
  set r : ℝ := x - (n : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
  have hr1 : r < 1 := by have := Int.lt_floor_add_one x; dsimp only [r, n]; linarith
  have hx_eq : x = (n : ℝ) + r := by dsimp only [r]; ring
  rcases lt_or_ge (r + u) 1 with hlt | hge
  · have hfl : ⌊x + u⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    dsimp only [gHypP]; rw [hfl]
    have hru : x + u - (n : ℝ) = r + u := by rw [hx_eq]; ring
    rw [hru]
    linarith [pow_add_ge_add_pow hp hr0 hu0]
  · have hfl : ⌊x + u⌋ = n + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    dsimp only [gHypP]; rw [hfl]; push_cast
    have hru : x + u - ((n : ℝ) + 1) = r + u - 1 := by rw [hx_eq]; ring
    rw [hru]
    have hkey := pow_supermod hp (a := 1 - u) (b := 1 - r) (c := r + u - 1)
      (by linarith) (by linarith) (by linarith)
    rw [show (r + u - 1) + (1 - r) = u by ring,
        show (r + u - 1) + (1 - u) = r by ring,
        show r + (1 - r) = 1 by ring, one_pow] at hkey
    linarith

/-- Generalized hypersimplex `p`-th moment bound on `[0, 1]^k`: `∑ u_j^p ≤ gHypP p (∑ u_j)`. -/
theorem hypersimplex_pow_sum_le_finset {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) (s : Finset ι)
    {u : ι → ℝ} (hu0 : ∀ j ∈ s, 0 ≤ u j) (hu1 : ∀ j ∈ s, u j ≤ 1) :
    ∑ j ∈ s, (u j) ^ p ≤ gHypP p (∑ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => simp [gHypP_zero hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih (fun j hj => hu0 j (Finset.mem_insert_of_mem hj))
                   (fun j hj => hu1 j (Finset.mem_insert_of_mem hj))
    have hstep := gHypP_add_unit_le hp (x := ∑ j ∈ s, u j)
      (hu0 a (Finset.mem_insert_self a s)) (hu1 a (Finset.mem_insert_self a s))
    rw [add_comm (u a)]
    linarith

theorem hypersimplex_pow_sum_le {k p : ℕ} (hp : 1 ≤ p) {u : Fin k → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    ∑ j : Fin k, (u j) ^ p ≤ gHypP p (∑ j : Fin k, u j) :=
  hypersimplex_pow_sum_le_finset hp Finset.univ (fun j _ => hu0 j) (fun j _ => hu1 j)

theorem hypersimplex_sq_sum_le {k : ℕ} {u : Fin k → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    ∑ j : Fin k, (u j) ^ 2 ≤ gHyp (∑ j : Fin k, u j) :=
  hypersimplex_pow_sum_le (by omega) hu0 hu1

lemma gHypP_slab_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} {j : ℕ} (h1 : (j : ℝ) ≤ x) (h2 : x ≤ (j : ℝ) + 1) :
    gHypP p x = (j : ℝ) + (x - (j : ℝ)) ^ p := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hfl : ⌊(j : ℝ) + 1⌋ = (j : ℤ) + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    dsimp only [gHypP]; rw [hfl]; push_cast
    rw [show (j : ℝ) + 1 - ((j : ℝ) + 1) = 0 by ring, zero_pow (Nat.ne_of_gt hp),
        show (j : ℝ) + 1 - (j : ℝ) = 1 by ring, one_pow]
    ring
  · have hfl : ⌊x⌋ = (j : ℤ) := by rw [Int.floor_eq_iff]; push_cast; exact ⟨h1, hlt⟩
    dsimp only [gHypP]; rw [hfl]; push_cast; rfl

/-- Shifted hypersimplex 4th-moment lower bound when `S > k - 1`:
    with `l = S - (k - 1) > 0`, `Sw = S - k*l`, `W2 = U2 - 2*l*S + k*l²`,
      `U₄ ≥ W2³/Sw² + 4 l W2²/Sw + 6 l² W2 + 4 l³ Sw + k l⁴`. -/
theorem shifted_u4_lower_bound {k : ℕ} {u : Fin k → ℝ}
    (_hu0 : ∀ j, 0 ≤ u j) (_hu1 : ∀ j, u j ≤ 1)
    {l : ℝ} (hl0 : 0 ≤ l) (hl : ∀ j, l ≤ u j)
    (hSw_pos : 0 < ∑ j : Fin k, (u j - l)) :
    let S := ∑ j : Fin k, u j
    let U2 := ∑ j : Fin k, (u j) ^ 2
    let Sw := S - (k : ℝ) * l
    let W2 := U2 - 2 * l * S + (k : ℝ) * l ^ 2
    W2 ^ 3 / Sw ^ 2 + 4 * l * W2 ^ 2 / Sw + 6 * l ^ 2 * W2 + 4 * l ^ 3 * Sw + (k : ℝ) * l ^ 4 ≤
      ∑ j : Fin k, (u j) ^ 4 := by
  intro S U2 Sw W2
  let w : Fin k → ℝ := fun j => u j - l
  have hw0 : ∀ j, 0 ≤ w j := fun j => sub_nonneg.mpr (hl j)
  have hSw_eq : ∑ j : Fin k, w j = Sw := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Sw, S]
  have hW2_eq : ∑ j : Fin k, (w j) ^ 2 = W2 := by
    have h : ∀ j : Fin k, (w j) ^ 2 = (u j) ^ 2 - 2 * l * u j + l ^ 2 := fun j => by dsimp only [w]; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, W2, U2, S]
  have hSw_p : 0 < Sw := hSw_eq ▸ hSw_pos
  have hW3 : W2 ^ 2 / Sw ≤ ∑ j : Fin k, (w j) ^ 3 := by
    rw [div_le_iff₀ hSw_p, mul_comm, ← hSw_eq, ← hW2_eq]
    exact holder_u2_sq_le_s_u3 hw0
  have hW4 : W2 ^ 3 / Sw ^ 2 ≤ ∑ j : Fin k, (w j) ^ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hSw_p), mul_comm, ← hSw_eq, ← hW2_eq]
    exact holder_u4_ge_u2_cube_div_s_sq hw0
  have hexp : ∑ j : Fin k, (u j) ^ 4 =
      (∑ j : Fin k, (w j) ^ 4) + 4 * l * (∑ j : Fin k, (w j) ^ 3) +
      6 * l ^ 2 * (∑ j : Fin k, (w j) ^ 2) + 4 * l ^ 3 * (∑ j : Fin k, w j) + (k : ℝ) * l ^ 4 := by
    have h : ∀ j : Fin k, (u j) ^ 4 = (w j) ^ 4 + 4 * l * (w j) ^ 3 + 6 * l ^ 2 * (w j) ^ 2 +
        4 * l ^ 3 * w j + l ^ 4 := fun j => by dsimp only [w]; ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hSw_eq, hW2_eq]
  have h4l : 4 * l * W2 ^ 2 / Sw = 4 * l * (W2 ^ 2 / Sw) := by ring
  rw [h4l]
  have hmul : 4 * l * (W2 ^ 2 / Sw) ≤ 4 * l * ∑ j : Fin k, (w j) ^ 3 :=
    mul_le_mul_of_nonneg_left hW3 (by linarith)
  linarith

/-! ### Part 4: Pure-`Nat` 4D Bisection Tree & Interval Soundness Lemmas -/

/-- Binary 4D bisection certificate tree (`L` = leaf, `s0..s3` = bisect dimension `0..3`). -/
inductive SplitTree4 where
  | L : SplitTree4
  | s0 : SplitTree4 → SplitTree4 → SplitTree4
  | s1 : SplitTree4 → SplitTree4 → SplitTree4
  | s2 : SplitTree4 → SplitTree4 → SplitTree4
  | s3 : SplitTree4 → SplitTree4 → SplitTree4

@[inline] def nMax (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a
@[inline] def nMin (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b
@[inline] def nGt (a b : Nat) : Bool := match Nat.ble a b with | true => false | false => true
@[inline] def absUB (alo ahi blo bhi : Nat) : Nat := nMax (Nat.sub ahi blo) (Nat.sub bhi alo)

lemma natAdd_cast (a b : Nat) : ((Nat.add a b : Nat) : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
lemma natMul_cast (a b : Nat) : ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul a b

lemma nMax_ge_left (a b : Nat) : a ≤ nMax a b := by
  unfold nMax; cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.ble_eq.mp h

lemma nMax_ge_right (a b : Nat) : b ≤ nMax a b := by
  unfold nMax; cases h : Nat.ble a b
  · have : ¬(a ≤ b) := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    exact Nat.le_of_not_le this
  · exact Nat.le_refl b

lemma nMax_le_of_le {a b : Nat} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : (b : ℝ) ≤ x) :
    ((nMax a b : Nat) : ℝ) ≤ x := by
  unfold nMax; cases Nat.ble a b <;> assumption

lemma nMin_le_left (a b : Nat) : nMin a b ≤ a := by
  unfold nMin; cases h : Nat.ble a b
  · have : ¬(a ≤ b) := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    exact Nat.le_of_not_le this
  · exact Nat.le_refl a

lemma nMin_le_right (a b : Nat) : nMin a b ≤ b := by
  unfold nMin; cases h : Nat.ble a b
  · exact Nat.le_refl b
  · exact Nat.ble_eq.mp h

lemma le_nMin_of_le {a b : Nat} {x : ℝ} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ ((nMin a b : Nat) : ℝ) := by
  unfold nMin; cases Nat.ble a b <;> assumption

lemma nGt_false_of_le {a b : Nat} (h : (a : ℝ) ≤ (b : ℝ)) : nGt a b = false := by
  have hab : a ≤ b := by exact_mod_cast h
  unfold nGt; rw [Nat.ble_eq.mpr hab]

lemma natSub_cast_le {a b : Nat} {x : ℝ} (hx0 : 0 ≤ x) (h : (a : ℝ) - (b : ℝ) ≤ x) :
    ((Nat.sub a b : Nat) : ℝ) ≤ x := by
  change ((a - b : Nat) : ℝ) ≤ x
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · have : a - b = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [this]; simpa using hx0

lemma le_natSub_cast {a b : Nat} {x : ℝ} (h : x ≤ (a : ℝ) - (b : ℝ)) (hx0 : 0 ≤ x) :
    x ≤ ((Nat.sub a b : Nat) : ℝ) := by
  change x ≤ ((a - b : Nat) : ℝ)
  have hab : b ≤ a := by
    have : (b : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub hab]; exact h

lemma abs_sub_le_absUB {a b : ℝ} {alo ahi blo bhi : Nat}
    (ha0 : (alo : ℝ) ≤ a) (ha1 : a ≤ (ahi : ℝ))
    (hb0 : (blo : ℝ) ≤ b) (hb1 : b ≤ (bhi : ℝ)) :
    |a - b| ≤ ((absUB alo ahi blo bhi : Nat) : ℝ) := by
  unfold absUB
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (by linarith)]
    have h1 : a - b ≤ ((Nat.sub ahi blo : Nat) : ℝ) := le_natSub_cast (by linarith) (by linarith)
    have h2 : ((Nat.sub ahi blo : Nat) : ℝ) ≤ ((nMax (Nat.sub ahi blo) (Nat.sub bhi alo) : Nat) : ℝ) := by
      exact_mod_cast nMax_ge_left _ _
    linarith
  · rw [abs_of_nonpos (by linarith)]
    have h1 : -(a - b) ≤ ((Nat.sub bhi alo : Nat) : ℝ) := le_natSub_cast (by linarith) (by linarith)
    have h2 : ((Nat.sub bhi alo : Nat) : ℝ) ≤ ((nMax (Nat.sub ahi blo) (Nat.sub bhi alo) : Nat) : ℝ) := by
      exact_mod_cast nMax_ge_right _ _
    linarith

lemma div_ceil2_sound {N : Nat} {y : ℝ} (h : 2 * y ≤ (N : ℝ)) :
    y ≤ ((Nat.div (Nat.add N 1) 2 : Nat) : ℝ) := by
  have hnat : N ≤ 2 * Nat.div (Nat.add N 1) 2 := by
    change N ≤ 2 * ((N + 1) / 2); omega
  have hr : (N : ℝ) ≤ 2 * ((Nat.div (Nat.add N 1) 2 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### Part 5: Pure-`Int` Exact Integer Bernstein Positivity Engine (`by rfl`) -/

/-- Evaluate a polynomial `c₀ + c₁ x + c₂ x² + …` represented as `List ℤ` via Horner's rule. -/
def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly cs x

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (k * a) :: polyScale k as

def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyScale (-1) q)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

lemma evalPoly_add (p q : List ℤ) (x : ℝ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, Int.cast_add, ih bs]; ring

lemma evalPoly_scale (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyScale k p) x = (k : ℝ) * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih =>
    simp only [polyScale, evalPoly, Int.cast_mul, ih]; ring

lemma evalPoly_sub (p q : List ℤ) (x : ℝ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  simp only [polySub, evalPoly_add, evalPoly_scale, Int.cast_neg, Int.cast_one]; ring

lemma evalPoly_mul (p q : List ℤ) (x : ℝ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, Int.cast_zero, zero_add, ih]; ring

lemma evalPoly_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalPoly (polyPow p n) x = (evalPoly p x) ^ n := by
  induction n with
  | zero => simp [polyPow, evalPoly]
  | succ n ih =>
    simp only [polyPow, evalPoly_mul, ih, pow_succ']

/-- `evalPoly` equals the explicit sum `∑_{k < p.length} p[k] * x^k`. -/
lemma evalPoly_eq_sum (p : List ℤ) (x : ℝ) :
    evalPoly p x = ∑ k ∈ Finset.range p.length, ((p.getD k 0 : ℤ) : ℝ) * x ^ k := by
  induction p with
  | nil => simp [evalPoly]
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [evalPoly, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ih]
    rw [Finset.mul_sum]
    have hpow : ∀ k : ℕ, x * (((as.getD k 0 : ℤ) : ℝ) * x ^ k) =
        ((as.getD k 0 : ℤ) : ℝ) * x ^ (k + 1) := fun k => by rw [pow_succ']; ring
    simp_rw [hpow]
    ring

/-- Integer scaled Bernstein coefficient `C_j = ∑_{k=0}^j a_k * C(d - k, j - k)` for degree `d`.
    Satisfies `∑_{k=0}^d a_k t^k = ∑_{j=0}^d C_j t^j (1 - t)^(d - j)` identically! -/
def bernCoeff (p : List ℤ) (d j : ℕ) : ℤ :=
  (List.range (j + 1)).foldl
    (fun acc k => acc + p.getD k 0 * (Nat.choose (d - k) (j - k) : ℤ)) 0

/-- Check that ALL integer scaled Bernstein coefficients `C_0, …, C_d` are nonnegative. -/
def checkBernNonneg (p : List ℤ) (d : ℕ) : Bool :=
  (List.range (d + 1)).all (fun j => decide (0 ≤ bernCoeff p d j))

/-- Check that ALL integer scaled Bernstein coefficients `C_0, …, C_d` are strictly positive. -/
def checkBernPos (p : List ℤ) (d : ℕ) : Bool :=
  (List.range (d + 1)).all (fun j => decide (0 < bernCoeff p d j))

private lemma foldl_add_range (f : ℕ → ℤ) (n : ℕ) (init : ℤ) :
    (List.range n).foldl (fun acc k => acc + f k) init = init + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    ring

lemma bernCoeff_eq_sum (p : List ℤ) (d j : ℕ) :
    bernCoeff p d j = ∑ k ∈ Finset.range (j + 1), p.getD k 0 * (Nat.choose (d - k) (j - k) : ℤ) := by
  unfold bernCoeff
  rw [foldl_add_range, zero_add]

/-- **EXACT INTEGER BERNSTEIN BASIS IDENTITY**:
    For any `p : List ℤ` with `p.length ≤ d + 1` and any `t : ℝ`:
      `evalPoly p t = ∑ j ∈ Finset.range (d + 1), (bernCoeff p d j : ℝ) * t ^ j * (1 - t) ^ (d - j)`. -/
theorem evalPoly_eq_bernstein (p : List ℤ) (d : ℕ) (hlen : p.length ≤ d + 1) (t : ℝ) :
    evalPoly p t =
      ∑ j ∈ Finset.range (d + 1), (bernCoeff p d j : ℝ) * t ^ j * (1 - t) ^ (d - j) := by
  rw [evalPoly_eq_sum]
  -- Pad sum up to `d + 1` using `p.getD k 0 = 0` for `k ≥ p.length`
  have hpad : ∑ k ∈ Finset.range p.length, ((p.getD k 0 : ℤ) : ℝ) * t ^ k =
      ∑ k ∈ Finset.range (d + 1), ((p.getD k 0 : ℤ) : ℝ) * t ^ k := by
    apply Finset.sum_subset (Finset.range_mono hlen)
    intro k _ hk
    have hge : p.length ≤ k := by simpa [Finset.mem_range] using hk
    have hzero : p.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [hzero]; simp
  rw [hpad]
  -- Expand each `t^k = t^k * (t + (1 - t))^(d - k)` using `add_pow`
  have hexp : ∀ k ∈ Finset.range (d + 1),
      ((p.getD k 0 : ℤ) : ℝ) * t ^ k =
        ∑ j ∈ Finset.range (d + 1),
          if k ≤ j then
            ((p.getD k 0 : ℤ) : ℝ) * ((Nat.choose (d - k) (j - k) : ℕ) : ℝ) * t ^ j * (1 - t) ^ (d - j)
          else 0 := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : t ^ k = t ^ k * (t + (1 - t)) ^ (d - k) := by ring
    rw [h1, add_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    -- Reindex `r ∈ range (d - k + 1)` to `j = k + r ∈ range (d + 1)`
    rw [← Finset.sum_filter (s := Finset.range (d + 1)) (p := fun j => k ≤ j)]
    apply Finset.sum_bij (fun r _ => k + r)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro r1 _ r2 _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      have hr' : r ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub1 : k + r - k = r := by omega
      have hsub2 : d - (k + r) = d - k - r := by omega
      rw [hsub1, hsub2, pow_add]
      ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [bernCoeff_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [← Finset.sum_filter (s := Finset.range (d + 1)) (p := fun k => k ≤ j)]
  have hfilt : (Finset.range (d + 1)).filter (fun k => k ≤ j) = Finset.range (j + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-- **SOUNDNESS OF PURE-`Int` BERNSTEIN NONNEGATIVITY CHECK**:
    If `p.length ≤ d + 1` and `checkBernNonneg p d = true`, then `0 ≤ evalPoly p t` for all `t ∈ [0, 1]`. -/
theorem evalPoly_nonneg_of_checkBernNonneg {p : List ℤ} {d : ℕ}
    (hlen : p.length ≤ d + 1) (hchk : checkBernNonneg p d = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ evalPoly p t := by
  rw [evalPoly_eq_bernstein p d hlen t]
  apply Finset.sum_nonneg
  intro j hj
  have hmem : j ∈ List.range (d + 1) := List.mem_range.mpr (Finset.mem_range.mp hj)
  have hdec : decide (0 ≤ bernCoeff p d j) = true := (List.all_eq_true.mp hchk) j hmem
  have hnn : (0 : ℝ) ≤ (bernCoeff p d j : ℝ) := by exact_mod_cast of_decide_eq_true hdec
  exact mul_nonneg (mul_nonneg hnn (pow_nonneg ht0 j)) (pow_nonneg (by linarith) (d - j))

/-- **SOUNDNESS OF PURE-`Int` BERNSTEIN STRICT POSITIVITY CHECK**:
    If `p.length ≤ d + 1` and `checkBernPos p d = true`, then `0 < evalPoly p t` for all `t ∈ [0, 1]`. -/
theorem evalPoly_pos_of_checkBernPos {p : List ℤ} {d : ℕ}
    (hlen : p.length ≤ d + 1) (hchk : checkBernPos p d = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalPoly p t := by
  rw [evalPoly_eq_bernstein p d hlen t]
  have hterm_nn : ∀ j ∈ Finset.range (d + 1),
      0 ≤ (bernCoeff p d j : ℝ) * t ^ j * (1 - t) ^ (d - j) := fun j hj => by
    have hmem : j ∈ List.range (d + 1) := List.mem_range.mpr (Finset.mem_range.mp hj)
    have hdec : decide (0 < bernCoeff p d j) = true := (List.all_eq_true.mp hchk) j hmem
    have hpos : (0 : ℝ) < (bernCoeff p d j : ℝ) := by exact_mod_cast of_decide_eq_true hdec
    exact mul_nonneg (mul_nonneg (le_of_lt hpos) (pow_nonneg ht0 j)) (pow_nonneg (by linarith) (d - j))
  -- At least one basis function `t^j (1 - t)^(d - j)` is strictly positive: if `t = 0`, `j = 0`; else `j = d`!
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have hdec : decide (0 < bernCoeff p d 0) = true :=
      (List.all_eq_true.mp hchk) 0 (List.mem_range.mpr (Nat.succ_pos d))
    have hpos : (0 : ℝ) < (bernCoeff p d 0 : ℝ) := by exact_mod_cast of_decide_eq_true hdec
    have hterm0 : 0 < (bernCoeff p d 0 : ℝ) * (0 : ℝ) ^ 0 * (1 - 0) ^ (d - 0) := by simp [hpos]
    exact lt_of_lt_of_le hterm0 (Finset.single_le_sum hterm_nn h0_mem)
  · have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have hdec : decide (0 < bernCoeff p d d) = true :=
      (List.all_eq_true.mp hchk) d (List.mem_range.mpr (Nat.lt_succ_self d))
    have hpos : (0 : ℝ) < (bernCoeff p d d : ℝ) := by exact_mod_cast of_decide_eq_true hdec
    have htermd : 0 < (bernCoeff p d d : ℝ) * t ^ d * (1 - t) ^ (d - d) := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos hpos (pow_pos ht_pos d)
    exact lt_of_lt_of_le htermd (Finset.single_le_sum hterm_nn hd_mem)

/-! ### Part 6: Pure-`Int` Bivariate 2D Polynomial & Bernstein Positivity Engine (`by rfl`) -/

/-- Bivariate polynomial `∑_i (evalPoly row_i y) * x^i` represented as `List (List ℤ)`. -/
def evalPoly2D : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, x, y => evalPoly r y + x * evalPoly2D rs x y

def poly2DAdd : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => polyAdd a b :: poly2DAdd as bs

def poly2DScaleY (q : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | a :: as => polyMul q a :: poly2DScaleY q as

def poly2DScale (k : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | a :: as => polyScale k a :: poly2DScale k as

def poly2DMul : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: as, q => poly2DAdd (poly2DScaleY a q) ([] :: poly2DMul as q)

lemma evalPoly2D_add (p q : List (List ℤ)) (x y : ℝ) :
    evalPoly2D (poly2DAdd p q) x y = evalPoly2D p x y + evalPoly2D q x y := by
  induction p generalizing q with
  | nil => simp [poly2DAdd, evalPoly2D]
  | cons a as ih =>
    cases q with
    | nil => simp [poly2DAdd, evalPoly2D]
    | cons b bs =>
      simp only [poly2DAdd, evalPoly2D, evalPoly_add, ih bs]; ring

lemma evalPoly2D_scaleY (q : List ℤ) (p : List (List ℤ)) (x y : ℝ) :
    evalPoly2D (poly2DScaleY q p) x y = evalPoly q y * evalPoly2D p x y := by
  induction p with
  | nil => simp [poly2DScaleY, evalPoly2D]
  | cons a as ih =>
    simp only [poly2DScaleY, evalPoly2D, evalPoly_mul, ih]; ring

lemma evalPoly2D_scale (k : ℤ) (p : List (List ℤ)) (x y : ℝ) :
    evalPoly2D (poly2DScale k p) x y = (k : ℝ) * evalPoly2D p x y := by
  induction p with
  | nil => simp [poly2DScale, evalPoly2D]
  | cons a as ih =>
    simp only [poly2DScale, evalPoly2D, evalPoly_scale, ih]; ring

lemma evalPoly2D_mul (p q : List (List ℤ)) (x y : ℝ) :
    evalPoly2D (poly2DMul p q) x y = evalPoly2D p x y * evalPoly2D q x y := by
  induction p with
  | nil => simp [poly2DMul, evalPoly2D]
  | cons a as ih =>
    simp only [poly2DMul, evalPoly2D_add, evalPoly2D_scaleY, evalPoly2D, evalPoly, zero_add, ih]; ring

/-- Scaled integer 2D Bernstein coefficient `C_{p,q}` of degree `(dx, dy)` in `(x, y)`. -/
def bernCoeff2D (P : List (List ℤ)) (dx dy p q : ℕ) : ℤ :=
  (List.range (p + 1)).foldl
    (fun acc i => acc + bernCoeff (P.getD i []) dy q * (Nat.choose (dx - i) (p - i) : ℤ)) 0

/-- Check that ALL `(dx + 1) * (dy + 1)` scaled 2D Bernstein coefficients are nonnegative. -/
def checkBern2DNonneg (P : List (List ℤ)) (dx dy : ℕ) : Bool :=
  (List.range (dx + 1)).all fun p =>
    (List.range (dy + 1)).all fun q => decide (0 ≤ bernCoeff2D P dx dy p q)

private lemma evalPoly2D_eq_sum (P : List (List ℤ)) (x y : ℝ) :
    evalPoly2D P x y = ∑ i ∈ Finset.range P.length, evalPoly (P.getD i []) y * x ^ i := by
  induction P with
  | nil => simp [evalPoly2D]
  | cons r rs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [evalPoly2D, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ih]
    rw [Finset.mul_sum]
    have hpow : ∀ k : ℕ, x * (evalPoly (rs.getD k []) y * x ^ k) =
        evalPoly (rs.getD k []) y * x ^ (k + 1) := fun k => by rw [pow_succ']; ring
    simp_rw [hpow]; ring

/-- **SOUNDNESS OF PURE-`Int` BIVARIATE 2D BERNSTEIN NONNEGATIVITY CHECK**:
    If `P.length ≤ dx + 1`, every row of `P` has length `≤ dy + 1`, and `checkBern2DNonneg P dx dy = true`,
    then `0 ≤ evalPoly2D P x y` for ALL `x, y ∈ [0, 1]`. -/
theorem evalPoly2D_nonneg_of_checkBern2DNonneg {P : List (List ℤ)} {dx dy : ℕ}
    (hlenX : P.length ≤ dx + 1) (hlenY : ∀ r ∈ P, r.length ≤ dy + 1)
    (hchk : checkBern2DNonneg P dx dy = true)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ evalPoly2D P x y := by
  have hrow_len : ∀ i : ℕ, (P.getD i []).length ≤ dy + 1 := fun i => by
    by_cases hi : i < P.length
    · have hmem : P.getD i [] ∈ P := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      exact hlenY _ hmem
    · have hge : P.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      simp
  rw [evalPoly2D_eq_sum]
  have hpad : ∑ i ∈ Finset.range P.length, evalPoly (P.getD i []) y * x ^ i =
      ∑ i ∈ Finset.range (dx + 1), evalPoly (P.getD i []) y * x ^ i := by
    apply Finset.sum_subset (Finset.range_mono hlenX)
    intro i _ hi
    have hge : P.length ≤ i := by simpa [Finset.mem_range] using hi
    have hnil : P.getD i [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [hnil]; simp [evalPoly]
  rw [hpad]
  have hexp : ∀ i ∈ Finset.range (dx + 1),
      evalPoly (P.getD i []) y * x ^ i =
        ∑ p ∈ Finset.range (dx + 1), ∑ q ∈ Finset.range (dy + 1),
          if i ≤ p then
            (bernCoeff (P.getD i []) dy q : ℝ) * ((Nat.choose (dx - i) (p - i) : ℕ) : ℝ) *
              x ^ p * (1 - x) ^ (dx - p) * y ^ q * (1 - y) ^ (dy - q)
          else 0 := by
    intro i hi
    have hid : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [evalPoly_eq_bernstein (P.getD i []) dy (hrow_len i) y]
    have hxpow : x ^ i = x ^ i * (x + (1 - x)) ^ (dx - i) := by ring
    rw [hxpow, add_pow, Finset.mul_sum, Finset.mul_sum]
    have hite : ∀ p : ℕ,
        (∑ q ∈ Finset.range (dy + 1),
          if i ≤ p then
            (bernCoeff (P.getD i []) dy q : ℝ) * ((Nat.choose (dx - i) (p - i) : ℕ) : ℝ) *
              x ^ p * (1 - x) ^ (dx - p) * y ^ q * (1 - y) ^ (dy - q)
          else 0) =
        if i ≤ p then
          ∑ q ∈ Finset.range (dy + 1),
            (bernCoeff (P.getD i []) dy q : ℝ) * ((Nat.choose (dx - i) (p - i) : ℕ) : ℝ) *
              x ^ p * (1 - x) ^ (dx - p) * y ^ q * (1 - y) ^ (dy - q)
        else 0 := fun p => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter (s := Finset.range (dx + 1)) (p := fun p => i ≤ p)]
    apply Finset.sum_bij (fun r _ => i + r)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    · intro r1 _ r2 _ h; omega
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨p - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      have hr' : r ≤ dx - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : i + r - i = r := by omega
      have h2 : dx - (i + r) = dx - i - r := by omega
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro q _
      rw [h1, h2, pow_add]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_nonneg
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro q hq
  have hcomb : ∑ i ∈ Finset.range (dx + 1),
      (if i ≤ p then
        (bernCoeff (P.getD i []) dy q : ℝ) * ((Nat.choose (dx - i) (p - i) : ℕ) : ℝ) *
          x ^ p * (1 - x) ^ (dx - p) * y ^ q * (1 - y) ^ (dy - q)
      else 0) =
      (bernCoeff2D P dx dy p q : ℝ) * x ^ p * (1 - x) ^ (dx - p) * y ^ q * (1 - y) ^ (dy - q) := by
    rw [← Finset.sum_filter (s := Finset.range (dx + 1)) (p := fun i => i ≤ p)]
    have hpd : p ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hfilt : (Finset.range (dx + 1)).filter (fun i => i ≤ p) = Finset.range (p + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    unfold bernCoeff2D
    rw [foldl_add_range, zero_add]
    push_cast
    simp only [Finset.sum_mul]
  rw [hcomb]
  have hp_mem : p ∈ List.range (dx + 1) := List.mem_range.mpr (Finset.mem_range.mp hp)
  have hq_mem : q ∈ List.range (dy + 1) := List.mem_range.mpr (Finset.mem_range.mp hq)
  have hdec : decide (0 ≤ bernCoeff2D P dx dy p q) = true :=
    (List.all_eq_true.mp ((List.all_eq_true.mp hchk) p hp_mem)) q hq_mem
  have hnn : (0 : ℝ) ≤ (bernCoeff2D P dx dy p q : ℝ) := by exact_mod_cast of_decide_eq_true hdec
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnn (pow_nonneg hx0 p))
    (pow_nonneg (by linarith) (dx - p))) (pow_nonneg hy0 q)) (pow_nonneg (by linarith) (dy - q))

end SSRV5
