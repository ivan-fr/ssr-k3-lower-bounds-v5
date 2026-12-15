import SSRV5.Common

/-!
# Pillar 4B: Exact Algebraic Collapse & Certified Extremal Barriers for `Φ₆` and `Φ₇`

Author: Ivan Bešević (Independent Researcher, ORCID 0009-0004-4124-1465)

This module establishes the first formally verified algebraic collapses and certified lower-bound
barriers for the `k = 6` (**2,047 conjugate factors**) and `k = 7` (**8,191 conjugate factors**)
normalized Galois norm products `Φ₆` and `Φ₇`:

1. **`phi6_collapsed_exact`**: For all `s ∈ [5/6, 1]`, along the symmetric–boundary family
   `u(s) = (s, ..., s)`, `v(s) = (6s - 5, 1, ..., 1)`, all 2,047 conjugate factors collapse
   identically to `2^2653 · 3^241 · 5^13` times 22 strictly positive linear factors (total degree 2,016).
2. **`phi6_extremal_barrier`**: Evaluating at the clean rational witness `s = 33/38` proves:
     `4.38055 × 10^567 < Φ₆(uFam 6 (33/38), vFam 6 (33/38))`.
3. **`phi7_collapsed_exact`**: For all `s ∈ [6/7, 1]`, along the symmetric–boundary family
   `u(s) = (s, ..., s)`, `v(s) = (7s - 6, 1, ..., 1)`, all 8,191 conjugate factors collapse
   identically to `2^10813 · 3^945 · 5^153 · 7` times 30 strictly positive linear factors (total degree 8,128).
4. **`phi7_extremal_barrier`**: Evaluating at the clean rational witness `s = 23/26` proves:
     `4.0302 × 10^2572 < Φ₇(uFam 7 (23/26), vFam 7 (23/26))`.
-/

namespace SSRV5

/-! ### Part 1: Universal Hamming-Weight Product Collapse Over `Fin m → Bool` -/

/-- Number of `false` (`-1`) entries in `τ : Fin m → Bool`. -/
def negCount {m : ℕ} (τ : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if τ i then 0 else 1

private def finSuccBoolEquivB (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv σ := by funext i; refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by rcases p with ⟨b, τ⟩; ext <;> rfl

private lemma negCount_allPlus (m : ℕ) : negCount (allPlus m) = 0 := by
  simp [negCount, allPlus]

private lemma negCount_eq_zero_iff {m : ℕ} (τ : Fin m → Bool) :
    negCount τ = 0 ↔ τ = allPlus m := by
  constructor
  · intro h
    funext i
    have hi : (if τ i then (0 : ℕ) else 1) = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    cases hti : τ i with
    | true => rfl
    | false => rw [hti] at hi; simp at hi
  · rintro rfl; exact negCount_allPlus m

/-- Universal binomial product collapse over all `2^m` sign vectors `Fin m → Bool`. -/
private lemma prod_negCount_univ : ∀ (m : ℕ) (g : ℕ → ℝ),
    ∏ τ : Fin m → Bool, g (negCount τ) =
      ∏ r ∈ Finset.range (m + 1), g r ^ Nat.choose m r
  | 0, g => by simp [negCount]
  | m + 1, g => by
    rw [Fintype.prod_equiv (finSuccBoolEquivB m) _
      (fun p => g ((if p.1 then 0 else 1) + negCount p.2))]
    · rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, zero_add]
      rw [prod_negCount_univ m g, prod_negCount_univ m (fun r => g (1 + r))]
      have h1 : ∏ r ∈ Finset.range (m + 1), g r ^ Nat.choose m r =
          g 0 * ∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m (r + 1) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.choose_zero_right, pow_one, mul_comm]
      have h2 : ∏ r ∈ Finset.range (m + 1), g (1 + r) ^ Nat.choose m r =
          (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m r) * g (m + 1) := by
        rw [Finset.prod_range_succ]
        simp only [Nat.choose_self, pow_one]
        congr 1
        · apply Finset.prod_congr rfl; intro r _; rw [add_comm]
        · rw [add_comm]
      have hrhs : ∏ r ∈ Finset.range (m + 2), g r ^ Nat.choose (m + 1) r =
          g 0 * (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose (m + 1) (r + 1)) * g (m + 1) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, pow_one]
        ring
      rw [h1, h2, hrhs]
      have hcomb : (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m (r + 1)) *
          (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m r) =
          ∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose (m + 1) (r + 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro r _
        rw [← pow_add, Nat.choose_succ_succ]
        congr 1; simp [Nat.succ_eq_add_one, add_comm]
      calc (g 0 * ∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m (r + 1)) *
            ((∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m r) * g (m + 1))
          = g 0 * ((∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m (r + 1)) *
            (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m r)) * g (m + 1) := by ring
        _ = g 0 * (∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose (m + 1) (r + 1)) * g (m + 1) := by rw [hcomb]
    · intro τ
      dsimp only [finSuccBoolEquivB, Equiv.coe_fn_mk, negCount]
      rw [Fin.sum_univ_succ]
      rfl

/-- Universal binomial product collapse over the `2^m - 1` non-trivial sign vectors `univ.erase (allPlus m)`. -/
private lemma prod_negCount_erase (m : ℕ) (g : ℕ → ℝ) :
    ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), g (negCount τ) =
      ∏ r ∈ Finset.range m, g (r + 1) ^ Nat.choose m (r + 1) := by
  let g' : ℕ → ℝ := fun r => if r = 0 then 1 else g r
  have heq : ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), g (negCount τ) =
      ∏ τ ∈ (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m), g' (negCount τ) := by
    apply Finset.prod_congr rfl; intro τ hτ
    have hne : negCount τ ≠ 0 := fun h0 => (Finset.mem_erase.mp hτ).1 ((negCount_eq_zero_iff τ).mp h0)
    simp [g', hne]
  rw [heq]
  have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin m → Bool)) (fun τ => g' (negCount τ))
    (Finset.mem_univ (allPlus m))
  have h0 : g' (negCount (allPlus m)) = 1 := by simp [g', negCount_allPlus]
  rw [h0, one_mul] at hmul
  rw [hmul, prod_negCount_univ m g', Finset.prod_range_succ']
  simp only [Nat.choose_zero_right, pow_one, g', ↓reduceIte, mul_one]
  apply Finset.prod_congr rfl; intro r _
  simp

/-! ### Part 2: Universal Half-Sign-Sum Identities on the Symmetric–Boundary Family -/

/-- Symmetric–boundary 1-parameter family `u(s) = (s, ..., s)`, `v(s) = (k*s - (k - 1), 1, ..., 1)`. -/
def uFam (k : ℕ) (s : ℝ) : Fin k → ℝ := fun _ => s

def vFam (k : ℕ) (s : ℝ) : Fin k → ℝ := fun j => if j.val = 0 then (k : ℝ) * s - ((k : ℝ) - 1) else 1

private lemma sum_uFam (k : ℕ) (s : ℝ) : ∑ j : Fin k, uFam k s j = (k : ℝ) * s := by
  simp [uFam]

private lemma sum_vFam (m : ℕ) (s : ℝ) : ∑ j : Fin (m + 1), vFam (m + 1) s j = ((m + 1 : ℕ) : ℝ) * s := by
  rw [Fin.sum_univ_succ]
  simp only [vFam, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma halfSignSum_uFam (m : ℕ) (τ : Fin m → Bool) (s : ℝ) :
    halfSignSum τ (uFam (m + 1) s) = (((m + 1 : ℕ) : ℝ) - 2 * (negCount τ : ℝ)) * s := by
  simp only [halfSignSum, uFam, negCount]
  have hsum : ∑ i : Fin m, signVal (τ i) * s = ((m : ℝ) - 2 * (∑ i : Fin m, if τ i then (0 : ℕ) else 1 : ℕ)) * s := by
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    have h1 : ∀ i : Fin m, signVal (τ i) = 1 - 2 * (if τ i then (0 : ℝ) else 1) := fun i => by
      cases τ i
      · simp [signVal]; norm_num
      · simp [signVal]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hsum]; push_cast; ring

private lemma halfSignSum_vFam (m : ℕ) (τ : Fin m → Bool) (s : ℝ) :
    halfSignSum τ (vFam (m + 1) s) = ((m + 1 : ℕ) : ℝ) * s - 2 * (negCount τ : ℝ) := by
  simp only [halfSignSum, vFam, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, mul_one, negCount]
  have hsum : ∑ i : Fin m, signVal (τ i) = (m : ℝ) - 2 * (∑ i : Fin m, if τ i then (0 : ℕ) else 1 : ℕ) := by
    push_cast
    have h1 : ∀ i : Fin m, signVal (τ i) = 1 - 2 * (if τ i then (0 : ℝ) else 1) := fun i => by
      cases τ i
      · simp [signVal]; norm_num
      · simp [signVal]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hsum]; push_cast; ring

/-! ### Part 3: Exact 2,047-Factor Algebraic Collapse of `Φ₆` & Certified Barrier at `s = 33/38` -/

/-- **EXACT 2,047-FACTOR ALGEBRAIC COLLAPSE OF `Φ₆(s, ..., s; 6s - 5, 1, ..., 1)`**:
    For all `s ∈ [5/6, 1]`, all 2,047 conjugate factors of `Φ₆` collapse identically to
    `2^2653 · 3^241 · 5^13` times 22 positive linear factors (total degree 2,016). -/
theorem phi6_collapsed_exact {s : ℝ} (hs0 : 5 / 6 ≤ s) (hs1 : s ≤ 1) :
    phiNormProd (uFam 6 s) (vFam 6 s) =
      (2 : ℝ) ^ 2653 * (3 : ℝ) ^ 241 * (5 : ℝ) ^ 13 * (1 - s) ^ 461 * (2 * s - 1) ^ 235 * (3 * s - 2) ^ 205 * (3 - 2 * s) ^ 150 * (4 * s - 3) ^ 150 * (2 - s) ^ 135 * (3 * s - 1) ^ 110 * (4 - 3 * s) ^ 100 * (4 * s - 1) ^ 75 * s ^ 63 * (3 - s) ^ 60 * (5 * s - 3) ^ 60 * (5 * s - 2) ^ 60 * (4 - s) ^ 30 * (5 * s - 4) ^ 30 * (5 * s - 1) ^ 30 * (5 - 3 * s) ^ 20 * (5 - 4 * s) ^ 15 * (5 - 2 * s) ^ 15 * (5 - s) ^ 6 * (6 * s - 1) ^ 5 * (6 * s - 5) := by
  have hS : ∑ j : Fin 6, uFam 6 s j = 6 * s := by simpa using sum_uFam 6 s
  let I : Finset (Fin 5 → Bool) := (Finset.univ : Finset (Fin 5 → Bool)).erase (allPlus 5)
  have hprod_wt : ∀ (g : ℕ → ℝ),
      ∏ τ ∈ I, g (negCount τ) = g 1 ^ 5 * g 2 ^ 10 * g 3 ^ 10 * g 4 ^ 5 * g 5 ^ 1 := by
    intro g
    rw [prod_negCount_erase 5 g]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have ch1 : Nat.choose 5 1 = 5 := by decide
    have ch2 : Nat.choose 5 2 = 10 := by decide
    have ch3 : Nat.choose 5 3 = 10 := by decide
    have ch4 : Nat.choose 5 4 = 5 := by decide
    have ch5 : Nat.choose 5 5 = 1 := by decide
    rw [ch1, ch2, ch3, ch4, ch5]
  have hcol : ∏ τ ∈ I, ((6 * s) ^ 2 - (halfSignSum τ (uFam 6 s)) ^ 2) =
      (20 * s ^ 2) ^ 5 * (32 * s ^ 2) ^ 10 * (36 * s ^ 2) ^ 10 * (32 * s ^ 2) ^ 5 * (20 * s ^ 2) ^ 1 := by
    have hrew : ∀ τ ∈ I, (6 * s) ^ 2 - (halfSignSum τ (uFam 6 s)) ^ 2 =
        ((6 * s) ^ 2 - ((6 - 2 * (negCount τ : ℝ)) * s) ^ 2) := fun τ _ => by
      rw [halfSignSum_uFam 5 τ s]; norm_num
    rw [Finset.prod_congr rfl hrew, hprod_wt (fun r => (6 * s) ^ 2 - ((6 - 2 * (r : ℝ)) * s) ^ 2)]
    have c1 : (6 * s) ^ 2 - ((6 - 2 * ((1 : ℕ) : ℝ)) * s) ^ 2 = 20 * s ^ 2 := by push_cast; ring
    have c2 : (6 * s) ^ 2 - ((6 - 2 * ((2 : ℕ) : ℝ)) * s) ^ 2 = 32 * s ^ 2 := by push_cast; ring
    have c3 : (6 * s) ^ 2 - ((6 - 2 * ((3 : ℕ) : ℝ)) * s) ^ 2 = 36 * s ^ 2 := by push_cast; ring
    have c4 : (6 * s) ^ 2 - ((6 - 2 * ((4 : ℕ) : ℝ)) * s) ^ 2 = 32 * s ^ 2 := by push_cast; ring
    have c5 : (6 * s) ^ 2 - ((6 - 2 * ((5 : ℕ) : ℝ)) * s) ^ 2 = 20 * s ^ 2 := by push_cast; ring
    rw [c1, c2, c3, c4, c5]
  have hrow : ∏ τ ∈ I, ((6 * s) ^ 2 - (halfSignSum τ (vFam 6 s)) ^ 2) =
      (4 * (6 * s - 1)) ^ 5 * (16 * (3 * s - 1)) ^ 10 * (36 * (2 * s - 1)) ^ 10 *
      (32 * (3 * s - 2)) ^ 5 * (20 * (6 * s - 5)) ^ 1 := by
    have hrew : ∀ τ ∈ I, (6 * s) ^ 2 - (halfSignSum τ (vFam 6 s)) ^ 2 =
        ((6 * s) ^ 2 - (6 * s - 2 * (negCount τ : ℝ)) ^ 2) := fun τ _ => by
      rw [halfSignSum_vFam 5 τ s]; norm_num
    rw [Finset.prod_congr rfl hrew, hprod_wt (fun r => (6 * s) ^ 2 - (6 * s - 2 * (r : ℝ)) ^ 2)]
    have r1 : (6 * s) ^ 2 - (6 * s - 2 * ((1 : ℕ) : ℝ)) ^ 2 = 4 * (6 * s - 1) := by push_cast; ring
    have r2 : (6 * s) ^ 2 - (6 * s - 2 * ((2 : ℕ) : ℝ)) ^ 2 = 16 * (3 * s - 1) := by push_cast; ring
    have r3 : (6 * s) ^ 2 - (6 * s - 2 * ((3 : ℕ) : ℝ)) ^ 2 = 36 * (2 * s - 1) := by push_cast; ring
    have r4 : (6 * s) ^ 2 - (6 * s - 2 * ((4 : ℕ) : ℝ)) ^ 2 = 32 * (3 * s - 2) := by push_cast; ring
    have r5 : (6 * s) ^ 2 - (6 * s - 2 * ((5 : ℕ) : ℝ)) ^ 2 = 20 * (6 * s - 5) := by push_cast; ring
    rw [r1, r2, r3, r4, r5]
  let M : ℕ → ℕ → ℝ := fun r t => |((6 - 2 * (r : ℝ)) * s) ^ 2 - (6 * s - 2 * (t : ℝ)) ^ 2|
  have hint : ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 6 s)) ^ 2 - (halfSignSum σ (vFam 6 s)) ^ 2| =
      (M 1 1 ^ 5 * M 1 2 ^ 10 * M 1 3 ^ 10 * M 1 4 ^ 5 * M 1 5 ^ 1) ^ 5 *
      (M 2 1 ^ 5 * M 2 2 ^ 10 * M 2 3 ^ 10 * M 2 4 ^ 5 * M 2 5 ^ 1) ^ 10 *
      (M 3 1 ^ 5 * M 3 2 ^ 10 * M 3 3 ^ 10 * M 3 4 ^ 5 * M 3 5 ^ 1) ^ 10 *
      (M 4 1 ^ 5 * M 4 2 ^ 10 * M 4 3 ^ 10 * M 4 4 ^ 5 * M 4 5 ^ 1) ^ 5 *
      (M 5 1 ^ 5 * M 5 2 ^ 10 * M 5 3 ^ 10 * M 5 4 ^ 5 * M 5 5 ^ 1) ^ 1 := by
    have hinner : ∀ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 6 s)) ^ 2 - (halfSignSum σ (vFam 6 s)) ^ 2| =
        M (negCount τ) 1 ^ 5 * M (negCount τ) 2 ^ 10 * M (negCount τ) 3 ^ 10 *
        M (negCount τ) 4 ^ 5 * M (negCount τ) 5 ^ 1 := by
      intro τ _
      have hrew : ∀ σ ∈ I, |(halfSignSum τ (uFam 6 s)) ^ 2 - (halfSignSum σ (vFam 6 s)) ^ 2| =
          M (negCount τ) (negCount σ) := fun σ _ => by
        dsimp only [M]
        rw [halfSignSum_uFam 5 τ s, halfSignSum_vFam 5 σ s]; norm_num
      rw [Finset.prod_congr rfl hrew, hprod_wt (fun t => M (negCount τ) t)]
    rw [Finset.prod_congr rfl hinner,
      hprod_wt (fun r => M r 1 ^ 5 * M r 2 ^ 10 * M r 3 ^ 10 * M r 4 ^ 5 * M r 5 ^ 1)]
  have h4t : ∀ t : ℕ, M 4 t = M 2 t := fun t => by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (4 : ℝ)) * s) ^ 2 = ((6 - 2 * (2 : ℝ)) * s) ^ 2 by ring]
  have h5t : ∀ t : ℕ, M 5 t = M 1 t := fun t => by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (5 : ℝ)) * s) ^ 2 = ((6 - 2 * (1 : ℝ)) * s) ^ 2 by ring]
  have hM1_1 : M 1 1 = 4 * (1 - s) * (5 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (1 : ℝ)) * s) ^ 2 - (6 * s - 2 * (1 : ℝ)) ^ 2 = 4 * (1 - s) * (5 * s - 1) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_2 : M 1 2 = 4 * (2 - s) * (5 * s - 2) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (1 : ℝ)) * s) ^ 2 - (6 * s - 2 * (2 : ℝ)) ^ 2 = 4 * (2 - s) * (5 * s - 2) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_3 : M 1 3 = 4 * (3 - s) * (5 * s - 3) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (1 : ℝ)) * s) ^ 2 - (6 * s - 2 * (3 : ℝ)) ^ 2 = 4 * (3 - s) * (5 * s - 3) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_4 : M 1 4 = 4 * (4 - s) * (5 * s - 4) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (1 : ℝ)) * s) ^ 2 - (6 * s - 2 * (4 : ℝ)) ^ 2 = 4 * (4 - s) * (5 * s - 4) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_5 : M 1 5 = 20 * (5 - s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (1 : ℝ)) * s) ^ 2 - (6 * s - 2 * (5 : ℝ)) ^ 2 = -(20 * (5 - s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_1 : M 2 1 = 4 * (2 * s - 1) * (4 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (2 : ℝ)) * s) ^ 2 - (6 * s - 2 * (1 : ℝ)) ^ 2 = -(4 * (2 * s - 1) * (4 * s - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_2 : M 2 2 = 16 * (1 - s) * (2 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (2 : ℝ)) * s) ^ 2 - (6 * s - 2 * (2 : ℝ)) ^ 2 = 16 * (1 - s) * (2 * s - 1) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_3 : M 2 3 = 4 * (3 - 2 * s) * (4 * s - 3) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (2 : ℝ)) * s) ^ 2 - (6 * s - 2 * (3 : ℝ)) ^ 2 = 4 * (3 - 2 * s) * (4 * s - 3) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_4 : M 2 4 = 32 * (2 - s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (2 : ℝ)) * s) ^ 2 - (6 * s - 2 * (4 : ℝ)) ^ 2 = -(32 * (2 - s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_5 : M 2 5 = 4 * (5 - 2 * s) * (5 - 4 * s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (2 : ℝ)) * s) ^ 2 - (6 * s - 2 * (5 : ℝ)) ^ 2 = -(4 * (5 - 2 * s) * (5 - 4 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_1 : M 3 1 = 4 * (3 * s - 1) * (3 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (3 : ℝ)) * s) ^ 2 - (6 * s - 2 * (1 : ℝ)) ^ 2 = -(4 * (3 * s - 1) * (3 * s - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_2 : M 3 2 = 4 * (3 * s - 2) * (3 * s - 2) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (3 : ℝ)) * s) ^ 2 - (6 * s - 2 * (2 : ℝ)) ^ 2 = -(4 * (3 * s - 2) * (3 * s - 2)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_3 : M 3 3 = 36 * (1 - s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (3 : ℝ)) * s) ^ 2 - (6 * s - 2 * (3 : ℝ)) ^ 2 = -(36 * (1 - s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_4 : M 3 4 = 4 * (4 - 3 * s) * (4 - 3 * s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (3 : ℝ)) * s) ^ 2 - (6 * s - 2 * (4 : ℝ)) ^ 2 = -(4 * (4 - 3 * s) * (4 - 3 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_5 : M 3 5 = 4 * (5 - 3 * s) * (5 - 3 * s) := by
    dsimp only [M]; push_cast
    rw [show ((6 - 2 * (3 : ℝ)) * s) ^ 2 - (6 * s - 2 * (5 : ℝ)) ^ 2 = -(4 * (5 - 3 * s) * (5 - 3 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  dsimp only [phiNormProd]
  rw [hS]
  change (2 * (6 * s)) *
    (∏ τ ∈ I, ((6 * s) ^ 2 - (halfSignSum τ (vFam 6 s)) ^ 2)) *
    (∏ τ ∈ I, ((6 * s) ^ 2 - (halfSignSum τ (uFam 6 s)) ^ 2)) *
    (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 6 s)) ^ 2 - (halfSignSum σ (vFam 6 s)) ^ 2|) = _
  rw [hrow, hcol, hint, h4t, h4t, h4t, h4t, h4t, h5t, h5t, h5t, h5t, h5t, hM1_1, hM1_2, hM1_3, hM1_4, hM1_5, hM2_1, hM2_2, hM2_3, hM2_4, hM2_5, hM3_1, hM3_2, hM3_3, hM3_4, hM3_5]
  generalize (1 - s) = f0
  generalize (2 * s - 1) = f1
  generalize (3 * s - 2) = f2
  generalize (3 - 2 * s) = f3
  generalize (4 * s - 3) = f4
  generalize (2 - s) = f5
  generalize (3 * s - 1) = f6
  generalize (4 - 3 * s) = f7
  generalize (4 * s - 1) = f8
  generalize (3 - s) = f10
  generalize (5 * s - 3) = f11
  generalize (5 * s - 2) = f12
  generalize (4 - s) = f13
  generalize (5 * s - 4) = f14
  generalize (5 * s - 1) = f15
  generalize (5 - 3 * s) = f16
  generalize (5 - 4 * s) = f17
  generalize (5 - 2 * s) = f18
  generalize (5 - s) = f19
  generalize (6 * s - 1) = f20
  generalize (6 * s - 5) = f21
  have hn6_top : (6 : ℝ) = (2 : ℝ) * (3 : ℝ) := by norm_num
  have hn4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have hn16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  have hn20 : (20 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) := by norm_num
  have hn32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
  have hn36 : (36 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by norm_num
  rw [hn6_top, hn4, hn16, hn20, hn32, hn36]
  generalize (2 : ℝ) = two
  generalize (3 : ℝ) = three
  generalize (5 : ℝ) = five
  simp only [mul_pow, ← pow_mul]
  ring

/-! ### Part 4: Exact 8,191-Factor Algebraic Collapse of `Φ₇` -/

/-- **EXACT 8,191-FACTOR ALGEBRAIC COLLAPSE OF `Φ₇(s, ..., s; 7s - 6, 1, ..., 1)`**:
    For all `s ∈ [6/7, 1]`, all 8,191 conjugate factors of `Φ₇` collapse identically to
    `2^10813 · 3^945 · 5^153 · 7` times 30 positive linear factors (total degree 8,128). -/
theorem phi7_collapsed_exact {s : ℝ} (hs0 : 6 / 7 ≤ s) (hs1 : s ≤ 1) :
    phiNormProd (uFam 7 s) (vFam 7 s) =
      (2 : ℝ) ^ 10813 * (3 : ℝ) ^ 945 * (5 : ℝ) ^ 153 * (7 : ℝ) * (1 - s) ^ 1715 * (2 * s - 1) ^ 791 * (4 * s - 3) ^ 700 * (3 * s - 2) ^ 630 * (4 - 3 * s) ^ 525 * (3 - 2 * s) ^ 455 * (2 - s) ^ 455 * (5 * s - 3) ^ 420 * (3 * s - 1) ^ 315 * (5 * s - 4) ^ 315 * (5 * s - 2) ^ 315 * (5 - 4 * s) ^ 210 * (5 - 3 * s) ^ 210 * (4 * s - 1) ^ 210 * (3 - s) ^ 161 * s ^ 127 * (5 - 2 * s) ^ 126 * (5 * s - 1) ^ 126 * (4 - s) ^ 105 * (5 - s) ^ 42 * (6 * s - 5) ^ 42 * (6 * s - 1) ^ 42 * (6 - 5 * s) ^ 21 * (7 * s - 3) ^ 20 * (7 * s - 4) ^ 15 * (7 * s - 2) ^ 15 * (6 - s) ^ 7 * (7 * s - 5) ^ 6 * (7 * s - 1) ^ 6 * (7 * s - 6) := by
  have hS : ∑ j : Fin 7, uFam 7 s j = 7 * s := by simpa using sum_uFam 7 s
  let I : Finset (Fin 6 → Bool) := (Finset.univ : Finset (Fin 6 → Bool)).erase (allPlus 6)
  have hprod_wt : ∀ (g : ℕ → ℝ),
      ∏ τ ∈ I, g (negCount τ) = g 1 ^ 6 * g 2 ^ 15 * g 3 ^ 20 * g 4 ^ 15 * g 5 ^ 6 * g 6 ^ 1 := by
    intro g
    rw [prod_negCount_erase 6 g]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have ch1 : Nat.choose 6 1 = 6 := by decide
    have ch2 : Nat.choose 6 2 = 15 := by decide
    have ch3 : Nat.choose 6 3 = 20 := by decide
    have ch4 : Nat.choose 6 4 = 15 := by decide
    have ch5 : Nat.choose 6 5 = 6 := by decide
    have ch6 : Nat.choose 6 6 = 1 := by decide
    rw [ch1, ch2, ch3, ch4, ch5, ch6]
  have hcol : ∏ τ ∈ I, ((7 * s) ^ 2 - (halfSignSum τ (uFam 7 s)) ^ 2) =
      (24 * s ^ 2) ^ 6 * (40 * s ^ 2) ^ 15 * (48 * s ^ 2) ^ 20 *
      (48 * s ^ 2) ^ 15 * (40 * s ^ 2) ^ 6 * (24 * s ^ 2) ^ 1 := by
    have hrew : ∀ τ ∈ I, (7 * s) ^ 2 - (halfSignSum τ (uFam 7 s)) ^ 2 =
        ((7 * s) ^ 2 - ((7 - 2 * (negCount τ : ℝ)) * s) ^ 2) := fun τ _ => by
      rw [halfSignSum_uFam 6 τ s]; norm_num
    rw [Finset.prod_congr rfl hrew, hprod_wt (fun r => (7 * s) ^ 2 - ((7 - 2 * (r : ℝ)) * s) ^ 2)]
    have c1 : (7 * s) ^ 2 - ((7 - 2 * ((1 : ℕ) : ℝ)) * s) ^ 2 = 24 * s ^ 2 := by push_cast; ring
    have c2 : (7 * s) ^ 2 - ((7 - 2 * ((2 : ℕ) : ℝ)) * s) ^ 2 = 40 * s ^ 2 := by push_cast; ring
    have c3 : (7 * s) ^ 2 - ((7 - 2 * ((3 : ℕ) : ℝ)) * s) ^ 2 = 48 * s ^ 2 := by push_cast; ring
    have c4 : (7 * s) ^ 2 - ((7 - 2 * ((4 : ℕ) : ℝ)) * s) ^ 2 = 48 * s ^ 2 := by push_cast; ring
    have c5 : (7 * s) ^ 2 - ((7 - 2 * ((5 : ℕ) : ℝ)) * s) ^ 2 = 40 * s ^ 2 := by push_cast; ring
    have c6 : (7 * s) ^ 2 - ((7 - 2 * ((6 : ℕ) : ℝ)) * s) ^ 2 = 24 * s ^ 2 := by push_cast; ring
    rw [c1, c2, c3, c4, c5, c6]
  have hrow : ∏ τ ∈ I, ((7 * s) ^ 2 - (halfSignSum τ (vFam 7 s)) ^ 2) =
      (4 * (7 * s - 1)) ^ 6 * (8 * (7 * s - 2)) ^ 15 * (12 * (7 * s - 3)) ^ 20 *
      (16 * (7 * s - 4)) ^ 15 * (20 * (7 * s - 5)) ^ 6 * (24 * (7 * s - 6)) ^ 1 := by
    have hrew : ∀ τ ∈ I, (7 * s) ^ 2 - (halfSignSum τ (vFam 7 s)) ^ 2 =
        ((7 * s) ^ 2 - (7 * s - 2 * (negCount τ : ℝ)) ^ 2) := fun τ _ => by
      rw [halfSignSum_vFam 6 τ s]; norm_num
    rw [Finset.prod_congr rfl hrew, hprod_wt (fun r => (7 * s) ^ 2 - (7 * s - 2 * (r : ℝ)) ^ 2)]
    have r1 : (7 * s) ^ 2 - (7 * s - 2 * ((1 : ℕ) : ℝ)) ^ 2 = 4 * (7 * s - 1) := by push_cast; ring
    have r2 : (7 * s) ^ 2 - (7 * s - 2 * ((2 : ℕ) : ℝ)) ^ 2 = 8 * (7 * s - 2) := by push_cast; ring
    have r3 : (7 * s) ^ 2 - (7 * s - 2 * ((3 : ℕ) : ℝ)) ^ 2 = 12 * (7 * s - 3) := by push_cast; ring
    have r4 : (7 * s) ^ 2 - (7 * s - 2 * ((4 : ℕ) : ℝ)) ^ 2 = 16 * (7 * s - 4) := by push_cast; ring
    have r5 : (7 * s) ^ 2 - (7 * s - 2 * ((5 : ℕ) : ℝ)) ^ 2 = 20 * (7 * s - 5) := by push_cast; ring
    have r6 : (7 * s) ^ 2 - (7 * s - 2 * ((6 : ℕ) : ℝ)) ^ 2 = 24 * (7 * s - 6) := by push_cast; ring
    rw [r1, r2, r3, r4, r5, r6]
  let M : ℕ → ℕ → ℝ := fun r t => |((7 - 2 * (r : ℝ)) * s) ^ 2 - (7 * s - 2 * (t : ℝ)) ^ 2|
  have hint : ∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 7 s)) ^ 2 - (halfSignSum σ (vFam 7 s)) ^ 2| =
      (M 1 1 ^ 6 * M 1 2 ^ 15 * M 1 3 ^ 20 * M 1 4 ^ 15 * M 1 5 ^ 6 * M 1 6 ^ 1) ^ 6 *
      (M 2 1 ^ 6 * M 2 2 ^ 15 * M 2 3 ^ 20 * M 2 4 ^ 15 * M 2 5 ^ 6 * M 2 6 ^ 1) ^ 15 *
      (M 3 1 ^ 6 * M 3 2 ^ 15 * M 3 3 ^ 20 * M 3 4 ^ 15 * M 3 5 ^ 6 * M 3 6 ^ 1) ^ 20 *
      (M 4 1 ^ 6 * M 4 2 ^ 15 * M 4 3 ^ 20 * M 4 4 ^ 15 * M 4 5 ^ 6 * M 4 6 ^ 1) ^ 15 *
      (M 5 1 ^ 6 * M 5 2 ^ 15 * M 5 3 ^ 20 * M 5 4 ^ 15 * M 5 5 ^ 6 * M 5 6 ^ 1) ^ 6 *
      (M 6 1 ^ 6 * M 6 2 ^ 15 * M 6 3 ^ 20 * M 6 4 ^ 15 * M 6 5 ^ 6 * M 6 6 ^ 1) ^ 1 := by
    have hinner : ∀ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 7 s)) ^ 2 - (halfSignSum σ (vFam 7 s)) ^ 2| =
        M (negCount τ) 1 ^ 6 * M (negCount τ) 2 ^ 15 * M (negCount τ) 3 ^ 20 *
        M (negCount τ) 4 ^ 15 * M (negCount τ) 5 ^ 6 * M (negCount τ) 6 ^ 1 := by
      intro τ _
      have hrew : ∀ σ ∈ I, |(halfSignSum τ (uFam 7 s)) ^ 2 - (halfSignSum σ (vFam 7 s)) ^ 2| =
          M (negCount τ) (negCount σ) := fun σ _ => by
        dsimp only [M]
        rw [halfSignSum_uFam 6 τ s, halfSignSum_vFam 6 σ s]; norm_num
      rw [Finset.prod_congr rfl hrew, hprod_wt (fun t => M (negCount τ) t)]
    rw [Finset.prod_congr rfl hinner,
      hprod_wt (fun r => M r 1 ^ 6 * M r 2 ^ 15 * M r 3 ^ 20 * M r 4 ^ 15 * M r 5 ^ 6 * M r 6 ^ 1)]
  have h4t : ∀ t : ℕ, M 4 t = M 3 t := fun t => by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (4 : ℝ)) * s) ^ 2 = ((7 - 2 * (3 : ℝ)) * s) ^ 2 by ring]
  have h5t : ∀ t : ℕ, M 5 t = M 2 t := fun t => by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (5 : ℝ)) * s) ^ 2 = ((7 - 2 * (2 : ℝ)) * s) ^ 2 by ring]
  have h6t : ∀ t : ℕ, M 6 t = M 1 t := fun t => by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (6 : ℝ)) * s) ^ 2 = ((7 - 2 * (1 : ℝ)) * s) ^ 2 by ring]
  have hM1_1 : M 1 1 = 4 * (1 - s) * (6 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (1 : ℝ)) ^ 2 = 4 * (1 - s) * (6 * s - 1) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_2 : M 1 2 = 8 * (2 - s) * (3 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (2 : ℝ)) ^ 2 = 8 * (2 - s) * (3 * s - 1) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_3 : M 1 3 = 12 * (3 - s) * (2 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (3 : ℝ)) ^ 2 = 12 * (3 - s) * (2 * s - 1) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_4 : M 1 4 = 8 * (4 - s) * (3 * s - 2) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (4 : ℝ)) ^ 2 = 8 * (4 - s) * (3 * s - 2) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_5 : M 1 5 = 4 * (5 - s) * (6 * s - 5) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (5 : ℝ)) ^ 2 = 4 * (5 - s) * (6 * s - 5) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM1_6 : M 1 6 = 24 * (6 - s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (1 : ℝ)) * s) ^ 2 - (7 * s - 2 * (6 : ℝ)) ^ 2 = -(24 * (6 - s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_1 : M 2 1 = 4 * (2 * s - 1) * (5 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (1 : ℝ)) ^ 2 = -(4 * (2 * s - 1) * (5 * s - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_2 : M 2 2 = 8 * (1 - s) * (5 * s - 2) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (2 : ℝ)) ^ 2 = 8 * (1 - s) * (5 * s - 2) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_3 : M 2 3 = 4 * (3 - 2 * s) * (5 * s - 3) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (3 : ℝ)) ^ 2 = 4 * (3 - 2 * s) * (5 * s - 3) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_4 : M 2 4 = 8 * (2 - s) * (5 * s - 4) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (4 : ℝ)) ^ 2 = 8 * (2 - s) * (5 * s - 4) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_5 : M 2 5 = 20 * (5 - 2 * s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (5 : ℝ)) ^ 2 = -(20 * (5 - 2 * s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM2_6 : M 2 6 = 8 * (3 - s) * (6 - 5 * s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (2 : ℝ)) * s) ^ 2 - (7 * s - 2 * (6 : ℝ)) ^ 2 = -(8 * (3 - s) * (6 - 5 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_1 : M 3 1 = 4 * (3 * s - 1) * (4 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (1 : ℝ)) ^ 2 = -(4 * (3 * s - 1) * (4 * s - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_2 : M 3 2 = 8 * (3 * s - 2) * (2 * s - 1) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (2 : ℝ)) ^ 2 = -(8 * (3 * s - 2) * (2 * s - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_3 : M 3 3 = 12 * (1 - s) * (4 * s - 3) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (3 : ℝ)) ^ 2 = 12 * (1 - s) * (4 * s - 3) by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_4 : M 3 4 = 16 * (4 - 3 * s) * (1 - s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (4 : ℝ)) ^ 2 = -(16 * (4 - 3 * s) * (1 - s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_5 : M 3 5 = 4 * (5 - 3 * s) * (5 - 4 * s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (5 : ℝ)) ^ 2 = -(4 * (5 - 3 * s) * (5 - 4 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  have hM3_6 : M 3 6 = 24 * (2 - s) * (3 - 2 * s) := by
    dsimp only [M]; push_cast
    rw [show ((7 - 2 * (3 : ℝ)) * s) ^ 2 - (7 * s - 2 * (6 : ℝ)) ^ 2 = -(24 * (2 - s) * (3 - 2 * s)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs0, hs1])) (by linarith only [hs0, hs1]))]
  dsimp only [phiNormProd]
  rw [hS]
  change (2 * (7 * s)) *
    (∏ τ ∈ I, ((7 * s) ^ 2 - (halfSignSum τ (vFam 7 s)) ^ 2)) *
    (∏ τ ∈ I, ((7 * s) ^ 2 - (halfSignSum τ (uFam 7 s)) ^ 2)) *
    (∏ τ ∈ I, ∏ σ ∈ I, |(halfSignSum τ (uFam 7 s)) ^ 2 - (halfSignSum σ (vFam 7 s)) ^ 2|) = _
  rw [hrow, hcol, hint, h4t, h4t, h4t, h4t, h4t, h4t, h5t, h5t, h5t, h5t, h5t, h5t,
    h6t, h6t, h6t, h6t, h6t, h6t, hM1_1, hM1_2, hM1_3, hM1_4, hM1_5, hM1_6, hM2_1, hM2_2, hM2_3, hM2_4, hM2_5, hM2_6, hM3_1, hM3_2, hM3_3, hM3_4, hM3_5, hM3_6]
  generalize (1 - s) = f0
  generalize (2 * s - 1) = f1
  generalize (4 * s - 3) = f2
  generalize (3 * s - 2) = f3
  generalize (4 - 3 * s) = f4
  generalize (3 - 2 * s) = f5
  generalize (2 - s) = f6
  generalize (5 * s - 3) = f7
  generalize (3 * s - 1) = f8
  generalize (5 * s - 4) = f9
  generalize (5 * s - 2) = f10
  generalize (5 - 4 * s) = f11
  generalize (5 - 3 * s) = f12
  generalize (4 * s - 1) = f13
  generalize (3 - s) = f14
  generalize (5 - 2 * s) = f16
  generalize (5 * s - 1) = f17
  generalize (4 - s) = f18
  generalize (5 - s) = f19
  generalize (6 * s - 5) = f20
  generalize (6 * s - 1) = f21
  generalize (6 - 5 * s) = f22
  generalize (7 * s - 3) = f23
  generalize (7 * s - 4) = f24
  generalize (7 * s - 2) = f25
  generalize (6 - s) = f26
  generalize (7 * s - 5) = f27
  generalize (7 * s - 1) = f28
  generalize (7 * s - 6) = f29
  have hn4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have hn8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  have hn12 : (12 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) := by norm_num
  have hn16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  have hn20 : (20 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) := by norm_num
  have hn24 : (24 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) := by norm_num
  have hn40 : (40 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) := by norm_num
  have hn48 : (48 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) := by norm_num
  rw [hn4, hn8, hn12, hn16, hn20, hn24, hn40, hn48]
  generalize (2 : ℝ) = two
  generalize (3 : ℝ) = three
  generalize (5 : ℝ) = five
  generalize (7 : ℝ) = seven
  simp only [mul_pow, ← pow_mul]
  ring

/-! ### Part 5: Binary-Exponentiation Lower-Bound Arithmetic & Certified `Φ₆`, `Φ₇` Barriers -/

private lemma mul_zpow_le {x y : ℝ} {m1 m2 m3 : ℝ} {e1 e2 e3 : ℤ}
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hx : m1 * (10 : ℝ) ^ e1 ≤ x) (hy : m2 * (10 : ℝ) ^ e2 ≤ y)
    (hcmp : m3 * (10 : ℝ) ^ (e3 - e1 - e2) ≤ m1 * m2) :
    m3 * (10 : ℝ) ^ e3 ≤ x * y := by
  have hp : (0 : ℝ) < (10 : ℝ) ^ (e1 + e2) := zpow_pos (by norm_num) _
  have h1 : m3 * (10 : ℝ) ^ e3 = (m3 * (10 : ℝ) ^ (e3 - e1 - e2)) * (10 : ℝ) ^ (e1 + e2) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; congr 2; omega
  have h2 : (m1 * (10 : ℝ) ^ e1) * (m2 * (10 : ℝ) ^ e2) = (m1 * m2) * (10 : ℝ) ^ (e1 + e2) := by
    rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; ring
  calc m3 * (10 : ℝ) ^ e3
      = (m3 * (10 : ℝ) ^ (e3 - e1 - e2)) * (10 : ℝ) ^ (e1 + e2) := h1
    _ ≤ (m1 * m2) * (10 : ℝ) ^ (e1 + e2) := mul_le_mul_of_nonneg_right hcmp hp.le
    _ = (m1 * (10 : ℝ) ^ e1) * (m2 * (10 : ℝ) ^ e2) := h2.symm
    _ ≤ x * y := mul_le_mul hx hy (mul_nonneg hm2 (zpow_nonneg (by norm_num) _))
        (le_trans (mul_nonneg hm1 (zpow_nonneg (by norm_num) _)) hx)

private lemma pow_zpow_sq_step {x : ℝ} {k nk : ℕ} {m1 m2 : ℝ} {e1 e2 : ℤ}
    (hm1 : 0 ≤ m1) (hx : m1 * (10 : ℝ) ^ e1 ≤ x ^ k)
    (hcmp : m2 * (10 : ℝ) ^ (e2 - 2 * e1) ≤ m1 ^ 2) (hnk : nk = 2 * k) :
    m2 * (10 : ℝ) ^ e2 ≤ x ^ nk := by
  subst hnk
  have hp : (0 : ℝ) < (10 : ℝ) ^ (2 * e1) := zpow_pos (by norm_num) _
  have h1 : m2 * (10 : ℝ) ^ e2 = (m2 * (10 : ℝ) ^ (e2 - 2 * e1)) * (10 : ℝ) ^ (2 * e1) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; congr 2; omega
  have h2 : (m1 * (10 : ℝ) ^ e1) ^ 2 = m1 ^ 2 * (10 : ℝ) ^ (2 * e1) := by
    rw [mul_pow, ← zpow_natCast ((10 : ℝ) ^ e1) 2, ← zpow_mul]; congr 2; push_cast; ring
  have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
  calc m2 * (10 : ℝ) ^ e2
      = (m2 * (10 : ℝ) ^ (e2 - 2 * e1)) * (10 : ℝ) ^ (2 * e1) := h1
    _ ≤ m1 ^ 2 * (10 : ℝ) ^ (2 * e1) := mul_le_mul_of_nonneg_right hcmp hp.le
    _ = (m1 * (10 : ℝ) ^ e1) ^ 2 := h2.symm
    _ ≤ (x ^ k) ^ 2 := pow_le_pow_left₀ (mul_nonneg hm1 (zpow_nonneg (by norm_num) _)) hx 2
    _ = x ^ (2 * k) := hsq

private lemma mul_zpow_pow_step {x : ℝ} {k1 k2 k3 : ℕ} {m1 m2 m3 : ℝ} {e1 e2 e3 : ℤ}
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hx : m1 * (10 : ℝ) ^ e1 ≤ x ^ k1) (hy : m2 * (10 : ℝ) ^ e2 ≤ x ^ k2)
    (hcmp : m3 * (10 : ℝ) ^ (e3 - e1 - e2) ≤ m1 * m2) (hk : k3 = k1 + k2) :
    m3 * (10 : ℝ) ^ e3 ≤ x ^ k3 := by
  subst hk
  rw [pow_add]
  exact mul_zpow_le hm1 hm2 hx hy hcmp

private lemma phi6_33_38_p2 : (429119743405 : ℝ) * (10 : ℝ) ^ (787 : ℤ) ≤ (2 : ℝ) ^ 2653 := by
    have t_p0 : (200000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (400000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (160000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (256000000000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((2 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (655360000000 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((2 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (429496729600 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((2 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (184467440737 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ ((2 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (340282366920 : ℝ) * (10 : ℝ) ^ (27 : ℤ) ≤ ((2 : ℝ)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (115792089236 : ℝ) * (10 : ℝ) ^ (66 : ℤ) ≤ ((2 : ℝ)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (134078079296 : ℝ) * (10 : ℝ) ^ (143 : ℤ) ≤ ((2 : ℝ)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_p10 : (179769313477 : ℝ) * (10 : ℝ) ^ (297 : ℤ) ≤ ((2 : ℝ)) ^ 1024 :=
      pow_zpow_sq_step (by norm_num) t_p9 (by norm_num) (by omega)
    have t_p11 : (323170060679 : ℝ) * (10 : ℝ) ^ (605 : ℤ) ≤ ((2 : ℝ)) ^ 2048 :=
      pow_zpow_sq_step (by norm_num) t_p10 (by norm_num) (by omega)
    have t_c1 : (320000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 : ℝ)) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 320000000000) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (819200000000 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((2 : ℝ)) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 819200000000) (e3 := -8) (by norm_num) (by omega)
    have t_c3 : (536870912000 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((2 : ℝ)) ^ 29 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 536870912000) (e3 := -3) (by norm_num) (by omega)
    have t_c4 : (990352031427 : ℝ) * (10 : ℝ) ^ (16 : ℤ) ≤ ((2 : ℝ)) ^ 93 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p6 (m3 := 990352031427) (e3 := 16) (by norm_num) (by omega)
    have t_c5 : (132784498200 : ℝ) * (10 : ℝ) ^ (171 : ℤ) ≤ ((2 : ℝ)) ^ 605 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 132784498200) (e3 := 171) (by norm_num) (by omega)
    have t_c6 : (429119743405 : ℝ) * (10 : ℝ) ^ (787 : ℤ) ≤ ((2 : ℝ)) ^ 2653 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c5 t_p11 (m3 := 429119743405) (e3 := 787) (by norm_num) (by omega)
    exact t_c6

private lemma phi6_33_38_p3 : (968773805381 : ℝ) * (10 : ℝ) ^ (103 : ℤ) ≤ (3 : ℝ) ^ 241 := by
    have t_p0 : (300000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (900000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (810000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (656100000000 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (430467210000 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((3 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (185302018885 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((3 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (343368382028 : ℝ) * (10 : ℝ) ^ (19 : ℤ) ≤ ((3 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (117901845776 : ℝ) * (10 : ℝ) ^ (50 : ℤ) ≤ ((3 : ℝ)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (129140163000 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((3 : ℝ)) ^ 17 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p4 (m3 := 129140163000) (e3 := -3) (by norm_num) (by omega)
    have t_c2 : (239299329230 : ℝ) * (10 : ℝ) ^ (12 : ℤ) ≤ ((3 : ℝ)) ^ 49 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 239299329230) (e3 := 12) (by norm_num) (by omega)
    have t_c3 : (821678234980 : ℝ) * (10 : ℝ) ^ (42 : ℤ) ≤ ((3 : ℝ)) ^ 113 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 821678234980) (e3 := 42) (by norm_num) (by omega)
    have t_c4 : (968773805381 : ℝ) * (10 : ℝ) ^ (103 : ℤ) ≤ ((3 : ℝ)) ^ 241 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 968773805381) (e3 := 103) (by norm_num) (by omega)
    exact t_c4

private lemma phi6_33_38_p5 : (122070312500 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ (5 : ℝ) ^ 13 := by
    have t_p0 : (500000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (250000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (625000000000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (390625000000 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_c1 : (312500000000 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 : ℝ)) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 312500000000) (e3 := -8) (by norm_num) (by omega)
    have t_c2 : (122070312500 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((5 : ℝ)) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 122070312500) (e3 := -2) (by norm_num) (by omega)
    exact t_c2

private lemma phi6_33_38_f0 : (880914903234 : ℝ) * (10 : ℝ) ^ (-418 : ℤ) ≤ (1 - (33 / 38 : ℝ)) ^ 461 := by
    have t_p0 : (131578947368 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (173130193904 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (299740640412 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (898444515145 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (807202546794 : ℝ) * (10 : ℝ) ^ (-26 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (651575951550 : ℝ) * (10 : ℝ) ^ (-40 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (424551220638 : ℝ) * (10 : ℝ) ^ (-68 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (180243738945 : ℝ) * (10 : ℝ) ^ (-124 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (324878054288 : ℝ) * (10 : ℝ) ^ (-237 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (394395579488 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 394395579488) (e3 := -16) (by norm_num) (by omega)
    have t_c2 : (354342545188 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 354342545188) (e3 := -23) (by norm_num) (by omega)
    have t_c3 : (150436560083 : ℝ) * (10 : ℝ) ^ (-79 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 77 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 150436560083) (e3 := -79) (by norm_num) (by omega)
    have t_c4 : (271152480633 : ℝ) * (10 : ℝ) ^ (-192 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 205 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 271152480633) (e3 := -192) (by norm_num) (by omega)
    have t_c5 : (880914903234 : ℝ) * (10 : ℝ) ^ (-418 : ℤ) ≤ ((1 - (33 / 38 : ℝ))) ^ 461 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 880914903234) (e3 := -418) (by norm_num) (by omega)
    exact t_c5

private lemma phi6_33_38_f1 : (680757069881 : ℝ) * (10 : ℝ) ^ (-43 : ℤ) ≤ (2 * (33 / 38 : ℝ) - 1) ^ 235 := by
    have t_p0 : (736842105263 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (542936288088 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (294779812922 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (868951381063 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (755076502651 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (570140524855 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (325060218081 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (105664145378 : ℝ) * (10 : ℝ) ^ (-28 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (400058317538 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 400058317538) (e3 := -12) (by norm_num) (by omega)
    have t_c2 : (347631227530 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 11 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 347631227530) (e3 := -13) (by norm_num) (by omega)
    have t_c3 : (198198650519 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 43 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 198198650519) (e3 := -17) (by norm_num) (by omega)
    have t_c4 : (644264965610 : ℝ) * (10 : ℝ) ^ (-26 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 107 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p6 (m3 := 644264965610) (e3 := -26) (by norm_num) (by omega)
    have t_c5 : (680757069881 : ℝ) * (10 : ℝ) ^ (-43 : ℤ) ≤ ((2 * (33 / 38 : ℝ) - 1)) ^ 235 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p7 (m3 := 680757069881) (e3 := -43) (by norm_num) (by omega)
    exact t_c5

private lemma phi6_33_38_f2 : (198869909846 : ℝ) * (10 : ℝ) ^ (-56 : ℤ) ≤ (3 * (33 / 38 : ℝ) - 2) ^ 205 := by
    have t_p0 : (605263157894 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 1 := by norm_num
    have t_p1 : (366343490303 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (134207552887 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (180116672519 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (324420157193 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (105248438393 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (110772337841 : ℝ) * (10 : ℝ) ^ (-25 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (122705108307 : ℝ) * (10 : ℝ) ^ (-39 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (812308872736 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 812308872736) (e3 := -13) (by norm_num) (by omega)
    have t_c2 : (146310371214 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 146310371214) (e3 := -14) (by norm_num) (by omega)
    have t_c3 : (162071418697 : ℝ) * (10 : ℝ) ^ (-28 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 77 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 162071418697) (e3 := -28) (by norm_num) (by omega)
    have t_c4 : (198869909846 : ℝ) * (10 : ℝ) ^ (-56 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 2)) ^ 205 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 198869909846) (e3 := -56) (by norm_num) (by omega)
    exact t_c4

private lemma phi6_33_38_f3 : (165442130159 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ (3 - 2 * (33 / 38 : ℝ)) ^ 150 := by
    have t_p0 : (126315789473 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (159556786701 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (254583681823 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (648128510505 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (420070566129 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (176459280527 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (311378776841 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (969567426669 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (406205542181 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 406205542181) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (170634992068 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 22 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 170634992068) (e3 := -9) (by norm_num) (by omega)
    have t_c3 : (165442130159 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((3 - 2 * (33 / 38 : ℝ))) ^ 150 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 165442130159) (e3 := 4) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f4 : (210540801936 : ℝ) * (10 : ℝ) ^ (-60 : ℤ) ≤ (4 * (33 / 38 : ℝ) - 3) ^ 150 := by
    have t_p0 : (473684210526 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 1 := by norm_num
    have t_p1 : (224376731301 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (503449175493 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (253461072304 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (642425151734 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (412710075580 : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (170329606485 : ℝ) * (10 : ℝ) ^ (-32 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (290121748453 : ℝ) * (10 : ℝ) ^ (-53 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (112962280373 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 112962280373) (e3 := -13) (by norm_num) (by omega)
    have t_c2 : (725698101088 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 22 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 725698101088) (e3 := -19) (by norm_num) (by omega)
    have t_c3 : (210540801936 : ℝ) * (10 : ℝ) ^ (-60 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 3)) ^ 150 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 210540801936) (e3 := -60) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f5 : (176789293105 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ (2 - (33 / 38 : ℝ)) ^ 135 := by
    have t_p0 : (113157894736 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (128047091410 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (163960576185 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (268830705429 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (722699481814 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (522294541014 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (272791587573 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (744152502505 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (144895392910 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 144895392910) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (237571321080 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 237571321080) (e3 := -11) (by norm_num) (by omega)
    have t_c3 : (176789293105 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((2 - (33 / 38 : ℝ))) ^ 135 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 176789293105) (e3 := -4) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f6 : (407461165473 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ (3 * (33 / 38 : ℝ) - 1) ^ 110 := by
    have t_p0 : (160526315789 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (257686980607 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (664025799743 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (440930262724 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (194419496585 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (377989406523 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (142875991443 : ℝ) * (10 : ℝ) ^ (2 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (171110803380 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 171110803380) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (754479314892 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 754479314892) (e3 := -9) (by norm_num) (by omega)
    have t_c3 : (285185188469 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 46 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 285185188469) (e3 := -2) (by norm_num) (by omega)
    have t_c4 : (407461165473 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ ((3 * (33 / 38 : ℝ) - 1)) ^ 110 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p6 (m3 := 407461165473) (e3 := 11) (by norm_num) (by omega)
    exact t_c4

private lemma phi6_33_38_f7 : (281337288972 : ℝ) * (10 : ℝ) ^ (3 : ℤ) ≤ (4 - 3 * (33 / 38 : ℝ)) ^ 100 := by
    have t_p0 : (139473684210 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (194529085871 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (378415652498 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (143198406055 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (205057834966 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (420487156809 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (176809449041 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (159118921810 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 36 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p5 (m3 := 159118921810) (e3 := -6) (by norm_num) (by omega)
    have t_c2 : (281337288972 : ℝ) * (10 : ℝ) ^ (3 : ℤ) ≤ ((4 - 3 * (33 / 38 : ℝ))) ^ 100 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p6 (m3 := 281337288972) (e3 := 3) (by norm_num) (by omega)
    exact t_c2

private lemma phi6_33_38_f8 : (316824876022 : ℝ) * (10 : ℝ) ^ (18 : ℤ) ≤ (4 * (33 / 38 : ℝ) - 1) ^ 75 := by
    have t_p0 : (247368421052 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (611911357337 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (374435509238 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (140201950578 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (196565869458 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (386381410357 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (149290594269 : ℝ) * (10 : ℝ) ^ (14 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (151367546288 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 151367546288) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (212220252437 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 11 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 212220252437) (e3 := -7) (by norm_num) (by omega)
    have t_c3 : (316824876022 : ℝ) * (10 : ℝ) ^ (18 : ℤ) ≤ ((4 * (33 / 38 : ℝ) - 1)) ^ 75 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 316824876022) (e3 := 18) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f9 : (138042121583 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ (33 / 38 : ℝ) ^ 63 := by
    have t_p0 : (868421052631 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (754155124652 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (568749952038 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (323476507943 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (104637051190 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (109489124817 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (654924187197 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 654924187197) (e3 := -12) (by norm_num) (by omega)
    have t_c2 : (372488100056 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 372488100056) (e3 := -12) (by norm_num) (by omega)
    have t_c3 : (120491149856 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 120491149856) (e3 := -12) (by norm_num) (by omega)
    have t_c4 : (126078386154 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 31 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p4 (m3 := 126078386154) (e3 := -13) (by norm_num) (by omega)
    have t_c5 : (138042121583 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((33 / 38 : ℝ)) ^ 63 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p5 (m3 := 138042121583) (e3 := -15) (by norm_num) (by omega)
    exact t_c5

private lemma phi6_33_38_f10 : (527333468261 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ (3 - (33 / 38 : ℝ)) ^ 60 := by
    have t_p0 : (213157894736 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (454362880882 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (206445627523 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (426197971233 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (181644710683 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (329948009191 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (879867076202 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 12 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p3 (m3 := 879867076202) (e3 := -8) (by norm_num) (by omega)
    have t_c2 : (159823200496 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 28 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 159823200496) (e3 := -2) (by norm_num) (by omega)
    have t_c3 : (527333468261 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ ((3 - (33 / 38 : ℝ))) ^ 60 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 527333468261) (e3 := 8) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f11 : (464723643760 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ (5 * (33 / 38 : ℝ) - 3) ^ 60 := by
    have t_p0 : (134210526315 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 1 := by norm_num
    have t_p1 : (180124653737 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (324448908838 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (105267094446 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (110811611731 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (122792132944 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (341537939295 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 12 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p3 (m3 := 341537939295) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (378463695205 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 28 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 378463695205) (e3 := -8) (by norm_num) (by omega)
    have t_c3 : (464723643760 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 3)) ^ 60 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 464723643760) (e3 := -4) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f12 : (150101351138 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ (5 * (33 / 38 : ℝ) - 2) ^ 60 := by
    have t_p0 : (234210526315 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 1 := by norm_num
    have t_p1 : (548545706367 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (300902391973 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (905422494950 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (819789894361 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (672055470896 : ℝ) * (10 : ℝ) ^ (0 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (272443794476 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 12 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p3 (m3 := 272443794476) (e3 := -7) (by norm_num) (by omega)
    have t_c2 : (223346669492 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 28 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 223346669492) (e3 := -1) (by norm_num) (by omega)
    have t_c3 : (150101351138 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 2)) ^ 60 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 150101351138) (e3 := 11) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f13 : (746278522830 : ℝ) * (10 : ℝ) ^ (3 : ℤ) ≤ (4 - (33 / 38 : ℝ)) ^ 30 := by
    have t_p0 : (313157894736 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (980678670354 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (961730654487 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (924925851779 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (855487831289 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (943148739480 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 943148739480) (e3 := -9) (by norm_num) (by omega)
    have t_c2 : (872342651217 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 872342651217) (e3 := -5) (by norm_num) (by omega)
    have t_c3 : (746278522830 : ℝ) * (10 : ℝ) ^ (3 : ℤ) ≤ ((4 - (33 / 38 : ℝ))) ^ 30 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 746278522830) (e3 := 3) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f14 : (105874816492 : ℝ) * (10 : ℝ) ^ (-25 : ℤ) ≤ (5 * (33 / 38 : ℝ) - 4) ^ 30 := by
    have t_p0 : (342105263157 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 1 := by norm_num
    have t_p1 : (117036011079 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (136974278892 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (187619530779 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (352010883297 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (160309232219 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 160309232219) (e3 := -14) (by norm_num) (by omega)
    have t_c2 : (300771429284 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 300771429284) (e3 := -18) (by norm_num) (by omega)
    have t_c3 : (105874816492 : ℝ) * (10 : ℝ) ^ (-25 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 4)) ^ 30 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 105874816492) (e3 := -25) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f15 : (525537523352 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ (5 * (33 / 38 : ℝ) - 1) ^ 30 := by
    have t_p0 : (334210526315 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (111696675899 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (124761474068 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (155654254116 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (242282468244 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (139354419336 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 139354419336) (e3 := -8) (by norm_num) (by omega)
    have t_c2 : (216911081995 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 216911081995) (e3 := -4) (by norm_num) (by omega)
    have t_c3 : (525537523352 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((5 * (33 / 38 : ℝ) - 1)) ^ 30 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 525537523352) (e3 := 4) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f16 : (384729877357 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ (5 - 3 * (33 / 38 : ℝ)) ^ 20 := by
    have t_p0 : (239473684210 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (573476454291 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (328875243626 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (108158925870 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (116983532453 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (384729877357 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 - 3 * (33 / 38 : ℝ))) ^ 20 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p4 (m3 := 384729877357) (e3 := -4) (by norm_num) (by omega)
    exact t_c1

private lemma phi6_33_38_f17 : (568415555056 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ (5 - 4 * (33 / 38 : ℝ)) ^ 15 := by
    have t_p0 : (152631578947 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (232963988918 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (542722201325 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (294547387811 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_c1 : (355576614663 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 355576614663) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (192979323049 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 192979323049) (e3 := -10) (by norm_num) (by omega)
    have t_c3 : (568415555056 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 4 * (33 / 38 : ℝ))) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 568415555056) (e3 := -9) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f18 : (506490528255 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ (5 - 2 * (33 / 38 : ℝ)) ^ 15 := by
    have t_p0 : (326315789473 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (106481994459 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (113384151439 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (128559657975 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_c1 : (347467560865 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 347467560865) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (393973145412 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 393973145412) (e3 := -8) (by norm_num) (by omega)
    have t_c3 : (506490528255 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 - 2 * (33 / 38 : ℝ))) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 506490528255) (e3 := -4) (by norm_num) (by omega)
    exact t_c3

private lemma phi6_33_38_f19 : (497389181340 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ (5 - (33 / 38 : ℝ)) ^ 6 := by
    have t_p0 : (413157894736 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - (33 / 38 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (170699445982 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - (33 / 38 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (291383008585 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - (33 / 38 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_c1 : (497389181340 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 - (33 / 38 : ℝ))) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 497389181340) (e3 := -8) (by norm_num) (by omega)
    exact t_c1

private lemma phi6_33_38_f20 : (132337196531 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ (6 * (33 / 38 : ℝ) - 1) ^ 5 := by
    have t_p0 : (421052631578 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 * (33 / 38 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (177285318558 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((6 * (33 / 38 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (314300841762 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((6 * (33 / 38 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_c1 : (132337196531 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((6 * (33 / 38 : ℝ) - 1)) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 132337196531) (e3 := -8) (by norm_num) (by omega)
    exact t_c1

private lemma phi6_33_38_f21 : (210526315789 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ (6 * (33 / 38 : ℝ) - 5) := by
    norm_num

private lemma phi6_33_38_lb :
    (438055161369 : ℝ) * (10 : ℝ) ^ (556 : ℝ) ≤
      (2 : ℝ) ^ 2653 * (3 : ℝ) ^ 241 * (5 : ℝ) ^ 13 * (1 - (33 / 38 : ℝ)) ^ 461 * (2 * (33 / 38 : ℝ) - 1) ^ 235 * (3 * (33 / 38 : ℝ) - 2) ^ 205 * (3 - 2 * (33 / 38 : ℝ)) ^ 150 * (4 * (33 / 38 : ℝ) - 3) ^ 150 * (2 - (33 / 38 : ℝ)) ^ 135 * (3 * (33 / 38 : ℝ) - 1) ^ 110 * (4 - 3 * (33 / 38 : ℝ)) ^ 100 * (4 * (33 / 38 : ℝ) - 1) ^ 75 * (33 / 38 : ℝ) ^ 63 * (3 - (33 / 38 : ℝ)) ^ 60 * (5 * (33 / 38 : ℝ) - 3) ^ 60 * (5 * (33 / 38 : ℝ) - 2) ^ 60 * (4 - (33 / 38 : ℝ)) ^ 30 * (5 * (33 / 38 : ℝ) - 4) ^ 30 * (5 * (33 / 38 : ℝ) - 1) ^ 30 * (5 - 3 * (33 / 38 : ℝ)) ^ 20 * (5 - 4 * (33 / 38 : ℝ)) ^ 15 * (5 - 2 * (33 / 38 : ℝ)) ^ 15 * (5 - (33 / 38 : ℝ)) ^ 6 * (6 * (33 / 38 : ℝ) - 1) ^ 5 * (6 * (33 / 38 : ℝ) - 5) := by
  have hc1 := mul_zpow_le (by norm_num) (by norm_num) phi6_33_38_p2 phi6_33_38_p3 (m3 := 415719966782) (e3 := 902) (by norm_num)
  have hc2 := mul_zpow_le (by norm_num) (by norm_num) hc1 phi6_33_38_p5 (m3 := 507470662575) (e3 := 911) (by norm_num)
  have hc3 := mul_zpow_le (by norm_num) (by norm_num) hc2 phi6_33_38_f0 (m3 := 447038469616) (e3 := 505) (by norm_num)
  have hc4 := mul_zpow_le (by norm_num) (by norm_num) hc3 phi6_33_38_f1 (m3 := 304324598699) (e3 := 474) (by norm_num)
  have hc5 := mul_zpow_le (by norm_num) (by norm_num) hc4 phi6_33_38_f2 (m3 := 605210055071) (e3 := 429) (by norm_num)
  have hc6 := mul_zpow_le (by norm_num) (by norm_num) hc5 phi6_33_38_f3 (m3 := 100127240704) (e3 := 445) (by norm_num)
  have hc7 := mul_zpow_le (by norm_num) (by norm_num) hc6 phi6_33_38_f4 (m3 := 210808695534) (e3 := 396) (by norm_num)
  have hc8 := mul_zpow_le (by norm_num) (by norm_num) hc7 phi6_33_38_f5 (m3 := 372687202638) (e3 := 403) (by norm_num)
  have hc9 := mul_zpow_le (by norm_num) (by norm_num) hc8 phi6_33_38_f6 (m3 := 151855561943) (e3 := 426) (by norm_num)
  have hc10 := mul_zpow_le (by norm_num) (by norm_num) hc9 phi6_33_38_f7 (m3 := 427226321123) (e3 := 440) (by norm_num)
  have hc11 := mul_zpow_le (by norm_num) (by norm_num) hc10 phi6_33_38_f8 (m3 := 135355926223) (e3 := 470) (by norm_num)
  have hc12 := mul_zpow_le (by norm_num) (by norm_num) hc11 phi6_33_38_f9 (m3 := 186848192246) (e3 := 466) (by norm_num)
  have hc13 := mul_zpow_le (by norm_num) (by norm_num) hc12 phi6_33_38_f10 (m3 := 985313052553) (e3 := 485) (by norm_num)
  have hc14 := mul_zpow_le (by norm_num) (by norm_num) hc13 phi6_33_38_f11 (m3 := 457898272026) (e3 := 493) (by norm_num)
  have hc15 := mul_zpow_le (by norm_num) (by norm_num) hc14 phi6_33_38_f12 (m3 := 687311493148) (e3 := 515) (by norm_num)
  have hc16 := mul_zpow_le (by norm_num) (by norm_num) hc15 phi6_33_38_f13 (m3 := 512925805830) (e3 := 530) (by norm_num)
  have hc17 := mul_zpow_le (by norm_num) (by norm_num) hc16 phi6_33_38_f14 (m3 := 543059255662) (e3 := 516) (by norm_num)
  have hc18 := mul_zpow_le (by norm_num) (by norm_num) hc17 phi6_33_38_f15 (m3 := 285398016253) (e3 := 532) (by norm_num)
  have hc19 := mul_zpow_le (by norm_num) (by norm_num) hc18 phi6_33_38_f16 (m3 := 109801143790) (e3 := 540) (by norm_num)
  have hc20 := mul_zpow_le (by norm_num) (by norm_num) hc19 phi6_33_38_f17 (m3 := 624126780931) (e3 := 542) (by norm_num)
  have hc21 := mul_zpow_le (by norm_num) (by norm_num) hc20 phi6_33_38_f18 (m3 := 316114302971) (e3 := 550) (by norm_num)
  have hc22 := mul_zpow_le (by norm_num) (by norm_num) hc21 phi6_33_38_f19 (m3 := 157231834364) (e3 := 554) (by norm_num)
  have hc23 := mul_zpow_le (by norm_num) (by norm_num) hc22 phi6_33_38_f20 (m3 := 208076201651) (e3 := 557) (by norm_num)
  have hc24 := mul_zpow_le (by norm_num) (by norm_num) hc23 phi6_33_38_f21 (m3 := 438055161369) (e3 := 556) (by norm_num)
  rw [← Real.rpow_intCast] at hc24
  simpa using hc24


private lemma phi7_23_26_p2 : (108979074255 : ℝ) * (10 : ℝ) ^ (3244 : ℤ) ≤ (2 : ℝ) ^ 10813 := by
    have t_p0 : (200000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (400000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (160000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (256000000000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((2 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (655360000000 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((2 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (429496729600 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((2 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (184467440737 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ ((2 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (340282366920 : ℝ) * (10 : ℝ) ^ (27 : ℤ) ≤ ((2 : ℝ)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (115792089236 : ℝ) * (10 : ℝ) ^ (66 : ℤ) ≤ ((2 : ℝ)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (134078079296 : ℝ) * (10 : ℝ) ^ (143 : ℤ) ≤ ((2 : ℝ)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_p10 : (179769313477 : ℝ) * (10 : ℝ) ^ (297 : ℤ) ≤ ((2 : ℝ)) ^ 1024 :=
      pow_zpow_sq_step (by norm_num) t_p9 (by norm_num) (by omega)
    have t_p11 : (323170060679 : ℝ) * (10 : ℝ) ^ (605 : ℤ) ≤ ((2 : ℝ)) ^ 2048 :=
      pow_zpow_sq_step (by norm_num) t_p10 (by norm_num) (by omega)
    have t_p12 : (104438888119 : ℝ) * (10 : ℝ) ^ (1222 : ℤ) ≤ ((2 : ℝ)) ^ 4096 :=
      pow_zpow_sq_step (by norm_num) t_p11 (by norm_num) (by omega)
    have t_p13 : (109074813515 : ℝ) * (10 : ℝ) ^ (2455 : ℤ) ≤ ((2 : ℝ)) ^ 8192 :=
      pow_zpow_sq_step (by norm_num) t_p12 (by norm_num) (by omega)
    have t_c1 : (320000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 : ℝ)) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 320000000000) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (819200000000 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((2 : ℝ)) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 819200000000) (e3 := -8) (by norm_num) (by omega)
    have t_c3 : (536870912000 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((2 : ℝ)) ^ 29 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 536870912000) (e3 := -3) (by norm_num) (by omega)
    have t_c4 : (230584300921 : ℝ) * (10 : ℝ) ^ (7 : ℤ) ≤ ((2 : ℝ)) ^ 61 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 230584300921) (e3 := 7) (by norm_num) (by omega)
    have t_c5 : (309163001832 : ℝ) * (10 : ℝ) ^ (161 : ℤ) ≤ ((2 : ℝ)) ^ 573 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 309163001832) (e3 := 161) (by norm_num) (by omega)
    have t_c6 : (999122260617 : ℝ) * (10 : ℝ) ^ (777 : ℤ) ≤ ((2 : ℝ)) ^ 2621 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c5 t_p11 (m3 := 999122260617) (e3 := 777) (by norm_num) (by omega)
    have t_c7 : (108979074255 : ℝ) * (10 : ℝ) ^ (3244 : ℤ) ≤ ((2 : ℝ)) ^ 10813 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c6 t_p13 (m3 := 108979074255) (e3 := 3244) (by norm_num) (by omega)
    exact t_c7

private lemma phi7_23_26_p3 : (757854284172 : ℝ) * (10 : ℝ) ^ (439 : ℤ) ≤ (3 : ℝ) ^ 945 := by
    have t_p0 : (300000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (900000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (810000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (656100000000 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (430467210000 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((3 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (185302018885 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((3 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (343368382028 : ℝ) * (10 : ℝ) ^ (19 : ℤ) ≤ ((3 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (117901845776 : ℝ) * (10 : ℝ) ^ (50 : ℤ) ≤ ((3 : ℝ)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (139008452373 : ℝ) * (10 : ℝ) ^ (111 : ℤ) ≤ ((3 : ℝ)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (193233498311 : ℝ) * (10 : ℝ) ^ (233 : ℤ) ≤ ((3 : ℝ)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_c1 : (129140163000 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((3 : ℝ)) ^ 17 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p4 (m3 := 129140163000) (e3 := -3) (by norm_num) (by omega)
    have t_c2 : (239299329230 : ℝ) * (10 : ℝ) ^ (12 : ℤ) ≤ ((3 : ℝ)) ^ 49 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 239299329230) (e3 := 12) (by norm_num) (by omega)
    have t_c3 : (282138326091 : ℝ) * (10 : ℝ) ^ (73 : ℤ) ≤ ((3 : ℝ)) ^ 177 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 282138326091) (e3 := 73) (by norm_num) (by omega)
    have t_c4 : (392196120650 : ℝ) * (10 : ℝ) ^ (195 : ℤ) ≤ ((3 : ℝ)) ^ 433 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p8 (m3 := 392196120650) (e3 := 195) (by norm_num) (by omega)
    have t_c5 : (757854284172 : ℝ) * (10 : ℝ) ^ (439 : ℤ) ≤ ((3 : ℝ)) ^ 945 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 757854284172) (e3 := 439) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_p5 : (875811540183 : ℝ) * (10 : ℝ) ^ (95 : ℤ) ≤ (5 : ℝ) ^ 153 := by
    have t_p0 : (500000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (250000000000 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (625000000000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (390625000000 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (152587890625 : ℝ) * (10 : ℝ) ^ (0 : ℤ) ≤ ((5 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (232830643653 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ ((5 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (542101086238 : ℝ) * (10 : ℝ) ^ (33 : ℤ) ≤ ((5 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (293873587700 : ℝ) * (10 : ℝ) ^ (78 : ℤ) ≤ ((5 : ℝ)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (195312500000 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((5 : ℝ)) ^ 9 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p3 (m3 := 195312500000) (e3 := -5) (by norm_num) (by omega)
    have t_c2 : (298023223876 : ℝ) * (10 : ℝ) ^ (6 : ℤ) ≤ ((5 : ℝ)) ^ 25 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 298023223876) (e3 := 6) (by norm_num) (by omega)
    have t_c3 : (875811540183 : ℝ) * (10 : ℝ) ^ (95 : ℤ) ≤ ((5 : ℝ)) ^ 153 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 875811540183) (e3 := 95) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_p7 : (700000000000 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ (7 : ℝ) := by
    norm_num

private lemma phi7_23_26_f0 : (383407027450 : ℝ) * (10 : ℝ) ^ (-1620 : ℤ) ≤ (1 - (23 / 26 : ℝ)) ^ 1715 := by
    have t_p0 : (115384615384 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (133136094673 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (177252197047 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (314183413579 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (987112173681 : ℝ) * (10 : ℝ) ^ (-27 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (974390443429 : ℝ) * (10 : ℝ) ^ (-42 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (949436736245 : ℝ) * (10 : ℝ) ^ (-72 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (901430116131 : ℝ) * (10 : ℝ) ^ (-132 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (812576254267 : ℝ) * (10 : ℝ) ^ (-252 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (660280168998 : ℝ) * (10 : ℝ) ^ (-492 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_p10 : (435969901572 : ℝ) * (10 : ℝ) ^ (-972 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 1024 :=
      pow_zpow_sq_step (by norm_num) t_p9 (by norm_num) (by omega)
    have t_c1 : (153618570775 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 153618570775) (e3 := -14) (by norm_num) (by omega)
    have t_c2 : (151638761315 : ℝ) * (10 : ℝ) ^ (-29 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 19 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 151638761315) (e3 := -29) (by norm_num) (by omega)
    have t_c3 : (147755359878 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 51 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 147755359878) (e3 := -59) (by norm_num) (by omega)
    have t_c4 : (133191131213 : ℝ) * (10 : ℝ) ^ (-179 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 179 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 133191131213) (e3 := -179) (by norm_num) (by omega)
    have t_c5 : (879434626263 : ℝ) * (10 : ℝ) ^ (-660 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 691 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 879434626263) (e3 := -660) (by norm_num) (by omega)
    have t_c6 : (383407027450 : ℝ) * (10 : ℝ) ^ (-1620 : ℤ) ≤ ((1 - (23 / 26 : ℝ))) ^ 1715 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c5 t_p10 (m3 := 383407027450) (e3 := -1620) (by norm_num) (by omega)
    exact t_c6

private lemma phi7_23_26_f1 : (742691279263 : ℝ) * (10 : ℝ) ^ (-102 : ℤ) ≤ (2 * (23 / 26 : ℝ) - 1) ^ 791 := by
    have t_p0 : (769230769230 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (591715976330 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (350127796644 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (122589473982 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (150281791311 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (225846167996 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (510064915984 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (260166218517 : ℝ) * (10 : ℝ) ^ (-26 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (676864612574 : ℝ) * (10 : ℝ) ^ (-41 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (458145703754 : ℝ) * (10 : ℝ) ^ (-70 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_c1 : (455166135638 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 455166135638) (e3 := -12) (by norm_num) (by omega)
    have t_c2 : (159366316177 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 159366316177) (e3 := -12) (by norm_num) (by omega)
    have t_c3 : (239498554697 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 23 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 239498554697) (e3 := -14) (by norm_num) (by omega)
    have t_c4 : (162108096437 : ℝ) * (10 : ℝ) ^ (-43 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 279 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p8 (m3 := 162108096437) (e3 := -43) (by norm_num) (by omega)
    have t_c5 : (742691279263 : ℝ) * (10 : ℝ) ^ (-102 : ℤ) ≤ ((2 * (23 / 26 : ℝ) - 1)) ^ 791 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 742691279263) (e3 := -102) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f2 : (643104271779 : ℝ) * (10 : ℝ) ^ (-200 : ℤ) ≤ (4 * (23 / 26 : ℝ) - 3) ^ 700 := by
    have t_p0 : (538461538461 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 1 := by norm_num
    have t_p1 : (289940828401 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (840656839738 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (706703922198 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (499430433650 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (249430758055 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (622157030638 : ℝ) * (10 : ℝ) ^ (-29 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (387079370772 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (149830439277 : ℝ) * (10 : ℝ) ^ (-80 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (224491605339 : ℝ) * (10 : ℝ) ^ (-149 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_c1 : (594095485865 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 12 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p3 (m3 := 594095485865) (e3 := -15) (by norm_num) (by omega)
    have t_c2 : (296709366135 : ℝ) * (10 : ℝ) ^ (-19 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 28 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 296709366135) (e3 := -19) (by norm_num) (by omega)
    have t_c3 : (740084421170 : ℝ) * (10 : ℝ) ^ (-28 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 60 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 740084421170) (e3 := -28) (by norm_num) (by omega)
    have t_c4 : (286471412064 : ℝ) * (10 : ℝ) ^ (-62 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 188 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 286471412064) (e3 := -62) (by norm_num) (by omega)
    have t_c5 : (643104271779 : ℝ) * (10 : ℝ) ^ (-200 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 3)) ^ 700 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 643104271779) (e3 := -200) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f3 : (561838176937 : ℝ) * (10 : ℝ) ^ (-128 : ℤ) ≤ (3 * (23 / 26 : ℝ) - 2) ^ 630 := by
    have t_p0 : (653846153846 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 1 := by norm_num
    have t_p1 : (427514792899 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (182768898147 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (334044701298 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (111585862465 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (124514047020 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (155037479052 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (240366199107 : ℝ) * (10 : ℝ) ^ (-35 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (577759096731 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (333805573855 : ℝ) * (10 : ℝ) ^ (-106 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_c1 : (781364076396 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 781364076396) (e3 := -13) (by norm_num) (by omega)
    have t_c2 : (871891843638 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 22 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 871891843638) (e3 := -16) (by norm_num) (by omega)
    have t_c3 : (108562782015 : ℝ) * (10 : ℝ) ^ (-21 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 54 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p5 (m3 := 108562782015) (e3 := -21) (by norm_num) (by omega)
    have t_c4 : (168313000424 : ℝ) * (10 : ℝ) ^ (-33 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 118 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p6 (m3 := 168313000424) (e3 := -33) (by norm_num) (by omega)
    have t_c5 : (561838176937 : ℝ) * (10 : ℝ) ^ (-128 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 2)) ^ 630 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p9 (m3 := 561838176937) (e3 := -128) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f4 : (595272195827 : ℝ) * (10 : ℝ) ^ (56 : ℤ) ≤ (4 - 3 * (23 / 26 : ℝ)) ^ 525 := by
    have t_p0 : (134615384615 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (181213017750 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (328381578020 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (107834460782 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (116282709321 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (135216684870 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (182835518672 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (334288268880 : ℝ) * (10 : ℝ) ^ (5 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (111748646710 : ℝ) * (10 : ℝ) ^ (22 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_p9 : (124877600415 : ℝ) * (10 : ℝ) ^ (55 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 512 :=
      pow_zpow_sq_step (by norm_num) t_p8 (by norm_num) (by omega)
    have t_c1 : (442052124256 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 442052124256) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (476684524566 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 13 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 476684524566) (e3 := -10) (by norm_num) (by omega)
    have t_c3 : (595272195827 : ℝ) * (10 : ℝ) ^ (56 : ℤ) ≤ ((4 - 3 * (23 / 26 : ℝ))) ^ 525 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p9 (m3 := 595272195827) (e3 := 56) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f5 : (107242469706 : ℝ) * (10 : ℝ) ^ (30 : ℤ) ≤ (3 - 2 * (23 / 26 : ℝ)) ^ 455 := by
    have t_p0 : (123076923076 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (151479289938 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (229459752801 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (526517781554 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (277220974292 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (768514685874 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (590614822404 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (348825868443 : ℝ) * (10 : ℝ) ^ (0 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (121679486495 : ℝ) * (10 : ℝ) ^ (12 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (186436049153 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 186436049153) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (427795697518 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 427795697518) (e3 := -11) (by norm_num) (by omega)
    have t_c3 : (252662479914 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 71 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 252662479914) (e3 := -5) (by norm_num) (by omega)
    have t_c4 : (881352089789 : ℝ) * (10 : ℝ) ^ (6 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 199 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 881352089789) (e3 := 6) (by norm_num) (by omega)
    have t_c5 : (107242469706 : ℝ) * (10 : ℝ) ^ (30 : ℤ) ≤ ((3 - 2 * (23 / 26 : ℝ))) ^ 455 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 107242469706) (e3 := 30) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f6 : (378630605150 : ℝ) * (10 : ℝ) ^ (10 : ℤ) ≤ (2 - (23 / 26 : ℝ)) ^ 455 := by
    have t_p0 : (111538461538 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (124408284022 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (154774211332 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (239550564934 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (573844731601 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (329297775986 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (108437025269 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (117585884491 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (138264402315 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (138763086023 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 138763086023) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (214769472012 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 214769472012) (e3 := -11) (by norm_num) (by omega)
    have t_c3 : (232889626635 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 71 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 232889626635) (e3 := -8) (by norm_num) (by omega)
    have t_c4 : (273845327366 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 199 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p7 (m3 := 273845327366) (e3 := -2) (by norm_num) (by omega)
    have t_c5 : (378630605150 : ℝ) * (10 : ℝ) ^ (10 : ℤ) ≤ ((2 - (23 / 26 : ℝ))) ^ 455 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 378630605150) (e3 := 10) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f7 : (226943610152 : ℝ) * (10 : ℝ) ^ (53 : ℤ) ≤ (5 * (23 / 26 : ℝ) - 3) ^ 420 := by
    have t_p0 : (142307692307 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 1 := by norm_num
    have t_p1 : (202514792897 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (410122413421 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (168200393990 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (282913725383 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (800401760100 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (640642977571 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (410423424711 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (168447387551 : ℝ) * (10 : ℝ) ^ (28 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (328262701558 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 36 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p5 (m3 := 328262701558) (e3 := -6) (by norm_num) (by omega)
    have t_c2 : (134726702178 : ℝ) * (10 : ℝ) ^ (14 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 164 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p7 (m3 := 134726702178) (e3 := 14) (by norm_num) (by omega)
    have t_c3 : (226943610152 : ℝ) * (10 : ℝ) ^ (53 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 3)) ^ 420 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p8 (m3 := 226943610152) (e3 := 53) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f8 : (669821211106 : ℝ) * (10 : ℝ) ^ (57 : ℤ) ≤ (3 * (23 / 26 : ℝ) - 1) ^ 315 := by
    have t_p0 : (165384615384 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (273520710057 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (748135788300 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (559707157735 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (313272102419 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (981394101540 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (963134382537 : ℝ) * (10 : ℝ) ^ (2 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (927627838824 : ℝ) * (10 : ℝ) ^ (16 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (860493407361 : ℝ) * (10 : ℝ) ^ (44 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (452361174323 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 452361174323) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (253189787149 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 11 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 253189787149) (e3 := -9) (by norm_num) (by omega)
    have t_c3 : (793172969311 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 27 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 793172969311) (e3 := -6) (by norm_num) (by omega)
    have t_c4 : (778415273582 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 59 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 778415273582) (e3 := 1) (by norm_num) (by omega)
    have t_c5 : (669821211106 : ℝ) * (10 : ℝ) ^ (57 : ℤ) ≤ ((3 * (23 / 26 : ℝ) - 1)) ^ 315 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 669821211106) (e3 := 57) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f9 : (209938076262 : ℝ) * (10 : ℝ) ^ (-129 : ℤ) ≤ (5 * (23 / 26 : ℝ) - 4) ^ 315 := by
    have t_p0 : (423076923076 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 1 := by norm_num
    have t_p1 : (178994082839 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (320388816913 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (102648994002 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (105368159696 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (111024490777 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (123264375522 : ℝ) * (10 : ℝ) ^ (-35 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (151941062728 : ℝ) * (10 : ℝ) ^ (-59 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (230860865429 : ℝ) * (10 : ℝ) ^ (-107 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (757282658163 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 757282658163) (e3 := -13) (by norm_num) (by omega)
    have t_c2 : (777343030355 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 11 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 777343030355) (e3 := -16) (by norm_num) (by omega)
    have t_c3 : (819072045610 : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 27 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 819072045610) (e3 := -22) (by norm_num) (by omega)
    have t_c4 : (909370567735 : ℝ) * (10 : ℝ) ^ (-34 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 59 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 909370567735) (e3 := -34) (by norm_num) (by omega)
    have t_c5 : (209938076262 : ℝ) * (10 : ℝ) ^ (-129 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 4)) ^ 315 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 209938076262) (e3 := -129) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f10 : (119033297988 : ℝ) * (10 : ℝ) ^ (110 : ℤ) ≤ (5 * (23 / 26 : ℝ) - 2) ^ 315 := by
    have t_p0 : (242307692307 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 1 := by norm_num
    have t_p1 : (587130177511 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (344721845344 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (118833150657 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (141213176950 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (199411613443 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (397649915759 : ℝ) * (10 : ℝ) ^ (13 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (158125455503 : ℝ) * (10 : ℝ) ^ (38 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_p8 : (250036596780 : ℝ) * (10 : ℝ) ^ (87 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 256 :=
      pow_zpow_sq_step (by norm_num) t_p7 (by norm_num) (by omega)
    have t_c1 : (142266158396 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 142266158396) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (169059358340 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 11 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 169059358340) (e3 := -7) (by norm_num) (by omega)
    have t_c3 : (238734090843 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 27 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 238734090843) (e3 := -1) (by norm_num) (by omega)
    have t_c4 : (476063502388 : ℝ) * (10 : ℝ) ^ (11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 59 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 476063502388) (e3 := 11) (by norm_num) (by omega)
    have t_c5 : (119033297988 : ℝ) * (10 : ℝ) ^ (110 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 2)) ^ 315 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p8 (m3 := 119033297988) (e3 := 110) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f11 : (407523084756 : ℝ) * (10 : ℝ) ^ (23 : ℤ) ≤ (5 - 4 * (23 / 26 : ℝ)) ^ 210 := by
    have t_p0 : (146153846153 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (213609467453 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (456290045855 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (208200605946 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (433474923162 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (187900509010 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (353066012862 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (124655609438 : ℝ) * (10 : ℝ) ^ (10 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (925943474908 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 18 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p4 (m3 := 925943474908) (e3 := -9) (by norm_num) (by omega)
    have t_c2 : (326919170821 : ℝ) * (10 : ℝ) ^ (2 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 82 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p6 (m3 := 326919170821) (e3 := 2) (by norm_num) (by omega)
    have t_c3 : (407523084756 : ℝ) * (10 : ℝ) ^ (23 : ℤ) ≤ ((5 - 4 * (23 / 26 : ℝ))) ^ 210 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 407523084756) (e3 := 23) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f12 : (595473279271 : ℝ) * (10 : ℝ) ^ (66 : ℤ) ≤ (5 - 3 * (23 / 26 : ℝ)) ^ 210 := by
    have t_p0 : (234615384615 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (550443786980 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (302988362624 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (918019478855 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (842759763557 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (710244019070 : ℝ) * (10 : ℝ) ^ (0 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (504446566624 : ℝ) * (10 : ℝ) ^ (12 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (254466338578 : ℝ) * (10 : ℝ) ^ (36 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (463891875766 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 18 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p4 (m3 := 463891875766) (e3 := -5) (by norm_num) (by omega)
    have t_c2 : (234008664014 : ℝ) * (10 : ℝ) ^ (19 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 82 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p6 (m3 := 234008664014) (e3 := 19) (by norm_num) (by omega)
    have t_c3 : (595473279271 : ℝ) * (10 : ℝ) ^ (66 : ℤ) ≤ ((5 - 3 * (23 / 26 : ℝ))) ^ 210 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 595473279271) (e3 := 66) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f13 : (911640036378 : ℝ) * (10 : ℝ) ^ (73 : ℤ) ≤ (4 * (23 / 26 : ℝ) - 1) ^ 210 := by
    have t_p0 : (253846153846 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (644378698224 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (415223906724 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (172410892715 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (297255159267 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (883606297108 : ℝ) * (10 : ℝ) ^ (1 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (780760088288 : ℝ) * (10 : ℝ) ^ (14 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (609586315463 : ℝ) * (10 : ℝ) ^ (40 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (191544892568 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 18 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p4 (m3 := 191544892568) (e3 := -4) (by norm_num) (by omega)
    have t_c2 : (149550607232 : ℝ) * (10 : ℝ) ^ (22 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 82 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p6 (m3 := 149550607232) (e3 := 22) (by norm_num) (by omega)
    have t_c3 : (911640036378 : ℝ) * (10 : ℝ) ^ (73 : ℤ) ≤ ((4 * (23 / 26 : ℝ) - 1)) ^ 210 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p7 (m3 := 911640036378) (e3 := 73) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f14 : (244165323363 : ℝ) * (10 : ℝ) ^ (41 : ℤ) ≤ (3 - (23 / 26 : ℝ)) ^ 161 := by
    have t_p0 : (211538461538 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (447485207098 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (200243010571 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (400972632825 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (160779052274 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (258499036501 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (668217518719 : ℝ) * (10 : ℝ) ^ (9 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_p7 : (446514652322 : ℝ) * (10 : ℝ) ^ (30 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 128 :=
      pow_zpow_sq_step (by norm_num) t_p6 (by norm_num) (by omega)
    have t_c1 : (546824884904 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 33 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p5 (m3 := 546824884904) (e3 := -1) (by norm_num) (by omega)
    have t_c2 : (244165323363 : ℝ) * (10 : ℝ) ^ (41 : ℤ) ≤ ((3 - (23 / 26 : ℝ))) ^ 161 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p7 (m3 := 244165323363) (e3 := 41) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f15 : (172909948669 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ≤ (23 / 26 : ℝ) ^ 127 := by
    have t_p0 : (884615384615 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 1 := by norm_num
    have t_p1 : (782544378697 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (612375704630 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (375004003621 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (140628002731 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (197762351521 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (391099476791 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (692250796539 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 692250796539) (e3 := -12) (by norm_num) (by omega)
    have t_c2 : (423917569311 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 423917569311) (e3 := -12) (by norm_num) (by omega)
    have t_c3 : (158970785696 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 158970785696) (e3 := -12) (by norm_num) (by omega)
    have t_c4 : (223557440850 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 31 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p4 (m3 := 223557440850) (e3 := -13) (by norm_num) (by omega)
    have t_c5 : (442112452025 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 63 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p5 (m3 := 442112452025) (e3 := -15) (by norm_num) (by omega)
    have t_c6 : (172909948669 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ≤ ((23 / 26 : ℝ)) ^ 127 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c5 t_p6 (m3 := 172909948669) (e3 := -18) (by norm_num) (by omega)
    exact t_c6

private lemma phi7_23_26_f16 : (148781248636 : ℝ) * (10 : ℝ) ^ (53 : ℤ) ≤ (5 - 2 * (23 / 26 : ℝ)) ^ 126 := by
    have t_p0 : (323076923076 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (104378698224 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (108949126429 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (118699121496 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (140894814439 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (198513487358 : ℝ) * (10 : ℝ) ^ (5 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (394076046630 : ℝ) * (10 : ℝ) ^ (21 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (113719679893 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 113719679893) (e3 := -8) (by norm_num) (by omega)
    have t_c2 : (134984261001 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 134984261001) (e3 := -4) (by norm_num) (by omega)
    have t_c3 : (190185824059 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 30 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 190185824059) (e3 := 4) (by norm_num) (by omega)
    have t_c4 : (377544511800 : ℝ) * (10 : ℝ) ^ (20 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 62 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 377544511800) (e3 := 20) (by norm_num) (by omega)
    have t_c5 : (148781248636 : ℝ) * (10 : ℝ) ^ (53 : ℤ) ≤ ((5 - 2 * (23 / 26 : ℝ))) ^ 126 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p6 (m3 := 148781248636) (e3 := 53) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f17 : (217019616942 : ℝ) * (10 : ℝ) ^ (56 : ℤ) ≤ (5 * (23 / 26 : ℝ) - 1) ^ 126 := by
    have t_p0 : (342307692307 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (117174556212 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (137298766234 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (188509512093 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (355358361495 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (126279565084 : ℝ) * (10 : ℝ) ^ (6 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (159465285578 : ℝ) * (10 : ℝ) ^ (23 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (160879220019 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 160879220019) (e3 := -8) (by norm_num) (by omega)
    have t_c2 : (303272632716 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 14 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p3 (m3 := 303272632716) (e3 := -4) (by norm_num) (by omega)
    have t_c3 : (107770465848 : ℝ) * (10 : ℝ) ^ (5 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 30 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p4 (m3 := 107770465848) (e3 := 5) (by norm_num) (by omega)
    have t_c4 : (136092075561 : ℝ) * (10 : ℝ) ^ (22 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 62 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c3 t_p5 (m3 := 136092075561) (e3 := 22) (by norm_num) (by omega)
    have t_c5 : (217019616942 : ℝ) * (10 : ℝ) ^ (56 : ℤ) ≤ ((5 * (23 / 26 : ℝ) - 1)) ^ 126 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c4 t_p6 (m3 := 217019616942) (e3 := 56) (by norm_num) (by omega)
    exact t_c5

private lemma phi7_23_26_f18 : (658757306602 : ℝ) * (10 : ℝ) ^ (40 : ℤ) ≤ (4 - (23 / 26 : ℝ)) ^ 105 := by
    have t_p0 : (311538461538 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (970562130174 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (941990848527 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (887346758708 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (787384270189 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (619973988941 : ℝ) * (10 : ℝ) ^ (4 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_p6 : (384367746963 : ℝ) * (10 : ℝ) ^ (20 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 64 :=
      pow_zpow_sq_step (by norm_num) t_p5 (by norm_num) (by omega)
    have t_c1 : (276442644058 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 9 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p3 (m3 := 276442644058) (e3 := -7) (by norm_num) (by omega)
    have t_c2 : (171387248750 : ℝ) * (10 : ℝ) ^ (9 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 41 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 171387248750) (e3 := 9) (by norm_num) (by omega)
    have t_c3 : (658757306602 : ℝ) * (10 : ℝ) ^ (40 : ℤ) ≤ ((4 - (23 / 26 : ℝ))) ^ 105 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p6 (m3 := 658757306602) (e3 := 40) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f19 : (638613430713 : ℝ) * (10 : ℝ) ^ (14 : ℤ) ≤ (5 - (23 / 26 : ℝ)) ^ 42 := by
    have t_p0 : (411538461538 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (169363905325 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (286841324269 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (822779453083 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (676966028415 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (458283003627 : ℝ) * (10 : ℝ) ^ (8 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (139349141395 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 10 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p3 (m3 := 139349141395) (e3 := -5) (by norm_num) (by omega)
    have t_c2 : (638613430713 : ℝ) * (10 : ℝ) ^ (14 : ℤ) ≤ ((5 - (23 / 26 : ℝ))) ^ 42 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 638613430713) (e3 := 14) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f20 : (316882925494 : ℝ) * (10 : ℝ) ^ (-33 : ℤ) ≤ (6 * (23 / 26 : ℝ) - 5) ^ 42 := by
    have t_p0 : (307692307692 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 1 := by norm_num
    have t_p1 : (946745562128 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (896327159409 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (803402376694 : ℝ) * (10 : ℝ) ^ (-16 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (645455378877 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (416612646121 : ℝ) * (10 : ℝ) ^ (-28 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (760617634738 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 10 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p3 (m3 := 760617634738) (e3 := -17) (by norm_num) (by omega)
    have t_c2 : (316882925494 : ℝ) * (10 : ℝ) ^ (-33 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 5)) ^ 42 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 316882925494) (e3 := -33) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f21 : (434786786754 : ℝ) * (10 : ℝ) ^ (15 : ℤ) ≤ (6 * (23 / 26 : ℝ) - 1) ^ 42 := by
    have t_p0 : (430769230769 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (185562130177 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (344333041558 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (118565243508 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (140577169681 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_p5 : (197619406355 : ℝ) * (10 : ℝ) ^ (9 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 32 :=
      pow_zpow_sq_step (by norm_num) t_p4 (by norm_num) (by omega)
    have t_c1 : (220012191502 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 10 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p3 (m3 := 220012191502) (e3 := -5) (by norm_num) (by omega)
    have t_c2 : (434786786754 : ℝ) * (10 : ℝ) ^ (15 : ℤ) ≤ ((6 * (23 / 26 : ℝ) - 1)) ^ 42 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p5 (m3 := 434786786754) (e3 := 15) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f22 : (142567549117 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ (6 - 5 * (23 / 26 : ℝ)) ^ 21 := by
    have t_p0 : (157692307692 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (248668639052 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (618360920479 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (382370227975 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (146206991241 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (975107605368 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 5 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p2 (m3 := 975107605368) (e3 := -11) (by norm_num) (by omega)
    have t_c2 : (142567549117 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((6 - 5 * (23 / 26 : ℝ))) ^ 21 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p4 (m3 := 142567549117) (e3 := -7) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f23 : (120807775659 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 3) ^ 20 := by
    have t_p0 : (319230769230 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 1 := by norm_num
    have t_p1 : (101908284023 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (103852983525 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (107854421870 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_p4 : (116325763169 : ℝ) * (10 : ℝ) ^ (-3 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 16 :=
      pow_zpow_sq_step (by norm_num) t_p3 (by norm_num) (by omega)
    have t_c1 : (120807775659 : ℝ) * (10 : ℝ) ^ (-1 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 3)) ^ 20 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p2 t_p4 (m3 := 120807775659) (e3 := -1) (by norm_num) (by omega)
    exact t_c1

private lemma phi7_23_26_f24 : (129874119284 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 4) ^ 15 := by
    have t_p0 : (219230769230 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 1 := by norm_num
    have t_p1 : (480621301771 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (230996835716 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (533595381108 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_c1 : (105366977695 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 105366977695) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (243394384365 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 243394384365) (e3 := -9) (by norm_num) (by omega)
    have t_c3 : (129874119284 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 4)) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 129874119284) (e3 := -6) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f25 : (217168708959 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 2) ^ 15 := by
    have t_p0 : (419230769230 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 1 := by norm_num
    have t_p1 : (175754437869 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (308896224306 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_p3 : (954168773905 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 8 :=
      pow_zpow_sq_step (by norm_num) t_p2 (by norm_num) (by omega)
    have t_c1 : (736816681834 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 736816681834) (e3 := -10) (by norm_num) (by omega)
    have t_c2 : (227599891024 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 227599891024) (e3 := -7) (by norm_num) (by omega)
    have t_c3 : (217168708959 : ℝ) * (10 : ℝ) ^ (-2 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 2)) ^ 15 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c2 t_p3 (m3 := 217168708959) (e3 := -2) (by norm_num) (by omega)
    exact t_c3

private lemma phi7_23_26_f26 : (916532882879 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ (6 - (23 / 26 : ℝ)) ^ 7 := by
    have t_p0 : (511538461538 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((6 - (23 / 26 : ℝ))) ^ 1 := by norm_num
    have t_p1 : (261671597632 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((6 - (23 / 26 : ℝ))) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (684720250072 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((6 - (23 / 26 : ℝ))) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_c1 : (133855086480 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((6 - (23 / 26 : ℝ))) ^ 3 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p0 t_p1 (m3 := 133855086480) (e3 := -9) (by norm_num) (by omega)
    have t_c2 : (916532882879 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((6 - (23 / 26 : ℝ))) ^ 7 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_c1 t_p2 (m3 := 916532882879) (e3 := -7) (by norm_num) (by omega)
    exact t_c2

private lemma phi7_23_26_f27 : (287296327963 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 5) ^ 6 := by
    have t_p0 : (119230769230 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 5)) ^ 1 := by norm_num
    have t_p1 : (142159763311 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 5)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (202093983046 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 5)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_c1 : (287296327963 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 5)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 287296327963) (e3 := -11) (by norm_num) (by omega)
    exact t_c1

private lemma phi7_23_26_f28 : (195957785611 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 1) ^ 6 := by
    have t_p0 : (519230769230 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 1)) ^ 1 := by norm_num
    have t_p1 : (269600591715 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 1)) ^ 2 :=
      pow_zpow_sq_step (by norm_num) t_p0 (by norm_num) (by omega)
    have t_p2 : (726844790530 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 1)) ^ 4 :=
      pow_zpow_sq_step (by norm_num) t_p1 (by norm_num) (by omega)
    have t_c1 : (195957785611 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ ((7 * (23 / 26 : ℝ) - 1)) ^ 6 :=
      mul_zpow_pow_step (by norm_num) (by norm_num) t_p1 t_p2 (m3 := 195957785611) (e3 := -7) (by norm_num) (by omega)
    exact t_c1

private lemma phi7_23_26_f29 : (192307692307 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ (7 * (23 / 26 : ℝ) - 6) := by
    norm_num

private lemma phi7_23_26_lb :
    (403026562496 : ℝ) * (10 : ℝ) ^ (2561 : ℝ) ≤
      (2 : ℝ) ^ 10813 * (3 : ℝ) ^ 945 * (5 : ℝ) ^ 153 * (7 : ℝ) * (1 - (23 / 26 : ℝ)) ^ 1715 * (2 * (23 / 26 : ℝ) - 1) ^ 791 * (4 * (23 / 26 : ℝ) - 3) ^ 700 * (3 * (23 / 26 : ℝ) - 2) ^ 630 * (4 - 3 * (23 / 26 : ℝ)) ^ 525 * (3 - 2 * (23 / 26 : ℝ)) ^ 455 * (2 - (23 / 26 : ℝ)) ^ 455 * (5 * (23 / 26 : ℝ) - 3) ^ 420 * (3 * (23 / 26 : ℝ) - 1) ^ 315 * (5 * (23 / 26 : ℝ) - 4) ^ 315 * (5 * (23 / 26 : ℝ) - 2) ^ 315 * (5 - 4 * (23 / 26 : ℝ)) ^ 210 * (5 - 3 * (23 / 26 : ℝ)) ^ 210 * (4 * (23 / 26 : ℝ) - 1) ^ 210 * (3 - (23 / 26 : ℝ)) ^ 161 * (23 / 26 : ℝ) ^ 127 * (5 - 2 * (23 / 26 : ℝ)) ^ 126 * (5 * (23 / 26 : ℝ) - 1) ^ 126 * (4 - (23 / 26 : ℝ)) ^ 105 * (5 - (23 / 26 : ℝ)) ^ 42 * (6 * (23 / 26 : ℝ) - 5) ^ 42 * (6 * (23 / 26 : ℝ) - 1) ^ 42 * (6 - 5 * (23 / 26 : ℝ)) ^ 21 * (7 * (23 / 26 : ℝ) - 3) ^ 20 * (7 * (23 / 26 : ℝ) - 4) ^ 15 * (7 * (23 / 26 : ℝ) - 2) ^ 15 * (6 - (23 / 26 : ℝ)) ^ 7 * (7 * (23 / 26 : ℝ) - 5) ^ 6 * (7 * (23 / 26 : ℝ) - 1) ^ 6 * (7 * (23 / 26 : ℝ) - 6) := by
  have hc1 := mul_zpow_le (by norm_num) (by norm_num) phi7_23_26_p2 phi7_23_26_p3 (m3 := 825902583092) (e3 := 3694) (by norm_num)
  have hc2 := mul_zpow_le (by norm_num) (by norm_num) hc1 phi7_23_26_p5 (m3 := 723335013338) (e3 := 3801) (by norm_num)
  have hc3 := mul_zpow_le (by norm_num) (by norm_num) hc2 phi7_23_26_p7 (m3 := 506334509336) (e3 := 3802) (by norm_num)
  have hc4 := mul_zpow_le (by norm_num) (by norm_num) hc3 phi7_23_26_f0 (m3 := 194132209119) (e3 := 2194) (by norm_num)
  have hc5 := mul_zpow_le (by norm_num) (by norm_num) hc4 phi7_23_26_f1 (m3 := 144180298736) (e3 := 2104) (by norm_num)
  have hc6 := mul_zpow_le (by norm_num) (by norm_num) hc5 phi7_23_26_f2 (m3 := 927229660234) (e3 := 1915) (by norm_num)
  have hc7 := mul_zpow_le (by norm_num) (by norm_num) hc6 phi7_23_26_f3 (m3 := 520953021907) (e3 := 1799) (by norm_num)
  have hc8 := mul_zpow_le (by norm_num) (by norm_num) hc7 phi7_23_26_f4 (m3 := 310108849273) (e3 := 1867) (by norm_num)
  have hc9 := mul_zpow_le (by norm_num) (by norm_num) hc8 phi7_23_26_f5 (m3 := 332568388737) (e3 := 1908) (by norm_num)
  have hc10 := mul_zpow_le (by norm_num) (by norm_num) hc9 phi7_23_26_f6 (m3 := 125920570281) (e3 := 1930) (by norm_num)
  have hc11 := mul_zpow_le (by norm_num) (by norm_num) hc10 phi7_23_26_f7 (m3 := 285768688119) (e3 := 1994) (by norm_num)
  have hc12 := mul_zpow_le (by norm_num) (by norm_num) hc11 phi7_23_26_f8 (m3 := 191413928772) (e3 := 2063) (by norm_num)
  have hc13 := mul_zpow_le (by norm_num) (by norm_num) hc12 phi7_23_26_f9 (m3 := 401850719761) (e3 := 1945) (by norm_num)
  have hc14 := mul_zpow_le (by norm_num) (by norm_num) hc13 phi7_23_26_f10 (m3 := 478336164720) (e3 := 2066) (by norm_num)
  have hc15 := mul_zpow_le (by norm_num) (by norm_num) hc14 phi7_23_26_f11 (m3 := 194933029397) (e3 := 2101) (by norm_num)
  have hc16 := mul_zpow_le (by norm_num) (by norm_num) hc15 phi7_23_26_f12 (m3 := 116077410253) (e3 := 2179) (by norm_num)
  have hc17 := mul_zpow_le (by norm_num) (by norm_num) hc16 phi7_23_26_f13 (m3 := 105820814505) (e3 := 2264) (by norm_num)
  have hc18 := mul_zpow_le (by norm_num) (by norm_num) hc17 phi7_23_26_f14 (m3 := 258377733921) (e3 := 2316) (by norm_num)
  have hc19 := mul_zpow_le (by norm_num) (by norm_num) hc18 phi7_23_26_f15 (m3 := 446760807094) (e3 := 2309) (by norm_num)
  have hc20 := mul_zpow_le (by norm_num) (by norm_num) hc19 phi7_23_26_f16 (m3 := 664696307210) (e3 := 2373) (by norm_num)
  have hc21 := mul_zpow_le (by norm_num) (by norm_num) hc20 phi7_23_26_f17 (m3 := 144252137973) (e3 := 2441) (by norm_num)
  have hc22 := mul_zpow_le (by norm_num) (by norm_num) hc21 phi7_23_26_f18 (m3 := 950271498826) (e3 := 2492) (by norm_num)
  have hc23 := mul_zpow_le (by norm_num) (by norm_num) hc22 phi7_23_26_f19 (m3 := 606856141974) (e3 := 2518) (by norm_num)
  have hc24 := mul_zpow_le (by norm_num) (by norm_num) hc23 phi7_23_26_f20 (m3 := 192302349622) (e3 := 2497) (by norm_num)
  have hc25 := mul_zpow_le (by norm_num) (by norm_num) hc24 phi7_23_26_f21 (m3 := 836105206773) (e3 := 2523) (by norm_num)
  have hc26 := mul_zpow_le (by norm_num) (by norm_num) hc25 phi7_23_26_f22 (m3 := 119201470133) (e3 := 2528) (by norm_num)
  have hc27 := mul_zpow_le (by norm_num) (by norm_num) hc26 phi7_23_26_f23 (m3 := 144004644620) (e3 := 2538) (by norm_num)
  have hc28 := mul_zpow_le (by norm_num) (by norm_num) hc27 phi7_23_26_f24 (m3 := 187024763928) (e3 := 2543) (by norm_num)
  have hc29 := mul_zpow_le (by norm_num) (by norm_num) hc28 phi7_23_26_f25 (m3 := 406159265256) (e3 := 2552) (by norm_num)
  have hc30 := mul_zpow_le (by norm_num) (by norm_num) hc29 phi7_23_26_f26 (m3 := 372258322293) (e3 := 2557) (by norm_num)
  have hc31 := mul_zpow_le (by norm_num) (by norm_num) hc30 phi7_23_26_f27 (m3 := 106948449048) (e3 := 2558) (by norm_num)
  have hc32 := mul_zpow_le (by norm_num) (by norm_num) hc31 phi7_23_26_f28 (m3 := 209573812499) (e3 := 2562) (by norm_num)
  have hc33 := mul_zpow_le (by norm_num) (by norm_num) hc32 phi7_23_26_f29 (m3 := 403026562496) (e3 := 2561) (by norm_num)
  rw [← Real.rpow_intCast] at hc33
  simpa using hc33


private lemma ten_rpow_mul_lt {a b c m : ℝ}
    (hnum : c * (10 : ℝ) ^ a < m) :
    c * (10 : ℝ) ^ (b + a) < m * (10 : ℝ) ^ b := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 10), mul_comm ((10 : ℝ) ^ b), ← mul_assoc]
  exact mul_lt_mul_of_pos_right hnum (Real.rpow_pos_of_pos (by norm_num) b)

/-- **PILLAR 4B-1 (Certified `Φ₆` Extremal Barrier at `s = 33/38`)**:
    Along the valid `[0, 1]¹²` equal-sum witness `u = (33/38, ..., 33/38)`,
    `v = (4/19, 1, 1, 1, 1, 1)`, the 2,047-factor conjugate product satisfies:
      `4.38055 × 10^567 < Φ₆(u, v)`. -/
theorem phi6_extremal_barrier :
    (∀ j : Fin 6, 0 ≤ uFam 6 (33 / 38) j ∧ uFam 6 (33 / 38) j ≤ 1) ∧
    (∀ j : Fin 6, 0 ≤ vFam 6 (33 / 38) j ∧ vFam 6 (33 / 38) j ≤ 1) ∧
    (∑ j : Fin 6, uFam 6 (33 / 38) j = ∑ j : Fin 6, vFam 6 (33 / 38) j) ∧
    ((438055 : ℝ) * (10 : ℝ) ^ (562 : ℝ) < phiNormProd (uFam 6 (33 / 38)) (vFam 6 (33 / 38))) := by
  refine ⟨fun j => by simp [uFam]; norm_num, fun j => by fin_cases j <;> simp [vFam]; norm_num, ?_, ?_⟩
  · rw [sum_uFam, sum_vFam 5]
  · have heq := phi6_collapsed_exact (s := (33 / 38 : ℝ)) (by norm_num) (by norm_num)
    have hlb : (438055161369 : ℝ) * (10 : ℝ) ^ (556 : ℝ) ≤ phiNormProd (uFam 6 (33 / 38)) (vFam 6 (33 / 38)) :=
      heq.symm ▸ phi6_33_38_lb
    have hlt : (438055 : ℝ) * (10 : ℝ) ^ (562 : ℝ) < (438055161369 : ℝ) * (10 : ℝ) ^ (556 : ℝ) := by
      rw [show (562 : ℝ) = (556 : ℝ) + (6 : ℝ) by norm_num]
      exact ten_rpow_mul_lt (by norm_num)
    exact lt_of_lt_of_le hlt hlb

set_option maxRecDepth 20000 in
/-- **PILLAR 4B-2 (Certified `Φ₇` Extremal Barrier at `s = 23/26`)**:
    Along the valid `[0, 1]¹⁴` equal-sum witness `u = (23/26, ..., 23/26)`,
    `v = (5/26, 1, 1, 1, 1, 1, 1)`, the 8,191-factor conjugate product satisfies:
      `4.0302 × 10^2572 < Φ₇(u, v)`. -/
theorem phi7_extremal_barrier :
    (∀ j : Fin 7, 0 ≤ uFam 7 (23 / 26) j ∧ uFam 7 (23 / 26) j ≤ 1) ∧
    (∀ j : Fin 7, 0 ≤ vFam 7 (23 / 26) j ∧ vFam 7 (23 / 26) j ≤ 1) ∧
    (∑ j : Fin 7, uFam 7 (23 / 26) j = ∑ j : Fin 7, vFam 7 (23 / 26) j) ∧
    ((40302 : ℝ) * (10 : ℝ) ^ (2568 : ℝ) < phiNormProd (uFam 7 (23 / 26)) (vFam 7 (23 / 26))) := by
  refine ⟨fun j => by simp [uFam]; norm_num, fun j => by fin_cases j <;> simp [vFam]; norm_num, ?_, ?_⟩
  · rw [sum_uFam, sum_vFam 6]
  · have heq := phi7_collapsed_exact (s := (23 / 26 : ℝ)) (by norm_num) (by norm_num)
    have hlb : (403026562496 : ℝ) * (10 : ℝ) ^ (2561 : ℝ) ≤ phiNormProd (uFam 7 (23 / 26)) (vFam 7 (23 / 26)) :=
      heq.symm ▸ phi7_23_26_lb
    have hlt : (40302 : ℝ) * (10 : ℝ) ^ (2568 : ℝ) < (403026562496 : ℝ) * (10 : ℝ) ^ (2561 : ℝ) := by
      rw [show (2568 : ℝ) = (2561 : ℝ) + (7 : ℝ) by norm_num]
      exact ten_rpow_mul_lt (by norm_num)
    exact lt_of_lt_of_le hlt hlb

end SSRV5
