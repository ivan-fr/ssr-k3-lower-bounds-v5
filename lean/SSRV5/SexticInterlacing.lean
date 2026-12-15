/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/SexticInterlacing.lean
============================
Pillar 3 (Foundation): Sextic Shift Interlacing & Pure Rolle-Theorem 6-Convexity (`k = 6`).

1. `sextic_shift_real`:
   For `a, b ∈ ℝ⁶` with equal power sums `p₁, p₂, p₃, p₄, p₅`:
     `∏ (x - b_j) - ∏ (x - a_i) = e₆(b) - e₆(a)` for all `x ∈ ℝ`.
2. `sextic_interlacing_of_shift`:
   For sorted `a₁ ≤ … ≤ a₆` and `b₁ ≤ … ≤ b₆` in `ℝ` with equal `p₁..p₅` and `e₆(a) < e₆(b)`:
     `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄ ≤ a₅ < b₅ ≤ b₆ < a₆`.
3. `six_convex_sum_le`:
   For ANY `C⁶` function `φ` with `φ⁽⁶⁾ ≥ 0` on `[A, B]` and sextic interlacing:
     `φ(b₁) + φ(b₂) + φ(b₃) + φ(b₄) + φ(b₅) + φ(b₆) ≤ φ(a₁) + φ(a₂) + φ(a₃) + φ(a₄) + φ(a₅) + φ(a₆)`.
-/

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace SSRV5

open Polynomial

set_option maxHeartbeats 600000

/-! ### Part 1: Exact Sextic Shift Identity over `ℝ` -/

/-- Exact sextic shift identity over `ℝ`: if `p₁..p₅` agree, then
    `∏ (x - b_j) - ∏ (x - a_i) = e₆(b) - e₆(a)`. -/
theorem sextic_shift_real (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x : ℝ)
    (hp1 : a1 + a2 + a3 + a4 + a5 + a6 = b1 + b2 + b3 + b4 + b5 + b6)
    (hp2 : a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 = b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2)
    (hp3 : a1^3 + a2^3 + a3^3 + a4^3 + a5^3 + a6^3 = b1^3 + b2^3 + b3^3 + b4^3 + b5^3 + b6^3)
    (hp4 : a1^4 + a2^4 + a3^4 + a4^4 + a5^4 + a6^4 = b1^4 + b2^4 + b3^4 + b4^4 + b5^4 + b6^4)
    (hp5 : a1^5 + a2^5 + a3^5 + a4^5 + a5^5 + a6^5 = b1^5 + b2^5 + b3^5 + b4^5 + b5^5 + b6^5) :
    (x - b1) * (x - b2) * (x - b3) * (x - b4) * (x - b5) * (x - b6) -
    (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
      b1 * b2 * b3 * b4 * b5 * b6 - a1 * a2 * a3 * a4 * a5 * a6 := by
  set pa1 := a1 + a2 + a3 + a4 + a5 + a6
  set pb1 := b1 + b2 + b3 + b4 + b5 + b6
  set pa2 := a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2
  set pb2 := b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2
  set pa3 := a1^3 + a2^3 + a3^3 + a4^3 + a5^3 + a6^3
  set pb3 := b1^3 + b2^3 + b3^3 + b4^3 + b5^3 + b6^3
  set pa4 := a1^4 + a2^4 + a3^4 + a4^4 + a5^4 + a6^4
  set pb4 := b1^4 + b2^4 + b3^4 + b4^4 + b5^4 + b6^4
  set pa5 := a1^5 + a2^5 + a3^5 + a4^5 + a5^5 + a6^5
  set pb5 := b1^5 + b2^5 + b3^5 + b4^5 + b5^5 + b6^5
  set ea2 := a1*a2 + a1*a3 + a1*a4 + a1*a5 + a1*a6 + a2*a3 + a2*a4 + a2*a5 + a2*a6 +
             a3*a4 + a3*a5 + a3*a6 + a4*a5 + a4*a6 + a5*a6
  set eb2 := b1*b2 + b1*b3 + b1*b4 + b1*b5 + b1*b6 + b2*b3 + b2*b4 + b2*b5 + b2*b6 +
             b3*b4 + b3*b5 + b3*b6 + b4*b5 + b4*b6 + b5*b6
  set ea3 := a1*a2*a3 + a1*a2*a4 + a1*a2*a5 + a1*a2*a6 + a1*a3*a4 + a1*a3*a5 + a1*a3*a6 +
             a1*a4*a5 + a1*a4*a6 + a1*a5*a6 + a2*a3*a4 + a2*a3*a5 + a2*a3*a6 + a2*a4*a5 +
             a2*a4*a6 + a2*a5*a6 + a3*a4*a5 + a3*a4*a6 + a3*a5*a6 + a4*a5*a6
  set eb3 := b1*b2*b3 + b1*b2*b4 + b1*b2*b5 + b1*b2*b6 + b1*b3*b4 + b1*b3*b5 + b1*b3*b6 +
             b1*b4*b5 + b1*b4*b6 + b1*b5*b6 + b2*b3*b4 + b2*b3*b5 + b2*b3*b6 + b2*b4*b5 +
             b2*b4*b6 + b2*b5*b6 + b3*b4*b5 + b3*b4*b6 + b3*b5*b6 + b4*b5*b6
  set ea4 := a1*a2*a3*a4 + a1*a2*a3*a5 + a1*a2*a3*a6 + a1*a2*a4*a5 + a1*a2*a4*a6 +
             a1*a2*a5*a6 + a1*a3*a4*a5 + a1*a3*a4*a6 + a1*a3*a5*a6 + a1*a4*a5*a6 +
             a2*a3*a4*a5 + a2*a3*a4*a6 + a2*a3*a5*a6 + a2*a4*a5*a6 + a3*a4*a5*a6
  set eb4 := b1*b2*b3*b4 + b1*b2*b3*b5 + b1*b2*b3*b6 + b1*b2*b4*b5 + b1*b2*b4*b6 +
             b1*b2*b5*b6 + b1*b3*b4*b5 + b1*b3*b4*b6 + b1*b3*b5*b6 + b1*b4*b5*b6 +
             b2*b3*b4*b5 + b2*b3*b4*b6 + b2*b3*b5*b6 + b2*b4*b5*b6 + b3*b4*b5*b6
  set ea5 := a1*a2*a3*a4*a5 + a1*a2*a3*a4*a6 + a1*a2*a3*a5*a6 + a1*a2*a4*a5*a6 +
             a1*a3*a4*a5*a6 + a2*a3*a4*a5*a6
  set eb5 := b1*b2*b3*b4*b5 + b1*b2*b3*b4*b6 + b1*b2*b3*b5*b6 + b1*b2*b4*b5*b6 +
             b1*b3*b4*b5*b6 + b2*b3*b4*b5*b6
  have he2 : ea2 = eb2 := by
    have ha : 2 * ea2 = pa1 ^ 2 - pa2 := by dsimp only [ea2, pa1, pa2]; ring
    have hb : 2 * eb2 = pb1 ^ 2 - pb2 := by dsimp only [eb2, pb1, pb2]; ring
    rw [hp1, hp2] at ha; linarith
  have he3 : ea3 = eb3 := by
    have ha : 3 * ea3 = ea2 * pa1 - pa1 * pa2 + pa3 := by dsimp only [ea2, ea3, pa1, pa2, pa3]; ring
    have hb : 3 * eb3 = eb2 * pb1 - pb1 * pb2 + pb3 := by dsimp only [eb2, eb3, pb1, pb2, pb3]; ring
    rw [hp1, hp2, hp3, he2] at ha; linarith
  have he4 : ea4 = eb4 := by
    have ha : 4 * ea4 = ea3 * pa1 - ea2 * pa2 + pa1 * pa3 - pa4 := by
      dsimp only [ea2, ea3, ea4, pa1, pa2, pa3, pa4]; ring
    have hb : 4 * eb4 = eb3 * pb1 - eb2 * pb2 + pb1 * pb3 - pb4 := by
      dsimp only [eb2, eb3, eb4, pb1, pb2, pb3, pb4]; ring
    rw [hp1, hp2, hp3, hp4, he2, he3] at ha; linarith
  have he5 : ea5 = eb5 := by
    have ha : 5 * ea5 = ea4 * pa1 - ea3 * pa2 + ea2 * pa3 - pa1 * pa4 + pa5 := by
      dsimp only [ea2, ea3, ea4, ea5, pa1, pa2, pa3, pa4, pa5]; ring
    have hb : 5 * eb5 = eb4 * pb1 - eb3 * pb2 + eb2 * pb3 - pb1 * pb4 + pb5 := by
      dsimp only [eb2, eb3, eb4, eb5, pb1, pb2, pb3, pb4, pb5]; ring
    rw [hp1, hp2, hp3, hp4, hp5, he2, he3, he4] at ha; linarith
  have hPa : (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
      x^6 - pa1*x^5 + ea2*x^4 - ea3*x^3 + ea4*x^2 - ea5*x + a1*a2*a3*a4*a5*a6 := by
    dsimp only [pa1, ea2, ea3, ea4, ea5]; ring
  have hPb : (x - b1) * (x - b2) * (x - b3) * (x - b4) * (x - b5) * (x - b6) =
      x^6 - pb1*x^5 + eb2*x^4 - eb3*x^3 + eb4*x^2 - eb5*x + b1*b2*b3*b4*b5*b6 := by
    dsimp only [pb1, eb2, eb3, eb4, eb5]; ring
  rw [hPa, hPb, hp1, he2, he3, he4, he5]
  ring

/-! ### Part 2: Universal Polynomial Rolle Multiplicity Lemma & Sextic Interlacing -/

private lemma rootMultiplicity_derivative_ge (p : ℝ[X]) (x : ℝ) (hp : p ≠ 0) :
    p.rootMultiplicity x - 1 ≤ (Polynomial.derivative p).rootMultiplicity x := by
  have hdvd : (X - C x) ^ p.rootMultiplicity x ∣ p := Polynomial.pow_rootMultiplicity_dvd p x
  generalize hm : p.rootMultiplicity x = m at hdvd ⊢
  cases m with
  | zero => simp
  | succ k =>
    rcases hdvd with ⟨q, hq⟩
    have hd_ne : Polynomial.derivative p ≠ 0 := by
      intro hz
      have hdeg : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hz
      have hle := Polynomial.natDegree_le_of_dvd (p := (X - C x) ^ (k + 1)) (q := p) ⟨q, hq⟩ hp
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
      omega
    have hderiv : Polynomial.derivative p =
        (X - C x) ^ k * (C ((k + 1 : ℕ) : ℝ) * q + (X - C x) * Polynomial.derivative q) := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
      simp only [mul_one, Nat.add_sub_cancel]
      ring
    exact (Polynomial.le_rootMultiplicity_iff hd_ne).mpr ⟨_, hderiv⟩

/-- Universal Rolle-for-Polynomials Multiplicity Lemma:
    If `p : ℝ[X]` (`p ≠ 0`, `p.derivative ≠ 0`) has roots (with multiplicity) totaling `k ≥ 1`
    inside a convex set `S ⊆ ℝ`, then `p.derivative` has at least `k - 1` roots (with multiplicity)
    inside `S`! -/
private lemma poly_deriv_roots_in_convex {p : ℝ[X]} (hp : p ≠ 0) (hp' : Polynomial.derivative p ≠ 0)
    (S : Set ℝ) [DecidablePred (· ∈ S)] (hconv : ∀ a b c : ℝ, a ∈ S → b ∈ S → a < c → c < b → c ∈ S)
    (L : List ℝ) (hL_ne : L ≠ []) (hL_sorted : L.Pairwise (· < ·))
    (hL_in : ∀ x ∈ L, x ∈ S) (hL_root : ∀ x ∈ L, p.IsRoot x) :
    (L.map (fun x => p.rootMultiplicity x)).sum - 1 ≤
      ((Polynomial.derivative p).roots.filter (· ∈ S)).card := by
  classical
  have hbetween : ∀ (M : List ℝ), M.Pairwise (· < ·) → (∀ x ∈ M, x ∈ S) → (∀ x ∈ M, p.IsRoot x) →
      ∃ C : List ℝ, C.Pairwise (· < ·) ∧ (∀ c ∈ C, c ∈ S) ∧ (∀ c ∈ C, (Polynomial.derivative p).IsRoot c) ∧
        (∀ c ∈ C, c ∉ M) ∧ (∀ x, M.head? = some x → ∀ c ∈ C, x < c) ∧
        C.length + 1 = if M = [] then 1 else M.length := by
    intro M
    induction M with
    | nil =>
      intro _ _ _
      exact ⟨[], List.Pairwise.nil, by simp, by simp, by simp, by simp, rfl⟩
    | cons a rest ih =>
      intro hpw hin hrt
      cases rest with
      | nil =>
        exact ⟨[], List.Pairwise.nil, by simp, by simp, by simp, by simp, rfl⟩
      | cons b rest' =>
        have hpw_tail : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hcont : ContinuousOn (fun t => p.eval t) (Set.Icc a b) := p.continuous.continuousOn
        have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => p.eval x) ((Polynomial.derivative p).eval t) t :=
          fun t _ => p.hasDerivAt t
        have heq : p.eval a = p.eval b := by
          rw [(hrt a (by simp)).eq_zero, (hrt b (by simp)).eq_zero]
        rcases exists_hasDerivAt_eq_zero hab hcont heq hdiff with ⟨c, ⟨hac, hcb⟩, hfc⟩
        rcases ih hpw_tail (fun y hy => hin y (by simp [hy])) (fun y hy => hrt y (by simp [hy])) with
          ⟨C, hCpw, hCin, hCrt, hCdisj, hChead, hClen⟩
        have hb_lt_C : ∀ y ∈ C, b < y := hChead b rfl
        have hc_lt_C : ∀ y ∈ C, c < y := fun y hy => lt_trans hcb (hb_lt_C y hy)
        have hc_not_in : c ∉ a :: b :: rest' := by
          intro hmem
          rcases List.mem_cons.mp hmem with h | hmem'
          · rw [h] at hac; exact lt_irrefl a hac
          · rcases List.mem_cons.mp hmem' with h | hmem''
            · rw [h] at hcb; exact lt_irrefl b hcb
            · have hb_lt := (List.pairwise_cons.mp hpw_tail).1 c hmem''
              linarith
        refine ⟨c :: C, List.pairwise_cons.mpr ⟨hc_lt_C, hCpw⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hconv a b y (hin a (by simp)) (hin b (by simp)) hac hcb
          · exact hCin y hy'
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hfc
          · exact hCrt y hy'
        · intro y hy hmem
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hc_not_in hmem
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · linarith [hb_lt_C y hy']
            · exact hCdisj y hy' hmem'
        · intro x hx y hy
          simp only [List.head?_cons, Option.some.injEq] at hx
          subst hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hac
          · exact lt_trans hab (hb_lt_C y hy')
        · simp only [List.length_cons, List.cons_ne_nil, ↓reduceIte] at hClen ⊢
          omega
  rcases hbetween L hL_sorted hL_in hL_root with ⟨C, hCpw, hCin, hCrt, hCdisj, _, hClen⟩
  have hL_nodup : L.Nodup := hL_sorted.imp (fun {x y} h => ne_of_lt h)
  have hC_nodup : C.Nodup := hCpw.imp (fun {x y} h => ne_of_lt h)
  let sL : Finset ℝ := L.toFinset
  let sC : Finset ℝ := C.toFinset
  have hdisj : Disjoint sL sC := Finset.disjoint_left.mpr fun x hxL hxC =>
    hCdisj x (List.mem_toFinset.mp hxC) (List.mem_toFinset.mp hxL)
  let M := (Polynomial.derivative p).roots.filter (· ∈ S)
  have hcard_ge : ∑ x ∈ sL ∪ sC, M.count x ≤ M.card := by
    have h1 : ∑ x ∈ sL ∪ sC, M.count x = ∑ x ∈ (sL ∪ sC) ∩ M.toFinset, M.count x := by
      refine (Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_).symm
      have hnotM : x ∉ M := fun h => hnot (Finset.mem_inter.mpr ⟨hx, Multiset.mem_toFinset.mpr h⟩)
      exact Multiset.count_eq_zero.mpr hnotM
    rw [h1]
    calc ∑ x ∈ (sL ∪ sC) ∩ M.toFinset, M.count x
        ≤ ∑ x ∈ M.toFinset, M.count x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)
      _ = M.card := Multiset.toFinset_sum_count_eq M
  rw [Finset.sum_union hdisj] at hcard_ge
  have hcount_L : ∀ x ∈ sL, p.rootMultiplicity x - 1 ≤ M.count x := by
    intro x hx
    have hxL : x ∈ L := List.mem_toFinset.mp hx
    have hxS : x ∈ S := hL_in x hxL
    have hMc : M.count x = (Polynomial.derivative p).rootMultiplicity x := by
      dsimp only [M]
      rw [Multiset.count_filter_of_pos hxS, Polynomial.count_roots]
    rw [hMc]
    exact rootMultiplicity_derivative_ge p x hp
  have hcount_C : ∀ x ∈ sC, 1 ≤ M.count x := by
    intro x hx
    have hxC : x ∈ C := List.mem_toFinset.mp hx
    have hxS : x ∈ S := hCin x hxC
    have hMc : M.count x = (Polynomial.derivative p).rootMultiplicity x := by
      dsimp only [M]
      rw [Multiset.count_filter_of_pos hxS, Polynomial.count_roots]
    rw [hMc]
    exact Polynomial.rootMultiplicity_pos hp' |>.mpr (hCrt x hxC)
  have hsumL : ∑ x ∈ sL, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ sL, M.count x :=
    Finset.sum_le_sum hcount_L
  have hsumC : C.length ≤ ∑ x ∈ sC, M.count x := by
    calc C.length = sC.card := (List.toFinset_card_of_nodup hC_nodup).symm
      _ = ∑ _x ∈ sC, 1 := by simp
      _ ≤ ∑ x ∈ sC, M.count x := Finset.sum_le_sum hcount_C
  have hsum_split : (L.map (fun x => p.rootMultiplicity x)).sum =
      (∑ x ∈ sL, (p.rootMultiplicity x - 1)) + L.length := by
    have h1 : (L.map (fun x => p.rootMultiplicity x)).sum = ∑ x ∈ sL, p.rootMultiplicity x := by
      rw [← List.sum_toFinset _ hL_nodup]
    have hpos : ∀ x ∈ sL, 1 ≤ p.rootMultiplicity x := fun x hx =>
      (Polynomial.rootMultiplicity_pos hp).mpr (hL_root x (List.mem_toFinset.mp hx))
    have h2 : ∑ x ∈ sL, p.rootMultiplicity x = ∑ x ∈ sL, ((p.rootMultiplicity x - 1) + 1) :=
      Finset.sum_congr rfl fun x hx => by have := hpos x hx; omega
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        List.toFinset_card_of_nodup hL_nodup]
  simp only [hL_ne, ↓reduceIte] at hClen
  change (L.map (fun x => p.rootMultiplicity x)).sum - 1 ≤ M.card
  omega

private lemma monic_prod_linear (R : List ℝ) :
    ((R.map (fun r => (X - C r : ℝ[X]))).prod).Monic := by
  induction R with
  | nil => simp [Polynomial.monic_one]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

private lemma natDegree_prod_linear (R : List ℝ) :
    ((R.map (fun r => (X - C r : ℝ[X]))).prod).natDegree = R.length := by
  induction R with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hm1 : (X - C a : ℝ[X]).Monic := Polynomial.monic_X_sub_C a
    have hm2 : ((as.map (fun r => (X - C r : ℝ[X]))).prod).Monic := monic_prod_linear as
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma pairwise_lt_of_le_nodup : ∀ {L : List ℝ}, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hle
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hnd
    exact List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne (h1 y hy) (fun heq => hn1 (heq ▸ hy)),
      pairwise_lt_of_le_nodup h2 hn2⟩

/-- Auxiliary: given a list `R` of roots of a monic product `p = ∏_{r ∈ R} (X - C r)`,
    for any convex set `S`, the multiplicity of `p.derivative` in `S` is at least
    `(R.filter (· ∈ S)).length - 1`. -/
private lemma prod_linear_deriv_roots_ge (R : List ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (hconv : ∀ a b c : ℝ, a ∈ S → b ∈ S → a < c → c < b → c ∈ S)
    (hR_ne : 2 ≤ R.length) :
    let p : ℝ[X] := (R.map (fun r => X - C r)).prod
    (R.filter (fun x => decide (x ∈ S))).length - 1 ≤ ((Polynomial.derivative p).roots.filter (· ∈ S)).card := by
  classical
  intro p
  have hmonic : p.Monic := monic_prod_linear R
  have hp : p ≠ 0 := hmonic.ne_zero
  have hdeg : p.natDegree = R.length := natDegree_prod_linear R
  have hp' : Polynomial.derivative p ≠ 0 := by
    intro hz
    have h0 : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hz
    omega
  have hroots_eq : p.roots = ↑R := by
    dsimp only [p]
    clear hmonic hp hdeg hp' hR_ne
    induction R with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      have hne1 : (X - C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have hne2 : (as.map (fun r => (X - C r : ℝ[X]))).prod ≠ 0 := (monic_prod_linear as).ne_zero
      rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C, ih]
      rfl
  set sub := R.filter (fun x => decide (x ∈ S))
  by_cases hsub : sub = []
  · simp [sub, hsub]
  · let s : Finset ℝ := sub.toFinset
    let L : List ℝ := s.sort (· ≤ ·)
    have hL_nodup : L.Nodup := s.sort_nodup (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) := pairwise_lt_of_le_nodup (s.pairwise_sort (· ≤ ·)) hL_nodup
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ sub := fun x => by
      simp [L, s, Finset.mem_sort, List.mem_toFinset]
    have hL_ne : L ≠ [] := by
      intro h0
      cases hsub_c : sub with
      | nil => exact hsub hsub_c
      | cons a _ =>
        have : a ∈ L := (hL_mem a).mpr (by rw [hsub_c]; simp)
        rw [h0] at this; simp at this
    have hL_in : ∀ x ∈ L, x ∈ S := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp ((hL_mem x).mp hx)).2
    have hL_root : ∀ x ∈ L, p.IsRoot x := fun x hx => by
      have hxR : x ∈ R := (List.mem_filter.mp ((hL_mem x).mp hx)).1
      rw [← Polynomial.mem_roots hp, hroots_eq]
      exact Multiset.mem_coe.mpr hxR
    have hsum_eq : (L.map (fun x => p.rootMultiplicity x)).sum = sub.length := by
      have h1 : (L.map (fun x => p.rootMultiplicity x)).sum = ∑ x ∈ s, p.rootMultiplicity x := by
        rw [← List.sum_toFinset _ hL_nodup]
        congr 1
        ext x; simp [hL_mem, s]
      rw [h1]
      have hcount : ∀ x ∈ s, p.rootMultiplicity x = sub.count x := by
        intro x hx
        have hxS : x ∈ S := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
        rw [← Polynomial.count_roots, hroots_eq, Multiset.coe_count]
        dsimp only [sub]
        clear hx h1 hL_root hL_in hL_ne hL_mem hL_sorted hL_nodup hsub hroots_eq hp' hdeg hp hmonic hR_ne s L p sub
        induction R with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons]
          by_cases haS : a ∈ S
          · simp only [decide_eq_true haS, ↓reduceIte, List.count_cons, ih]
          · simp only [decide_eq_false haS, Bool.false_eq_true, ↓reduceIte, List.count_cons]
            have hne : a ≠ x := fun h => haS (h ▸ hxS)
            simp [beq_eq_false_iff_ne.mpr hne, ih]
      rw [Finset.sum_congr rfl hcount]
      have htot := Multiset.toFinset_sum_count_eq (↑sub : Multiset ℝ)
      have hs_eq : (↑sub : Multiset ℝ).toFinset = s := by
        ext x; simp [s, List.mem_toFinset]
      rw [hs_eq] at htot
      simpa [Multiset.coe_count] using htot
    have hres := poly_deriv_roots_in_convex hp hp' S hconv L hL_ne hL_sorted hL_in hL_root
    omega

private lemma multiset_disj_filter_card_le (M : Multiset ℝ) (P Q : ℝ → Prop)
    [DecidablePred P] [DecidablePred Q] (hd : ∀ x, ¬ (P x ∧ Q x)) :
    (M.filter P).card + (M.filter Q).card ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hP : P a
    · have hQ : ¬ Q a := fun h => hd a ⟨hP, h⟩
      simp only [Multiset.filter_cons_of_pos _ hP, Multiset.filter_cons_of_neg _ hQ, Multiset.card_cons]
      omega
    · by_cases hQ : Q a
      · simp only [Multiset.filter_cons_of_neg _ hP, Multiset.filter_cons_of_pos _ hQ, Multiset.card_cons]
        omega
      · simp only [Multiset.filter_cons_of_neg _ hP, Multiset.filter_cons_of_neg _ hQ, Multiset.card_cons]
        omega

private lemma multiset_disj3_filter_card_le (M : Multiset ℝ) (P Q R : ℝ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hPQ : ∀ x, ¬ (P x ∧ Q x)) (hPR : ∀ x, ¬ (P x ∧ R x)) (hQR : ∀ x, ¬ (Q x ∧ R x)) :
    (M.filter P).card + (M.filter Q).card + (M.filter R).card ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hP : P a
    · have hQ : ¬ Q a := fun h => hPQ a ⟨hP, h⟩
      have hR : ¬ R a := fun h => hPR a ⟨hP, h⟩
      simp only [Multiset.filter_cons_of_pos _ hP, Multiset.filter_cons_of_neg _ hQ,
        Multiset.filter_cons_of_neg _ hR, Multiset.card_cons]; omega
    · by_cases hQ : Q a
      · have hR : ¬ R a := fun h => hQR a ⟨hQ, h⟩
        simp only [Multiset.filter_cons_of_neg _ hP, Multiset.filter_cons_of_pos _ hQ,
          Multiset.filter_cons_of_neg _ hR, Multiset.card_cons]; omega
      · by_cases hR : R a
        · simp only [Multiset.filter_cons_of_neg _ hP, Multiset.filter_cons_of_neg _ hQ,
            Multiset.filter_cons_of_pos _ hR, Multiset.card_cons]; omega
        · simp only [Multiset.filter_cons_of_neg _ hP, Multiset.filter_cons_of_neg _ hQ,
            Multiset.filter_cons_of_neg _ hR, Multiset.card_cons]; omega

/-- **SEXTIC INTERLACING THEOREM (`k = 6`)**:
    For sorted `a₁ ≤ … ≤ a₆` and `b₁ ≤ … ≤ b₆` in `ℝ` with equal `p₁..p₅` and `e₆(a) < e₆(b)`:
      `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄ ≤ a₅ < b₅ ≤ b₆ < a₆`! -/
theorem sextic_interlacing_of_shift (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ)
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (ha34 : a3 ≤ a4) (ha45 : a4 ≤ a5) (ha56 : a5 ≤ a6)
    (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hb34 : b3 ≤ b4) (hb45 : b4 ≤ b5) (hb56 : b5 ≤ b6)
    (hp1 : a1 + a2 + a3 + a4 + a5 + a6 = b1 + b2 + b3 + b4 + b5 + b6)
    (hp2 : a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 = b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2)
    (hp3 : a1^3 + a2^3 + a3^3 + a4^3 + a5^3 + a6^3 = b1^3 + b2^3 + b3^3 + b4^3 + b5^3 + b6^3)
    (hp4 : a1^4 + a2^4 + a3^4 + a4^4 + a5^4 + a6^4 = b1^4 + b2^4 + b3^4 + b4^4 + b5^4 + b6^4)
    (hp5 : a1^5 + a2^5 + a3^5 + a4^5 + a5^5 + a6^5 = b1^5 + b2^5 + b3^5 + b4^5 + b5^5 + b6^5)
    (he6 : a1 * a2 * a3 * a4 * a5 * a6 < b1 * b2 * b3 * b4 * b5 * b6) :
    a1 < b1 ∧ b1 ≤ b2 ∧ b2 < a2 ∧ a2 ≤ a3 ∧ a3 < b3 ∧ b3 ≤ b4 ∧
      b4 < a4 ∧ a4 ≤ a5 ∧ a5 < b5 ∧ b5 ≤ b6 ∧ b6 < a6 := by
  classical
  let Ra : List ℝ := [a1, a2, a3, a4, a5, a6]
  let Rb : List ℝ := [b1, b2, b3, b4, b5, b6]
  let Pa : ℝ[X] := (Ra.map (fun r => X - C r)).prod
  let Pb : ℝ[X] := (Rb.map (fun r => X - C r)).prod
  have hPa_eval : ∀ x : ℝ, Pa.eval x = (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) := by
    intro x; simp [Pa, Ra]; ring
  have hPb_eval : ∀ x : ℝ, Pb.eval x = (x - b1) * (x - b2) * (x - b3) * (x - b4) * (x - b5) * (x - b6) := by
    intro x; simp [Pb, Rb]; ring
  have hdiff_poly : Pb - Pa = C (b1 * b2 * b3 * b4 * b5 * b6 - a1 * a2 * a3 * a4 * a5 * a6) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_C, hPa_eval, hPb_eval]
    exact sextic_shift_real a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x hp1 hp2 hp3 hp4 hp5
  have hderiv_eq : Polynomial.derivative Pb = Polynomial.derivative Pa := by
    have h0 : Polynomial.derivative (Pb - Pa) = 0 := by rw [hdiff_poly, Polynomial.derivative_C]
    rw [Polynomial.derivative_sub] at h0
    exact sub_eq_zero.mp h0
  have hPa_deg : Pa.natDegree = 6 := natDegree_prod_linear Ra
  have hPa'_card : (Polynomial.derivative Pa).roots.card ≤ 5 := by
    have hdeg' : (Polynomial.derivative Pa).natDegree ≤ 5 := by
      have := Polynomial.natDegree_derivative_le Pa; omega
    exact le_trans (Polynomial.card_roots' _) hdeg'
  -- Step 1: Every `b_j` satisfies `Pa.eval b_j < 0`, hence lies in `(a1,a2) ∪ (a3,a4) ∪ (a5,a6)`
  have hmem_neg : ∀ x : ℝ, Pa.eval x < 0 → (a1 < x ∧ x < a2) ∨ (a3 < x ∧ x < a4) ∨ (a5 < x ∧ x < a6) := by
    intro x hx
    rw [hPa_eval] at hx
    by_contra h; push Not at h
    rcases le_or_gt x a1 with h1 | h1
    · have p1 : 0 ≤ (x - a1) * (x - a2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have p2 : 0 ≤ (x - a3) * (x - a4) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have p3 : 0 ≤ (x - a5) * (x - a6) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have : (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
          ((x - a1) * (x - a2)) * ((x - a3) * (x - a4)) * ((x - a5) * (x - a6)) := by ring
      linarith [mul_nonneg (mul_nonneg p1 p2) p3]
    · have h2 : a2 ≤ x := h.1 h1
      rcases le_or_gt x a3 with h3 | h3
      · have p1 : 0 ≤ (x - a1) * (x - a2) := mul_nonneg (by linarith) (by linarith)
        have p2 : 0 ≤ (x - a3) * (x - a4) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have p3 : 0 ≤ (x - a5) * (x - a6) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have : (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
            ((x - a1) * (x - a2)) * ((x - a3) * (x - a4)) * ((x - a5) * (x - a6)) := by ring
        linarith [mul_nonneg (mul_nonneg p1 p2) p3]
      · have h4 : a4 ≤ x := h.2.1 h3
        rcases le_or_gt x a5 with h5 | h5
        · have p1 : 0 ≤ (x - a1) * (x - a2) := mul_nonneg (by linarith) (by linarith)
          have p2 : 0 ≤ (x - a3) * (x - a4) := mul_nonneg (by linarith) (by linarith)
          have p3 : 0 ≤ (x - a5) * (x - a6) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have : (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
              ((x - a1) * (x - a2)) * ((x - a3) * (x - a4)) * ((x - a5) * (x - a6)) := by ring
          linarith [mul_nonneg (mul_nonneg p1 p2) p3]
        · have h6 : a6 ≤ x := h.2.2 h5
          have p1 : 0 ≤ (x - a1) * (x - a2) := mul_nonneg (by linarith) (by linarith)
          have p2 : 0 ≤ (x - a3) * (x - a4) := mul_nonneg (by linarith) (by linarith)
          have p3 : 0 ≤ (x - a5) * (x - a6) := mul_nonneg (by linarith) (by linarith)
          have : (x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - a5) * (x - a6) =
              ((x - a1) * (x - a2)) * ((x - a3) * (x - a4)) * ((x - a5) * (x - a6)) := by ring
          linarith [mul_nonneg (mul_nonneg p1 p2) p3]
  have hb_in_union : ∀ x ∈ Rb, (a1 < x ∧ x < a2) ∨ (a3 < x ∧ x < a4) ∨ (a5 < x ∧ x < a6) := by
    intro x hx
    apply hmem_neg
    have hPb0 : Pb.eval x = 0 := by
      rw [hPb_eval]; simp only [Rb, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> ring
    have hsh := sextic_shift_real a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x hp1 hp2 hp3 hp4 hp5
    rw [hPa_eval]; rw [hPb_eval] at hPb0; linarith
  -- Step 2: At most 2 roots of `Rb` can lie in ANY open interval `(u, v)` disjoint from `Ra`!
  -- Specifically, for `(a1, a2)`, `(a3, a4)`, `(a5, a6)`, count roots of `Pa' = Pb'` across 3 disjoint sets:
  have hle2_I1 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a1 a2))).length ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h1 := prod_linear_deriv_roots_ge Rb (Set.Ioo a1 a2)
      (fun _ _ _ ha hb h1 h2 => ⟨lt_trans ha.1 h1, lt_trans h2 hb.2⟩) (by simp [Rb])
    have h2 := prod_linear_deriv_roots_ge Ra (Set.Ici a2)
      (fun _ _ _ ha _ h1 _ => le_trans ha (le_of_lt h1)) (by simp [Ra])
    change (Rb.filter (fun x => decide (x ∈ Set.Ioo a1 a2))).length - 1 ≤
      ((Polynomial.derivative Pb).roots.filter (· ∈ Set.Ioo a1 a2)).card at h1
    change (Ra.filter (fun x => decide (x ∈ Set.Ici a2))).length - 1 ≤
      ((Polynomial.derivative Pa).roots.filter (· ∈ Set.Ici a2)).card at h2
    rw [hderiv_eq] at h1
    have hlen_R : 5 ≤ (Ra.filter (fun x => decide (x ∈ Set.Ici a2))).length := by
      have c2 : decide (a2 ∈ Set.Ici a2) = true := decide_eq_true (Set.mem_Ici.mpr le_rfl)
      have c3 : decide (a3 ∈ Set.Ici a2) = true := decide_eq_true (Set.mem_Ici.mpr ha23)
      have c4 : decide (a4 ∈ Set.Ici a2) = true := decide_eq_true (Set.mem_Ici.mpr (by linarith))
      have c5 : decide (a5 ∈ Set.Ici a2) = true := decide_eq_true (Set.mem_Ici.mpr (by linarith))
      have c6 : decide (a6 ∈ Set.Ici a2) = true := decide_eq_true (Set.mem_Ici.mpr (by linarith))
      simp only [Ra, List.filter_cons, List.filter_nil, c2, c3, c4, c5, c6, ↓reduceIte]
      split_ifs <;> simp
    have hdisj_card := multiset_disj_filter_card_le (Polynomial.derivative Pa).roots
      (· ∈ Set.Ioo a1 a2) (· ∈ Set.Ici a2) (fun x ⟨hx1, hx2⟩ => by linarith [hx1.2, Set.mem_Ici.mp hx2])
    omega
  have hle2_I2 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a3 a4))).length ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h1 := prod_linear_deriv_roots_ge Ra (Set.Iic a3)
      (fun _ _ _ _ hb _ h2 => le_trans (le_of_lt h2) hb) (by simp [Ra])
    have h2 := prod_linear_deriv_roots_ge Rb (Set.Ioo a3 a4)
      (fun _ _ _ ha hb h1 h2 => ⟨lt_trans ha.1 h1, lt_trans h2 hb.2⟩) (by simp [Rb])
    have h3 := prod_linear_deriv_roots_ge Ra (Set.Ici a4)
      (fun _ _ _ ha _ h1 _ => le_trans ha (le_of_lt h1)) (by simp [Ra])
    change (Ra.filter (fun x => decide (x ∈ Set.Iic a3))).length - 1 ≤
      ((Polynomial.derivative Pa).roots.filter (· ∈ Set.Iic a3)).card at h1
    change (Rb.filter (fun x => decide (x ∈ Set.Ioo a3 a4))).length - 1 ≤
      ((Polynomial.derivative Pb).roots.filter (· ∈ Set.Ioo a3 a4)).card at h2
    change (Ra.filter (fun x => decide (x ∈ Set.Ici a4))).length - 1 ≤
      ((Polynomial.derivative Pa).roots.filter (· ∈ Set.Ici a4)).card at h3
    rw [hderiv_eq] at h2
    have hlen_L : 3 ≤ (Ra.filter (fun x => decide (x ∈ Set.Iic a3))).length := by
      have c1 : decide (a1 ∈ Set.Iic a3) = true := decide_eq_true (Set.mem_Iic.mpr (by linarith))
      have c2 : decide (a2 ∈ Set.Iic a3) = true := decide_eq_true (Set.mem_Iic.mpr ha23)
      have c3 : decide (a3 ∈ Set.Iic a3) = true := decide_eq_true (Set.mem_Iic.mpr le_rfl)
      simp only [Ra, List.filter_cons, List.filter_nil, c1, c2, c3, ↓reduceIte]
      split_ifs <;> simp
    have hlen_R : 3 ≤ (Ra.filter (fun x => decide (x ∈ Set.Ici a4))).length := by
      have c4 : decide (a4 ∈ Set.Ici a4) = true := decide_eq_true (Set.mem_Ici.mpr le_rfl)
      have c5 : decide (a5 ∈ Set.Ici a4) = true := decide_eq_true (Set.mem_Ici.mpr ha45)
      have c6 : decide (a6 ∈ Set.Ici a4) = true := decide_eq_true (Set.mem_Ici.mpr (by linarith))
      simp only [Ra, List.filter_cons, List.filter_nil, c4, c5, c6, ↓reduceIte]
      split_ifs <;> simp
    by_cases ha34_eq : a3 = a4
    · have hempty : Rb.filter (fun x => decide (x ∈ Set.Ioo a3 a4)) = [] := by
        rw [ha34_eq]
        simp [Rb]
      rw [hempty] at hgt; simp at hgt
    · have ha34_lt : a3 < a4 := lt_of_le_of_ne ha34 ha34_eq
      have hle123 := multiset_disj3_filter_card_le (Polynomial.derivative Pa).roots
        (· ∈ Set.Iic a3) (· ∈ Set.Ioo a3 a4) (· ∈ Set.Ici a4)
        (fun x ⟨hx1, hx2⟩ => by linarith [Set.mem_Iic.mp hx1, hx2.1])
        (fun x ⟨hx1, hx3⟩ => by linarith [Set.mem_Iic.mp hx1, Set.mem_Ici.mp hx3, ha34_lt])
        (fun x ⟨hx2, hx3⟩ => by linarith [hx2.2, Set.mem_Ici.mp hx3])
      omega
  have hle2_I3 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a5 a6))).length ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h1 := prod_linear_deriv_roots_ge Ra (Set.Iic a5)
      (fun _ _ _ _ hb _ h2 => le_trans (le_of_lt h2) hb) (by simp [Ra])
    have h2 := prod_linear_deriv_roots_ge Rb (Set.Ioo a5 a6)
      (fun _ _ _ ha hb h1 h2 => ⟨lt_trans ha.1 h1, lt_trans h2 hb.2⟩) (by simp [Rb])
    change (Ra.filter (fun x => decide (x ∈ Set.Iic a5))).length - 1 ≤
      ((Polynomial.derivative Pa).roots.filter (· ∈ Set.Iic a5)).card at h1
    change (Rb.filter (fun x => decide (x ∈ Set.Ioo a5 a6))).length - 1 ≤
      ((Polynomial.derivative Pb).roots.filter (· ∈ Set.Ioo a5 a6)).card at h2
    rw [hderiv_eq] at h2
    have hlen_L : 5 ≤ (Ra.filter (fun x => decide (x ∈ Set.Iic a5))).length := by
      have c1 : decide (a1 ∈ Set.Iic a5) = true := decide_eq_true (Set.mem_Iic.mpr (by linarith))
      have c2 : decide (a2 ∈ Set.Iic a5) = true := decide_eq_true (Set.mem_Iic.mpr (by linarith))
      have c3 : decide (a3 ∈ Set.Iic a5) = true := decide_eq_true (Set.mem_Iic.mpr (by linarith))
      have c4 : decide (a4 ∈ Set.Iic a5) = true := decide_eq_true (Set.mem_Iic.mpr ha45)
      have c5 : decide (a5 ∈ Set.Iic a5) = true := decide_eq_true (Set.mem_Iic.mpr le_rfl)
      simp only [Ra, List.filter_cons, List.filter_nil, c1, c2, c3, c4, c5, ↓reduceIte]
      split_ifs <;> simp
    have hle := multiset_disj_filter_card_le (Polynomial.derivative Pa).roots
      (· ∈ Set.Iic a5) (· ∈ Set.Ioo a5 a6) (fun x ⟨hx1, hx2⟩ => by linarith [Set.mem_Iic.mp hx1, hx2.1])
    omega
  -- Step 3: Pigeonhole! 6 elements of `Rb` lie in 3 disjoint intervals with ≤ 2 each ⇒ EXACTLY 2 in each!
  have hsum6 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a1 a2))).length +
      (Rb.filter (fun x => decide (x ∈ Set.Ioo a3 a4))).length +
      (Rb.filter (fun x => decide (x ∈ Set.Ioo a5 a6))).length = 6 := by
    have hpart : ∀ (M : List ℝ), (∀ x ∈ M, x ∈ Set.Ioo a1 a2 ∨ x ∈ Set.Ioo a3 a4 ∨ x ∈ Set.Ioo a5 a6) →
        (M.filter (fun x => decide (x ∈ Set.Ioo a1 a2))).length +
        (M.filter (fun x => decide (x ∈ Set.Ioo a3 a4))).length +
        (M.filter (fun x => decide (x ∈ Set.Ioo a5 a6))).length = M.length := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        have hxs := ih (fun y hy => hx y (by simp [hy]))
        rcases hx x (by simp) with h1 | h2 | h3
        · have n2 : ¬ x ∈ Set.Ioo a3 a4 := fun h => by linarith [h1.2, h.1]
          have n3 : ¬ x ∈ Set.Ioo a5 a6 := fun h => by linarith [h1.2, h.1]
          simp only [List.filter_cons, decide_eq_true h1, decide_eq_false n2, decide_eq_false n3,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have n1 : ¬ x ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2, h2.1]
          have n3 : ¬ x ∈ Set.Ioo a5 a6 := fun h => by linarith [h2.2, h.1]
          simp only [List.filter_cons, decide_eq_false n1, decide_eq_true h2, decide_eq_false n3,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have n1 : ¬ x ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2, h3.1]
          have n2 : ¬ x ∈ Set.Ioo a3 a4 := fun h => by linarith [h.2, h3.1]
          simp only [List.filter_cons, decide_eq_false n1, decide_eq_false n2, decide_eq_true h3,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
    exact hpart Rb hb_in_union
  have hc1 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a1 a2))).length = 2 := by omega
  have hc2 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a3 a4))).length = 2 := by omega
  have hc3 : (Rb.filter (fun x => decide (x ∈ Set.Ioo a5 a6))).length = 2 := by omega
  have hcls : ∀ x ∈ Rb, (x < a2 → x ∈ Set.Ioo a1 a2) ∧
      (a2 ≤ x → x < a4 → x ∈ Set.Ioo a3 a4) ∧ (a4 ≤ x → x ∈ Set.Ioo a5 a6) := by
    intro x hx
    rcases hb_in_union x hx with h1 | h2 | h3
    · exact ⟨fun _ => h1, fun h _ => by linarith [h1.2], fun h => by linarith [h1.2]⟩
    · exact ⟨fun h => by linarith [h2.1], fun _ _ => h2, fun h => by linarith [h2.2]⟩
    · exact ⟨fun h => by linarith [h3.1], fun _ h => by linarith [h3.1], fun _ => h3⟩
  have hb2_lt_a2 : b2 < a2 := by
    by_contra hge; push Not at hge
    have n2 : ¬ b2 ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2]
    have n3 : ¬ b3 ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2]
    have n4 : ¬ b4 ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2]
    have n5 : ¬ b5 ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2]
    have n6 : ¬ b6 ∈ Set.Ioo a1 a2 := fun h => by linarith [h.2]
    simp only [Rb, List.filter_cons, List.filter_nil, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, decide_eq_false n5, decide_eq_false n6, Bool.false_eq_true, ↓reduceIte] at hc1
    by_cases h1 : b1 ∈ Set.Ioo a1 a2 <;> simp [h1] at hc1
  have hb1_in : b1 ∈ Set.Ioo a1 a2 := (hcls b1 (by simp [Rb])).1 (lt_of_le_of_lt hb12 hb2_lt_a2)
  have hb2_in : b2 ∈ Set.Ioo a1 a2 := (hcls b2 (by simp [Rb])).1 hb2_lt_a2
  have ha2_le_b3 : a2 ≤ b3 := by
    by_contra hlt; push Not at hlt
    have h3_in : b3 ∈ Set.Ioo a1 a2 := (hcls b3 (by simp [Rb])).1 hlt
    simp only [Rb, List.filter_cons, List.filter_nil, decide_eq_true hb1_in, decide_eq_true hb2_in,
      decide_eq_true h3_in, ↓reduceIte] at hc1
    split_ifs at hc1 <;> simp at hc1
  have hb4_lt_a4 : b4 < a4 := by
    by_contra hge; push Not at hge
    have n1 : ¬ b1 ∈ Set.Ioo a3 a4 := fun h => by linarith [hb1_in.2, h.1]
    have n2 : ¬ b2 ∈ Set.Ioo a3 a4 := fun h => by linarith [hb2_in.2, h.1]
    have n4 : ¬ b4 ∈ Set.Ioo a3 a4 := fun h => by linarith [h.2]
    have n5 : ¬ b5 ∈ Set.Ioo a3 a4 := fun h => by linarith [h.2]
    have n6 : ¬ b6 ∈ Set.Ioo a3 a4 := fun h => by linarith [h.2]
    simp only [Rb, List.filter_cons, List.filter_nil, decide_eq_false n1, decide_eq_false n2,
      decide_eq_false n4, decide_eq_false n5, decide_eq_false n6, Bool.false_eq_true, ↓reduceIte] at hc2
    by_cases h3 : b3 ∈ Set.Ioo a3 a4 <;> simp [h3] at hc2
  have hb3_in : b3 ∈ Set.Ioo a3 a4 := (hcls b3 (by simp [Rb])).2.1 ha2_le_b3 (lt_of_le_of_lt hb34 hb4_lt_a4)
  have hb4_in : b4 ∈ Set.Ioo a3 a4 := (hcls b4 (by simp [Rb])).2.1 (le_trans ha2_le_b3 hb34) hb4_lt_a4
  have ha4_le_b5 : a4 ≤ b5 := by
    by_contra hlt; push Not at hlt
    have h5_in : b5 ∈ Set.Ioo a3 a4 := (hcls b5 (by simp [Rb])).2.1 (by linarith) hlt
    have n1 : ¬ b1 ∈ Set.Ioo a3 a4 := fun h => by linarith [hb1_in.2, h.1]
    have n2 : ¬ b2 ∈ Set.Ioo a3 a4 := fun h => by linarith [hb2_in.2, h.1]
    simp only [Rb, List.filter_cons, List.filter_nil, decide_eq_false n1, decide_eq_false n2,
      decide_eq_true hb3_in, decide_eq_true hb4_in, decide_eq_true h5_in, ↓reduceIte, Bool.false_eq_true] at hc2
    split_ifs at hc2 <;> simp at hc2
  have hb5_in : b5 ∈ Set.Ioo a5 a6 := (hcls b5 (by simp [Rb])).2.2 ha4_le_b5
  have hb6_in : b6 ∈ Set.Ioo a5 a6 := (hcls b6 (by simp [Rb])).2.2 (le_trans ha4_le_b5 hb56)
  exact ⟨hb1_in.1, hb12, hb2_in.2, ha23, hb3_in.1, hb34, hb4_in.2, ha45, hb5_in.1, hb56, hb6_in.2⟩

/-! ### Part 3: Degree-5 Newton–Hermite Interpolation & 6-Stage Rolle `six_convex_sum_le` -/

private lemma rolle_ge6 {A B x y : ℝ} {f f1 : ℝ → ℝ}
    (hAx : A ≤ x) (hxy : x ≤ y) (hyB : y ≤ B)
    (hd : ∀ t ∈ Set.Icc A B, HasDerivAt f (f1 t) t)
    (hfx : f x = 0) (hfy : f y = 0) (hmult : x = y → f1 x = 0) :
    ∃ c, x ≤ c ∧ c ≤ y ∧ (x < y → x < c ∧ c < y) ∧ f1 c = 0 := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨x, le_rfl, le_rfl, fun h => absurd h (lt_irrefl x), hmult rfl⟩
  · have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
      (hd t ⟨le_trans hAx ht.1, le_trans ht.2 hyB⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f1 t) t := fun t ht =>
      hd t ⟨le_trans hAx (le_of_lt ht.1), le_trans (le_of_lt ht.2) hyB⟩
    rcases exists_hasDerivAt_eq_zero hlt hcont (hfx.trans hfy.symm) hdiff with ⟨c, ⟨hxc, hcy⟩, hfc⟩
    exact ⟨c, le_of_lt hxc, le_of_lt hcy, fun _ => ⟨hxc, hcy⟩, hfc⟩

private lemma rolle_strict6 {A B x y : ℝ} {f f1 : ℝ → ℝ}
    (hAx : A ≤ x) (hxy : x < y) (hyB : y ≤ B)
    (hd : ∀ t ∈ Set.Icc A B, HasDerivAt f (f1 t) t)
    (hfx : f x = 0) (hfy : f y = 0) :
    ∃ c, x < c ∧ c < y ∧ f1 c = 0 := by
  have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hd t ⟨le_trans hAx ht.1, le_trans ht.2 hyB⟩).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt f (f1 t) t := fun t ht =>
    hd t ⟨le_trans hAx (le_of_lt ht.1), le_trans (le_of_lt ht.2) hyB⟩
  rcases exists_hasDerivAt_eq_zero hxy hcont (hfx.trans hfy.symm) hdiff with ⟨c, ⟨hxc, hcy⟩, hfc⟩
  exact ⟨c, hxc, hcy, hfc⟩

/-- Universal 6-stage Rolle lemma for 7 ordered zeros `z0 ≤ z1 ≤ … ≤ z6` with NO triple collisions
    (`z_i < z_{i+2}` for `i = 0..4`): Stage 1 produces 6 STRICTLY ordered zeros of `f1`,
    and Stages 2–6 apply standard strict Rolle to produce `ξ ∈ [A, B]` with `f6 ξ = 0`! -/
private lemma exists_deriv6_zero_no_triple {A B z0 z1 z2 z3 z4 z5 z6 : ℝ}
    {f f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (hAz0 : A ≤ z0) (h01 : z0 ≤ z1) (h12 : z1 ≤ z2) (h23 : z2 ≤ z3)
    (h34 : z3 ≤ z4) (h45 : z4 ≤ z5) (h56 : z5 ≤ z6) (hz6B : z6 ≤ B)
    (h02 : z0 < z2) (h13 : z1 < z3) (h24 : z2 < z4) (h35 : z3 < z5) (h46 : z4 < z6)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt f2 (f3 t) t)
    (hd4 : ∀ t ∈ Set.Icc A B, HasDerivAt f3 (f4 t) t)
    (hd5 : ∀ t ∈ Set.Icc A B, HasDerivAt f4 (f5 t) t)
    (hd6 : ∀ t ∈ Set.Icc A B, HasDerivAt f5 (f6 t) t)
    (hf0 : f z0 = 0) (hf1 : f z1 = 0) (hf2 : f z2 = 0) (hf3 : f z3 = 0)
    (hf4 : f z4 = 0) (hf5 : f z5 = 0) (hf6 : f z6 = 0)
    (hm01 : z0 = z1 → f1 z0 = 0) (hm12 : z1 = z2 → f1 z1 = 0)
    (hm23 : z2 = z3 → f1 z2 = 0) (hm34 : z3 = z4 → f1 z3 = 0)
    (hm45 : z4 = z5 → f1 z4 = 0) (hm56 : z5 = z6 → f1 z5 = 0) :
    ∃ ξ ∈ Set.Icc A B, f6 ξ = 0 := by
  -- Stage 1: 6 zeros of `f1`
  rcases rolle_ge6 hAz0 h01 (by linarith) hd1 hf0 hf1 hm01 with ⟨u0, hu0l, hu0r, hu0s, hfu0⟩
  rcases rolle_ge6 (by linarith) h12 (by linarith) hd1 hf1 hf2 hm12 with ⟨u1, hu1l, hu1r, hu1s, hfu1⟩
  rcases rolle_ge6 (by linarith) h23 (by linarith) hd1 hf2 hf3 hm23 with ⟨u2, hu2l, hu2r, hu2s, hfu2⟩
  rcases rolle_ge6 (by linarith) h34 (by linarith) hd1 hf3 hf4 hm34 with ⟨u3, hu3l, hu3r, hu3s, hfu3⟩
  rcases rolle_ge6 (by linarith) h45 (by linarith) hd1 hf4 hf5 hm45 with ⟨u4, hu4l, hu4r, hu4s, hfu4⟩
  rcases rolle_ge6 (by linarith) h56 hz6B hd1 hf5 hf6 hm56 with ⟨u5, hu5l, hu5r, hu5s, hfu5⟩
  have hstrict : ∀ {a b c x y : ℝ}, a ≤ b → b ≤ c → a < c →
      x ≤ b → b ≤ y → (a < b → x < b) → (b < c → b < y) → x < y := by
    intro a b c x y hab hbc hac hxb hby hx hy
    rcases eq_or_lt_of_le hab with rfl | h1
    · exact lt_of_le_of_lt hxb (hy hac)
    · exact lt_of_lt_of_le (hx h1) hby
  have hu01 : u0 < u1 := hstrict h01 h12 h02 hu0r hu1l (fun h => (hu0s h).2) (fun h => (hu1s h).1)
  have hu12 : u1 < u2 := hstrict h12 h23 h13 hu1r hu2l (fun h => (hu1s h).2) (fun h => (hu2s h).1)
  have hu23 : u2 < u3 := hstrict h23 h34 h24 hu2r hu3l (fun h => (hu2s h).2) (fun h => (hu3s h).1)
  have hu34 : u3 < u4 := hstrict h34 h45 h35 hu3r hu4l (fun h => (hu3s h).2) (fun h => (hu4s h).1)
  have hu45 : u4 < u5 := hstrict h45 h56 h46 hu4r hu5l (fun h => (hu4s h).2) (fun h => (hu5s h).1)
  -- Stage 2: 5 strictly ordered zeros of `f2`
  rcases rolle_strict6 (by linarith) hu01 (by linarith) hd2 hfu0 hfu1 with ⟨v0, hv0l, hv0r, hfv0⟩
  rcases rolle_strict6 (by linarith) hu12 (by linarith) hd2 hfu1 hfu2 with ⟨v1, hv1l, hv1r, hfv1⟩
  rcases rolle_strict6 (by linarith) hu23 (by linarith) hd2 hfu2 hfu3 with ⟨v2, hv2l, hv2r, hfv2⟩
  rcases rolle_strict6 (by linarith) hu34 (by linarith) hd2 hfu3 hfu4 with ⟨v3, hv3l, hv3r, hfv3⟩
  rcases rolle_strict6 (by linarith) hu45 (by linarith) hd2 hfu4 hfu5 with ⟨v4, hv4l, hv4r, hfv4⟩
  -- Stage 3: 4 strictly ordered zeros of `f3`
  rcases rolle_strict6 (by linarith) (lt_trans hv0r hv1l) (by linarith) hd3 hfv0 hfv1 with ⟨w0, hw0l, hw0r, hfw0⟩
  rcases rolle_strict6 (by linarith) (lt_trans hv1r hv2l) (by linarith) hd3 hfv1 hfv2 with ⟨w1, hw1l, hw1r, hfw1⟩
  rcases rolle_strict6 (by linarith) (lt_trans hv2r hv3l) (by linarith) hd3 hfv2 hfv3 with ⟨w2, hw2l, hw2r, hfw2⟩
  rcases rolle_strict6 (by linarith) (lt_trans hv3r hv4l) (by linarith) hd3 hfv3 hfv4 with ⟨w3, hw3l, hw3r, hfw3⟩
  -- Stage 4: 3 strictly ordered zeros of `f4`
  rcases rolle_strict6 (by linarith) (lt_trans hw0r hw1l) (by linarith) hd4 hfw0 hfw1 with ⟨r0, hr0l, hr0r, hfr0⟩
  rcases rolle_strict6 (by linarith) (lt_trans hw1r hw2l) (by linarith) hd4 hfw1 hfw2 with ⟨r1, hr1l, hr1r, hfr1⟩
  rcases rolle_strict6 (by linarith) (lt_trans hw2r hw3l) (by linarith) hd4 hfw2 hfw3 with ⟨r2, hr2l, hr2r, hfr2⟩
  -- Stage 5: 2 strictly ordered zeros of `f5`
  rcases rolle_strict6 (by linarith) (lt_trans hr0r hr1l) (by linarith) hd5 hfr0 hfr1 with ⟨s0, hs0l, hs0r, hfs0⟩
  rcases rolle_strict6 (by linarith) (lt_trans hr1r hr2l) (by linarith) hd5 hfr1 hfr2 with ⟨s1, hs1l, hs1r, hfs1⟩
  -- Stage 6: 1 zero of `f6`
  rcases rolle_strict6 (by linarith) (lt_trans hs0r hs1l) (by linarith) hd6 hfs0 hfs1 with ⟨ξ, hξl, hξr, hfξ⟩
  exact ⟨ξ, ⟨by linarith, by linarith⟩, hfξ⟩

/-- Degree-5 Newton–Hermite interpolation at 6 points `b1 ≤ b2 < b3 ≤ b4 < b5 ≤ b6`. -/
private lemma exists_quintic_hermite {b1 b2 b3 b4 b5 b6 : ℝ} (φ φ1 : ℝ → ℝ)
    (hb12 : b1 ≤ b2) (hb23 : b2 < b3) (hb34 : b3 ≤ b4) (hb45 : b4 < b5) (hb56 : b5 ≤ b6) :
    ∃ c0 c1 c2 c3 c4 c5 : ℝ,
      let q := fun t => c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4 + c5*t^5
      let q1 := fun t => c1 + 2*c2*t + 3*c3*t^2 + 4*c4*t^3 + 5*c5*t^4
      q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ q b4 = φ b4 ∧ q b5 = φ b5 ∧ q b6 = φ b6 ∧
      (b1 = b2 → q1 b1 = φ1 b1) ∧ (b3 = b4 → q1 b3 = φ1 b3) ∧ (b5 = b6 → q1 b5 = φ1 b5) := by
  have h_from_newton : ∀ a0 a1 a2 a3 a4 a5 : ℝ,
      let p := fun t => a0 + a1*(t - b1) + a2*(t - b1)*(t - b2) +
        a3*(t - b1)*(t - b2)*(t - b3) + a4*(t - b1)*(t - b2)*(t - b3)*(t - b4) +
        a5*(t - b1)*(t - b2)*(t - b3)*(t - b4)*(t - b5)
      let p1 := fun t => a1 + a2*((t - b2) + (t - b1)) +
        a3*((t - b2)*(t - b3) + (t - b1)*(t - b3) + (t - b1)*(t - b2)) +
        a4*((t - b2)*(t - b3)*(t - b4) + (t - b1)*(t - b3)*(t - b4) +
            (t - b1)*(t - b2)*(t - b4) + (t - b1)*(t - b2)*(t - b3)) +
        a5*((t - b2)*(t - b3)*(t - b4)*(t - b5) + (t - b1)*(t - b3)*(t - b4)*(t - b5) +
            (t - b1)*(t - b2)*(t - b4)*(t - b5) + (t - b1)*(t - b2)*(t - b3)*(t - b5) +
            (t - b1)*(t - b2)*(t - b3)*(t - b4))
      (p b1 = φ b1 ∧ p b2 = φ b2 ∧ p b3 = φ b3 ∧ p b4 = φ b4 ∧ p b5 = φ b5 ∧ p b6 = φ b6 ∧
        (b1 = b2 → p1 b1 = φ1 b1) ∧ (b3 = b4 → p1 b3 = φ1 b3) ∧ (b5 = b6 → p1 b5 = φ1 b5)) →
      ∃ c0 c1 c2 c3 c4 c5 : ℝ,
        let q := fun t => c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4 + c5*t^5
        let q1 := fun t => c1 + 2*c2*t + 3*c3*t^2 + 4*c4*t^3 + 5*c5*t^4
        q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ q b4 = φ b4 ∧ q b5 = φ b5 ∧ q b6 = φ b6 ∧
        (b1 = b2 → q1 b1 = φ1 b1) ∧ (b3 = b4 → q1 b3 = φ1 b3) ∧ (b5 = b6 → q1 b5 = φ1 b5) := by
    intro a0 a1 a2 a3 a4 a5 p p1 hp
    set e1 := b1 + b2 + b3 + b4 + b5
    set e2 := b1*b2 + b1*b3 + b1*b4 + b1*b5 + b2*b3 + b2*b4 + b2*b5 + b3*b4 + b3*b5 + b4*b5
    set e3 := b1*b2*b3 + b1*b2*b4 + b1*b2*b5 + b1*b3*b4 + b1*b3*b5 + b1*b4*b5 + b2*b3*b4 + b2*b3*b5 + b2*b4*b5 + b3*b4*b5
    set e4 := b1*b2*b3*b4 + b1*b2*b3*b5 + b1*b2*b4*b5 + b1*b3*b4*b5 + b2*b3*b4*b5
    set e5 := b1*b2*b3*b4*b5
    refine ⟨a0 - a1*b1 + a2*b1*b2 - a3*b1*b2*b3 + a4*b1*b2*b3*b4 - a5*e5,
            a1 - a2*(b1 + b2) + a3*(b1*b2 + b1*b3 + b2*b3) -
              a4*(b1*b2*b3 + b1*b2*b4 + b1*b3*b4 + b2*b3*b4) + a5*e4,
            a2 - a3*(b1 + b2 + b3) + a4*(b1*b2 + b1*b3 + b1*b4 + b2*b3 + b2*b4 + b3*b4) - a5*e3,
            a3 - a4*(b1 + b2 + b3 + b4) + a5*e2,
            a4 - a5*e1, a5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hp.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · rw [← hp.2.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · rw [← hp.2.2.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · rw [← hp.2.2.2.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · rw [← hp.2.2.2.2.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · rw [← hp.2.2.2.2.2.1]; dsimp only [p, e1, e2, e3, e4, e5]; ring
    · intro h; rw [← hp.2.2.2.2.2.2.1 h]; dsimp only [p1, e1, e2, e3, e4]; ring
    · intro h; rw [← hp.2.2.2.2.2.2.2.1 h]; dsimp only [p1, e1, e2, e3, e4]; ring
    · intro h; rw [← hp.2.2.2.2.2.2.2.2 h]; dsimp only [p1, e1, e2, e3, e4]; ring
  let a0 : ℝ := φ b1
  let a1 : ℝ := if b1 = b2 then φ1 b1 else (φ b2 - φ b1) / (b2 - b1)
  have hb31 : b3 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have hb32 : b3 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb23)
  let a2 : ℝ := (φ b3 - a0 - a1 * (b3 - b1)) / ((b3 - b1) * (b3 - b2))
  let a3 : ℝ := if b3 = b4 then
      (φ1 b3 - a1 - a2 * ((b3 - b2) + (b3 - b1))) / ((b3 - b1) * (b3 - b2))
    else
      (φ b4 - a0 - a1 * (b4 - b1) - a2 * (b4 - b1) * (b4 - b2)) / ((b4 - b1) * (b4 - b2) * (b4 - b3))
  have hb51 : b5 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have hb52 : b5 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have hb53 : b5 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have hb54 : b5 - b4 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb45)
  let a4 : ℝ := (φ b5 - a0 - a1 * (b5 - b1) - a2 * (b5 - b1) * (b5 - b2) -
      a3 * (b5 - b1) * (b5 - b2) * (b5 - b3)) / ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4))
  let a5 : ℝ := if b5 = b6 then
      (φ1 b5 - a1 - a2 * ((b5 - b2) + (b5 - b1)) -
        a3 * ((b5 - b2)*(b5 - b3) + (b5 - b1)*(b5 - b3) + (b5 - b1)*(b5 - b2)) -
        a4 * ((b5 - b2)*(b5 - b3)*(b5 - b4) + (b5 - b1)*(b5 - b3)*(b5 - b4) +
              (b5 - b1)*(b5 - b2)*(b5 - b4) + (b5 - b1)*(b5 - b2)*(b5 - b3))) /
        ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4))
    else
      (φ b6 - a0 - a1 * (b6 - b1) - a2 * (b6 - b1) * (b6 - b2) -
        a3 * (b6 - b1) * (b6 - b2) * (b6 - b3) -
        a4 * (b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4)) /
        ((b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5))
  apply h_from_newton a0 a1 a2 a3 a4 a5
  refine ⟨by dsimp only [a0]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hb12 with rfl | h12
    · dsimp only [a0]; ring
    · have d21 : b2 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h12)
      dsimp only [a0, a1]; simp only [ne_of_lt h12, ↓reduceIte]; field_simp [d21]; ring
  · dsimp only [a2]; field_simp [hb31, hb32]; ring
  · rcases eq_or_lt_of_le hb34 with rfl | h34
    · dsimp only [a2]; field_simp [hb31, hb32]; ring
    · have d41 : b4 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d42 : b4 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d43 : b4 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h34)
      dsimp only [a3]; simp only [ne_of_lt h34, ↓reduceIte]; field_simp [d41, d42, d43]; ring
  · dsimp only [a4]
    have hnum : (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hb51 hb52) hb53) hb54
    have hrew : (φ b5 - a0 - a1 * (b5 - b1) - a2 * (b5 - b1) * (b5 - b2) -
        a3 * (b5 - b1) * (b5 - b2) * (b5 - b3)) / ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) *
        (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) =
      (φ b5 - a0 - a1 * (b5 - b1) - a2 * (b5 - b1) * (b5 - b2) -
        a3 * (b5 - b1) * (b5 - b2) * (b5 - b3)) / ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) *
        ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) := by ring
    have hzero : a5 * (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) * (b5 - b5) = 0 := by ring
    rw [hzero, add_zero, hrew, div_mul_cancel₀ _ hnum]; ring
  · rcases eq_or_lt_of_le hb56 with rfl | h56
    · dsimp only [a4]
      have hnum : (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hb51 hb52) hb53) hb54
      have hrew : (φ b5 - a0 - a1 * (b5 - b1) - a2 * (b5 - b1) * (b5 - b2) -
          a3 * (b5 - b1) * (b5 - b2) * (b5 - b3)) / ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) *
          (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) =
        (φ b5 - a0 - a1 * (b5 - b1) - a2 * (b5 - b1) * (b5 - b2) -
          a3 * (b5 - b1) * (b5 - b2) * (b5 - b3)) / ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) *
          ((b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4)) := by ring
      have hzero : a5 * (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) * (b5 - b5) = 0 := by ring
      rw [hzero, add_zero, hrew, div_mul_cancel₀ _ hnum]; ring
    · have d61 : b6 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d62 : b6 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d63 : b6 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d64 : b6 - b4 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have d65 : b6 - b5 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h56)
      have hnum : (b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero d61 d62) d63) d64) d65
      dsimp only [a5]; simp only [ne_of_lt h56, ↓reduceIte]
      have hrew : (φ b6 - a0 - a1 * (b6 - b1) - a2 * (b6 - b1) * (b6 - b2) -
          a3 * (b6 - b1) * (b6 - b2) * (b6 - b3) -
          a4 * (b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4)) /
          ((b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5)) *
          (b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5) =
        (φ b6 - a0 - a1 * (b6 - b1) - a2 * (b6 - b1) * (b6 - b2) -
          a3 * (b6 - b1) * (b6 - b2) * (b6 - b3) -
          a4 * (b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4)) /
          ((b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5)) *
          ((b6 - b1) * (b6 - b2) * (b6 - b3) * (b6 - b4) * (b6 - b5)) := by ring
      rw [hrew, div_mul_cancel₀ _ hnum]; ring
  · intro heq; subst heq; dsimp only [a1]; simp only [↓reduceIte]; ring
  · intro heq; subst heq; dsimp only [a3]; simp only [↓reduceIte]; field_simp [hb31, hb32]; ring
  · intro heq; subst heq; dsimp only [a5]; simp only [↓reduceIte]
    have hnum : (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hb51 hb52) hb53) hb54
    have hsimp : (b5 - b2) * (b5 - b3) * (b5 - b4) * (b5 - b5) +
        (b5 - b1) * (b5 - b3) * (b5 - b4) * (b5 - b5) +
        (b5 - b1) * (b5 - b2) * (b5 - b4) * (b5 - b5) +
        (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b5) +
        (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) =
        (b5 - b1) * (b5 - b2) * (b5 - b3) * (b5 - b4) := by ring
    rw [hsimp, div_mul_cancel₀ _ hnum]; ring

/-- **6-CONVEXITY SUM INEQUALITY (`k = 6`)**:
    For ANY `C⁶` function `φ` with `φ⁽⁶⁾ ≥ 0` on `[A, B]` and sextic interlacing
    `A ≤ a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄ ≤ a₅ < b₅ ≤ b₆ < a₆ ≤ B` with equal `p₁..p₅`:
      `φ(b₁) + φ(b₂) + φ(b₃) + φ(b₄) + φ(b₅) + φ(b₆) ≤ φ(a₁) + φ(a₂) + φ(a₃) + φ(a₄) + φ(a₅) + φ(a₆)`! -/
theorem six_convex_sum_le {A B a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    {φ φ1 φ2 φ3 φ4 φ5 φ6 : ℝ → ℝ}
    (hAa1 : A ≤ a1) (ha1b1 : a1 < b1) (hb12 : b1 ≤ b2) (hb2a2 : b2 < a2)
    (ha23 : a2 ≤ a3) (ha3b3 : a3 < b3) (hb34 : b3 ≤ b4) (hb4a4 : b4 < a4)
    (ha45 : a4 ≤ a5) (ha5b5 : a5 < b5) (hb56 : b5 ≤ b6) (hb6a6 : b6 < a6) (ha6B : a6 ≤ B)
    (hp1 : a1 + a2 + a3 + a4 + a5 + a6 = b1 + b2 + b3 + b4 + b5 + b6)
    (hp2 : a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 = b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2)
    (hp3 : a1^3 + a2^3 + a3^3 + a4^3 + a5^3 + a6^3 = b1^3 + b2^3 + b3^3 + b4^3 + b5^3 + b6^3)
    (hp4 : a1^4 + a2^4 + a3^4 + a4^4 + a5^4 + a6^4 = b1^4 + b2^4 + b3^4 + b4^4 + b5^4 + b6^4)
    (hp5 : a1^5 + a2^5 + a3^5 + a4^5 + a5^5 + a6^5 = b1^5 + b2^5 + b3^5 + b4^5 + b5^5 + b6^5)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt φ (φ1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt φ2 (φ3 t) t)
    (hd4 : ∀ t ∈ Set.Icc A B, HasDerivAt φ3 (φ4 t) t)
    (hd5 : ∀ t ∈ Set.Icc A B, HasDerivAt φ4 (φ5 t) t)
    (hd6 : ∀ t ∈ Set.Icc A B, HasDerivAt φ5 (φ6 t) t)
    (hφ6_nn : ∀ t ∈ Set.Icc A B, 0 ≤ φ6 t) :
    φ b1 + φ b2 + φ b3 + φ b4 + φ b5 + φ b6 ≤ φ a1 + φ a2 + φ a3 + φ a4 + φ a5 + φ a6 := by
  have hb23 : b2 < b3 := lt_trans hb2a2 (lt_of_le_of_lt ha23 ha3b3)
  have hb45 : b4 < b5 := lt_trans hb4a4 (lt_of_le_of_lt ha45 ha5b5)
  rcases exists_quintic_hermite φ φ1 hb12 hb23 hb34 hb45 hb56 with
    ⟨c0, c1, c2, c3, c4, c5, hq1, hq2, hq3, hq4, hq5, hq6, hqm12, hqm34, hqm56⟩
  dsimp only at hq1 hq2 hq3 hq4 hq5 hq6 hqm12 hqm34 hqm56
  let q : ℝ → ℝ := fun t => c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4 + c5*t^5
  let q1 : ℝ → ℝ := fun t => c1 + 2*c2*t + 3*c3*t^2 + 4*c4*t^3 + 5*c5*t^4
  let q2 : ℝ → ℝ := fun t => 2*c2 + 6*c3*t + 12*c4*t^2 + 20*c5*t^3
  let q3 : ℝ → ℝ := fun t => 6*c3 + 24*c4*t + 60*c5*t^2
  let q4 : ℝ → ℝ := fun t => 24*c4 + 120*c5*t
  let q5 : ℝ → ℝ := fun _ => 120*c5
  let ψ : ℝ → ℝ := fun t => φ t - q t
  let ψ1 : ℝ → ℝ := fun t => φ1 t - q1 t
  let ψ2 : ℝ → ℝ := fun t => φ2 t - q2 t
  let ψ3 : ℝ → ℝ := fun t => φ3 t - q3 t
  let ψ4 : ℝ → ℝ := fun t => φ4 t - q4 t
  let ψ5 : ℝ → ℝ := fun t => φ5 t - q5 t
  set eb1 := b1 + b2 + b3 + b4 + b5 + b6
  set eb2 := b1*b2 + b1*b3 + b1*b4 + b1*b5 + b1*b6 + b2*b3 + b2*b4 + b2*b5 + b2*b6 +
             b3*b4 + b3*b5 + b3*b6 + b4*b5 + b4*b6 + b5*b6
  set eb3 := b1*b2*b3 + b1*b2*b4 + b1*b2*b5 + b1*b2*b6 + b1*b3*b4 + b1*b3*b5 + b1*b3*b6 +
             b1*b4*b5 + b1*b4*b6 + b1*b5*b6 + b2*b3*b4 + b2*b3*b5 + b2*b3*b6 + b2*b4*b5 +
             b2*b4*b6 + b2*b5*b6 + b3*b4*b5 + b3*b4*b6 + b3*b5*b6 + b4*b5*b6
  set eb4 := b1*b2*b3*b4 + b1*b2*b3*b5 + b1*b2*b3*b6 + b1*b2*b4*b5 + b1*b2*b4*b6 +
             b1*b2*b5*b6 + b1*b3*b4*b5 + b1*b3*b4*b6 + b1*b3*b5*b6 + b1*b4*b5*b6 +
             b2*b3*b4*b5 + b2*b3*b4*b6 + b2*b3*b5*b6 + b2*b4*b5*b6 + b3*b4*b5*b6
  set eb5 := b1*b2*b3*b4*b5 + b1*b2*b3*b4*b6 + b1*b2*b3*b5*b6 + b1*b2*b4*b5*b6 +
             b1*b3*b4*b5*b6 + b2*b3*b4*b5*b6
  set eb6 := b1*b2*b3*b4*b5*b6
  let Q : ℝ → ℝ := fun t => t^6 - eb1*t^5 + eb2*t^4 - eb3*t^3 + eb4*t^2 - eb5*t + eb6
  let Q1 : ℝ → ℝ := fun t => 6*t^5 - 5*eb1*t^4 + 4*eb2*t^3 - 3*eb3*t^2 + 2*eb4*t - eb5
  let Q2 : ℝ → ℝ := fun t => 30*t^4 - 20*eb1*t^3 + 12*eb2*t^2 - 6*eb3*t + 2*eb4
  let Q3 : ℝ → ℝ := fun t => 120*t^3 - 60*eb1*t^2 + 24*eb2*t - 6*eb3
  let Q4 : ℝ → ℝ := fun t => 360*t^2 - 120*eb1*t + 24*eb2
  let Q5 : ℝ → ℝ := fun t => 720*t - 120*eb1
  have hQ_fac : ∀ t, Q t = (t - b1)*(t - b2)*(t - b3)*(t - b4)*(t - b5)*(t - b6) := fun t => by
    dsimp only [Q, eb1, eb2, eb3, eb4, eb5, eb6]; ring
  have hQ1_fac : ∀ t, Q1 t =
      (t - b2)*(t - b3)*(t - b4)*(t - b5)*(t - b6) + (t - b1)*(t - b3)*(t - b4)*(t - b5)*(t - b6) +
      (t - b1)*(t - b2)*(t - b4)*(t - b5)*(t - b6) + (t - b1)*(t - b2)*(t - b3)*(t - b5)*(t - b6) +
      (t - b1)*(t - b2)*(t - b3)*(t - b4)*(t - b6) + (t - b1)*(t - b2)*(t - b3)*(t - b4)*(t - b5) := fun t => by
    dsimp only [Q1, eb1, eb2, eb3, eb4, eb5]; ring
  have hd_q : ∀ t, HasDerivAt q (q1 t) t := fun t => by
    have d := (((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
      ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)).add
      ((hasDerivAt_pow 4 t).const_mul c4)).add ((hasDerivAt_pow 5 t).const_mul c5)
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q]) |>.congr_deriv ?_
    simp [q1]; ring
  have hd_q1 : ∀ t, HasDerivAt q1 (q2 t) t := fun t => by
    have d := ((((hasDerivAt_const t c1).add ((hasDerivAt_id t).const_mul (2*c2))).add
      ((hasDerivAt_pow 2 t).const_mul (3*c3))).add ((hasDerivAt_pow 3 t).const_mul (4*c4))).add
      ((hasDerivAt_pow 4 t).const_mul (5*c5))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q1]) |>.congr_deriv ?_
    simp [q2]; ring
  have hd_q2 : ∀ t, HasDerivAt q2 (q3 t) t := fun t => by
    have d := (((hasDerivAt_const t (2*c2)).add ((hasDerivAt_id t).const_mul (6*c3))).add
      ((hasDerivAt_pow 2 t).const_mul (12*c4))).add ((hasDerivAt_pow 3 t).const_mul (20*c5))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q2]) |>.congr_deriv ?_
    simp [q3]; ring
  have hd_q3 : ∀ t, HasDerivAt q3 (q4 t) t := fun t => by
    have d := ((hasDerivAt_const t (6*c3)).add ((hasDerivAt_id t).const_mul (24*c4))).add
      ((hasDerivAt_pow 2 t).const_mul (60*c5))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q3]) |>.congr_deriv ?_
    simp [q4]; ring
  have hd_q4 : ∀ t, HasDerivAt q4 (q5 t) t := fun t => by
    have d := (hasDerivAt_const t (24*c4)).add ((hasDerivAt_id t).const_mul (120*c5))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q4]) |>.congr_deriv ?_
    simp [q5]
  have hd_q5 : ∀ t, HasDerivAt q5 0 t := fun t => hasDerivAt_const t (120*c5)
  have hd_Q : ∀ t, HasDerivAt Q (Q1 t) t := fun t => by
    have d := ((((((hasDerivAt_pow 6 t).sub ((hasDerivAt_pow 5 t).const_mul eb1)).add
      ((hasDerivAt_pow 4 t).const_mul eb2)).sub ((hasDerivAt_pow 3 t).const_mul eb3)).add
      ((hasDerivAt_pow 2 t).const_mul eb4)).sub ((hasDerivAt_id t).const_mul eb5)).add (hasDerivAt_const t eb6)
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q]) |>.congr_deriv ?_
    simp [Q1]; ring
  have hd_Q1 : ∀ t, HasDerivAt Q1 (Q2 t) t := fun t => by
    have d := (((((hasDerivAt_pow 5 t).const_mul 6).sub ((hasDerivAt_pow 4 t).const_mul (5*eb1))).add
      ((hasDerivAt_pow 3 t).const_mul (4*eb2))).sub ((hasDerivAt_pow 2 t).const_mul (3*eb3))).add
      ((hasDerivAt_id t).const_mul (2*eb4)) |>.sub (hasDerivAt_const t eb5)
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q1]) |>.congr_deriv ?_
    simp [Q2]; ring
  have hd_Q2 : ∀ t, HasDerivAt Q2 (Q3 t) t := fun t => by
    have d := ((((hasDerivAt_pow 4 t).const_mul 30).sub ((hasDerivAt_pow 3 t).const_mul (20*eb1))).add
      ((hasDerivAt_pow 2 t).const_mul (12*eb2))).sub ((hasDerivAt_id t).const_mul (6*eb3)) |>.add
      (hasDerivAt_const t (2*eb4))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q2]) |>.congr_deriv ?_
    simp [Q3]; ring
  have hd_Q3 : ∀ t, HasDerivAt Q3 (Q4 t) t := fun t => by
    have d := (((hasDerivAt_pow 3 t).const_mul 120).sub ((hasDerivAt_pow 2 t).const_mul (60*eb1))).add
      ((hasDerivAt_id t).const_mul (24*eb2)) |>.sub (hasDerivAt_const t (6*eb3))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q3]) |>.congr_deriv ?_
    simp [Q4]; ring
  have hd_Q4 : ∀ t, HasDerivAt Q4 (Q5 t) t := fun t => by
    have d := (((hasDerivAt_pow 2 t).const_mul 360).sub ((hasDerivAt_id t).const_mul (120*eb1))).add
      (hasDerivAt_const t (24*eb2))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q4]) |>.congr_deriv ?_
    simp [Q5]; ring
  have hd_Q5 : ∀ t, HasDerivAt Q5 720 t := fun t => by
    have d := ((hasDerivAt_id t).const_mul 720).sub (hasDerivAt_const t (120*eb1))
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q5]) |>.congr_deriv ?_
    norm_num
  have hψ_nn : ∀ x ∈ Set.Icc A B,
      (x < b1 ∨ (b2 < x ∧ x < b3) ∨ (b4 < x ∧ x < b5) ∨ b6 < x) → 0 ≤ ψ x := by
    intro x hx hloc
    by_contra hneg; push Not at hneg
    have hQx_pos : 0 < Q x := by
      rw [hQ_fac]
      have hmul : (x - b1)*(x - b2)*(x - b3)*(x - b4)*(x - b5)*(x - b6) =
          ((x - b1)*(x - b2)) * ((x - b3)*(x - b4)) * ((x - b5)*(x - b6)) := by ring
      rw [hmul]
      rcases hloc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith)))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith)))
          (mul_pos (by linarith) (by linarith))
    let K : ℝ := ψ x / Q x
    have hK_neg : K < 0 := div_neg_of_neg_of_pos hneg hQx_pos
    let h : ℝ → ℝ := fun t => ψ t - K * Q t
    let h1 : ℝ → ℝ := fun t => ψ1 t - K * Q1 t
    let h2 : ℝ → ℝ := fun t => ψ2 t - K * Q2 t
    let h3 : ℝ → ℝ := fun t => ψ3 t - K * Q3 t
    let h4 : ℝ → ℝ := fun t => ψ4 t - K * Q4 t
    let h5 : ℝ → ℝ := fun t => ψ5 t - K * Q5 t
    let h6 : ℝ → ℝ := fun t => φ6 t - 720 * K
    have hh1 : ∀ t ∈ Set.Icc A B, HasDerivAt h (h1 t) t := fun t ht => ((hd1 t ht).sub (hd_q t)).sub ((hd_Q t).const_mul K)
    have hh2 : ∀ t ∈ Set.Icc A B, HasDerivAt h1 (h2 t) t := fun t ht => ((hd2 t ht).sub (hd_q1 t)).sub ((hd_Q1 t).const_mul K)
    have hh3 : ∀ t ∈ Set.Icc A B, HasDerivAt h2 (h3 t) t := fun t ht => ((hd3 t ht).sub (hd_q2 t)).sub ((hd_Q2 t).const_mul K)
    have hh4 : ∀ t ∈ Set.Icc A B, HasDerivAt h3 (h4 t) t := fun t ht => ((hd4 t ht).sub (hd_q3 t)).sub ((hd_Q3 t).const_mul K)
    have hh5 : ∀ t ∈ Set.Icc A B, HasDerivAt h4 (h5 t) t := fun t ht => ((hd5 t ht).sub (hd_q4 t)).sub ((hd_Q4 t).const_mul K)
    have hh6 : ∀ t ∈ Set.Icc A B, HasDerivAt h5 (h6 t) t := fun t ht => by
      have := ((hd6 t ht).sub (hd_q5 t)).sub ((hd_Q5 t).const_mul K)
      convert this using 1; dsimp only [h6]; ring
    have hhb1 : h b1 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq1]; ring
    have hhb2 : h b2 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq2]; ring
    have hhb3 : h b3 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq3]; ring
    have hhb4 : h b4 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq4]; ring
    have hhb5 : h b5 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq5]; ring
    have hhb6 : h b6 = 0 := by dsimp only [h, ψ, q]; rw [hQ_fac, hq6]; ring
    have hhx : h x = 0 := by dsimp only [h, K]; field_simp [ne_of_gt hQx_pos]; ring
    have hhm12 : b1 = b2 → h1 b1 = 0 := fun heq => by dsimp only [h1, ψ1, q1]; rw [hQ1_fac, hqm12 heq, heq]; ring
    have hhm34 : b3 = b4 → h1 b3 = 0 := fun heq => by dsimp only [h1, ψ1, q1]; rw [hQ1_fac, hqm34 heq, heq]; ring
    have hhm56 : b5 = b6 → h1 b5 = 0 := fun heq => by dsimp only [h1, ψ1, q1]; rw [hQ1_fac, hqm56 heq, heq]; ring
    have hxi : ∃ ξ ∈ Set.Icc A B, h6 ξ = 0 := by
      rcases hloc with hl | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | hl
      · exact exists_deriv6_zero_no_triple hx.1 (le_of_lt hl) hb12 (le_of_lt hb23) hb34 (le_of_lt hb45) hb56 (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hh1 hh2 hh3 hh4 hh5 hh6 hhx hhb1 hhb2 hhb3 hhb4 hhb5 hhb6
          (fun e => absurd e (ne_of_lt hl)) hhm12 (fun e => absurd e (ne_of_lt hb23)) hhm34
          (fun e => absurd e (ne_of_lt hb45)) hhm56
      · exact exists_deriv6_zero_no_triple (by linarith) hb12 (le_of_lt hl1) (le_of_lt hl2) hb34 (le_of_lt hb45) hb56 (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hh1 hh2 hh3 hh4 hh5 hh6 hhb1 hhb2 hhx hhb3 hhb4 hhb5 hhb6
          hhm12 (fun e => absurd e (ne_of_lt hl1)) (fun e => absurd e (ne_of_lt hl2)) hhm34
          (fun e => absurd e (ne_of_lt hb45)) hhm56
      · exact exists_deriv6_zero_no_triple (by linarith) hb12 (le_of_lt hb23) hb34 (le_of_lt hl1) (le_of_lt hl2) hb56 (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hh1 hh2 hh3 hh4 hh5 hh6 hhb1 hhb2 hhb3 hhb4 hhx hhb5 hhb6
          hhm12 (fun e => absurd e (ne_of_lt hb23)) hhm34 (fun e => absurd e (ne_of_lt hl1))
          (fun e => absurd e (ne_of_lt hl2)) hhm56
      · exact exists_deriv6_zero_no_triple (by linarith) hb12 (le_of_lt hb23) hb34 (le_of_lt hb45) hb56 (le_of_lt hl) hx.2
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hh1 hh2 hh3 hh4 hh5 hh6 hhb1 hhb2 hhb3 hhb4 hhb5 hhb6 hhx
          hhm12 (fun e => absurd e (ne_of_lt hb23)) hhm34 (fun e => absurd e (ne_of_lt hb45))
          hhm56 (fun e => absurd e (ne_of_lt hl))
    rcases hxi with ⟨ξ, hξ, hξ0⟩
    have hnn := hφ6_nn ξ hξ
    dsimp only [h6] at hξ0
    linarith
  have h1 := hψ_nn a1 ⟨hAa1, by linarith⟩ (Or.inl ha1b1)
  have h2 := hψ_nn a2 ⟨by linarith, by linarith⟩ (Or.inr (Or.inl ⟨hb2a2, lt_of_le_of_lt ha23 ha3b3⟩))
  have h3 := hψ_nn a3 ⟨by linarith, by linarith⟩ (Or.inr (Or.inl ⟨lt_of_lt_of_le hb2a2 ha23, ha3b3⟩))
  have h4 := hψ_nn a4 ⟨by linarith, by linarith⟩ (Or.inr (Or.inr (Or.inl ⟨hb4a4, lt_of_le_of_lt ha45 ha5b5⟩)))
  have h5 := hψ_nn a5 ⟨by linarith, by linarith⟩ (Or.inr (Or.inr (Or.inl ⟨lt_of_lt_of_le hb4a4 ha45, ha5b5⟩)))
  have h6 := hψ_nn a6 ⟨by linarith, ha6B⟩ (Or.inr (Or.inr (Or.inr hb6a6)))
  have hq_eq : q a1 + q a2 + q a3 + q a4 + q a5 + q a6 = q b1 + q b2 + q b3 + q b4 + q b5 + q b6 := by
    dsimp only [q]
    linear_combination c1 * hp1 + c2 * hp2 + c3 * hp3 + c4 * hp4 + c5 * hp5
  dsimp only [ψ] at h1 h2 h3 h4 h5 h6
  linarith

end SSRV5
