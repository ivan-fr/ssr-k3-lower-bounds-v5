import SSRV5.Phi3Exact5980

/-!
# Pillar 2: Exact Global Pure-Kernel Ceiling `Φ_{4,2}(u; v) ≤ 305` & Duality with `Φ₃`

Author: Ivan Bešević (Independent Researcher, ORCID 0009-0004-4124-1465)

This module proves the complete Pillar 2 exact integer ceiling `⌈max Φ_{4,2}⌉ = 305`:
1. **`phi42_factored_exact`**: Exact 31-factor identity for `Φ_{4,2}(u₀, u₁, u₂, u₃; v₀, v₁)`.
2. **`phi42_sym_vanishes`**, **`phi42_1D_collapse`**, **`phi42_duality_phi3`** (`Φ_{4,2}(2-3a, a, a, a; 1, 1) = -Φ_{3,1D}(a)`),
   and **`phi42_extremal_barrier_304`** (`304 < Φ_{4,2}(w)` at `a = 160/251`).
3. **Face A Mean-Based 8-AM–GM Peak Cap on `B_{4,2}`**:
   - `phi42_cap_amgm_2d`: 8 three-term AM–GMs collapse 4D → 2D `Φ_{4,2,2D}(a, v₀)`.
   - `phi42_2d_mono_v0`: Single `1 × 1` pure-`Int` 2D Bernstein monotonicity (`by rfl`) on `a ∈ [151/256, 2/3], v₀ ∈ [3a-1, 1]`.
   - `phi42_1d_bernstein_4_ok`: 4-subinterval exact rational Bernstein proof (`by rfl`) of `305 - Φ_{4,2,1D}(a) > 0`.
4. **Two-Face Pure-`Nat` Exterior/Direct Trees (`D = 4096`)**:
   - Face A exterior tree (`4,473` leaves): `phi42_cert_treeA_305_ok` (`by rfl`, ZERO axioms!).
   - Face B direct tree (`4,089` leaves with `4x(S-x) ≤ min(4*xh*xch, sh²)`): `phi42_cert_treeB_305_ok` (`by rfl`, ZERO axioms!).
5. **Global Main Theorems**:
   - **`phi42_exact_global_le_305`**: `∀ u ∈ [0,1]⁴, v ∈ [0,1]², ∑ u = ∑ v > 0 → Φ_{4,2}(u; v) ≤ 305`.
   - **`phi42_exact_integer_ceiling`**: `304 < max Φ_{4,2} ≤ 305`, locking `⌈max Φ_{4,2}⌉ = 305`!
-/

namespace SSRV5

/-! ### Part 1: `(4, 2)` Conjugate Product, Exact 31-Factor Form & Duality with `Φ₃` -/

/-- Normalized `(4, 2)` conjugate product on `u₀ + u₁ + u₂ + u₃ = v₀ + v₁` (all 31 remaining conjugates). -/
def phi42 (u0 u1 u2 u3 v0 v1 : ℝ) : ℝ :=
  ((u0 + u1 + u2 + u3 + v0 + v1) * |u0 + u1 + u2 + u3 + v0 - v1| * |u0 + u1 + u2 + u3 - v0 + v1|) *
  (|u0 + u1 + u2 - u3 + v0 + v1| * |u0 + u1 + u2 - u3 + v0 - v1| *
   |u0 + u1 + u2 - u3 - v0 + v1| * |u0 + u1 + u2 - u3 - v0 - v1|) *
  (|u0 + u1 - u2 + u3 + v0 + v1| * |u0 + u1 - u2 + u3 + v0 - v1| *
   |u0 + u1 - u2 + u3 - v0 + v1| * |u0 + u1 - u2 + u3 - v0 - v1|) *
  (|u0 - u1 + u2 + u3 + v0 + v1| * |u0 - u1 + u2 + u3 + v0 - v1| *
   |u0 - u1 + u2 + u3 - v0 + v1| * |u0 - u1 + u2 + u3 - v0 - v1|) *
  (|u0 - u1 - u2 - u3 + v0 + v1| * |u0 - u1 - u2 - u3 + v0 - v1| *
   |u0 - u1 - u2 - u3 - v0 + v1| * |u0 - u1 - u2 - u3 - v0 - v1|) *
  (|u0 + u1 - u2 - u3 + v0 + v1| * |u0 + u1 - u2 - u3 + v0 - v1| *
   |u0 + u1 - u2 - u3 - v0 + v1| * |u0 + u1 - u2 - u3 - v0 - v1|) *
  (|u0 - u1 + u2 - u3 + v0 + v1| * |u0 - u1 + u2 - u3 + v0 - v1| *
   |u0 - u1 + u2 - u3 - v0 + v1| * |u0 - u1 + u2 - u3 - v0 - v1|) *
  (|u0 - u1 - u2 + u3 + v0 + v1| * |u0 - u1 - u2 + u3 + v0 - v1| *
   |u0 - u1 - u2 + u3 - v0 + v1| * |u0 - u1 - u2 + u3 - v0 - v1|)

/-- Explicit dependency-free 31-factor form of `Φ_{4,2}` on `u₀ + u₁ + u₂ + u₃ = v₀ + v₁`. -/
def phi42Factored (u0 u1 u2 u3 v0 v1 : ℝ) : ℝ :=
  let S := u0 + u1 + u2 + u3
  (8 * S * v0 * v1) *
    ((4 * u0 * (S - u0)) * (4 * |v0 - u0| * |v1 - u0|)) *
    ((4 * u1 * (S - u1)) * (4 * |v0 - u1| * |v1 - u1|)) *
    ((4 * u2 * (S - u2)) * (4 * |v0 - u2| * |v1 - u2|)) *
    ((4 * u3 * (S - u3)) * (4 * |v0 - u3| * |v1 - u3|)) *
    ((4 * (u0 + u1) * (u2 + u3)) * (4 * |v0 - (u2 + u3)| * |v1 - (u2 + u3)|)) *
    ((4 * (u0 + u2) * (u1 + u3)) * (4 * |v0 - (u1 + u3)| * |v1 - (u1 + u3)|)) *
    ((4 * (u0 + u3) * (u1 + u2)) * (4 * |v0 - (u1 + u2)| * |v1 - (u1 + u2)|))

/-- Exact 31-factor representation of `Φ_{4,2}` on `u_i, v_j ≥ 0`, `∑ u_i = v₀ + v₁`. -/
theorem phi42_factored_exact {u0 u1 u2 u3 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (hS : u0 + u1 + u2 + u3 = v0 + v1) :
    phi42 u0 u1 u2 u3 v0 v1 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  set S := u0 + u1 + u2 + u3
  have habs2 : ∀ x : ℝ, |2 * x| = 2 * |x| := fun x => by rw [abs_mul, abs_of_pos (by norm_num)]
  have habs2n : ∀ x : ℝ, |-(2 * x)| = 2 * |x| := fun x => by rw [abs_neg, habs2]
  have habs2p : ∀ x : ℝ, 0 ≤ x → |2 * x| = 2 * x := fun x hx => abs_of_nonneg (by linarith)
  have habs2np : ∀ x : ℝ, 0 ≤ x → |-(2 * x)| = 2 * x := fun x hx => by rw [abs_neg, habs2p x hx]
  dsimp only [phi42, phi42Factored]
  rw [show u0 + u1 + u2 + u3 + v0 + v1 = 2 * S by linarith,
      show u0 + u1 + u2 + u3 + v0 - v1 = 2 * v0 by linarith,
      show u0 + u1 + u2 + u3 - v0 + v1 = 2 * v1 by linarith,
      show u0 + u1 + u2 - u3 + v0 + v1 = 2 * (S - u3) by linarith,
      show u0 + u1 + u2 - u3 + v0 - v1 = 2 * (v0 - u3) by linarith,
      show u0 + u1 + u2 - u3 - v0 + v1 = 2 * (v1 - u3) by linarith,
      show u0 + u1 + u2 - u3 - v0 - v1 = -(2 * u3) by linarith,
      show u0 + u1 - u2 + u3 + v0 + v1 = 2 * (S - u2) by linarith,
      show u0 + u1 - u2 + u3 + v0 - v1 = 2 * (v0 - u2) by linarith,
      show u0 + u1 - u2 + u3 - v0 + v1 = 2 * (v1 - u2) by linarith,
      show u0 + u1 - u2 + u3 - v0 - v1 = -(2 * u2) by linarith,
      show u0 - u1 + u2 + u3 + v0 + v1 = 2 * (S - u1) by linarith,
      show u0 - u1 + u2 + u3 + v0 - v1 = 2 * (v0 - u1) by linarith,
      show u0 - u1 + u2 + u3 - v0 + v1 = 2 * (v1 - u1) by linarith,
      show u0 - u1 + u2 + u3 - v0 - v1 = -(2 * u1) by linarith,
      show u0 - u1 - u2 - u3 + v0 + v1 = 2 * u0 by linarith,
      show u0 - u1 - u2 - u3 + v0 - v1 = -(2 * (v1 - u0)) by linarith,
      show u0 - u1 - u2 - u3 - v0 + v1 = -(2 * (v0 - u0)) by linarith,
      show u0 - u1 - u2 - u3 - v0 - v1 = -(2 * (S - u0)) by linarith,
      show u0 + u1 - u2 - u3 + v0 + v1 = 2 * (u0 + u1) by linarith,
      show u0 + u1 - u2 - u3 + v0 - v1 = 2 * (v0 - (u2 + u3)) by linarith,
      show u0 + u1 - u2 - u3 - v0 + v1 = 2 * (v1 - (u2 + u3)) by linarith,
      show u0 + u1 - u2 - u3 - v0 - v1 = -(2 * (u2 + u3)) by linarith,
      show u0 - u1 + u2 - u3 + v0 + v1 = 2 * (u0 + u2) by linarith,
      show u0 - u1 + u2 - u3 + v0 - v1 = 2 * (v0 - (u1 + u3)) by linarith,
      show u0 - u1 + u2 - u3 - v0 + v1 = 2 * (v1 - (u1 + u3)) by linarith,
      show u0 - u1 + u2 - u3 - v0 - v1 = -(2 * (u1 + u3)) by linarith,
      show u0 - u1 - u2 + u3 + v0 + v1 = 2 * (u0 + u3) by linarith,
      show u0 - u1 - u2 + u3 + v0 - v1 = 2 * (v0 - (u1 + u2)) by linarith,
      show u0 - u1 - u2 + u3 - v0 + v1 = 2 * (v1 - (u1 + u2)) by linarith,
      show u0 - u1 - u2 + u3 - v0 - v1 = -(2 * (u1 + u2)) by linarith]
  rw [habs2p v0 hv0, habs2p v1 hv1,
      habs2p (S - u3) (by dsimp only [S]; linarith), habs2 (v0 - u3), habs2 (v1 - u3), habs2np u3 hu3,
      habs2p (S - u2) (by dsimp only [S]; linarith), habs2 (v0 - u2), habs2 (v1 - u2), habs2np u2 hu2,
      habs2p (S - u1) (by dsimp only [S]; linarith), habs2 (v0 - u1), habs2 (v1 - u1), habs2np u1 hu1,
      habs2p u0 hu0, habs2n (v1 - u0), habs2n (v0 - u0), habs2np (S - u0) (by dsimp only [S]; linarith),
      habs2p (u0 + u1) (by linarith), habs2 (v0 - (u2 + u3)), habs2 (v1 - (u2 + u3)), habs2np (u2 + u3) (by linarith),
      habs2p (u0 + u2) (by linarith), habs2 (v0 - (u1 + u3)), habs2 (v1 - (u1 + u3)), habs2np (u1 + u3) (by linarith),
      habs2p (u0 + u3) (by linarith), habs2 (v0 - (u1 + u2)), habs2 (v1 - (u1 + u2)), habs2np (u1 + u2) (by linarith)]
  dsimp only [S]; ring

/-- Spontaneous symmetry breaking: `(1/2, 1/2, 1/2, 1/2; 1, 1)` vanishes identically. -/
theorem phi42_sym_vanishes : phi42 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 = 0 := by
  dsimp only [phi42]; norm_num

/-- Exact 1D `(4, 2)` extremizer polynomial `Φ_{4,2,1D}(a) = -Φ_{3,1D}(a)` on `a ∈ [1/2, 2/3]`. -/
def phi42_1D (a : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ 38 * a ^ 7 * (2 - a) ^ 3 * (1 - a) ^ 9 * (2 - 3 * a) * (3 * a - 1) ^ 2 * (2 * a - 1) ^ 6

/-- Exact 31-factor collapse along `(2 - 3a, a, a, a; 1, 1)` for `a ∈ [1/2, 2/3]`. -/
theorem phi42_1D_collapse {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 2 / 3) :
    phi42 (2 - 3 * a) a a a 1 1 = phi42_1D a := by
  rw [phi42_factored_exact (by linarith) (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by ring)]
  dsimp only [phi42Factored, phi42_1D]
  rw [show (2 - 3 * a) + a + a + a = 2 by ring,
      show 1 - (2 - 3 * a) = 3 * a - 1 by ring,
      show 1 - (a + a) = -(2 * a - 1) by ring,
      show 2 - 3 * a + a = 2 * (1 - a) by ring,
      abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 3 * a - 1),
      abs_of_nonneg (by linarith : 0 ≤ 1 - a),
      abs_of_nonneg (by linarith : 0 ≤ 2 * a - 1)]
  ring

/-- Exact `(4, 2) ↔ (3, 3)` polynomial duality: `Φ_{4,2,1D}(a) = -Φ_{3,1D}(a)`. -/
theorem phi42_duality_phi3 (a : ℝ) : phi42_1D a = -phi3_1D a := by
  dsimp only [phi42_1D, phi3_1D]; ring

/-- Certified `(4, 2)` extremal lower barrier: `304 < Φ_{4,2}(w)` at `a = 160 / 251`. -/
theorem phi42_extremal_barrier_304 :
    (304 : ℝ) < phi42 (2 - 3 * (160 / 251)) (160 / 251) (160 / 251) (160 / 251) 1 1 := by
  rw [phi42_1D_collapse (by norm_num) (by norm_num)]
  dsimp only [phi42_1D]; norm_num

private lemma phi42Factored_nonneg {u0 u1 u2 u3 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) :
    0 ≤ phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]
  have h1 : 0 ≤ u0 + u1 + u2 + u3 - u0 := by linarith
  have h2 : 0 ≤ u0 + u1 + u2 + u3 - u1 := by linarith
  have h3 : 0 ≤ u0 + u1 + u2 + u3 - u2 := by linarith
  have h4 : 0 ≤ u0 + u1 + u2 + u3 - u3 := by linarith
  positivity

private lemma phi42Factored_scale {c : ℝ} (hc : 0 < c) (u0 u1 u2 u3 v0 v1 : ℝ) :
    phi42Factored (c * u0) (c * u1) (c * u2) (c * u3) (c * v0) (c * v1) =
      c ^ 31 * phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]
  have hc_abs : |c| = c := abs_of_pos hc
  have h1 : ∀ a b : ℝ, |c * a - c * b| = c * |a - b| := fun a b => by
    rw [show c * a - c * b = c * (a - b) by ring, abs_mul, hc_abs]
  have h2 : ∀ a b d : ℝ, |c * a - (c * b + c * d)| = c * |a - (b + d)| := fun a b d => by
    rw [show c * a - (c * b + c * d) = c * (a - (b + d)) by ring, abs_mul, hc_abs]
  simp_rw [h1, h2]; ring

private lemma phi42Factored_swap_v (u0 u1 u2 u3 v0 v1 : ℝ) :
    phi42Factored u0 u1 u2 u3 v1 v0 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]; ring

private lemma phi42Factored_swap_u01 {u0 u1 u2 u3 v0 v1 : ℝ}
    (hS : u0 + u1 + u2 + u3 = v0 + v1) :
    phi42Factored u1 u0 u2 u3 v0 v1 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]
  rw [show u1 + u0 + u2 + u3 = u0 + u1 + u2 + u3 by ring,
      show u1 + u0 = u0 + u1 by ring,
      show v0 - (u0 + u3) = -(v1 - (u1 + u2)) by linarith,
      show v1 - (u0 + u3) = -(v0 - (u1 + u2)) by linarith,
      show v0 - (u0 + u2) = -(v1 - (u1 + u3)) by linarith,
      show v1 - (u0 + u2) = -(v0 - (u1 + u3)) by linarith]
  simp only [abs_neg]; ring

private lemma phi42Factored_swap_u12 (u0 u1 u2 u3 v0 v1 : ℝ) :
    phi42Factored u0 u2 u1 u3 v0 v1 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]
  rw [show u0 + u2 + u1 + u3 = u0 + u1 + u2 + u3 by ring, show u2 + u1 = u1 + u2 by ring]; ring

private lemma phi42Factored_swap_u23 (u0 u1 u2 u3 v0 v1 : ℝ) :
    phi42Factored u0 u1 u3 u2 v0 v1 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  dsimp only [phi42Factored]
  rw [show u0 + u1 + u3 + u2 = u0 + u1 + u2 + u3 by ring, show u3 + u2 = u2 + u3 by ring]; ring

private lemma exists_sorted4_u {u0 u1 u2 u3 v0 v1 : ℝ} (hS : u0 + u1 + u2 + u3 = v0 + v1) :
    ∃ a0 a1 a2 a3 : ℝ, a0 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧
      (a0 = u0 ∨ a0 = u1 ∨ a0 = u2 ∨ a0 = u3) ∧ (a1 = u0 ∨ a1 = u1 ∨ a1 = u2 ∨ a1 = u3) ∧
      (a2 = u0 ∨ a2 = u1 ∨ a2 = u2 ∨ a2 = u3) ∧ (a3 = u0 ∨ a3 = u1 ∨ a3 = u2 ∨ a3 = u3) ∧
      a0 + a1 + a2 + a3 = u0 + u1 + u2 + u3 ∧
      phi42Factored a0 a1 a2 a3 v0 v1 = phi42Factored u0 u1 u2 u3 v0 v1 := by
  have sort3 : ∀ x0 x1 x2 x3 : ℝ, x0 + x1 + x2 + x3 = v0 + v1 →
      ∃ y0 y1 y2 : ℝ, y0 ≤ y1 ∧ y1 ≤ y2 ∧
        (y0 = x0 ∨ y0 = x1 ∨ y0 = x2) ∧ (y1 = x0 ∨ y1 = x1 ∨ y1 = x2) ∧ (y2 = x0 ∨ y2 = x1 ∨ y2 = x2) ∧
        y0 + y1 + y2 + x3 = x0 + x1 + x2 + x3 ∧
        phi42Factored y0 y1 y2 x3 v0 v1 = phi42Factored x0 x1 x2 x3 v0 v1 := by
    intro x0 x1 x2 x3 hs
    rcases le_total x0 x1 with h01 | h10
    · rcases le_total x1 x2 with h12 | h21
      · exact ⟨x0, x1, x2, h01, h12, by tauto, by tauto, by tauto, rfl, rfl⟩
      · rcases le_total x0 x2 with h02 | h20
        · exact ⟨x0, x2, x1, h02, h21, by tauto, by tauto, by tauto, by ring, phi42Factored_swap_u12 _ _ _ _ _ _⟩
        · refine ⟨x2, x0, x1, h20, h01, by tauto, by tauto, by tauto, by ring, ?_⟩
          rw [phi42Factored_swap_u01 (by linarith), phi42Factored_swap_u12]
    · rcases le_total x0 x2 with h02 | h20
      · exact ⟨x1, x0, x2, h10, h02, by tauto, by tauto, by tauto, by ring, phi42Factored_swap_u01 hs⟩
      · rcases le_total x1 x2 with h12 | h21
        · refine ⟨x1, x2, x0, h12, h20, by tauto, by tauto, by tauto, by ring, ?_⟩
          rw [phi42Factored_swap_u12, phi42Factored_swap_u01 hs]
        · refine ⟨x2, x1, x0, h21, h10, by tauto, by tauto, by tauto, by ring, ?_⟩
          rw [phi42Factored_swap_u01 (by linarith), phi42Factored_swap_u12, phi42Factored_swap_u01 hs]
  obtain ⟨b0, b1, b2, hb01, hb12, hb0m, hb1m, hb2m, hSb, hfb⟩ := sort3 u0 u1 u2 u3 hS
  have hmem3 : ∀ {x : ℝ}, (x = u0 ∨ x = u1 ∨ x = u2) → (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) := by
    intro x h; rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  rcases le_total b2 u3 with hle | hge
  · exact ⟨b0, b1, b2, u3, hb01, hb12, hle,
      hmem3 hb0m, hmem3 hb1m, hmem3 hb2m, Or.inr (Or.inr (Or.inr rfl)), hSb, hfb⟩
  · obtain ⟨c0, c1, c2, hc01, hc12, hc0m, hc1m, hc2m, hSc, hfc⟩ := sort3 b0 b1 u3 b2 (by linarith)
    have hc2_le : c2 ≤ b2 := by rcases hc2m with rfl | rfl | rfl <;> linarith
    have hmem_c : ∀ {x : ℝ}, (x = b0 ∨ x = b1 ∨ x = u3) → (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) := by
      intro x h; rcases h with rfl | rfl | rfl
      · exact hmem3 hb0m
      · exact hmem3 hb1m
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact ⟨c0, c1, c2, b2, hc01, hc12, hc2_le,
      hmem_c hc0m, hmem_c hc1m, hmem_c hc2m, hmem3 hb2m, by linarith,
      by rw [hfc, phi42Factored_swap_u23, hfb]⟩

/-! ### Part 2: Face A Mean-Based 8-AM–GM Peak Cap `B_{4,2}` (4D → 2D → 1D → 4-Subinterval Bernstein) -/

private lemma am3_div42 {x y z m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : x + y + z = 3 * m) : x * y * z ≤ m ^ 3 := by
  have h : (x + y + z) ^ 3 - 27 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
      3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  have h2 : 0 ≤ 3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by positivity
  rw [hm] at h h1
  have h27 : (3 * m) ^ 3 = 27 * m ^ 3 := by ring
  rw [h27] at h
  linarith only [h, h1, h2]

/-- Reduced 2D Face A profile `Φ_{4,2,2D}(a, v₀) = Φ_{4,2}(1 + v₀ - 3a, a, a, a; v₀, 1)`. -/
def phi42_2D (a v : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ 34 * a ^ 7 * (1 - a) ^ 3 * (3 * a - 1) * (2 * a - 1) ^ 3 *
    ((1 + v) * v * (1 + v - 3 * a) * (3 * a - v) *
     (1 + v - a) ^ 3 * (v - a) ^ 3 * (1 + v - 2 * a) ^ 3 * (2 * a - v) ^ 3)

/-- **STEP 2a (4D → 2D via 8 three-term AM–GMs)**:
    On the Face A peak cap `B_{4,2}`, `phi42Factored u0 u1 u2 u3 v0 1 ≤ phi42_2D ((u1+u2+u3)/3) v0`. -/
theorem phi42_cap_amgm_2d {u0 u1 u2 u3 v0 : ℝ}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv0 : 0 ≤ v0) (hv01 : v0 ≤ 1)
    (hS : u0 + u1 + u2 + u3 = v0 + 1)
    (hcap1 : 1 ≤ u1 + u2) (_hcap2 : u3 ≤ v0) :
    phi42Factored u0 u1 u2 u3 v0 1 ≤ phi42_2D ((u1 + u2 + u3) / 3) v0 := by
  set a := (u1 + u2 + u3) / 3
  have h3a : u1 + u2 + u3 = 3 * a := by dsimp only [a]; ring
  have hu0_eq : u0 = 1 + v0 - 3 * a := by linarith
  have hSv : u0 + u1 + u2 + u3 = 1 + v0 := by linarith
  have hu1 : 0 ≤ u1 := by linarith
  have hu2 : 0 ≤ u2 := by linarith
  have hu3_nn : 0 ≤ u3 := by linarith
  have h3a1 : 0 ≤ 3 * a - 1 := by linarith
  have h3av : 0 ≤ 3 * a - v0 := by linarith
  have h_v0_u1 : 0 ≤ v0 - u1 := by linarith
  have h_v0_u2 : 0 ≤ v0 - u2 := by linarith
  have h_v0_u3 : 0 ≤ v0 - u3 := by linarith
  have h_1_u1 : 0 ≤ 1 - u1 := by linarith
  have h_1_u2 : 0 ≤ 1 - u2 := by linarith
  have h_1_u3 : 0 ≤ 1 - u3 := by linarith
  have h_su1 : 0 ≤ 1 + v0 - u1 := by linarith
  have h_su2 : 0 ≤ 1 + v0 - u2 := by linarith
  have h_su3 : 0 ≤ 1 + v0 - u3 := by linarith
  have h_p23_v0 : 0 ≤ (u2 + u3) - v0 := by linarith
  have h_p13_v0 : 0 ≤ (u1 + u3) - v0 := by linarith
  have h_p12_v0 : 0 ≤ (u1 + u2) - v0 := by linarith
  have h_p23_1 : 0 ≤ (u2 + u3) - 1 := by linarith
  have h_p13_1 : 0 ≤ (u1 + u3) - 1 := by linarith
  have h_p12_1 : 0 ≤ (u1 + u2) - 1 := by linarith
  have h_u01 : 0 ≤ u0 + u1 := by linarith
  have h_u02 : 0 ≤ u0 + u2 := by linarith
  have h_u03 : 0 ≤ u0 + u3 := by linarith
  have h_u23 : 0 ≤ u2 + u3 := by linarith
  have h_u13 : 0 ≤ u1 + u3 := by linarith
  have h_u12 : 0 ≤ u1 + u2 := by linarith
  have hphi_eq : phi42Factored u0 u1 u2 u3 v0 1 =
      (8 * (1 + v0) * v0 * (4 * u0 * (3 * a)) * (4 * (3 * a - 1) * (3 * a - v0)) * (16 : ℝ) ^ 6) *
      (u1 * u2 * u3) *
      ((1 + v0 - u1) * (1 + v0 - u2) * (1 + v0 - u3)) *
      ((v0 - u1) * (v0 - u2) * (v0 - u3)) *
      ((1 - u1) * (1 - u2) * (1 - u3)) *
      ((u0 + u1) * (u0 + u2) * (u0 + u3)) *
      ((u2 + u3) * (u1 + u3) * (u1 + u2)) *
      (((u2 + u3) - v0) * ((u1 + u3) - v0) * ((u1 + u2) - v0)) *
      (((u2 + u3) - 1) * ((u1 + u3) - 1) * ((u1 + u2) - 1)) := by
    dsimp only [phi42Factored]
    rw [hSv,
        show 1 + v0 - u0 = 3 * a by linarith,
        show |v0 - u0| = 3 * a - 1 by rw [show v0 - u0 = 3 * a - 1 by linarith, abs_of_nonneg h3a1],
        show |1 - u0| = 3 * a - v0 by rw [show 1 - u0 = 3 * a - v0 by linarith, abs_of_nonneg h3av],
        abs_of_nonneg h_v0_u1, abs_of_nonneg h_1_u1,
        abs_of_nonneg h_v0_u2, abs_of_nonneg h_1_u2,
        abs_of_nonneg h_v0_u3, abs_of_nonneg h_1_u3,
        show |v0 - (u2 + u3)| = (u2 + u3) - v0 by rw [abs_sub_comm, abs_of_nonneg h_p23_v0],
        show |1 - (u2 + u3)| = (u2 + u3) - 1 by rw [abs_sub_comm, abs_of_nonneg h_p23_1],
        show |v0 - (u1 + u3)| = (u1 + u3) - v0 by rw [abs_sub_comm, abs_of_nonneg h_p13_v0],
        show |1 - (u1 + u3)| = (u1 + u3) - 1 by rw [abs_sub_comm, abs_of_nonneg h_p13_1],
        show |v0 - (u1 + u2)| = (u1 + u2) - v0 by rw [abs_sub_comm, abs_of_nonneg h_p12_v0],
        show |1 - (u1 + u2)| = (u1 + u2) - 1 by rw [abs_sub_comm, abs_of_nonneg h_p12_1]]
    generalize 1 + v0 - u1 = s1; generalize 1 + v0 - u2 = s2; generalize 1 + v0 - u3 = s3
    generalize v0 - u1 = b1; generalize v0 - u2 = b2; generalize v0 - u3 = b3
    generalize 1 - u1 = c1; generalize 1 - u2 = c2; generalize 1 - u3 = c3
    generalize u0 + u1 = d1; generalize u0 + u2 = d2; generalize u0 + u3 = d3
    generalize (u2 + u3) - v0 = e1; generalize (u1 + u3) - v0 = e2; generalize (u1 + u2) - v0 = e3
    generalize (u2 + u3) - 1 = f1; generalize (u1 + u3) - 1 = f2; generalize (u1 + u2) - 1 = f3
    generalize u2 + u3 = p1; generalize u1 + u3 = p2; generalize u1 + u2 = p3
    generalize 8 * (1 + v0) * v0 = q0; generalize 4 * u0 * (3 * a) = q1; generalize 4 * (3 * a - 1) * (3 * a - v0) = q2
    ring
  have g1 : u1 * u2 * u3 ≤ a ^ 3 := am3_div42 hu1 hu2 hu3_nn h3a
  have g2 : (1 + v0 - u1) * (1 + v0 - u2) * (1 + v0 - u3) ≤ (1 + v0 - a) ^ 3 :=
    am3_div42 h_su1 h_su2 h_su3 (by linarith only [h3a])
  have g3 : (v0 - u1) * (v0 - u2) * (v0 - u3) ≤ (v0 - a) ^ 3 :=
    am3_div42 h_v0_u1 h_v0_u2 h_v0_u3 (by linarith only [h3a])
  have g4 : (1 - u1) * (1 - u2) * (1 - u3) ≤ (1 - a) ^ 3 :=
    am3_div42 h_1_u1 h_1_u2 h_1_u3 (by linarith only [h3a])
  have g5 : (u0 + u1) * (u0 + u2) * (u0 + u3) ≤ (1 + v0 - 2 * a) ^ 3 :=
    am3_div42 h_u01 h_u02 h_u03 (by linarith only [h3a, hu0_eq])
  have g6 : (u2 + u3) * (u1 + u3) * (u1 + u2) ≤ (2 * a) ^ 3 :=
    am3_div42 h_u23 h_u13 h_u12 (by linarith only [h3a])
  have g7 : ((u2 + u3) - v0) * ((u1 + u3) - v0) * ((u1 + u2) - v0) ≤ (2 * a - v0) ^ 3 :=
    am3_div42 h_p23_v0 h_p13_v0 h_p12_v0 (by linarith only [h3a])
  have g8 : ((u2 + u3) - 1) * ((u1 + u3) - 1) * ((u1 + u2) - 1) ≤ (2 * a - 1) ^ 3 :=
    am3_div42 h_p23_1 h_p13_1 h_p12_1 (by linarith only [h3a])
  have hpre_nn : 0 ≤ 8 * (1 + v0) * v0 * (4 * u0 * (3 * a)) * (4 * (3 * a - 1) * (3 * a - v0)) * (16 : ℝ) ^ 6 := by
    have ha_nn : 0 ≤ a := by linarith only [hu1, hu2, hu3_nn, h3a]
    positivity
  have hprod_le :
      (8 * (1 + v0) * v0 * (4 * u0 * (3 * a)) * (4 * (3 * a - 1) * (3 * a - v0)) * (16 : ℝ) ^ 6) *
      (u1 * u2 * u3) * ((1 + v0 - u1) * (1 + v0 - u2) * (1 + v0 - u3)) *
      ((v0 - u1) * (v0 - u2) * (v0 - u3)) * ((1 - u1) * (1 - u2) * (1 - u3)) *
      ((u0 + u1) * (u0 + u2) * (u0 + u3)) * ((u2 + u3) * (u1 + u3) * (u1 + u2)) *
      (((u2 + u3) - v0) * ((u1 + u3) - v0) * ((u1 + u2) - v0)) *
      (((u2 + u3) - 1) * ((u1 + u3) - 1) * ((u1 + u2) - 1)) ≤
      (8 * (1 + v0) * v0 * (4 * u0 * (3 * a)) * (4 * (3 * a - 1) * (3 * a - v0)) * (16 : ℝ) ^ 6) *
      a ^ 3 * (1 + v0 - a) ^ 3 * (v0 - a) ^ 3 * (1 - a) ^ 3 *
      (1 + v0 - 2 * a) ^ 3 * (2 * a) ^ 3 * (2 * a - v0) ^ 3 * (2 * a - 1) ^ 3 := by
    have step : ∀ {A B x y : ℝ}, 0 ≤ A → 0 ≤ x → A ≤ B → x ≤ y → A * x ≤ B * y :=
      fun hA hx hAB hxy => mul_le_mul hAB hxy hx (le_trans hA hAB)
    have nn1 : 0 ≤ u1 * u2 * u3 := mul_nonneg (mul_nonneg hu1 hu2) hu3_nn
    have nn2 : 0 ≤ (1 + v0 - u1) * (1 + v0 - u2) * (1 + v0 - u3) := mul_nonneg (mul_nonneg h_su1 h_su2) h_su3
    have nn3 : 0 ≤ (v0 - u1) * (v0 - u2) * (v0 - u3) := mul_nonneg (mul_nonneg h_v0_u1 h_v0_u2) h_v0_u3
    have nn4 : 0 ≤ (1 - u1) * (1 - u2) * (1 - u3) := mul_nonneg (mul_nonneg h_1_u1 h_1_u2) h_1_u3
    have nn5 : 0 ≤ (u0 + u1) * (u0 + u2) * (u0 + u3) := mul_nonneg (mul_nonneg h_u01 h_u02) h_u03
    have nn6 : 0 ≤ (u2 + u3) * (u1 + u3) * (u1 + u2) := mul_nonneg (mul_nonneg h_u23 h_u13) h_u12
    have nn7 : 0 ≤ ((u2 + u3) - v0) * ((u1 + u3) - v0) * ((u1 + u2) - v0) := mul_nonneg (mul_nonneg h_p23_v0 h_p13_v0) h_p12_v0
    have nn8 : 0 ≤ ((u2 + u3) - 1) * ((u1 + u3) - 1) * ((u1 + u2) - 1) := mul_nonneg (mul_nonneg h_p23_1 h_p13_1) h_p12_1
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
  dsimp only [phi42_2D]
  rw [hu0_eq]
  generalize 1 + v0 - 3 * a = t0; generalize 1 + v0 - 2 * a = t1; generalize 1 + v0 - a = t2
  generalize 1 + v0 = t3; generalize 3 * a - 1 = t4; generalize 3 * a - v0 = t5
  generalize v0 - a = t6; generalize 2 * a - v0 = t7; generalize 1 - a = t8; generalize 2 * a - 1 = t9
  ring

/-! #### Step 2b: Exact 2D Monotonicity `∂_v Φ_{4,2,2D}(a, v) ≥ 0` via Single `1 × 1` 2D Bernstein (`by rfl`) -/

private def p42L0 : List (List ℤ) := [[1359, 177], [177, -177]]  -- 768*(1 + v)
private def p42L1 : List (List ℤ) := [[591, 177], [177, -177]]   -- 768*v
private def p42L2 : List (List ℤ) := [[0, 177], [0, -177]]       -- 768*(1 + v - 3a)
private def p42L3 : List (List ℤ) := [[768, -177], [0, 177]]     -- 768*(3a - v)
private def p42L4 : List (List ℤ) := [[906, 177], [118, -177]]   -- 768*(1 + v - a)
private def p42L5 : List (List ℤ) := [[138, 177], [118, -177]]   -- 768*(v - a)
private def p42L6 : List (List ℤ) := [[453, 177], [59, -177]]    -- 768*(1 + v - 2a)
private def p42L7 : List (List ℤ) := [[315, -177], [-59, 177]]   -- 768*(2a - v)

private def p2Mul7_42 (a b c d e f g : List (List ℤ)) : List (List ℤ) :=
  poly2DMul (poly2DMul (poly2DMul (poly2DMul (poly2DMul (poly2DMul a b) c) d) e) f) g

private def phi42MonoPoly2D : List (List ℤ) :=
  poly2DAdd (poly2DScale 1 (p2Mul7_42 p42L1 p42L2 p42L3 p42L4 p42L5 p42L6 p42L7))
  (poly2DAdd (poly2DScale 1 (p2Mul7_42 p42L0 p42L2 p42L3 p42L4 p42L5 p42L6 p42L7))
  (poly2DAdd (poly2DScale 1 (p2Mul7_42 p42L0 p42L1 p42L3 p42L4 p42L5 p42L6 p42L7))
  (poly2DAdd (poly2DScale (-1) (p2Mul7_42 p42L0 p42L1 p42L2 p42L4 p42L5 p42L6 p42L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7_42 p42L0 p42L1 p42L2 p42L3 p42L5 p42L6 p42L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7_42 p42L0 p42L1 p42L2 p42L3 p42L4 p42L6 p42L7))
  (poly2DAdd (poly2DScale 3 (p2Mul7_42 p42L0 p42L1 p42L2 p42L3 p42L4 p42L5 p42L7))
             (poly2DScale (-3) (p2Mul7_42 p42L0 p42L1 p42L2 p42L3 p42L4 p42L5 p42L6))))))))

private lemma phi42MonoPoly2D_lenX : phi42MonoPoly2D.length ≤ 7 + 1 := by decide
private lemma phi42MonoPoly2D_lenY : ∀ r ∈ phi42MonoPoly2D, r.length ≤ 7 + 1 := by decide

/-- Pure-`Int` 2D Bernstein certificate for `∂_v Φ_{4,2,2D} > 0` on `a ∈ [151/256, 2/3], v ∈ [3a-1, 1]`. -/
theorem phi42_mono_2d_bern_ok : checkBern2DNonneg phi42MonoPoly2D 7 7 = true := by rfl

private lemma hasDerivAt_lin42 (c m a : ℝ) :
    HasDerivAt (fun x : ℝ => c + m * x) m a := by
  have h := (hasDerivAt_const a c).add ((hasDerivAt_id a).const_mul m)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
  simp

private lemma hasDerivAt_lin_pow42 (c m a : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => (c + m * x) ^ n) ((n : ℝ) * (c + m * a) ^ (n - 1) * m) a :=
  (hasDerivAt_lin42 c m a).pow n

/-- **STEP 2b (2D → 1D Monotonicity)**:
    For all `a ∈ [151/256, 2/3]` and `v ∈ [3a - 1, 1]`, `phi42_2D a v ≤ phi42_1D a`. -/
theorem phi42_2d_mono_v0 {a v : ℝ}
    (ha0 : 151 / 256 ≤ a) (ha1 : a ≤ 2 / 3)
    (hv0 : 3 * a - 1 ≤ v) (hv1 : v ≤ 1) :
    phi42_2D a v ≤ phi42_1D a := by
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
  · have hv_eq : v = 1 := by linarith
    rw [hv_eq]; dsimp only [phi42_2D, phi42_1D]; norm_num
  · let g : ℝ → ℝ := fun t =>
      (1 + t) * t * (1 + t - 3 * a) * (3 * a - t) *
      (1 + t - a) ^ 3 * (t - a) ^ 3 * (1 + t - 2 * a) ^ 3 * (2 * a - t) ^ 3
    let N : ℝ → ℝ := fun t =>
      let l0 := 1 + t; let l1 := t; let l2 := 1 + t - 3 * a; let l3 := 3 * a - t
      let l4 := 1 + t - a; let l5 := t - a; let l6 := 1 + t - 2 * a; let l7 := 2 * a - t
       (1) * (l1 * l2 * l3 * l4 * l5 * l6 * l7) +
       (1) * (l0 * l2 * l3 * l4 * l5 * l6 * l7) +
       (1) * (l0 * l1 * l3 * l4 * l5 * l6 * l7) +
      (-1) * (l0 * l1 * l2 * l4 * l5 * l6 * l7) +
       (3) * (l0 * l1 * l2 * l3 * l5 * l6 * l7) +
       (3) * (l0 * l1 * l2 * l3 * l4 * l6 * l7) +
       (3) * (l0 * l1 * l2 * l3 * l4 * l5 * l7) +
      (-3) * (l0 * l1 * l2 * l3 * l4 * l5 * l6)
    let g' : ℝ → ℝ := fun t =>
      ((1 + t - a) ^ 2 * (t - a) ^ 2 * (1 + t - 2 * a) ^ 2 * (2 * a - t) ^ 2) * N t
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have d0 : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
        (hasDerivAt_lin42 1 1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have d1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have d2 : HasDerivAt (fun x : ℝ => 1 + x - 3 * a) 1 t :=
        (hasDerivAt_lin42 (1 - 3 * a) 1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have d3 : HasDerivAt (fun x : ℝ => 3 * a - x) (-1) t :=
        (hasDerivAt_lin42 (3 * a) (-1) t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have d4 : HasDerivAt (fun x : ℝ => (1 + x - a) ^ 3) (3 * (1 + t - a) ^ 2) t :=
        (hasDerivAt_lin_pow42 (1 - a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
          |>.congr_deriv (by norm_num; ring)
      have d5 : HasDerivAt (fun x : ℝ => (x - a) ^ 3) (3 * (t - a) ^ 2) t :=
        (hasDerivAt_lin_pow42 (-a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
          |>.congr_deriv (by norm_num; ring)
      have d6 : HasDerivAt (fun x : ℝ => (1 + x - 2 * a) ^ 3) (3 * (1 + t - 2 * a) ^ 2) t :=
        (hasDerivAt_lin_pow42 (1 - 2 * a) 1 t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
          |>.congr_deriv (by norm_num; ring)
      have d7 : HasDerivAt (fun x : ℝ => (2 * a - x) ^ 3) (-(3 * (2 * a - t) ^ 2)) t :=
        (hasDerivAt_lin_pow42 (2 * a) (-1) t 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
          |>.congr_deriv (by norm_num; ring)
      have dall := ((((((d0.mul d1).mul d2).mul d3).mul d4).mul d5).mul d6).mul d7
      refine dall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      simp only [Pi.mul_apply]; dsimp only [g', N]
      generalize 1 + t - 3 * a = l2; generalize 1 + t - 2 * a = l6; generalize 1 + t - a = l4
      generalize 1 + t = l0; generalize 3 * a - t = l3; generalize t - a = l5; generalize 2 * a - t = l7
      ring
    have hg'_nn : ∀ t ∈ Set.Icc (3 * a - 1) 1, 0 ≤ g' t := by
      intro t ⟨ht0, ht1⟩
      have h2m3a_pos : 0 < 2 - 3 * a := by linarith
      set x := (768 * a - 453) / 59
      set y := (t - (3 * a - 1)) / (2 - 3 * a)
      have hx0 : 0 ≤ x := by dsimp only [x]; linarith
      have hx1 : x ≤ 1 := by dsimp only [x]; linarith
      have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt h2m3a_pos)
      have hy1 : y ≤ 1 := (div_le_one h2m3a_pos).mpr (by linarith)
      have ha_eq : 768 * a = 453 + 59 * x := by dsimp only [x]; ring
      have ht_eq : 768 * t = 591 + 177 * x + (177 - 177 * x) * y := by
        have h1 : t = (3 * a - 1) + (2 - 3 * a) * y := by
          dsimp only [y]; field_simp [ne_of_gt h2m3a_pos]; ring
        have h2 : 768 * t = 768 * (3 * a - 1) + 768 * (2 - 3 * a) * y := by linarith
        have h3 : 768 * (3 * a - 1) = 591 + 177 * x := by linarith
        have h4 : 768 * (2 - 3 * a) = 177 - 177 * x := by linarith
        rw [h3, h4] at h2
        exact h2
      have hbern := evalPoly2D_nonneg_of_checkBern2DNonneg phi42MonoPoly2D_lenX phi42MonoPoly2D_lenY
        phi42_mono_2d_bern_ok hx0 hx1 hy0 hy1
      have hN_nn : 0 ≤ N t := by
        have h0 : evalPoly2D p42L0 x y = 768 * (1 + t) := by simp [p42L0, evalPoly2D, evalPoly]; linarith
        have h1 : evalPoly2D p42L1 x y = 768 * t := by simp [p42L1, evalPoly2D, evalPoly]; linarith
        have h2 : evalPoly2D p42L2 x y = 768 * (1 + t - 3 * a) := by simp [p42L2, evalPoly2D, evalPoly]; linarith
        have h3 : evalPoly2D p42L3 x y = 768 * (3 * a - t) := by simp [p42L3, evalPoly2D, evalPoly]; linarith
        have h4 : evalPoly2D p42L4 x y = 768 * (1 + t - a) := by simp [p42L4, evalPoly2D, evalPoly]; linarith
        have h5 : evalPoly2D p42L5 x y = 768 * (t - a) := by simp [p42L5, evalPoly2D, evalPoly]; linarith
        have h6 : evalPoly2D p42L6 x y = 768 * (1 + t - 2 * a) := by simp [p42L6, evalPoly2D, evalPoly]; linarith
        have h7 : evalPoly2D p42L7 x y = 768 * (2 * a - t) := by simp [p42L7, evalPoly2D, evalPoly]; linarith
        have heval' : evalPoly2D phi42MonoPoly2D x y = (768 : ℝ) ^ 7 * N t := by
          dsimp only [phi42MonoPoly2D, p2Mul7_42]
          simp only [evalPoly2D_add, evalPoly2D_scale, evalPoly2D_mul]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
          push_cast; dsimp only [N]
          generalize 1 + t - 3 * a = l2; generalize 1 + t - 2 * a = l6; generalize 1 + t - a = l4
          generalize 1 + t = l0; generalize 3 * a - t = l3; generalize t - a = l5; generalize 2 * a - t = l7
          ring
        rw [heval'] at hbern
        nlinarith
      dsimp only [g']
      positivity
    have hmono : MonotoneOn g (Set.Icc (3 * a - 1) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t _; exact (hderiv t).continuousAt.continuousWithinAt
      · intro t _; exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht; rw [(hderiv t).deriv]; exact hg'_nn t (interior_subset ht)
    have hgle : g v ≤ g 1 := hmono ⟨hv0, hv1⟩ ⟨by linarith, le_rfl⟩ hv1
    have hpref_nn : 0 ≤ 3 * (2 : ℝ) ^ 34 * a ^ 7 * (1 - a) ^ 3 * (3 * a - 1) * (2 * a - 1) ^ 3 := by
      have : 0 ≤ a := by linarith
      have : 0 ≤ 1 - a := by linarith
      have : 0 ≤ 3 * a - 1 := by linarith
      have : 0 ≤ 2 * a - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hgle hpref_nn
    refine le_trans (le_of_eq rfl) (le_trans hmul (le_of_eq ?_))
    dsimp only [g, phi42_1D]; ring

/-! #### Step 2c: 4-Subinterval Exact Pure-`Int` Bernstein Positivity of `305 - Φ_{4,2,1D}(a) > 0` -/

/-- Exact integer polynomial `D^28 * (305 - Φ_{4,2,1D}((b + step*t)/D))` for `t ∈ [0, 1]`. -/
def phi42SubPoly (D b step : ℤ) : List ℤ :=
  let p_a := [b, step]
  let p_2ma := [2 * D - b, -step]
  let p_1ma := [D - b, -step]
  let p_2m3a := [2 * D - 3 * b, -3 * step]
  let p_3am1 := [3 * b - D, 3 * step]
  let p_2am1 := [2 * b - D, 2 * step]
  let phiP := polyScale (3 * (2 ^ 38))
    (polyMul (polyPow p_a 7)
      (polyMul (polyPow p_2ma 3)
        (polyMul (polyPow p_1ma 9)
          (polyMul p_2m3a
            (polyMul (polyPow p_3am1 2) (polyPow p_2am1 6))))))
  polySub [305 * D ^ 28] phiP

private lemma evalPoly_phi42SubPoly (D b step : ℤ) (hD : (D : ℝ) ≠ 0) (t : ℝ) :
    evalPoly (phi42SubPoly D b step) t =
      (D : ℝ) ^ 28 * (305 - phi42_1D (((b : ℝ) + (step : ℝ) * t) / (D : ℝ))) := by
  dsimp only [phi42SubPoly, phi42_1D]
  simp only [evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly]
  push_cast
  field_simp [hD]
  ring

set_option maxHeartbeats 800000 in
/-- **4-SUBINTERVAL EXACT RATIONAL BERNSTEIN CERTIFICATE FOR `305 - Φ_{4,2,1D}(a) > 0` (`by rfl`)**. -/
theorem phi42_1d_bernstein_4_ok :
    (List.range 4).all (fun k => checkPoly28 (phi42SubPoly 3072 (1812 + 59 * (k : ℤ)) 59)) = true := by rfl

private lemma phi42SubPoly_lt {D b step : ℤ} {a t : ℝ}
    (hDpos : (0 : ℝ) < (D : ℝ))
    (ha_eq : a = ((b : ℝ) + (step : ℝ) * t) / (D : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hchk : checkPoly28 (phi42SubPoly D b step) = true) :
    phi42_1D a < 305 := by
  have hev := evalPoly_phi42SubPoly D b step (ne_of_gt hDpos) t
  generalize phi42SubPoly D b step = p at hchk hev
  unfold checkPoly28 at hchk
  have h1 : decide (p.length ≤ 29) = true := (Bool.and_eq_true _ _ |>.mp hchk).1
  have h2 : checkBernPos p 28 = true := (Bool.and_eq_true _ _ |>.mp hchk).2
  have hpos := evalPoly_pos_of_checkBernPos (of_decide_eq_true h1) h2 ht0 ht1
  rw [hev, ← ha_eq] at hpos
  have hdiff : 0 < (305 : ℝ) - phi42_1D a := pos_of_mul_pos_right hpos (le_of_lt (pow_pos hDpos 28))
  linarith

/-- **STEP 2c**: For all `a ∈ [151/256, 2/3]`, `phi42_1D a < 305`. -/
theorem phi42_1d_lt_305 {a : ℝ} (ha0 : 151 / 256 ≤ a) (ha1 : a ≤ 2 / 3) :
    phi42_1D a < 305 := by
  have hscaled_lo : (0 : ℝ) ≤ (3072 * a - 1812) / 59 := by linarith
  have hscaled_hi : (3072 * a - 1812) / 59 ≤ 4 := by linarith
  set k : ℕ := min 3 (Nat.floor ((3072 * a - 1812) / 59))
  have hk_lt : k < 4 := by dsimp only [k]; omega
  have ht0 : 0 ≤ (3072 * a - 1812) / 59 - (k : ℝ) := by
    have hk_le : k ≤ Nat.floor ((3072 * a - 1812) / 59) := Nat.min_le_right _ _
    have hfl : (Nat.floor ((3072 * a - 1812) / 59) : ℝ) ≤ (3072 * a - 1812) / 59 := Nat.floor_le hscaled_lo
    have hkr : (k : ℝ) ≤ (Nat.floor ((3072 * a - 1812) / 59) : ℝ) := by exact_mod_cast hk_le
    linarith
  have ht1 : (3072 * a - 1812) / 59 - (k : ℝ) ≤ 1 := by
    by_cases h3 : Nat.floor ((3072 * a - 1812) / 59) ≤ 3
    · have hk_eq : k = Nat.floor ((3072 * a - 1812) / 59) := by dsimp only [k]; omega
      rw [hk_eq]
      have hlt : (3072 * a - 1812) / 59 < (Nat.floor ((3072 * a - 1812) / 59) : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    · have hk_eq : k = 3 := by dsimp only [k]; omega
      rw [hk_eq]; push_cast; linarith
  set t := (3072 * a - 1812) / 59 - (k : ℝ)
  have ha_eq : a = (((1812 + 59 * (k : ℤ) : ℤ) : ℝ) + ((59 : ℤ) : ℝ) * t) / ((3072 : ℤ) : ℝ) := by
    dsimp only [t]; push_cast; ring
  have hchk : checkPoly28 (phi42SubPoly 3072 (1812 + 59 * (k : ℤ)) 59) = true :=
    (List.all_eq_true.mp phi42_1d_bernstein_4_ok) k (List.mem_range.mpr hk_lt)
  exact phi42SubPoly_lt (D := 3072) (b := 1812 + 59 * (k : ℤ)) (step := 59)
    (by norm_num) ha_eq ht0 ht1 hchk

/-- Combining Steps 2a–2c: on the Face A peak cap `B_{4,2}`, `phi42Factored u0 u1 u2 u3 v0 1 ≤ 305`. -/
theorem phi42_cap_le_305 {u0 u1 u2 u3 v0 : ℝ}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv0 : 0 ≤ v0) (hv01 : v0 ≤ 1)
    (hS : u0 + u1 + u2 + u3 = v0 + 1)
    (hcap1 : 1 ≤ u1 + u2) (hcap2 : u3 ≤ v0)
    (ha0 : 151 / 256 ≤ (u1 + u2 + u3) / 3) :
    phi42Factored u0 u1 u2 u3 v0 1 ≤ 305 := by
  have ha1 : (u1 + u2 + u3) / 3 ≤ 2 / 3 := by linarith
  have hv_lo : 3 * ((u1 + u2 + u3) / 3) - 1 ≤ v0 := by linarith
  exact le_trans (phi42_cap_amgm_2d hu0 hu01 hu12 hu23 hu3 hv0 hv01 hS hcap1 hcap2)
    (le_trans (phi42_2d_mono_v0 ha0 ha1 hv_lo hv01) (le_of_lt (phi42_1d_lt_305 ha0 ha1)))

/-! ### Part 3: Pure-`Nat` Face A Exterior (`4,473` leaves) & Face B Direct (`4,089` leaves) Trees -/

/-- Scaled integer target `305 * 4096^31`. -/
def phi42ScaledTarget305 : Nat := 305 * (4096 ^ 31)

/-- Shared pure-`Nat` leaf evaluator for `Φ_{4,2}` with exact `4 x (S - x) ≤ min(4*xh*xch, sh²)` cap. -/
def checkLeaf42Common305 (u0l u0h u1l u1h u2l u2h u3l u3h v0l v0h v1l v1h : Nat) : Bool :=
  let suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) u3l
  let suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) u3h
  let svL := Nat.add v0l v1l
  let svH := Nat.add v0h v1h
  let sl := nMax suL svL
  let sh := nMin suH svH
  match Nat.ble sl sh with
  | false => true
  | true =>
    let uc0l := nMax (Nat.add (Nat.add u1l u2l) u3l) (Nat.sub sl u0h)
    let uc0h := nMin (Nat.add (Nat.add u1h u2h) u3h) (Nat.sub sh u0l)
    let uc1l := nMax (Nat.add (Nat.add u0l u2l) u3l) (Nat.sub sl u1h)
    let uc1h := nMin (Nat.add (Nat.add u0h u2h) u3h) (Nat.sub sh u1l)
    let uc2l := nMax (Nat.add (Nat.add u0l u1l) u3l) (Nat.sub sl u2h)
    let uc2h := nMin (Nat.add (Nat.add u0h u1h) u3h) (Nat.sub sh u2l)
    let uc3l := nMax (Nat.add (Nat.add u0l u1l) u2l) (Nat.sub sl u3h)
    let uc3h := nMin (Nat.add (Nat.add u0h u1h) u2h) (Nat.sub sh u3l)
    match nGt uc0l uc0h || nGt uc1l uc1h || nGt uc2l uc2h || nGt uc3l uc3h with
    | true => true
    | false =>
      let sh2 := Nat.mul sh sh
      let p0 := Nat.mul (Nat.mul (Nat.mul 8 sh) v0h) v1h
      let s0 := Nat.mul (nMin (Nat.mul 4 (Nat.mul u0h uc0h)) sh2) (Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (absUB v1l v1h u0l u0h)))
      let s1 := Nat.mul (nMin (Nat.mul 4 (Nat.mul u1h uc1h)) sh2) (Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (absUB v1l v1h u1l u1h)))
      let s2 := Nat.mul (nMin (Nat.mul 4 (Nat.mul u2h uc2h)) sh2) (Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (absUB v1l v1h u2l u2h)))
      let s3 := Nat.mul (nMin (Nat.mul 4 (Nat.mul u3h uc3h)) sh2) (Nat.mul 4 (Nat.mul (absUB v0l v0h u3l u3h) (absUB v1l v1h u3l u3h)))
      let p01l := Nat.add u0l u1l; let p01h := Nat.add u0h u1h
      let p23l := Nat.add u2l u3l; let p23h := Nat.add u2h u3h
      let pair0 := Nat.mul (nMin (Nat.mul 4 (Nat.mul p01h p23h)) sh2)
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h p23l p23h) (absUB p01l p01h v1l v1h))
                            (nMin (absUB v1l v1h p23l p23h) (absUB p01l p01h v0l v0h))))
      let p02l := Nat.add u0l u2l; let p02h := Nat.add u0h u2h
      let p13l := Nat.add u1l u3l; let p13h := Nat.add u1h u3h
      let pair1 := Nat.mul (nMin (Nat.mul 4 (Nat.mul p02h p13h)) sh2)
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h p13l p13h) (absUB p02l p02h v1l v1h))
                            (nMin (absUB v1l v1h p13l p13h) (absUB p02l p02h v0l v0h))))
      let p03l := Nat.add u0l u3l; let p03h := Nat.add u0h u3h
      let p12l := Nat.add u1l u2l; let p12h := Nat.add u1h u2h
      let pair2 := Nat.mul (nMin (Nat.mul 4 (Nat.mul p03h p12h)) sh2)
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h p12l p12h) (absUB p03l p03h v1l v1h))
                            (nMin (absUB v1l v1h p12l p12h) (absUB p03l p03h v0l v0h))))
      Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul p0 s0) s1) s2) s3) pair0) pair1) pair2)
        phi42ScaledTarget305

/-- Face A (`v₁ = D`) exterior leaf checker parameterized by `D` (keeps `Nat.sub _ D` symbolic in soundness). -/
def checkLeaf42AExtAt (D u0l u0h u1l u1h u2l u2h u3l u3h : Nat) : Bool :=
  let suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) u3l
  let suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) u3h
  match nGt D suH with
  | true => true
  | false =>
    let v0l := Nat.sub suL D
    let v0h := nMin D (Nat.sub suH D)
    match Nat.ble v0l v0h with
    | false => true
    | true =>
      let inCap :=
        Nat.ble D (Nat.add u1l u2l) &&
        Nat.ble u3h v0l &&
        Nat.ble 7248 (Nat.add (Nat.add u1l u2l) u3l) &&
        Nat.ble 3072 v0l
      match inCap with
      | true => true
      | false => checkLeaf42Common305 u0l u0h u1l u1h u2l u2h u3l u3h v0l v0h D D

/-- Face A (`v₁ = 4096`) exterior leaf checker with `B_{4,2}` peak cap exclusion. -/
def checkLeaf42AExt (u0l u0h u1l u1h u2l u2h u3l u3h : Nat) : Bool :=
  checkLeaf42AExtAt 4096 u0l u0h u1l u1h u2l u2h u3l u3h

def withTighten42A (u0l u0h u1l u1h u2l u2h u3l u3h : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let u1l := nMax u1l u0l; let u0h := nMin u0h u1h
  let u2l := nMax u2l u1l; let u1h := nMin u1h u2h
  let u3l := nMax u3l u2l; let u2h := nMin u2h u3h
  let suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) u3h
  let suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) u3l
  match Nat.ble 4096 suH && Nat.ble suL 8192 with
  | false => true
  | true =>
    match nGt u0l u0h || nGt u1l u1h || nGt u2l u2h || nGt u3l u3h with
    | true => true
    | false => k u0l u0h u1l u1h u2l u2h u3l u3h

def checkTree42AExt : SplitTree4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .L, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h =>
    withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h checkLeaf42AExt
  | .s0 l r, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h =>
    withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h fun u0l u0h u1l u1h u2l u2h u3l u3h =>
      let m := Nat.div (Nat.add u0l u0h) 2
      checkTree42AExt l u0l m u1l u1h u2l u2h u3l u3h && checkTree42AExt r m u0h u1l u1h u2l u2h u3l u3h
  | .s1 l r, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h =>
    withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h fun u0l u0h u1l u1h u2l u2h u3l u3h =>
      let m := Nat.div (Nat.add u1l u1h) 2
      checkTree42AExt l u0l u0h u1l m u2l u2h u3l u3h && checkTree42AExt r u0l u0h m u1h u2l u2h u3l u3h
  | .s2 l r, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h =>
    withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h fun u0l u0h u1l u1h u2l u2h u3l u3h =>
      let m := Nat.div (Nat.add u2l u2h) 2
      checkTree42AExt l u0l u0h u1l u1h u2l m u3l u3h && checkTree42AExt r u0l u0h u1l u1h m u2h u3l u3h
  | .s3 l r, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h =>
    withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h fun u0l u0h u1l u1h u2l u2h u3l u3h =>
      let m := Nat.div (Nat.add u3l u3h) 2
      checkTree42AExt l u0l u0h u1l u1h u2l u2h u3l m && checkTree42AExt r u0l u0h u1l u1h u2l u2h m u3h

/-- Face B (`u₃ = 4096`) direct leaf checker over `(u0, u1, u2, v0)`. -/
def checkLeaf42B305 (u0l u0h u1l u1h u2l u2h v0l v0h : Nat) : Bool :=
  let suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) 4096
  let suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) 4096
  match Nat.ble v0l suH with
  | false => true
  | true =>
    let v1l := nMax v0l (Nat.sub suL v0h)
    let v1h := nMin 4096 (Nat.sub suH v0l)
    match Nat.ble v1l v1h with
    | false => true
    | true => checkLeaf42Common305 u0l u0h u1l u1h u2l u2h 4096 4096 v0l v0h v1l v1h

def withTighten42B (u0l u0h u1l u1h u2l u2h v0l v0h : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let u1l := nMax u1l u0l; let u0h := nMin u0h u1h
  let u2l := nMax u2l u1l; let u1h := nMin u1h u2h
  let sh := Nat.add (Nat.add (Nat.add u0h u1h) u2h) 4096
  let sl := Nat.add (Nat.add u0l u1l) u2l
  let v0l := nMax v0l sl
  let v0h := nMin v0h (Nat.div (Nat.add sh 1) 2)
  match nGt u0l u0h || nGt u1l u1h || nGt u2l u2h || nGt v0l v0h with
  | true => true
  | false => k u0l u0h u1l u1h u2l u2h v0l v0h

def checkTree42B305 : SplitTree4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .L, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h checkLeaf42B305
  | .s0 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u0l u0h) 2
      checkTree42B305 l u0l m u1l u1h u2l u2h v0l v0h && checkTree42B305 r m u0h u1l u1h u2l u2h v0l v0h
  | .s1 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u1l u1h) 2
      checkTree42B305 l u0l u0h u1l m u2l u2h v0l v0h && checkTree42B305 r u0l u0h m u1h u2l u2h v0l v0h
  | .s2 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add u2l u2h) 2
      checkTree42B305 l u0l u0h u1l u1h u2l m v0l v0h && checkTree42B305 r u0l u0h u1l u1h m u2h v0l v0h
  | .s3 l r, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h =>
    withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h fun u0l u0h u1l u1h u2l u2h v0l v0h =>
      let m := Nat.div (Nat.add v0l v0h) 2
      checkTree42B305 l u0l u0h u1l u1h u2l u2h v0l m && checkTree42B305 r u0l u0h u1l u1h u2l u2h m v0h

private lemma quad4_cap_le {a b S : ℝ} {ah bh sh : Nat}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (habS : a + b = S)
    (hah : a ≤ (ah : ℝ)) (hbh : b ≤ (bh : ℝ)) (hSh : S ≤ (sh : ℝ)) :
    4 * a * b ≤ ((nMin (Nat.mul 4 (Nat.mul ah bh)) (Nat.mul sh sh) : Nat) : ℝ) := by
  apply le_nMin_of_le
  · simp only [natMul_cast, Nat.cast_ofNat]
    have := mul_le_mul hah hbh hb0 (Nat.cast_nonneg ah); linarith
  · simp only [natMul_cast]
    have hS0 : 0 ≤ S := by linarith
    have h1 : 4 * a * b ≤ S ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : S ^ 2 ≤ (sh : ℝ) * (sh : ℝ) := by nlinarith
    linarith

private lemma single_fac_le42 {x xc S y0 y1 : ℝ} {xl xh _xcl xch v0l v0h v1l v1h sh : Nat}
    (hx0 : 0 ≤ x) (hxc0 : 0 ≤ xc) (hxS : x + xc = S) (hSh : S ≤ (sh : ℝ))
    (hxl : (xl : ℝ) ≤ x) (hxh : x ≤ (xh : ℝ))
    (hxch : xc ≤ (xch : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hv1l : (v1l : ℝ) ≤ y1) (hv1h : y1 ≤ (v1h : ℝ)) :
    (4 * x * xc) * (4 * |y0 - x| * |y1 - x|) ≤
      ((Nat.mul (nMin (Nat.mul 4 (Nat.mul xh xch)) (Nat.mul sh sh))
        (Nat.mul 4 (Nat.mul (absUB v0l v0h xl xh) (absUB v1l v1h xl xh))) : Nat) : ℝ) := by
  have hq := quad4_cap_le hx0 hxc0 hxS hxh hxch hSh
  have h1 := abs_sub_le_absUB hv0l hv0h hxl hxh
  have h2 := abs_sub_le_absUB hv1l hv1h hxl hxh
  have h12 : 4 * |y0 - x| * |y1 - x| ≤ ((Nat.mul 4 (Nat.mul (absUB v0l v0h xl xh) (absUB v1l v1h xl xh)) : Nat) : ℝ) := by
    simp only [natMul_cast, Nat.cast_ofNat]
    have := mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _); linarith
  rw [natMul_cast]
  exact mul_le_mul hq h12 (by positivity) (Nat.cast_nonneg _)

private lemma pair_fac_le42 {p1 p2 S y0 y1 : ℝ} {p1l p1h p2l p2h v0l v0h v1l v1h sh : Nat}
    (hp1_nn : 0 ≤ p1) (hp2_nn : 0 ≤ p2) (hS : p1 + p2 = S) (hSy : S = y0 + y1) (hSh : S ≤ (sh : ℝ))
    (hp1l : (p1l : ℝ) ≤ p1) (hp1h : p1 ≤ (p1h : ℝ))
    (hp2l : (p2l : ℝ) ≤ p2) (hp2h : p2 ≤ (p2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hv1l : (v1l : ℝ) ≤ y1) (hv1h : y1 ≤ (v1h : ℝ)) :
    (4 * p1 * p2) * (4 * |y0 - p2| * |y1 - p2|) ≤
      ((Nat.mul (nMin (Nat.mul 4 (Nat.mul p1h p2h)) (Nat.mul sh sh))
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h p2l p2h) (absUB p1l p1h v1l v1h))
                            (nMin (absUB v1l v1h p2l p2h) (absUB p1l p1h v0l v0h)))) : Nat) : ℝ) := by
  have hq := quad4_cap_le hp1_nn hp2_nn hS hp1h hp2h hSh
  have ha1 : |y0 - p2| ≤ ((absUB v0l v0h p2l p2h : Nat) : ℝ) := abs_sub_le_absUB hv0l hv0h hp2l hp2h
  have ha2 : |y0 - p2| ≤ ((absUB p1l p1h v1l v1h : Nat) : ℝ) := by
    rw [show y0 - p2 = p1 - y1 by linarith]; exact abs_sub_le_absUB hp1l hp1h hv1l hv1h
  have ha := le_nMin_of_le ha1 ha2
  have hb1 : |y1 - p2| ≤ ((absUB v1l v1h p2l p2h : Nat) : ℝ) := abs_sub_le_absUB hv1l hv1h hp2l hp2h
  have hb2 : |y1 - p2| ≤ ((absUB p1l p1h v0l v0h : Nat) : ℝ) := by
    rw [show y1 - p2 = p1 - y0 by linarith]; exact abs_sub_le_absUB hp1l hp1h hv0l hv0h
  have hb := le_nMin_of_le hb1 hb2
  have h12 : 4 * |y0 - p2| * |y1 - p2| ≤
      ((Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h p2l p2h) (absUB p1l p1h v1l v1h))
                           (nMin (absUB v1l v1h p2l p2h) (absUB p1l p1h v0l v0h))) : Nat) : ℝ) := by
    simp only [natMul_cast, Nat.cast_ofNat]
    have := mul_le_mul ha hb (abs_nonneg _) (Nat.cast_nonneg _); linarith
  rw [natMul_cast]
  exact mul_le_mul hq h12 (by positivity) (Nat.cast_nonneg _)

set_option maxHeartbeats 500000 in
lemma checkLeaf42Common305_sound {x0 x1 x2 x3 y0 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hS : x0 + x1 + x2 + x3 = y0 + y1)
    {u0l u0h u1l u1h u2l u2h u3l u3h v0l v0h v1l v1h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (h3l : (u3l : ℝ) ≤ x3) (h3h : x3 ≤ (u3h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hv1l : (v1l : ℝ) ≤ y1) (hv1h : y1 ≤ (v1h : ℝ))
    (hchk : checkLeaf42Common305 u0l u0h u1l u1h u2l u2h u3l u3h v0l v0h v1l v1h = true) :
    phi42Factored x0 x1 x2 x3 y0 y1 ≤ (phi42ScaledTarget305 : ℝ) := by
  dsimp only [checkLeaf42Common305] at hchk
  set suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) u3l
  set suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) u3h
  set svL := Nat.add v0l v1l
  set svH := Nat.add v0h v1h
  set sl := nMax suL svL
  set sh := nMin suH svH
  set S := x0 + x1 + x2 + x3
  have hsl : (sl : ℝ) ≤ S := nMax_le_of_le (by dsimp only [suL, S]; simp only [natAdd_cast]; linarith)
    (by dsimp only [svL, S]; simp only [natAdd_cast]; linarith)
  have hsh : S ≤ (sh : ℝ) := le_nMin_of_le (by dsimp only [suH, S]; simp only [natAdd_cast]; linarith)
    (by dsimp only [svH, S]; simp only [natAdd_cast]; linarith)
  have hs_ble : Nat.ble sl sh = true := Nat.ble_eq.mpr (by exact_mod_cast (by linarith : (sl : ℝ) ≤ sh))
  rw [hs_ble] at hchk; dsimp only at hchk
  set uc0l := nMax (Nat.add (Nat.add u1l u2l) u3l) (Nat.sub sl u0h)
  set uc0h := nMin (Nat.add (Nat.add u1h u2h) u3h) (Nat.sub sh u0l)
  set uc1l := nMax (Nat.add (Nat.add u0l u2l) u3l) (Nat.sub sl u1h)
  set uc1h := nMin (Nat.add (Nat.add u0h u2h) u3h) (Nat.sub sh u1l)
  set uc2l := nMax (Nat.add (Nat.add u0l u1l) u3l) (Nat.sub sl u2h)
  set uc2h := nMin (Nat.add (Nat.add u0h u1h) u3h) (Nat.sub sh u2l)
  set uc3l := nMax (Nat.add (Nat.add u0l u1l) u2l) (Nat.sub sl u3h)
  set uc3h := nMin (Nat.add (Nat.add u0h u1h) u2h) (Nat.sub sh u3l)
  have huc0l : (uc0l : ℝ) ≤ S - x0 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
  have huc0h : S - x0 ≤ (uc0h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
  have huc1l : (uc1l : ℝ) ≤ S - x1 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
  have huc1h : S - x1 ≤ (uc1h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
  have huc2l : (uc2l : ℝ) ≤ S - x2 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
  have huc2h : S - x2 ≤ (uc2h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
  have huc3l : (uc3l : ℝ) ≤ S - x3 := nMax_le_of_le (by simp only [natAdd_cast]; linarith) (natSub_cast_le (by linarith) (by linarith))
  have huc3h : S - x3 ≤ (uc3h : ℝ) := le_nMin_of_le (by simp only [natAdd_cast]; linarith) (le_natSub_cast (by linarith) (by linarith))
  rw [nGt_false_of_le (by linarith : (uc0l : ℝ) ≤ uc0h),
      nGt_false_of_le (by linarith : (uc1l : ℝ) ≤ uc1h),
      nGt_false_of_le (by linarith : (uc2l : ℝ) ≤ uc2h),
      nGt_false_of_le (by linarith : (uc3l : ℝ) ≤ uc3h)] at hchk
  simp only [Bool.or_self] at hchk
  have hble_r : ((Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul
      (Nat.mul (Nat.mul (Nat.mul 8 sh) v0h) v1h)
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul u0h uc0h)) (Nat.mul sh sh)) (Nat.mul 4 (Nat.mul (absUB v0l v0h u0l u0h) (absUB v1l v1h u0l u0h)))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul u1h uc1h)) (Nat.mul sh sh)) (Nat.mul 4 (Nat.mul (absUB v0l v0h u1l u1h) (absUB v1l v1h u1l u1h)))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul u2h uc2h)) (Nat.mul sh sh)) (Nat.mul 4 (Nat.mul (absUB v0l v0h u2l u2h) (absUB v1l v1h u2l u2h)))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul u3h uc3h)) (Nat.mul sh sh)) (Nat.mul 4 (Nat.mul (absUB v0l v0h u3l u3h) (absUB v1l v1h u3l u3h)))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul (Nat.add u0h u1h) (Nat.add u2h u3h))) (Nat.mul sh sh))
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h (Nat.add u2l u3l) (Nat.add u2h u3h)) (absUB (Nat.add u0l u1l) (Nat.add u0h u1h) v1l v1h))
                            (nMin (absUB v1l v1h (Nat.add u2l u3l) (Nat.add u2h u3h)) (absUB (Nat.add u0l u1l) (Nat.add u0h u1h) v0l v0h))))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul (Nat.add u0h u2h) (Nat.add u1h u3h))) (Nat.mul sh sh))
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h (Nat.add u1l u3l) (Nat.add u1h u3h)) (absUB (Nat.add u0l u2l) (Nat.add u0h u2h) v1l v1h))
                            (nMin (absUB v1l v1h (Nat.add u1l u3l) (Nat.add u1h u3h)) (absUB (Nat.add u0l u2l) (Nat.add u0h u2h) v0l v0h))))))
      (Nat.mul (nMin (Nat.mul 4 (Nat.mul (Nat.add u0h u3h) (Nat.add u1h u2h))) (Nat.mul sh sh))
        (Nat.mul 4 (Nat.mul (nMin (absUB v0l v0h (Nat.add u1l u2l) (Nat.add u1h u2h)) (absUB (Nat.add u0l u3l) (Nat.add u0h u3h) v1l v1h))
                            (nMin (absUB v1l v1h (Nat.add u1l u2l) (Nat.add u1h u2h)) (absUB (Nat.add u0l u3l) (Nat.add u0h u3h) v0l v0h))))) : Nat) : ℝ) ≤
      (phi42ScaledTarget305 : ℝ) := by exact_mod_cast (Nat.ble_eq.mp hchk)
  have hS0 : 0 ≤ S := by dsimp only [S]; linarith
  have hp0 : 8 * S * y0 * y1 ≤ ((Nat.mul (Nat.mul (Nat.mul 8 sh) v0h) v1h : Nat) : ℝ) := by
    simp only [natMul_cast, Nat.cast_ofNat]
    have h8S : 8 * S ≤ 8 * (sh : ℝ) := by linarith
    have h8Sy0 : 8 * S * y0 ≤ 8 * (sh : ℝ) * (v0h : ℝ) := mul_le_mul h8S hv0h hy0 (by positivity)
    exact mul_le_mul h8Sy0 hv1h hy1 (by positivity)
  have hs0 := single_fac_le42 (_xcl := uc0l) hx0 (by linarith : 0 ≤ S - x0) (by ring) hsh h0l h0h huc0h hv0l hv0h hv1l hv1h
  have hs1 := single_fac_le42 (_xcl := uc1l) hx1 (by linarith : 0 ≤ S - x1) (by ring) hsh h1l h1h huc1h hv0l hv0h hv1l hv1h
  have hs2 := single_fac_le42 (_xcl := uc2l) hx2 (by linarith : 0 ≤ S - x2) (by ring) hsh h2l h2h huc2h hv0l hv0h hv1l hv1h
  have hs3 := single_fac_le42 (_xcl := uc3l) hx3 (by linarith : 0 ≤ S - x3) (by ring) hsh h3l h3h huc3h hv0l hv0h hv1l hv1h
  have hpr0 := pair_fac_le42 (p1 := x0 + x1) (p2 := x2 + x3)
    (p1l := Nat.add u0l u1l) (p1h := Nat.add u0h u1h) (p2l := Nat.add u2l u3l) (p2h := Nat.add u2h u3h)
    (by linarith) (by linarith) (by dsimp only [S]; ring) hS hsh
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith)
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith) hv0l hv0h hv1l hv1h
  have hpr1 := pair_fac_le42 (p1 := x0 + x2) (p2 := x1 + x3)
    (p1l := Nat.add u0l u2l) (p1h := Nat.add u0h u2h) (p2l := Nat.add u1l u3l) (p2h := Nat.add u1h u3h)
    (by linarith) (by linarith) (by dsimp only [S]; ring) hS hsh
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith)
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith) hv0l hv0h hv1l hv1h
  have hpr2 := pair_fac_le42 (p1 := x0 + x3) (p2 := x1 + x2)
    (p1l := Nat.add u0l u3l) (p1h := Nat.add u0h u3h) (p2l := Nat.add u1l u2l) (p2h := Nat.add u1h u2h)
    (by linarith) (by linarith) (by dsimp only [S]; ring) hS hsh
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith)
    (by rw [natAdd_cast]; linarith) (by rw [natAdd_cast]; linarith) hv0l hv0h hv1l hv1h
  refine le_trans ?_ hble_r
  dsimp only [phi42Factored]
  have step : ∀ {A B x y : ℝ}, 0 ≤ A → 0 ≤ x → A ≤ B → x ≤ y → A * x ≤ B * y :=
    fun hA hx hAB hxy => mul_le_mul hAB hxy hx (le_trans hA hAB)
  have hSc0 : 0 ≤ S - x0 := by dsimp only [S]; linarith
  have hSc1 : 0 ≤ S - x1 := by dsimp only [S]; linarith
  have hSc2 : 0 ≤ S - x2 := by dsimp only [S]; linarith
  have hSc3 : 0 ≤ S - x3 := by dsimp only [S]; linarith
  have n0 : 0 ≤ 8 * S * y0 * y1 := by positivity
  have n1 : 0 ≤ (4 * x0 * (S - x0)) * (4 * |y0 - x0| * |y1 - x0|) := by positivity
  have n2 : 0 ≤ (4 * x1 * (S - x1)) * (4 * |y0 - x1| * |y1 - x1|) := by positivity
  have n3 : 0 ≤ (4 * x2 * (S - x2)) * (4 * |y0 - x2| * |y1 - x2|) := by positivity
  have n4 : 0 ≤ (4 * x3 * (S - x3)) * (4 * |y0 - x3| * |y1 - x3|) := by positivity
  have n5 : 0 ≤ (4 * (x0 + x1) * (x2 + x3)) * (4 * |y0 - (x2 + x3)| * |y1 - (x2 + x3)|) := by positivity
  have n6 : 0 ≤ (4 * (x0 + x2) * (x1 + x3)) * (4 * |y0 - (x1 + x3)| * |y1 - (x1 + x3)|) := by positivity
  have n7 : 0 ≤ (4 * (x0 + x3) * (x1 + x2)) * (4 * |y0 - (x1 + x2)| * |y1 - (x1 + x2)|) := by positivity
  simp only [natMul_cast] at *
  have r1 := step n0 n1 hp0 hs0
  have r2 := step (mul_nonneg n0 n1) n2 r1 hs1
  have r3 := step (mul_nonneg (mul_nonneg n0 n1) n2) n3 r2 hs2
  have r4 := step (mul_nonneg (mul_nonneg (mul_nonneg n0 n1) n2) n3) n4 r3 hs3
  have r5 := step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n0 n1) n2) n3) n4) n5 r4 hpr0
  have r6 := step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n0 n1) n2) n3) n4) n5) n6 r5 hpr1
  exact step (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n0 n1) n2) n3) n4) n5) n6) n7 r6 hpr2

private lemma checkLeaf42AExtAt_sound {D : Nat} (hDr : (D : ℝ) = 4096) {x0 x1 x2 x3 y0 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx23 : x2 ≤ x3) (hx3 : x3 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ 4096) (hS : x0 + x1 + x2 + x3 = y0 + 4096)
    {u0l u0h u1l u1h u2l u2h u3l u3h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (h3l : (u3l : ℝ) ≤ x3) (h3h : x3 ≤ (u3h : ℝ))
    (hchk : checkLeaf42AExtAt D u0l u0h u1l u1h u2l u2h u3l u3h = true) :
    phi42Factored x0 x1 x2 x3 y0 4096 ≤ (phi42ScaledTarget305 : ℝ) := by
  dsimp only [checkLeaf42AExtAt] at hchk
  set suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) u3l
  set suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) u3h
  have hsuH_ge : (D : ℝ) ≤ (suH : ℝ) := by dsimp only [suH]; simp only [natAdd_cast]; linarith
  rw [nGt_false_of_le hsuH_ge] at hchk; dsimp only at hchk
  set v0l := Nat.sub suL D
  set v0h := nMin D (Nat.sub suH D)
  have hv0l : (v0l : ℝ) ≤ y0 := natSub_cast_le hy0 (by dsimp only [suL]; simp only [natAdd_cast]; linarith)
  have hv0h : y0 ≤ (v0h : ℝ) := le_nMin_of_le (by linarith) (le_natSub_cast (by dsimp only [suH]; simp only [natAdd_cast]; linarith) hy0)
  have hv0_ble : Nat.ble v0l v0h = true := Nat.ble_eq.mpr (by exact_mod_cast (by linarith : (v0l : ℝ) ≤ v0h))
  rw [hv0_ble] at hchk; dsimp only at hchk
  cases hcap : (Nat.ble D (Nat.add u1l u2l) && Nat.ble u3h v0l &&
      Nat.ble 7248 (Nat.add (Nat.add u1l u2l) u3l) && Nat.ble 3072 v0l)
  · rw [hcap] at hchk; dsimp only at hchk
    exact checkLeaf42Common305_sound hx0 (by linarith) (by linarith) (by linarith) hy0 (by norm_num) hS
      h0l h0h h1l h1h h2l h2h h3l h3h hv0l hv0h (by linarith) (by linarith) hchk
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hcap
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, _hc4⟩ := hcap
    have hc1r : (4096 : ℝ) ≤ x1 + x2 := by
      have : (D : ℝ) ≤ (u1l : ℝ) + u2l := by exact_mod_cast hc1
      linarith
    have hc2r : x3 ≤ y0 := by
      have : (u3h : ℝ) ≤ v0l := by exact_mod_cast hc2
      linarith
    have hc3r : (7248 : ℝ) ≤ x1 + x2 + x3 := by
      have : (7248 : ℝ) ≤ (u1l : ℝ) + u2l + u3l := by exact_mod_cast hc3
      linarith
    have hbd := phi42_cap_le_305
      (u0 := x0 / 4096) (u1 := x1 / 4096) (u2 := x2 / 4096) (u3 := x3 / 4096) (v0 := y0 / 4096)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hsc := phi42Factored_scale (c := 4096) (by norm_num) (x0 / 4096) (x1 / 4096) (x2 / 4096) (x3 / 4096) (y0 / 4096) 1
    simp only [mul_div_cancel₀ _ (by norm_num : (4096 : ℝ) ≠ 0), mul_one] at hsc
    rw [hsc]
    have hT : (phi42ScaledTarget305 : ℝ) = 305 * (4096 : ℝ) ^ 31 := by
      simp only [phi42ScaledTarget305, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hT]
    have h4096_nn : (0 : ℝ) ≤ (4096 : ℝ) ^ 31 := by positivity
    calc (4096 : ℝ) ^ 31 * phi42Factored (x0 / 4096) (x1 / 4096) (x2 / 4096) (x3 / 4096) (y0 / 4096) 1
        ≤ (4096 : ℝ) ^ 31 * 305 := mul_le_mul_of_nonneg_left hbd h4096_nn
      _ = 305 * (4096 : ℝ) ^ 31 := mul_comm _ _

lemma checkLeaf42AExt_sound {x0 x1 x2 x3 y0 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx23 : x2 ≤ x3) (hx3 : x3 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ 4096) (hS : x0 + x1 + x2 + x3 = y0 + 4096)
    {u0l u0h u1l u1h u2l u2h u3l u3h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (h3l : (u3l : ℝ) ≤ x3) (h3h : x3 ≤ (u3h : ℝ))
    (hchk : checkLeaf42AExt u0l u0h u1l u1h u2l u2h u3l u3h = true) :
    phi42Factored x0 x1 x2 x3 y0 4096 ≤ (phi42ScaledTarget305 : ℝ) :=
  checkLeaf42AExtAt_sound (D := 4096) (by norm_num) hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS
    h0l h0h h1l h1h h2l h2h h3l h3h hchk

lemma withTighten42A_sound {x0 x1 x2 x3 y0 : ℝ}
    (_hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx23 : x2 ≤ x3) (_hx3 : x3 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ 4096) (hS : x0 + x1 + x2 + x3 = y0 + 4096)
    {u0l u0h u1l u1h u2l u2h u3l u3h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (h3l : (u3l : ℝ) ≤ x3) (h3h : x3 ≤ (u3h : ℝ))
    {k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (hchk : withTighten42A u0l u0h u1l u1h u2l u2h u3l u3h k = true)
    (hk : ∀ a0l a0h a1l a1h a2l a2h a3l a3h : Nat,
      (a0l : ℝ) ≤ x0 → x0 ≤ (a0h : ℝ) → (a1l : ℝ) ≤ x1 → x1 ≤ (a1h : ℝ) →
      (a2l : ℝ) ≤ x2 → x2 ≤ (a2h : ℝ) → (a3l : ℝ) ≤ x3 → x3 ≤ (a3h : ℝ) →
      k a0l a0h a1l a1h a2l a2h a3l a3h = true →
      phi42Factored x0 x1 x2 x3 y0 4096 ≤ (phi42ScaledTarget305 : ℝ)) :
    phi42Factored x0 x1 x2 x3 y0 4096 ≤ (phi42ScaledTarget305 : ℝ) := by
  dsimp only [withTighten42A] at hchk
  set u1l' := nMax u1l u0l; set u0h' := nMin u0h u1h
  set u2l' := nMax u2l u1l'; set u1h' := nMin u1h u2h
  set u3l' := nMax u3l u2l'; set u2h' := nMin u2h u3h
  have hu1l' : (u1l' : ℝ) ≤ x1 := nMax_le_of_le h1l (by linarith)
  have hu0h' : x0 ≤ (u0h' : ℝ) := le_nMin_of_le h0h (by linarith)
  have hu2l' : (u2l' : ℝ) ≤ x2 := nMax_le_of_le h2l (by linarith)
  have hu1h' : x1 ≤ (u1h' : ℝ) := le_nMin_of_le h1h (by linarith)
  have hu3l' : (u3l' : ℝ) ≤ x3 := nMax_le_of_le h3l (by linarith)
  have hu2h' : x2 ≤ (u2h' : ℝ) := le_nMin_of_le h2h (by linarith)
  have hble1 : Nat.ble 4096 (Nat.add (Nat.add (Nat.add u0h' u1h') u2h') u3h) = true :=
    Nat.ble_eq.mpr (by exact_mod_cast (by simp only [natAdd_cast]; linarith : (4096 : ℝ) ≤ ((Nat.add (Nat.add (Nat.add u0h' u1h') u2h') u3h : Nat) : ℝ)))
  have hble2 : Nat.ble (Nat.add (Nat.add (Nat.add u0l u1l') u2l') u3l') 8192 = true :=
    Nat.ble_eq.mpr (by exact_mod_cast (by simp only [natAdd_cast]; linarith : ((Nat.add (Nat.add (Nat.add u0l u1l') u2l') u3l' : Nat) : ℝ) ≤ 8192))
  rw [hble1, hble2] at hchk
  simp only [Bool.and_self] at hchk
  rw [nGt_false_of_le (by linarith : (u0l : ℝ) ≤ u0h'),
      nGt_false_of_le (by linarith : (u1l' : ℝ) ≤ u1h'),
      nGt_false_of_le (by linarith : (u2l' : ℝ) ≤ u2h'),
      nGt_false_of_le (by linarith : (u3l' : ℝ) ≤ u3h)] at hchk
  simp only [Bool.or_self] at hchk
  exact hk u0l u0h' u1l' u1h' u2l' u2h' u3l' u3h h0l hu0h' hu1l' hu1h' hu2l' hu2h' hu3l' h3h hchk

lemma checkTree42AExt_sound (t : SplitTree4) {x0 x1 x2 x3 y0 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx23 : x2 ≤ x3) (hx3 : x3 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ 4096) (hS : x0 + x1 + x2 + x3 = y0 + 4096)
    {u0l u0h u1l u1h u2l u2h u3l u3h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (h3l : (u3l : ℝ) ≤ x3) (h3h : x3 ≤ (u3h : ℝ))
    (hchk : checkTree42AExt t u0l u0h u1l u1h u2l u2h u3l u3h = true) :
    phi42Factored x0 x1 x2 x3 y0 4096 ≤ (phi42ScaledTarget305 : ℝ) := by
  induction t generalizing u0l u0h u1l u1h u2l u2h u3l u3h with
  | L =>
    exact withTighten42A_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS h0l h0h h1l h1h h2l h2h h3l h3h hchk
      (fun _ _ _ _ _ _ _ _ a0l a0h a1l a1h a2l a2h a3l a3h hc =>
        checkLeaf42AExt_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS a0l a0h a1l a1h a2l a2h a3l a3h hc)
  | s0 l r ihl ihr =>
    exact withTighten42A_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS h0l h0h h1l h1h h2l h2h h3l h3h hchk
      (fun a0l a0h a1l a1h a2l a2h a3l a3h ha0l ha0h ha1l ha1h ha2l ha2h ha3l ha3h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a0l a0h) 2
        rcases le_total x0 (m : ℝ) with hle | hge
        · exact ihl ha0l hle ha1l ha1h ha2l ha2h ha3l ha3h hc.1
        · exact ihr hge ha0h ha1l ha1h ha2l ha2h ha3l ha3h hc.2)
  | s1 l r ihl ihr =>
    exact withTighten42A_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS h0l h0h h1l h1h h2l h2h h3l h3h hchk
      (fun a0l a0h a1l a1h a2l a2h a3l a3h ha0l ha0h ha1l ha1h ha2l ha2h ha3l ha3h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a1l a1h) 2
        rcases le_total x1 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l hle ha2l ha2h ha3l ha3h hc.1
        · exact ihr ha0l ha0h hge ha1h ha2l ha2h ha3l ha3h hc.2)
  | s2 l r ihl ihr =>
    exact withTighten42A_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS h0l h0h h1l h1h h2l h2h h3l h3h hchk
      (fun a0l a0h a1l a1h a2l a2h a3l a3h ha0l ha0h ha1l ha1h ha2l ha2h ha3l ha3h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a2l a2h) 2
        rcases le_total x2 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l hle ha3l ha3h hc.1
        · exact ihr ha0l ha0h ha1l ha1h hge ha2h ha3l ha3h hc.2)
  | s3 l r ihl ihr =>
    exact withTighten42A_sound hx0 hx01 hx12 hx23 hx3 hy0 hy01 hS h0l h0h h1l h1h h2l h2h h3l h3h hchk
      (fun a0l a0h a1l a1h a2l a2h a3l a3h ha0l ha0h ha1l ha1h ha2l ha2h ha3l ha3h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a3l a3h) 2
        rcases le_total x3 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l ha2h ha3l hle hc.1
        · exact ihr ha0l ha0h ha1l ha1h ha2l ha2h hge ha3h hc.2)

lemma checkLeaf42B305_sound {x0 x1 x2 y0 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (_hx2 : x2 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096) (hS : x0 + x1 + x2 + 4096 = y0 + y1)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hchk : checkLeaf42B305 u0l u0h u1l u1h u2l u2h v0l v0h = true) :
    phi42Factored x0 x1 x2 4096 y0 y1 ≤ (phi42ScaledTarget305 : ℝ) := by
  dsimp only [checkLeaf42B305] at hchk
  set suL := Nat.add (Nat.add (Nat.add u0l u1l) u2l) 4096
  set suH := Nat.add (Nat.add (Nat.add u0h u1h) u2h) 4096
  have hv0_le_suH : Nat.ble v0l suH = true :=
    Nat.ble_eq.mpr (by exact_mod_cast (by dsimp only [suH]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith : (v0l : ℝ) ≤ suH))
  rw [hv0_le_suH] at hchk; dsimp only at hchk
  set v1l := nMax v0l (Nat.sub suL v0h)
  set v1h := nMin 4096 (Nat.sub suH v0l)
  have hv1l : (v1l : ℝ) ≤ y1 :=
    nMax_le_of_le (by linarith) (natSub_cast_le (by linarith) (by dsimp only [suL]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith))
  have hv1h : y1 ≤ (v1h : ℝ) :=
    le_nMin_of_le hy1 (le_natSub_cast (by dsimp only [suH]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith) (by linarith))
  have hv1_ble : Nat.ble v1l v1h = true := Nat.ble_eq.mpr (by exact_mod_cast (by linarith : (v1l : ℝ) ≤ v1h))
  rw [hv1_ble] at hchk; dsimp only at hchk
  exact checkLeaf42Common305_sound hx0 (by linarith) (by linarith) (by norm_num) hy0 (by linarith) hS
    h0l h0h h1l h1h h2l h2h (by norm_num) (by norm_num) hv0l hv0h hv1l hv1h hchk

lemma withTighten42B_sound {x0 x1 x2 y0 y1 : ℝ}
    (_hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (_hx2 : x2 ≤ 4096)
    (_hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096) (hS : x0 + x1 + x2 + 4096 = y0 + y1)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    {k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (hchk : withTighten42B u0l u0h u1l u1h u2l u2h v0l v0h k = true)
    (hk : ∀ a0l a0h a1l a1h a2l a2h b0l b0h : Nat,
      (a0l : ℝ) ≤ x0 → x0 ≤ (a0h : ℝ) → (a1l : ℝ) ≤ x1 → x1 ≤ (a1h : ℝ) →
      (a2l : ℝ) ≤ x2 → x2 ≤ (a2h : ℝ) → (b0l : ℝ) ≤ y0 → y0 ≤ (b0h : ℝ) →
      k a0l a0h a1l a1h a2l a2h b0l b0h = true →
      phi42Factored x0 x1 x2 4096 y0 y1 ≤ (phi42ScaledTarget305 : ℝ)) :
    phi42Factored x0 x1 x2 4096 y0 y1 ≤ (phi42ScaledTarget305 : ℝ) := by
  dsimp only [withTighten42B] at hchk
  set u1l' := nMax u1l u0l; set u0h' := nMin u0h u1h
  set u2l' := nMax u2l u1l'; set u1h' := nMin u1h u2h
  have hu1l' : (u1l' : ℝ) ≤ x1 := nMax_le_of_le h1l (by linarith)
  have hu0h' : x0 ≤ (u0h' : ℝ) := le_nMin_of_le h0h (by linarith)
  have hu2l' : (u2l' : ℝ) ≤ x2 := nMax_le_of_le h2l (by linarith)
  have hu1h' : x1 ≤ (u1h' : ℝ) := le_nMin_of_le h1h (by linarith)
  set sh := Nat.add (Nat.add (Nat.add u0h' u1h') u2h) 4096
  set sl := Nat.add (Nat.add u0l u1l') u2l'
  set v0l' := nMax v0l sl
  set v0h' := nMin v0h (Nat.div (Nat.add sh 1) 2)
  have hv0l' : (v0l' : ℝ) ≤ y0 := nMax_le_of_le hv0l (by dsimp only [sl]; simp only [natAdd_cast]; linarith)
  have hv0h' : y0 ≤ (v0h' : ℝ) := le_nMin_of_le hv0h (div_ceil2_sound (by dsimp only [sh]; simp only [natAdd_cast, Nat.cast_ofNat]; linarith))
  rw [nGt_false_of_le (by linarith : (u0l : ℝ) ≤ u0h'),
      nGt_false_of_le (by linarith : (u1l' : ℝ) ≤ u1h'),
      nGt_false_of_le (by linarith : (u2l' : ℝ) ≤ u2h),
      nGt_false_of_le (by linarith : (v0l' : ℝ) ≤ v0h')] at hchk
  simp only [Bool.or_self] at hchk
  exact hk u0l u0h' u1l' u1h' u2l' u2h v0l' v0h' h0l hu0h' hu1l' hu1h' hu2l' h2h hv0l' hv0h' hchk

lemma checkTree42B305_sound (t : SplitTree4) {x0 x1 x2 y0 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ 4096)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy1 : y1 ≤ 4096) (hS : x0 + x1 + x2 + 4096 = y0 + y1)
    {u0l u0h u1l u1h u2l u2h v0l v0h : Nat}
    (h0l : (u0l : ℝ) ≤ x0) (h0h : x0 ≤ (u0h : ℝ))
    (h1l : (u1l : ℝ) ≤ x1) (h1h : x1 ≤ (u1h : ℝ))
    (h2l : (u2l : ℝ) ≤ x2) (h2h : x2 ≤ (u2h : ℝ))
    (hv0l : (v0l : ℝ) ≤ y0) (hv0h : y0 ≤ (v0h : ℝ))
    (hchk : checkTree42B305 t u0l u0h u1l u1h u2l u2h v0l v0h = true) :
    phi42Factored x0 x1 x2 4096 y0 y1 ≤ (phi42ScaledTarget305 : ℝ) := by
  induction t generalizing u0l u0h u1l u1h u2l u2h v0l v0h with
  | L =>
    exact withTighten42B_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun _ _ _ _ _ _ _ _ a0l a0h a1l a1h a2l a2h b0l b0h hc =>
        checkLeaf42B305_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS a0l a0h a1l a1h a2l a2h b0l b0h hc)
  | s0 l r ihl ihr =>
    exact withTighten42B_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a0l a0h) 2
        rcases le_total x0 (m : ℝ) with hle | hge
        · exact ihl ha0l hle ha1l ha1h ha2l ha2h hb0l hb0h hc.1
        · exact ihr hge ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc.2)
  | s1 l r ihl ihr =>
    exact withTighten42B_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a1l a1h) 2
        rcases le_total x1 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l hle ha2l ha2h hb0l hb0h hc.1
        · exact ihr ha0l ha0h hge ha1h ha2l ha2h hb0l hb0h hc.2)
  | s2 l r ihl ihr =>
    exact withTighten42B_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add a2l a2h) 2
        rcases le_total x2 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l hle hb0l hb0h hc.1
        · exact ihr ha0l ha0h ha1l ha1h hge ha2h hb0l hb0h hc.2)
  | s3 l r ihl ihr =>
    exact withTighten42B_sound hx0 hx01 hx12 hx2 hy0 hy01 hy1 hS h0l h0h h1l h1h h2l h2h hv0l hv0h hchk
      (fun a0l a0h a1l a1h a2l a2h b0l b0h ha0l ha0h ha1l ha1h ha2l ha2h hb0l hb0h hc => by
        simp only [Bool.and_eq_true] at hc; set m := Nat.div (Nat.add b0l b0h) 2
        rcases le_total y0 (m : ℝ) with hle | hge
        · exact ihl ha0l ha0h ha1l ha1h ha2l ha2h hb0l hle hc.1
        · exact ihr ha0l ha0h ha1l ha1h ha2l ha2h hge hb0h hc.2)

/-- Exact 4,473-leaf pure-`Nat` Face A exterior certificate tree (`D = 4096`). -/
def phi42CertTreeA305 : SplitTree4 :=
(.s1 (.s1 (.s2 (.s3 (.s0 (.s1 .L (.s2 .L (.s0 .L .L))) (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s1 (.s2 .L (.s0 .L (.s3 .L .L))) (.s3 (.s2 .L (.s2 .L .L)) (.s2 .L (.s1 (.s0 .L .L) (.s0 .L .L))))) (.s3 (.s1 (.s0 (.s2 .L .L) (.s2 .L .L)) (.s2 .L (.s2 (.s0 .L .L) (.s0 .L (.s1 .L .L))))) (.s2 (.s1 .L .L) (.s2 (.s1 .L (.s3 (.s0 .L .L) (.s3 .L .L))) (.s1 (.s0 .L .L) (.s3 (.s0 .L (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))))))))) (.s3 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s2 .L (.s0 .L .L)) (.s3 .L .L)))) (.s2 (.s0 (.s3 .L (.s1 (.s0 .L .L) (.s3 .L (.s1 .L .L)))) (.s3 .L (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))))) (.s3 (.s0 (.s3 (.s1 .L .L) (.s2 .L .L)) (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s3 (.s1 .L (.s0 .L .L)) (.s1 .L (.s2 .L .L)))) (.s3 (.s1 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s1 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) (.s1 .L .L)))))) (.s2 (.s3 (.s0 (.s2 .L .L) (.s2 .L (.s0 .L .L))) (.s3 (.s0 (.s2 .L .L) (.s2 .L (.s0 .L .L))) (.s0 (.s2 .L .L) (.s2 .L (.s0 .L .L))))) (.s3 (.s0 (.s2 (.s0 .L .L) (.s3 .L .L)) (.s2 (.s0 .L .L) (.s2 .L .L))) (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s2 (.s0 .L .L) (.s1 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))))))))))) (.s3 (.s0 (.s2 (.s1 (.s0 (.s2 .L .L) (.s3 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) (.s1 .L .L))))) (.s2 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s3 (.s0 .L .L) (.s1 .L .L)) (.s3 .L .L))) (.s0 (.s2 (.s3 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L))))) (.s2 (.s0 (.s0 (.s2 (.s3 (.s1 (.s0 .L .L) (.s2 .L .L)) (.s3 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L)))) (.s3 (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s1 .L (.s3 (.s1 .L .L) .L)))) (.s3 (.s2 (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s2 .L .L) (.s3 .L (.s0 .L .L)))) (.s2 (.s3 (.s1 .L (.s2 .L .L)) (.s1 (.s0 .L .L) (.s2 (.s3 .L .L) (.s3 .L (.s0 .L .L))))) (.s1 (.s3 .L (.s0 .L .L)) (.s3 (.s0 .L .L) (.s3 .L .L)))))) (.s3 (.s2 (.s0 (.s3 (.s1 .L .L) (.s2 .L .L)) (.s2 (.s0 .L .L) (.s3 .L (.s0 .L .L)))) (.s0 (.s1 (.s2 .L .L) (.s3 .L .L)) (.s3 .L (.s0 .L .L)))) (.s3 (.s0 (.s2 (.s2 (.s1 .L (.s3 .L (.s0 .L .L))) (.s1 .L (.s3 .L (.s0 .L .L)))) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s1 .L .L))) (.s0 (.s2 (.s1 (.s2 (.s3 .L .L) (.s3 .L .L)) (.s3 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s3 (.s0 .L .L) .L) (.s0 .L .L)))) (.s1 (.s3 .L .L) (.s0 .L .L))) (.s2 (.s3 (.s1 (.s2 .L .L) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) .L)) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L))) .L))))) (.s3 (.s1 (.s0 (.s0 .L .L) .L) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s0 (.s1 (.s0 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s0 .L .L))))))) (.s2 (.s2 (.s3 (.s1 (.s3 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 (.s3 (.s2 .L .L) (.s2 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s3 (.s0 (.s0 .L (.s0 .L .L)) (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L .L))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))))) (.s1 (.s0 (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s3 .L (.s0 .L .L)))) (.s3 (.s0 (.s2 .L (.s3 .L (.s0 .L .L))) (.s2 (.s1 .L .L) (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L))))) (.s2 (.s3 (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s1 (.s0 .L (.s3 .L .L)) (.s0 .L (.s3 .L .L)))) (.s3 (.s0 (.s0 .L .L) (.s2 (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 .L (.s3 .L .L))))) (.s0 (.s1 .L .L) (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))))))))) (.s3 (.s0 (.s3 (.s1 .L .L) (.s2 .L (.s3 .L (.s0 .L .L)))) (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s3 .L (.s2 .L .L)) (.s3 .L (.s2 .L (.s3 .L .L)))))) (.s3 (.s0 (.s2 (.s1 (.s3 .L (.s2 .L (.s0 .L .L))) (.s3 .L (.s0 .L (.s0 .L .L)))) (.s2 (.s1 (.s3 .L (.s0 .L (.s0 .L .L))) (.s3 .L (.s0 .L (.s3 .L (.s0 .L .L))))) (.s1 (.s3 .L (.s0 .L (.s2 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) (.s3 .L (.s0 .L .L))))))) (.s2 (.s1 (.s3 .L (.s2 .L (.s0 .L .L))) (.s1 (.s3 .L (.s0 .L (.s0 .L .L))) (.s3 .L (.s0 .L (.s0 .L .L))))) (.s0 (.s2 (.s3 (.s0 .L .L) (.s1 (.s0 (.s0 .L .L) .L) (.s3 (.s0 .L .L) (.s2 .L .L)))) (.s3 (.s1 .L (.s1 .L .L)) (.s1 (.s0 (.s0 .L .L) .L) (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L (.s2 .L (.s3 .L (.s0 .L .L)))))))) (.s3 (.s2 (.s0 .L .L) (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s2 .L (.s0 .L .L))))) (.s2 (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s2 .L (.s3 .L .L)))) (.s3 (.s0 (.s2 .L (.s1 .L (.s3 .L .L))) (.s2 (.s0 .L .L) (.s1 .L (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L)))))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s3 (.s2 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))))) (.s2 (.s3 (.s0 .L .L) (.s1 .L (.s2 .L (.s0 .L .L)))) (.s3 (.s1 .L (.s2 (.s0 .L .L) .L)) (.s0 (.s1 .L .L) .L)))))))))) (.s0 (.s2 (.s1 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s3 .L (.s0 .L .L)))) (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s3 .L .L))) (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))))) (.s3 (.s0 (.s1 .L .L) (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) .L))))) (.s3 (.s2 (.s1 (.s0 (.s3 .L .L) (.s3 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L)))))) (.s1 (.s0 (.s3 .L (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s0 .L (.s1 .L .L))) (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L))))))) (.s2 (.s3 (.s1 (.s0 (.s0 .L .L) (.s3 (.s1 .L .L) (.s0 .L .L))) (.s0 (.s0 .L (.s1 .L .L)) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s0 (.s1 .L .L) (.s3 (.s2 .L (.s0 .L .L)) .L)))) (.s1 (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L)))) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L))) (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L)) (.s3 (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s0 .L .L) .L))))))) (.s1 (.s2 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s3 (.s2 (.s0 .L .L) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) .L)))) (.s3 (.s2 (.s0 (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s3 .L (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) .L) (.s1 .L (.s2 (.s0 .L .L) .L)))) (.s2 (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s3 (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s1 .L (.s0 .L .L)))))) (.s3 (.s2 (.s1 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L))))) (.s3 (.s0 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s3 .L .L) (.s0 (.s0 .L .L) (.s3 (.s2 .L .L) (.s0 .L .L))))) (.s2 (.s0 (.s3 (.s0 .L .L) (.s1 .L (.s2 .L .L))) (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L))) (.s0 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L))) (.s1 (.s3 (.s0 .L .L) .L) (.s2 (.s3 .L .L) .L))))) (.s0 (.s2 (.s0 (.s1 .L .L) (.s3 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))) (.s2 (.s0 (.s3 (.s1 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) (.s0 (.s0 .L .L) .L)))))) (.s2 (.s0 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L))) (.s3 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 .L .L) (.s0 .L .L)))) (.s3 (.s0 (.s2 (.s3 (.s0 (.s0 .L .L) .L) (.s0 .L .L)) (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s0 (.s2 (.s3 .L .L) .L) .L))))))))) (.s0 (.s3 (.s0 (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s1 (.s0 .L .L) .L) (.s3 .L (.s0 .L .L))))) (.s3 (.s0 (.s1 (.s0 .L (.s3 .L .L)) (.s0 .L (.s0 .L .L))) (.s1 (.s2 (.s0 .L (.s3 .L (.s1 .L .L))) (.s0 (.s0 .L .L) (.s3 .L (.s0 .L (.s0 .L .L))))) (.s3 (.s0 .L .L) (.s0 .L (.s1 (.s3 .L .L) (.s3 .L .L)))))) (.s0 (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))) (.s3 (.s2 (.s0 (.s1 .L .L) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s1 (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))) (.s3 (.s1 (.s1 .L .L) .L) (.s2 .L (.s0 .L .L)))))) (.s2 (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) (.s0 (.s1 (.s3 (.s1 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 (.s1 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)))))))) (.s3 (.s1 (.s0 (.s3 .L (.s3 .L (.s2 .L (.s0 .L (.s0 .L .L))))) (.s3 (.s0 .L .L) (.s0 (.s2 (.s3 .L (.s1 .L .L)) (.s3 .L (.s2 (.s1 .L (.s0 .L .L)) (.s3 .L (.s1 .L (.s0 .L .L)))))) (.s2 (.s0 (.s3 .L (.s1 .L .L)) (.s3 .L (.s0 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s2 (.s1 .L (.s3 .L .L)) (.s3 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s3 .L (.s0 (.s0 .L .L) .L)) (.s3 .L (.s1 .L (.s0 .L .L)))))))))) (.s0 (.s3 (.s0 .L .L) (.s0 (.s1 .L .L) (.s3 (.s0 .L .L) (.s1 (.s0 .L (.s2 .L (.s3 .L .L))) (.s0 .L (.s3 .L (.s0 .L .L))))))) (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s3 (.s2 .L (.s0 .L (.s0 .L .L))) (.s2 (.s0 (.s3 .L (.s1 .L .L)) (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L)))) (.s0 (.s1 (.s3 .L (.s0 .L (.s0 .L .L))) (.s3 .L (.s0 .L .L))) (.s3 (.s1 (.s0 .L .L) .L) (.s1 (.s0 (.s0 .L .L) .L) .L))))) (.s3 (.s1 (.s1 .L .L) .L) (.s1 (.s3 (.s1 (.s0 .L .L) .L) (.s1 (.s2 (.s0 .L .L) .L) .L)) .L)))))) (.s3 (.s0 (.s3 (.s1 (.s0 (.s2 (.s0 .L .L) (.s3 .L (.s2 .L (.s0 .L .L)))) (.s2 (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s3 (.s0 (.s1 .L .L) (.s2 (.s0 .L .L) (.s1 .L (.s2 .L (.s0 .L .L))))) (.s0 (.s2 (.s0 .L .L) (.s1 .L (.s3 .L .L))) (.s2 (.s1 .L (.s3 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s3 .L (.s2 .L (.s0 .L .L))) (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L)))))))))) (.s0 (.s1 (.s3 .L (.s2 .L (.s0 .L .L))) (.s3 .L (.s0 .L (.s0 .L .L)))) (.s3 (.s2 (.s0 .L (.s1 .L .L)) (.s0 (.s1 .L (.s0 .L .L)) (.s1 (.s0 (.s1 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s0 .L .L) .L)))) (.s2 (.s0 (.s1 .L .L) (.s3 (.s1 (.s0 .L .L) .L) (.s2 .L (.s0 .L (.s0 .L .L))))) (.s0 (.s1 (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s1 (.s3 .L .L) .L)) (.s1 (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 (.s1 .L .L) (.s1 .L .L))) (.s2 (.s0 .L .L) .L))))))) (.s1 (.s0 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s3 .L .L)) (.s3 (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s1 .L (.s3 .L (.s0 .L .L))) (.s0 .L (.s1 .L (.s3 (.s0 .L .L) (.s0 .L .L))))))) (.s2 (.s1 (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L (.s2 .L (.s3 .L (.s0 .L (.s0 .L .L)))))) (.s3 (.s0 .L (.s1 (.s0 .L .L) (.s3 .L .L))) (.s0 (.s1 .L .L) (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s2 .L (.s0 (.s0 .L .L) (.s1 .L .L))))))) (.s3 (.s0 (.s2 (.s1 .L (.s3 .L (.s0 .L .L))) (.s1 (.s3 .L (.s0 .L .L)) (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))))) (.s1 (.s2 (.s3 (.s0 .L .L) (.s0 .L (.s1 .L .L))) (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s2 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s2 .L .L))))) (.s2 (.s3 (.s0 (.s0 .L .L) (.s2 .L (.s1 .L .L))) (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s1 .L .L) (.s1 .L .L)))) (.s3 (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)))))) (.s0 (.s2 (.s1 (.s3 .L .L) (.s3 (.s2 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L)))) (.s1 (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L (.s1 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s2 (.s3 (.s0 .L (.s2 .L (.s1 .L .L))) (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) .L)))) (.s2 (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s2 .L .L) (.s2 .L .L))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) (.s0 (.s3 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s0 .L .L) .L)))))))) (.s0 (.s3 (.s2 (.s1 .L .L) (.s1 (.s0 .L (.s3 .L (.s0 .L .L))) (.s0 .L (.s2 .L (.s0 .L .L))))) (.s2 (.s0 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))))) (.s2 (.s3 (.s0 (.s2 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s0 (.s0 .L .L) (.s2 .L .L)) .L))) (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s1 (.s0 (.s3 (.s0 .L .L) .L) (.s0 .L .L)) .L))) (.s0 (.s3 (.s1 (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 (.s0 (.s0 .L .L) .L) .L) .L)) (.s1 (.s3 (.s0 (.s1 (.s3 .L .L) .L) (.s1 .L .L)) .L) .L)))))) (.s2 (.s3 (.s1 (.s3 (.s0 .L .L) (.s0 (.s1 .L .L) (.s2 .L (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L (.s3 .L (.s0 .L .L))))) (.s3 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s1 (.s3 (.s0 .L .L) (.s0 (.s1 .L .L) (.s1 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) .L)))))) (.s1 (.s3 (.s0 (.s2 .L (.s3 .L (.s2 .L (.s0 .L .L)))) (.s2 (.s0 .L .L) (.s3 (.s0 .L (.s0 .L .L)) (.s1 .L (.s2 (.s0 .L .L) (.s0 .L .L)))))) (.s1 (.s2 (.s3 .L .L) (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s2 .L .L)))) (.s0 (.s3 (.s2 .L (.s3 .L (.s0 .L .L))) (.s2 .L (.s3 (.s0 .L .L) .L))) (.s2 (.s3 (.s0 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s3 (.s0 (.s2 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)))))) (.s3 (.s0 (.s3 (.s0 (.s1 .L .L) (.s2 .L (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s2 .L (.s1 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))))) (.s2 (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) (.s0 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)) .L))) (.s0 (.s2 (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)) (.s1 (.s3 (.s0 .L .L) .L) .L))) (.s1 (.s1 (.s2 (.s0 .L .L) .L) .L) .L))))) (.s1 (.s3 (.s0 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 (.s0 .L .L) (.s2 .L (.s1 .L (.s0 .L .L))))) (.s1 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s3 .L (.s1 .L .L)) (.s3 (.s0 .L .L) (.s1 .L .L))))) (.s1 (.s2 (.s0 (.s3 .L .L) (.s1 .L (.s3 .L (.s2 .L .L)))) (.s0 (.s3 (.s1 .L .L) (.s1 .L (.s0 .L .L))) (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s2 .L .L))))) (.s2 (.s0 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s1 .L .L))) (.s3 (.s2 (.s1 .L .L) (.s1 .L .L)) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)))) (.s0 (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)))))) (.s1 (.s3 (.s2 (.s2 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s2 (.s3 (.s0 (.s1 .L .L) .L) (.s0 (.s2 .L .L) .L)) (.s2 (.s1 .L .L) .L))) (.s3 (.s2 (.s0 (.s2 (.s3 .L .L) (.s1 .L .L)) (.s0 (.s3 .L (.s0 .L .L)) .L)) (.s0 (.s3 .L (.s0 .L .L)) .L)) (.s2 (.s1 (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s0 (.s3 (.s0 .L .L) .L) .L)) (.s0 .L .L))))) (.s1 (.s3 (.s2 (.s0 (.s3 (.s1 .L (.s2 .L (.s0 .L .L))) (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s3 (.s0 (.s2 .L .L) (.s2 .L .L)) (.s0 (.s2 .L .L) (.s1 .L .L))) (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)))) (.s1 (.s2 (.s3 (.s0 (.s2 .L .L) (.s0 (.s1 .L .L) .L)) (.s0 (.s2 .L .L) (.s0 .L .L))) (.s0 (.s3 (.s0 .L .L) .L) .L)) (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s2 (.s1 (.s0 .L .L) .L) .L)) (.s0 (.s0 .L .L) .L)))) (.s0 (.s2 (.s3 (.s3 (.s0 (.s1 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L))) (.s0 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 (.s0 .L .L) .L) .L))) (.s0 (.s1 (.s3 (.s2 (.s0 .L .L) .L) .L) (.s2 .L .L)) (.s1 (.s0 .L .L) .L))) (.s0 (.s3 (.s2 (.s3 (.s1 .L .L) .L) .L) .L) (.s3 (.s1 .L .L) .L))) (.s2 (.s0 (.s3 (.s1 (.s2 (.s0 (.s1 .L .L) .L) .L) .L) .L) .L) (.s0 .L .L))))) (.s0 (.s2 (.s3 (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 (.s1 .L .L) (.s1 .L .L))) (.s2 (.s3 .L (.s0 .L .L)) (.s0 (.s2 .L .L) .L))) (.s2 (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 (.s3 (.s1 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) .L))) (.s0 (.s1 (.s3 (.s0 (.s2 (.s3 .L .L) .L) (.s0 .L .L)) .L) .L) (.s0 .L .L))) (.s3 (.s0 (.s1 (.s3 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s3 (.s0 .L .L) .L) .L)) (.s2 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) .L)) (.s0 (.s1 (.s0 .L .L) .L) .L))) (.s1 (.s3 (.s1 (.s2 (.s0 .L .L) .L) .L) .L) .L))))) (.s2 (.s3 (.s0 (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) (.s3 (.s1 (.s2 .L (.s3 .L (.s0 .L .L))) (.s0 (.s1 .L .L) (.s2 .L (.s3 (.s0 .L .L) .L)))) (.s2 (.s0 .L .L) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))))) (.s1 (.s3 (.s0 (.s2 (.s3 (.s0 .L .L) (.s1 .L .L)) (.s3 (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s2 .L .L) .L)) (.s2 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s3 (.s0 .L .L) .L) .L)))) (.s0 (.s2 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s1 (.s2 (.s0 .L .L) .L) .L))) (.s0 (.s3 (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)))) (.s0 (.s3 (.s0 (.s2 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s1 (.s3 (.s0 .L .L) .L) .L))) (.s3 (.s0 (.s0 (.s1 (.s3 (.s2 (.s0 .L (.s1 .L (.s3 .L .L))) (.s1 (.s0 .L (.s3 .L .L)) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)))) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s2 .L .L)))) (.s2 (.s3 (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 .L .L)) (.s0 (.s3 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s0 (.s1 .L .L) .L) .L)))) (.s2 (.s1 (.s3 (.s0 (.s3 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s1 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s1 (.s0 .L .L) .L) (.s0 .L .L))) (.s0 (.s3 (.s1 (.s3 (.s0 .L .L) .L) .L) .L) (.s1 (.s0 (.s2 .L .L) .L) .L))) (.s1 (.s0 (.s3 (.s1 (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) (.s3 (.s1 (.s0 (.s3 (.s0 .L .L) .L) .L) .L) .L)) (.s0 (.s0 .L .L) .L)))) (.s1 (.s1 (.s3 (.s2 (.s0 (.s1 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) (.s0 (.s2 (.s0 .L .L) .L) .L)) .L)) (.s0 (.s3 (.s0 (.s1 (.s0 (.s1 .L .L) .L) .L) (.s1 .L .L)) (.s0 (.s2 (.s0 .L .L) .L) .L)) .L)))))))) (.s0 (.s3 (.s3 (.s1 (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L (.s0 .L .L)))) (.s0 (.s1 (.s2 (.s3 .L (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s3 .L (.s0 .L .L)) (.s1 .L (.s2 .L (.s3 (.s0 .L .L) (.s0 .L (.s3 .L (.s0 .L .L)))))))))) (.s1 (.s3 (.s2 (.s1 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s1 .L .L) (.s1 .L (.s0 .L .L))))) (.s2 (.s1 (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) (.s2 .L (.s0 .L .L)))) (.s2 (.s3 .L (.s0 .L .L)) (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s1 .L .L))))) (.s3 (.s0 (.s1 .L (.s2 .L (.s2 .L (.s0 .L .L)))) (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L))))) (.s0 (.s1 (.s2 .L .L) (.s2 (.s3 .L (.s0 .L .L)) (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L (.s0 .L .L)))) (.s0 (.s1 .L (.s2 .L (.s1 .L .L))) (.s1 .L (.s3 (.s0 .L .L) (.s2 .L .L))))))) (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 (.s2 .L (.s3 .L .L)) (.s1 .L .L)))) (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 (.s1 .L (.s2 .L .L)) .L)))))))))) (.s3 (.s0 (.s1 (.s2 (.s3 (.s0 .L (.s1 .L .L)) (.s0 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s2 .L (.s0 .L .L))))) (.s0 (.s3 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L)))))) (.s2 (.s1 (.s3 (.s0 .L (.s0 .L .L)) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L)))))) (.s3 (.s0 (.s3 (.s2 .L (.s1 .L (.s0 .L .L))) (.s2 .L (.s0 .L (.s1 .L .L)))) (.s3 (.s1 (.s0 .L .L) (.s0 (.s2 .L (.s3 .L (.s0 .L .L))) (.s2 .L (.s1 .L (.s2 .L .L))))) (.s0 (.s1 .L (.s2 .L .L)) (.s1 (.s0 .L .L) (.s2 (.s0 .L .L) .L))))) (.s0 (.s3 (.s1 .L (.s0 .L (.s2 .L .L))) (.s0 (.s0 .L .L) (.s2 .L (.s1 .L .L)))) (.s0 (.s2 (.s1 .L (.s3 .L .L)) (.s1 .L .L)) (.s2 (.s1 (.s0 .L .L) (.s3 .L .L)) (.s1 .L .L))))))) (.s1 (.s3 (.s2 (.s0 (.s1 .L (.s0 .L .L)) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))))) (.s2 (.s1 (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) (.s3 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s3 .L (.s1 .L (.s0 .L .L)))) (.s0 (.s0 .L .L) (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L (.s2 .L .L))))))) (.s1 (.s0 (.s0 .L .L) (.s2 (.s3 .L (.s2 .L (.s0 .L .L))) (.s3 .L (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s2 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))))))) (.s2 (.s3 (.s1 (.s0 (.s2 (.s0 .L .L) (.s3 .L .L)) (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L)))) (.s0 (.s2 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) .L)))) (.s1 (.s0 (.s3 (.s0 .L (.s0 .L .L)) (.s2 .L .L)) (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L (.s3 .L (.s0 .L .L))))) (.s3 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L (.s2 .L .L)) (.s0 .L .L))))) (.s0 (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 .L .L))))) (.s3 (.s0 (.s2 (.s1 (.s1 .L (.s0 .L .L)) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L))) (.s1 (.s3 .L .L) (.s3 (.s0 (.s3 (.s1 .L (.s1 .L .L)) (.s1 .L .L)) (.s1 .L (.s2 .L .L))) .L))) (.s2 (.s1 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s1 .L (.s0 .L .L)))) (.s0 (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s1 .L .L)) (.s1 (.s0 (.s3 .L .L) (.s3 .L .L)) (.s2 (.s0 .L .L) .L))))))) (.s0 (.s1 (.s3 (.s0 (.s2 (.s1 (.s0 .L .L) (.s2 .L .L)) (.s1 (.s0 .L .L) (.s2 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s0 .L .L) (.s3 (.s0 .L .L) .L)))) (.s2 (.s3 (.s1 (.s0 .L (.s2 .L .L)) (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L (.s2 (.s1 .L .L) (.s0 .L .L))))) (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 .L (.s1 (.s0 .L .L) .L))))) (.s0 (.s3 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L)) (.s0 (.s1 .L .L) (.s2 .L (.s0 .L .L)))) (.s2 (.s1 (.s2 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s2 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s1 .L .L))) (.s3 (.s2 (.s1 (.s2 (.s0 .L .L) .L) .L) .L) (.s2 (.s1 (.s0 .L (.s0 .L .L)) .L) .L))))) (.s3 (.s1 (.s0 (.s2 (.s1 (.s2 (.s3 .L (.s1 .L .L)) (.s3 .L (.s1 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s0 .L (.s1 .L .L))) (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s3 (.s1 .L .L) (.s0 .L (.s1 .L .L))) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)))) (.s1 (.s2 (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L)))) (.s3 (.s1 .L (.s3 .L (.s0 .L .L))) (.s3 (.s1 .L (.s2 .L .L)) (.s0 .L (.s1 .L .L))))) (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s1 .L .L)) (.s1 (.s2 (.s3 .L .L) .L) (.s2 (.s0 .L (.s0 .L .L)) .L)))) (.s2 (.s3 (.s2 (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L (.s2 (.s0 .L .L) (.s3 .L (.s0 .L .L))))) (.s1 (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))))) (.s2 (.s3 (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L (.s2 .L .L)))) (.s1 (.s3 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 (.s2 .L .L) (.s0 (.s0 .L .L) .L))))) (.s0 (.s3 (.s2 (.s1 .L .L) .L) (.s1 (.s0 .L .L) .L)) (.s2 (.s3 (.s1 (.s0 .L .L) .L) .L) .L))))) (.s0 (.s3 (.s2 (.s1 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L .L)) (.s2 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L .L)) (.s2 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 (.s3 (.s1 (.s2 (.s1 (.s2 .L .L) (.s3 .L .L)) (.s1 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)) (.s2 (.s1 (.s3 (.s1 .L .L) (.s1 .L .L)) .L) (.s1 (.s0 .L .L) .L))) (.s1 (.s3 (.s2 (.s1 (.s3 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s2 .L .L) (.s0 .L (.s0 .L .L)))) (.s1 (.s3 (.s0 .L .L) .L) .L)) (.s2 (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s0 .L .L)) (.s0 .L .L)) .L)) (.s2 (.s2 .L .L) .L))) (.s1 (.s0 .L .L) .L)))) (.s1 (.s0 (.s2 (.s1 (.s3 (.s2 (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))) (.s3 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s3 (.s2 .L .L) .L) (.s2 (.s3 (.s0 .L .L) .L) .L)))) (.s3 (.s1 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s0 .L .L)) (.s1 (.s0 (.s0 .L .L) (.s0 .L .L)) .L))) (.s1 (.s3 (.s2 (.s0 (.s2 (.s1 (.s2 .L .L) (.s3 .L .L)) (.s1 (.s0 .L .L) .L)) (.s2 (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L .L)) (.s3 (.s0 .L .L) .L))) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 (.s2 (.s1 (.s2 .L .L) (.s3 .L .L)) (.s3 .L .L)) (.s3 (.s2 (.s1 (.s0 .L .L) .L) .L) (.s1 .L .L))) .L)) (.s3 (.s2 (.s3 (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s1 .L .L) .L)) (.s0 (.s2 (.s0 .L .L) .L) (.s1 .L .L))) .L) (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) .L) .L) (.s3 .L .L)) .L)))) (.s0 (.s3 (.s0 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s2 (.s2 (.s1 .L .L) .L) .L)) (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s0 .L .L)) .L)) (.s2 (.s1 (.s2 (.s1 (.s0 (.s0 .L .L) .L) .L) .L) .L) .L))))))) (.s3 (.s1 (.s3 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s1 (.s3 (.s2 .L (.s0 .L .L)) (.s2 .L (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L)))))) (.s3 (.s3 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s1 (.s0 .L .L) .L) .L))) (.s1 (.s2 (.s0 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) (.s2 .L .L))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 .L .L))) (.s0 (.s3 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s3 .L (.s0 .L .L)) .L))) (.s2 (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)))) (.s0 (.s3 .L (.s2 (.s0 .L .L) .L)) (.s0 .L .L)))))) (.s1 (.s3 (.s0 (.s2 (.s3 (.s1 (.s0 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s1 .L (.s0 .L .L))))) (.s1 (.s0 (.s2 (.s0 .L .L) (.s3 .L (.s2 .L (.s0 .L .L)))) (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s2 (.s3 (.s1 (.s0 .L .L) (.s0 .L (.s2 .L (.s1 .L .L)))) (.s1 (.s0 (.s0 .L .L) (.s2 (.s3 .L .L) (.s3 .L (.s1 .L (.s0 .L .L))))) (.s0 (.s2 (.s0 .L .L) (.s3 .L (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L)))) (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))))))) (.s3 (.s1 (.s0 .L (.s2 .L .L)) (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) .L))) (.s1 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)))))))) (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s1 (.s2 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))) (.s1 (.s0 (.s3 (.s2 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L))) (.s3 (.s0 .L .L) (.s2 (.s1 .L .L) .L))) (.s3 (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)) (.s0 (.s2 (.s1 (.s0 .L .L) .L) .L) (.s2 (.s1 .L .L) .L)))))) (.s3 (.s2 (.s2 (.s0 (.s1 .L (.s2 .L (.s0 .L .L))) (.s3 .L (.s1 .L (.s2 .L .L)))) (.s0 (.s1 (.s0 .L .L) (.s3 .L (.s0 .L .L))) (.s1 .L (.s0 .L .L)))) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s2 (.s3 (.s2 (.s2 .L (.s0 .L .L)) (.s1 .L (.s2 (.s0 .L .L) .L))) (.s2 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) .L) (.s1 .L (.s1 .L (.s0 .L .L))))) (.s1 (.s3 .L .L) (.s2 (.s3 .L .L) .L)))) (.s1 .L .L)) (.s2 (.s3 (.s0 (.s2 (.s2 (.s3 .L (.s1 .L (.s0 .L .L))) (.s3 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) (.s2 (.s0 (.s0 .L .L) .L) .L)) (.s2 (.s1 (.s3 .L (.s2 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L))) .L)) (.s0 (.s2 (.s3 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 (.s2 .L .L) (.s3 .L (.s0 .L .L))) (.s0 (.s2 .L .L) (.s3 .L .L))) (.s0 (.s1 (.s0 .L .L) .L) .L))) (.s2 (.s0 .L .L) .L)) (.s2 (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s1 .L .L) .L)) (.s2 (.s0 (.s3 (.s0 .L .L) .L) .L) .L)) .L))) .L)))) (.s1 (.s3 (.s2 (.s3 (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s2 (.s3 .L .L) (.s3 .L .L)))) (.s2 (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s3 (.s1 .L (.s2 .L .L)) (.s0 (.s1 .L .L) .L)))) (.s0 (.s2 (.s3 (.s1 .L (.s2 .L .L)) (.s1 .L (.s2 .L .L))) (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s0 .L .L)))) (.s2 (.s3 (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) .L)) (.s1 .L (.s2 (.s0 .L .L) .L))) (.s1 (.s3 .L .L) (.s2 (.s0 .L .L) .L))))) (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s3 (.s0 .L .L) .L)) (.s2 (.s0 (.s3 (.s3 .L .L) .L) (.s1 .L .L)) .L))) (.s3 (.s1 (.s2 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)) .L) (.s2 (.s0 (.s2 (.s3 (.s0 .L .L) .L) .L) (.s2 (.s3 (.s0 .L .L) .L) .L)) .L)) (.s1 (.s2 (.s3 (.s1 .L .L) .L) .L) (.s2 (.s3 .L .L) .L)))) (.s2 (.s0 (.s3 (.s3 (.s2 (.s1 (.s3 (.s0 (.s2 .L .L) (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L (.s0 .L .L))))) (.s0 (.s2 .L (.s1 .L (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s0 .L (.s2 .L .L))) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L)))))) (.s0 (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L (.s1 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s3 (.s2 (.s1 (.s0 .L (.s2 .L .L)) (.s0 (.s0 .L .L) (.s3 .L .L))) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) .L))) (.s2 (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s3 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) .L))))) (.s0 (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)) (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) .L)) (.s1 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) .L) (.s2 (.s0 (.s0 .L .L) .L) .L)) (.s2 (.s0 .L .L) .L)))) (.s0 (.s2 (.s1 (.s3 (.s2 (.s3 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s2 (.s1 .L .L) (.s0 .L .L))) (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s0 .L .L) .L))) (.s1 (.s3 (.s1 (.s0 .L .L) .L) .L) .L)) (.s2 (.s1 (.s3 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) .L)) (.s2 (.s3 (.s0 (.s1 (.s0 .L .L) .L) (.s0 .L .L)) .L) .L)) (.s1 (.s0 .L .L) .L)))) (.s2 (.s0 (.s1 (.s3 (.s3 (.s0 .L .L) .L) .L) (.s2 (.s0 .L .L) .L)) (.s1 (.s2 (.s0 .L .L) .L) .L)) (.s0 .L .L))) (.s1 (.s3 (.s2 (.s3 (.s3 (.s2 (.s1 .L (.s0 (.s2 .L .L) (.s1 .L (.s0 .L .L)))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) .L)) (.s1 (.s2 (.s2 .L .L) (.s0 .L .L)) (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s1 .L .L)) .L))) (.s1 (.s3 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s0 (.s0 .L .L) .L) .L))) (.s1 (.s3 (.s0 .L .L) .L) (.s0 .L .L))) (.s1 .L .L)) (.s3 (.s2 (.s0 (.s3 (.s2 (.s0 (.s3 (.s1 (.s2 (.s0 .L .L) .L) (.s3 .L .L)) (.s1 (.s0 .L .L) .L)) (.s1 (.s2 (.s3 (.s0 .L .L) .L) .L) .L)) (.s0 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)) (.s2 (.s1 (.s3 .L .L) .L) .L)) (.s0 .L .L)) .L))) (.s0 (.s3 (.s2 (.s0 (.s1 (.s0 .L .L) .L) .L) .L) .L) .L)))) (.s1 (.s2 (.s0 (.s3 (.s3 (.s0 (.s2 (.s1 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s1 (.s0 .L .L) .L) (.s3 .L (.s0 .L .L))))) (.s0 (.s3 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) (.s0 (.s1 .L .L) (.s1 (.s0 .L .L) .L))) (.s2 (.s1 (.s3 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 (.s1 .L .L) (.s2 (.s0 .L .L) .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)))) (.s1 (.s0 (.s3 .L .L) (.s0 .L .L)) .L))) (.s2 (.s3 (.s1 (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) (.s3 .L .L))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) .L) (.s2 (.s0 .L .L) .L))) (.s0 (.s1 (.s3 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) .L)) (.s2 (.s1 .L .L) .L)) (.s1 (.s2 (.s1 (.s2 (.s3 (.s0 .L .L) .L) .L) .L) .L) .L))) (.s1 (.s0 (.s3 (.s0 .L .L) .L) .L) .L)))) (.s0 (.s3 (.s2 (.s1 (.s3 (.s0 (.s3 (.s2 (.s1 .L .L) (.s0 .L .L)) (.s2 (.s1 (.s0 .L .L) .L) .L)) (.s3 (.s2 (.s1 (.s3 .L .L) (.s0 .L .L)) .L) (.s2 (.s0 (.s0 .L .L) .L) .L))) (.s2 (.s0 (.s1 (.s0 .L .L) .L) .L) .L)) (.s3 (.s2 (.s0 (.s3 (.s0 .L .L) .L) .L) .L) .L)) (.s1 (.s0 (.s0 .L .L) .L) .L)) (.s2 (.s0 .L .L) .L)) (.s2 (.s3 (.s1 (.s3 (.s2 (.s0 (.s1 (.s0 (.s3 .L .L) .L) .L) .L) .L) .L) (.s0 .L .L)) .L) .L))) (.s3 (.s1 (.s3 (.s0 (.s2 (.s3 .L (.s2 (.s0 .L .L) (.s0 .L .L))) .L) (.s2 (.s3 .L (.s1 .L .L)) .L)) (.s2 (.s0 (.s2 (.s3 (.s1 (.s3 .L (.s0 .L .L)) .L) (.s0 .L .L)) .L) (.s1 .L .L)) .L)) (.s2 (.s0 (.s3 (.s3 (.s0 .L .L) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L)) .L)) (.s0 (.s3 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L)) (.s2 (.s2 (.s0 (.s3 (.s3 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s2 .L .L) .L)) (.s0 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) (.s0 .L .L))) (.s0 (.s2 (.s0 .L .L) .L) .L)) (.s3 .L .L)) (.s0 (.s3 (.s0 (.s3 (.s0 .L .L) .L) .L) .L) .L)) (.s2 (.s0 (.s1 (.s2 .L .L) (.s2 .L (.s0 .L .L))) .L) (.s1 (.s2 (.s0 .L .L) .L) .L)))))))) (.s0 (.s3 (.s0 (.s2 (.s3 (.s2 (.s0 (.s1 .L (.s3 (.s0 .L .L) (.s1 .L (.s0 .L (.s3 .L (.s0 .L .L)))))) (.s1 .L (.s3 (.s2 (.s1 .L (.s0 .L (.s0 .L .L))) (.s1 .L (.s0 .L (.s0 .L .L)))) (.s1 (.s0 .L .L) (.s0 (.s3 (.s2 .L (.s0 .L .L)) (.s1 .L .L)) (.s3 (.s1 .L (.s2 .L .L)) (.s1 (.s0 .L .L) .L))))))) (.s0 (.s1 .L (.s1 .L .L)) (.s1 .L (.s1 (.s2 (.s0 .L .L) (.s1 .L .L)) .L)))) (.s0 (.s1 (.s2 .L (.s0 .L .L)) (.s3 (.s1 (.s2 .L (.s1 .L .L)) .L) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) .L))) (.s1 (.s3 (.s2 .L (.s0 .L .L)) (.s1 .L (.s2 .L (.s0 .L .L)))) (.s1 (.s3 (.s2 (.s0 .L (.s3 .L (.s0 .L .L))) (.s1 (.s2 .L .L) .L)) (.s2 (.s1 .L .L) .L)) .L)))) (.s0 (.s3 (.s1 .L .L) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) (.s1 (.s3 (.s2 (.s0 .L .L) .L) (.s1 .L .L)) .L))) (.s3 (.s1 (.s3 (.s1 .L .L) (.s0 (.s2 .L .L) (.s1 .L .L))) (.s3 (.s0 (.s1 (.s0 .L .L) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s1 .L (.s1 .L .L))) (.s2 (.s1 .L (.s3 .L (.s0 .L .L))) (.s1 .L (.s1 .L .L))))) (.s1 (.s0 .L .L) (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s1 .L (.s2 .L .L)) .L)))) (.s0 (.s2 (.s1 (.s0 (.s0 .L .L) (.s2 .L .L)) (.s0 (.s3 (.s2 (.s1 .L (.s1 .L .L)) (.s1 .L .L)) (.s1 (.s1 .L .L) .L)) (.s2 (.s3 (.s1 .L (.s1 .L .L)) (.s1 .L .L)) (.s1 (.s1 .L .L) .L)))) (.s1 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L)) (.s1 (.s2 (.s2 .L .L) (.s0 .L .L)) (.s0 (.s2 (.s0 (.s1 (.s0 .L .L) .L) .L) .L) .L))))) (.s1 (.s2 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 (.s2 .L .L) .L) (.s0 (.s0 .L .L) .L))) (.s3 (.s0 (.s0 .L .L) .L) (.s1 .L .L))) (.s0 (.s2 (.s1 (.s2 (.s3 (.s0 (.s3 (.s0 .L .L) .L) (.s1 .L .L)) (.s1 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) .L)) .L) .L) (.s3 (.s0 (.s1 .L .L) .L) (.s0 .L .L)))))) (.s0 (.s3 (.s1 (.s2 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s0 .L .L) .L)) (.s0 (.s0 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 .L .L)) .L) (.s2 (.s2 (.s1 (.s3 (.s0 .L .L) .L) (.s3 .L .L)) .L) .L)) (.s0 (.s2 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s3 (.s2 (.s1 .L .L) .L) .L)))) (.s0 (.s0 (.s1 (.s2 (.s1 .L .L) .L) .L) (.s3 (.s1 (.s1 .L .L) .L) (.s3 .L .L))) (.s3 (.s1 (.s2 (.s0 .L .L) .L) (.s0 .L .L)) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))))) (.s3 (.s2 (.s1 (.s0 (.s3 (.s2 (.s0 .L .L) .L) (.s0 .L (.s0 .L .L))) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L))) (.s0 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))) .L) (.s2 (.s1 (.s2 (.s1 (.s0 .L .L) .L) (.s0 .L .L)) .L) .L)))) (.s2 (.s0 (.s3 (.s2 (.s1 (.s0 (.s1 (.s3 (.s1 .L .L) (.s0 .L .L)) (.s3 .L .L)) (.s2 .L .L)) (.s0 (.s2 (.s1 (.s1 .L .L) (.s3 .L .L)) .L) (.s3 (.s0 .L .L) .L))) (.s0 (.s0 (.s0 .L .L) (.s0 .L .L)) .L)) (.s2 (.s1 (.s1 .L .L) .L) .L)) (.s2 (.s1 (.s2 .L .L) .L) .L)) .L)))) (.s1 (.s3 (.s1 (.s0 (.s0 (.s2 (.s3 (.s1 (.s2 (.s0 .L (.s1 .L (.s0 .L .L))) (.s0 (.s0 .L .L) (.s2 (.s0 .L (.s3 .L (.s0 .L .L))) (.s0 (.s0 .L .L) (.s1 .L (.s2 .L (.s0 .L .L))))))) (.s0 (.s1 (.s2 .L (.s0 .L .L)) .L) (.s1 (.s2 (.s0 (.s0 .L .L) (.s1 (.s3 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L)))) (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s1 .L .L))) .L))) .L))) (.s1 (.s0 (.s3 (.s2 (.s0 .L .L) (.s0 .L (.s3 (.s2 .L .L) (.s2 .L (.s1 .L .L))))) (.s2 (.s0 .L (.s1 .L (.s0 .L .L))) (.s1 (.s2 (.s3 .L .L) .L) .L))) (.s3 (.s2 (.s0 (.s1 .L .L) (.s1 .L (.s3 .L (.s0 .L .L)))) (.s0 (.s3 (.s2 (.s0 .L .L) (.s1 .L (.s0 .L (.s3 .L (.s0 .L .L))))) (.s2 (.s1 .L (.s0 .L (.s2 .L .L))) (.s1 (.s0 .L (.s0 .L .L)) .L))) (.s3 (.s2 (.s1 .L (.s0 .L (.s0 .L .L))) (.s0 (.s1 .L (.s3 (.s0 .L .L) (.s1 .L .L))) (.s1 (.s0 .L .L) (.s3 (.s2 .L (.s1 .L .L)) (.s1 (.s0 .L .L) .L))))) (.s2 (.s0 (.s1 .L (.s3 .L (.s1 .L .L))) (.s1 .L (.s3 (.s0 .L (.s0 .L .L)) (.s1 .L .L)))) (.s1 (.s0 (.s3 .L (.s0 .L .L)) (.s3 (.s0 .L .L) (.s1 .L .L))) .L))))) (.s2 (.s0 (.s1 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s1 (.s3 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s3 (.s1 (.s0 .L .L) .L) .L))) (.s1 (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s0 .L .L) (.s3 .L (.s0 .L .L))) .L)) .L) .L)))) (.s0 (.s2 (.s3 (.s3 (.s0 .L .L) .L) .L) .L) (.s2 (.s3 (.s3 (.s1 (.s0 (.s0 .L .L) (.s0 (.s0 .L .L) (.s3 .L (.s1 .L .L)))) .L) .L) .L) .L)))) (.s3 (.s0 (.s1 (.s3 (.s1 (.s0 .L .L) .L) .L) .L) (.s1 (.s3 (.s1 (.s0 (.s2 .L .L) (.s2 (.s0 .L (.s2 .L .L)) .L)) .L) .L) .L)) .L)) (.s3 (.s2 (.s0 (.s1 (.s3 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))) (.s1 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s2 (.s0 (.s1 (.s0 .L .L) (.s1 (.s3 .L (.s0 .L (.s0 .L .L))) (.s0 (.s3 .L (.s1 .L (.s0 .L .L))) (.s3 .L (.s1 (.s0 .L .L) (.s0 .L .L)))))) (.s1 (.s3 .L (.s0 .L .L)) (.s1 (.s3 .L (.s0 (.s0 .L .L) (.s0 .L .L))) (.s3 (.s2 .L .L) (.s0 (.s1 (.s0 .L .L) .L) .L))))) (.s1 (.s0 (.s2 (.s1 .L (.s0 .L (.s0 .L .L))) (.s1 .L (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s1 (.s0 .L .L) (.s2 (.s0 (.s0 .L .L) .L) (.s0 .L .L)))) (.s1 (.s0 (.s2 (.s0 (.s3 (.s2 .L .L) (.s1 .L .L)) (.s3 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) .L) (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s1 (.s0 .L .L) .L) .L))) .L))) (.s2 (.s1 (.s0 (.s3 .L .L) .L) (.s2 (.s3 .L (.s0 .L .L)) (.s0 (.s1 .L .L) .L))) (.s1 (.s0 (.s1 .L .L) .L) .L)))) (.s0 (.s3 (.s2 (.s1 (.s0 (.s2 (.s1 .L (.s0 .L .L)) (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L (.s1 .L .L))) (.s0 (.s2 .L (.s1 .L (.s3 .L (.s0 .L .L)))) (.s2 (.s0 .L .L) (.s1 .L (.s3 .L .L)))))) (.s2 (.s3 .L (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) (.s1 .L (.s0 .L .L))) (.s2 (.s3 .L .L) (.s1 .L (.s3 .L .L)))))) (.s0 (.s3 (.s1 (.s0 (.s2 .L (.s3 .L (.s1 .L .L))) (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) (.s1 .L .L)))) (.s2 (.s3 (.s0 .L .L) .L) .L)) (.s2 (.s1 (.s0 .L .L) .L) .L)) (.s2 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) .L)) (.s3 (.s0 (.s1 (.s3 .L .L) (.s2 .L .L)) .L) .L)))) (.s1 (.s3 (.s0 (.s2 (.s1 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s3 (.s2 (.s0 .L .L) (.s1 .L .L)) (.s1 (.s2 .L .L) .L)) (.s3 (.s2 (.s0 .L .L) (.s1 .L .L)) (.s1 (.s1 .L .L) .L)))) (.s1 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) .L) .L)) (.s1 (.s2 (.s0 (.s2 .L .L) .L) (.s3 .L (.s0 .L .L))) (.s0 (.s2 (.s0 (.s2 (.s1 .L .L) .L) .L) .L) .L))) (.s1 (.s2 (.s2 (.s0 (.s0 (.s1 .L (.s3 .L .L)) (.s1 .L (.s1 .L .L))) (.s1 .L (.s0 .L .L))) .L) .L) .L)) .L)) (.s2 (.s2 (.s1 (.s0 (.s3 (.s0 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s3 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 (.s0 .L .L) .L) .L) .L)) (.s0 (.s1 (.s1 (.s2 (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s1 .L .L)) .L) .L) .L) .L) (.s1 (.s0 (.s1 (.s0 .L .L) .L) .L) .L))) .L)) (.s3 (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s0 (.s3 (.s1 (.s1 .L .L) .L) .L) .L)) (.s1 (.s0 (.s3 .L .L) .L) .L)) (.s0 (.s3 (.s2 .L .L) .L) (.s0 .L .L)))))) (.s1 (.s2 (.s0 (.s2 (.s2 (.s3 .L .L) (.s3 (.s0 .L .L) .L)) (.s0 .L .L)) (.s1 (.s0 .L .L) .L)) .L) (.s0 (.s0 .L .L) .L))) .L) (.s0 (.s0 (.s0 (.s3 (.s2 (.s2 (.s1 (.s3 (.s0 (.s3 (.s1 .L .L) (.s1 .L .L)) (.s2 (.s1 .L .L) .L)) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s1 .L .L) .L))) (.s3 .L .L)) (.s3 .L .L)) .L) (.s0 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L) (.s3 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s3 (.s0 .L .L) .L)))) (.s3 (.s2 (.s2 (.s2 (.s3 (.s2 (.s0 .L .L) .L) (.s2 .L .L)) .L) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L))) (.s3 (.s0 (.s3 (.s0 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s3 (.s0 .L .L) .L)) (.s0 (.s2 (.s3 (.s0 .L .L) .L) .L) .L)) .L) .L)) .L)) .L))

/-- Exact 4,089-leaf pure-`Nat` Face B direct certificate tree (`D = 4096`). -/
def phi42CertTreeB305 : SplitTree4 :=
(.s3 (.s1 (.s1 (.s1 (.s1 (.s3 .L (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L))) (.s0 (.s2 (.s2 .L .L) .L) (.s1 (.s2 (.s2 .L .L) .L) (.s2 (.s2 .L .L) .L)))) (.s0 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) .L) (.s1 .L .L))) .L) .L) (.s3 (.s1 (.s1 (.s3 (.s1 (.s0 (.s3 (.s1 (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) (.s2 (.s2 .L .L) .L)) (.s2 (.s2 .L (.s2 .L .L)) .L)) (.s1 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s0 (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)) .L) .L)) (.s1 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)))) (.s0 (.s1 (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s2 (.s0 (.s2 .L .L) (.s3 (.s0 .L .L) (.s2 .L (.s0 .L .L)))) (.s0 (.s3 (.s0 .L .L) (.s2 .L .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s0 .L .L))))) (.s2 (.s0 (.s0 .L .L) .L) .L)) (.s3 (.s1 (.s0 (.s3 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s2 (.s2 (.s1 .L .L) (.s0 .L .L)) .L)) (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 .L (.s0 .L .L))) (.s0 .L .L)) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L))) (.s1 (.s3 (.s0 (.s2 (.s2 .L (.s2 .L .L)) .L) (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s2 .L .L) .L)) .L)) (.s0 (.s2 (.s2 .L (.s2 (.s0 .L .L) .L)) .L) (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L))) (.s0 (.s3 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 .L (.s1 .L .L)) (.s0 .L .L)) .L)) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L .L)) .L))))) (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L)) (.s3 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 .L .L)) .L) .L)))) (.s0 (.s2 (.s2 (.s2 (.s2 (.s3 (.s0 .L .L) (.s1 (.s3 .L .L) (.s0 .L .L))) (.s3 (.s0 .L .L) (.s1 (.s0 (.s0 .L .L) (.s2 .L .L)) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) .L))))) (.s2 (.s0 (.s3 .L (.s1 (.s0 .L .L) (.s0 .L .L))) (.s1 (.s3 .L (.s0 .L .L)) .L)) (.s0 (.s0 .L .L) .L))) .L) .L) (.s1 (.s3 (.s1 (.s3 .L (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s3 .L (.s2 (.s2 (.s0 .L .L) .L) .L))) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 (.s0 .L .L) .L)) (.s1 .L .L)) .L) .L)) (.s2 (.s2 (.s2 (.s2 (.s0 (.s3 .L (.s2 .L .L)) (.s1 .L .L)) (.s0 .L .L)) .L) .L) .L)))))) (.s1 (.s0 (.s0 (.s0 (.s3 (.s0 .L .L) (.s3 (.s0 (.s1 (.s0 .L .L) .L) (.s1 (.s1 (.s3 .L (.s0 .L .L)) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) (.s0 .L .L)))) (.s3 (.s2 (.s0 .L .L) .L) (.s0 (.s3 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L)) (.s3 (.s1 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L))))) (.s0 (.s3 (.s1 (.s0 .L .L) .L) (.s0 (.s3 (.s1 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s3 (.s1 (.s1 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)))) (.s1 (.s1 (.s3 .L (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)) (.s0 .L .L)) .L))) (.s1 (.s2 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) .L)) .L)) .L) (.s1 (.s1 (.s3 (.s0 (.s2 (.s2 (.s1 .L (.s1 .L (.s0 .L .L))) (.s3 (.s2 (.s1 .L (.s2 (.s1 .L (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L (.s2 .L (.s0 .L .L))))) (.s1 (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s3 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L)))))))) (.s1 (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s0 (.s3 .L .L) (.s1 (.s0 (.s1 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 (.s1 .L .L) (.s2 (.s0 .L .L) .L))))) (.s1 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 (.s0 .L .L) (.s0 .L .L))))))) (.s2 (.s1 .L (.s2 .L (.s3 (.s1 .L (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L))))) .L))) (.s1 (.s0 .L .L) (.s2 (.s3 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s1 .L .L))))) (.s1 .L (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L)))))) (.s3 (.s1 (.s0 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 (.s1 .L .L) (.s1 .L .L)))) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))))))))))) (.s3 (.s0 (.s1 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) (.s1 (.s1 (.s0 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L)) (.s0 (.s0 .L .L) .L))) (.s0 (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s1 (.s2 (.s1 .L .L) .L) (.s0 .L .L)) (.s1 (.s3 (.s0 .L .L) .L) (.s2 (.s1 (.s0 .L .L) .L) .L)))) (.s1 (.s3 (.s0 (.s1 (.s0 .L .L) (.s1 .L .L)) (.s2 (.s1 .L .L) .L)) (.s0 (.s1 .L (.s3 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 .L (.s2 (.s0 .L .L) .L))))) (.s0 (.s1 (.s3 (.s0 .L .L) (.s3 (.s0 .L .L) (.s1 .L .L))) (.s3 .L (.s0 .L .L))) (.s2 (.s1 (.s3 .L (.s1 (.s0 .L .L) .L)) (.s0 .L .L)) .L)))))) (.s3 (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s1 .L .L) (.s0 .L .L)) .L)) .L) (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L)) (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s0 .L .L))) .L) (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s2 .L .L) .L) .L)) .L))) (.s3 (.s0 (.s0 (.s2 (.s2 (.s2 (.s1 (.s2 .L .L) (.s2 .L .L)) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 .L .L))) (.s0 .L .L)) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s1 (.s0 .L .L) (.s2 .L .L))) (.s2 (.s1 (.s2 .L .L) (.s2 .L .L)) (.s1 .L .L))) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 .L .L)) (.s2 (.s2 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s2 (.s0 .L .L) .L) (.s0 .L .L))) (.s0 .L .L)) .L) .L))) (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L (.s2 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))) (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s0 .L .L) .L))) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s2 .L .L)) (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) .L))) .L) .L)) (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s2 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s2 .L .L) (.s0 .L .L))) .L) .L)) (.s2 (.s2 (.s2 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s1 .L .L))) (.s0 (.s2 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L)))) (.s2 (.s0 (.s2 (.s0 .L .L) .L) .L) .L)) .L) .L))))) (.s0 (.s1 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L (.s0 .L .L)))) (.s2 (.s2 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) (.s0 (.s3 (.s1 .L (.s2 .L .L)) (.s0 .L .L)) (.s3 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) (.s0 .L .L))))) (.s1 (.s2 (.s3 .L .L) (.s0 .L .L)) (.s0 (.s2 (.s3 .L (.s0 .L .L)) .L) (.s3 .L (.s2 (.s0 .L .L) .L)))))) (.s0 .L .L)) (.s3 (.s1 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L (.s2 .L (.s0 .L .L))) (.s0 (.s2 .L .L) (.s2 (.s3 .L .L) (.s0 .L .L))))) (.s2 (.s2 (.s0 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 .L .L)) .L)) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 (.s0 .L .L) (.s2 (.s0 .L .L) (.s3 .L .L)))) (.s2 (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)))) (.s0 (.s2 (.s0 .L .L) .L) (.s0 .L .L))) .L)) (.s2 (.s2 (.s2 .L (.s2 (.s1 .L (.s3 (.s2 .L (.s0 .L (.s0 .L .L))) .L)) (.s1 (.s0 .L (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s2 (.s0 .L (.s3 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s3 .L .L) (.s3 (.s0 .L .L) (.s0 .L .L))))))) (.s2 (.s2 (.s1 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L))) (.s0 (.s2 (.s1 .L .L) (.s0 .L .L)) (.s2 (.s3 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) (.s0 .L .L))) .L))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L (.s0 .L .L))) (.s2 (.s2 (.s0 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) (.s2 (.s0 (.s0 .L .L) .L) (.s1 .L .L)))) (.s2 (.s1 (.s1 .L .L) (.s0 .L .L)) .L)) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s1 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) .L))) (.s0 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 .L .L)) .L) .L))))) (.s1 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L (.s2 .L (.s0 .L .L))) (.s2 (.s0 (.s1 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L))))) (.s2 (.s2 (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) .L) .L)) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L .L) .L))) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s2 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 .L .L) .L)) .L) .L))) (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)))) (.s2 .L .L)) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L .L))) (.s2 (.s2 (.s0 (.s1 .L .L) .L) (.s1 .L (.s0 .L .L))) (.s1 .L .L))) .L) .L)))))))) (.s0 (.s2 (.s2 .L (.s2 .L (.s1 .L (.s2 .L (.s3 (.s1 .L (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L))))) .L))))) (.s3 (.s1 (.s0 .L (.s3 (.s0 .L .L) .L)) (.s3 (.s0 (.s1 .L (.s3 (.s0 .L .L) .L)) (.s1 (.s3 (.s0 (.s0 .L .L) (.s2 (.s1 .L (.s0 .L .L)) .L)) (.s1 .L (.s0 .L (.s0 .L .L)))) (.s2 (.s3 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) .L))) (.s0 .L (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 .L (.s1 .L (.s0 .L .L))) (.s0 .L .L)))))) (.s2 (.s2 (.s0 .L .L) (.s2 .L .L)) .L))) (.s3 (.s0 (.s2 (.s2 (.s0 .L .L) (.s2 (.s2 (.s1 .L (.s3 (.s2 .L (.s1 .L (.s0 .L (.s3 (.s0 .L .L) .L)))) .L)) (.s3 (.s0 (.s1 .L (.s3 (.s2 .L (.s1 .L .L)) .L)) (.s1 (.s2 .L (.s0 .L .L)) (.s2 (.s3 (.s1 .L (.s0 .L .L)) (.s0 .L .L)) (.s1 (.s3 .L .L) (.s0 .L .L))))) (.s1 .L (.s2 .L (.s3 (.s0 .L .L) .L))))) (.s3 (.s1 (.s2 (.s0 .L (.s2 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 (.s2 (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) (.s0 .L .L)) (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s3 .L (.s2 (.s0 .L .L) .L))))) (.s2 (.s1 .L (.s2 (.s1 .L (.s3 (.s0 .L .L) .L)) (.s0 .L (.s1 .L .L)))) (.s0 (.s1 .L (.s1 .L .L)) (.s1 (.s0 .L .L) .L)))))) (.s3 (.s2 (.s1 (.s0 .L .L) .L) .L) (.s0 (.s1 (.s0 .L .L) .L) (.s0 .L .L)))) (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 (.s1 .L (.s2 .L .L)) (.s2 (.s3 (.s1 .L (.s1 .L (.s0 .L .L))) .L) (.s1 (.s0 .L (.s0 .L .L)) (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 .L (.s0 .L .L))))))) (.s2 (.s2 (.s1 (.s2 (.s0 (.s2 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) .L)) (.s2 (.s3 (.s0 .L .L) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s3 .L (.s0 .L .L)))) (.s1 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) .L)) .L) (.s3 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L (.s2 .L .L))) (.s2 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) .L)) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))) .L) .L) (.s2 (.s2 (.s2 .L (.s2 (.s0 (.s2 .L (.s0 .L .L)) (.s2 .L .L)) (.s1 (.s2 .L .L) (.s2 (.s0 .L .L) .L)))) (.s1 (.s1 .L .L) .L)) .L))) (.s0 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s2 (.s1 .L (.s3 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) (.s1 (.s3 (.s2 .L .L) .L) (.s3 (.s0 .L .L) (.s0 .L .L)))) (.s3 .L (.s0 .L .L)))) .L) (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 (.s3 (.s2 .L (.s0 .L .L)) .L) (.s3 (.s2 .L .L) .L)))) (.s3 (.s2 (.s1 (.s1 .L .L) (.s0 .L .L)) .L) (.s2 (.s2 (.s1 .L (.s0 .L .L)) .L) .L))) .L)))) (.s2 (.s2 .L (.s2 (.s0 .L (.s2 .L (.s0 .L (.s0 .L .L)))) (.s3 (.s0 (.s2 .L (.s0 .L .L)) (.s0 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s3 (.s0 .L .L) .L))) .L))) (.s0 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) .L) (.s3 .L .L)))))) (.s3 (.s0 (.s0 (.s3 (.s0 (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 (.s1 .L .L) (.s0 .L .L)) .L) .L) (.s0 (.s0 .L (.s0 .L .L)) (.s0 (.s1 (.s0 .L .L) .L) (.s3 .L (.s0 .L .L))))) (.s1 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) .L)) (.s0 (.s0 (.s0 .L .L) (.s1 (.s2 (.s2 .L .L) .L) .L)) (.s0 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L))))) .L) (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L) (.s0 (.s3 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L))) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s1 .L .L)) (.s0 .L .L)) .L) .L) (.s0 .L .L))) (.s1 (.s2 (.s2 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 (.s2 (.s1 .L .L) .L) (.s2 (.s1 (.s0 .L .L) .L) .L))) .L) .L) (.s0 (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s1 (.s3 (.s0 (.s0 .L .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) .L) (.s1 (.s3 (.s0 .L .L) (.s1 (.s2 (.s2 .L .L) .L) .L)) .L))))) .L)) (.s1 (.s3 (.s0 (.s1 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L)) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L)) (.s1 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s0 .L (.s2 .L .L)) (.s0 .L (.s0 .L .L)))) (.s0 .L .L)) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s1 .L .L)) (.s0 .L (.s2 .L .L))) (.s0 (.s2 .L .L) (.s2 .L .L))) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L))))) (.s1 (.s0 (.s2 (.s2 (.s1 .L .L) (.s2 (.s2 .L .L) .L)) .L) (.s1 (.s2 (.s2 (.s2 .L (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L (.s2 .L .L)))) (.s0 (.s2 (.s0 .L .L) .L) (.s2 (.s0 .L .L) .L))) .L) (.s2 (.s2 (.s2 (.s2 .L (.s3 (.s2 .L (.s0 .L .L)) .L)) (.s2 (.s0 .L (.s2 (.s0 .L .L) .L)) (.s0 .L .L))) .L) .L))) (.s0 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L))) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s0 (.s3 .L (.s0 .L .L)) .L))) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s1 (.s0 .L .L) .L)) .L) .L) .L)))))) (.s0 (.s0 (.s0 .L (.s0 .L .L)) (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L)))) (.s0 (.s0 (.s3 .L .L) .L) .L)))) (.s3 (.s0 (.s1 (.s1 (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L))) (.s1 (.s2 (.s0 .L .L) .L) .L)) .L) .L)) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)))) (.s0 (.s3 .L (.s0 (.s3 .L (.s1 (.s0 (.s3 .L (.s0 .L .L)) .L) .L)) (.s3 .L (.s0 .L .L)))) (.s0 .L .L))) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 (.s3 .L (.s1 (.s0 .L .L) .L)) (.s1 (.s0 .L .L) .L))) (.s1 (.s0 (.s1 (.s3 .L (.s0 .L .L)) .L) .L) .L)) .L) .L) .L) .L)) (.s0 (.s3 (.s1 (.s1 (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s1 (.s2 .L .L) (.s2 .L .L))) (.s2 (.s1 (.s0 .L .L) .L) .L)) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s2 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) .L))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L)))) (.s0 (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) (.s1 (.s3 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L)) .L)) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L))) .L) (.s1 (.s1 (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s1 .L .L)) (.s2 (.s2 .L .L) (.s0 .L .L))) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) .L) .L)) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L (.s2 .L (.s1 .L (.s0 .L .L))))) (.s2 (.s0 (.s2 .L (.s0 .L .L)) (.s2 (.s1 .L .L) (.s0 .L .L))) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L .L)) .L)) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 (.s0 .L .L) .L)) (.s2 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L)) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L)))) (.s0 (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L))) (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L)) (.s3 .L (.s0 (.s0 .L .L) .L)))) (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L))) (.s0 .L .L)))) .L)) (.s3 (.s0 (.s1 (.s1 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s3 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) (.s2 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s1 (.s0 .L .L) .L))) (.s2 (.s0 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L) .L)) (.s2 (.s0 .L .L) .L)) .L) (.s1 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 (.s1 .L .L) (.s1 .L .L)) (.s2 .L (.s0 .L .L)))) (.s1 (.s2 (.s1 (.s0 .L .L) .L) .L) .L)) .L) .L) .L) .L) .L)) (.s1 (.s1 (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s1 .L (.s1 .L .L)) (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 (.s0 .L .L) .L) .L)) .L) .L) .L))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L)) (.s1 (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) (.s1 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 .L .L)) .L) .L)) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L))) (.s2 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L) .L)))) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 (.s0 .L .L) .L) .L) .L) .L) .L) .L)) .L))))) (.s1 (.s1 (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) .L) .L) .L) .L) (.s3 (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L)) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L)) (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) .L)) (.s2 (.s2 (.s2 (.s2 (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s3 .L (.s0 .L .L))) (.s0 .L .L)) .L) .L) .L)))) (.s2 (.s2 (.s2 (.s2 (.s0 (.s2 (.s3 .L (.s2 (.s0 .L .L) .L)) .L) .L) .L) .L) .L) .L)) .L) .L)) (.s0 (.s3 (.s0 (.s1 (.s1 (.s3 (.s0 (.s2 (.s2 .L (.s2 .L .L)) .L) (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L (.s1 .L (.s2 .L (.s0 .L .L)))))) (.s2 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s0 .L .L)) .L)) .L)) (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s0 .L .L) (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s1 .L (.s0 .L .L))) (.s0 .L .L))) .L))) (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L))) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 (.s0 .L .L) .L)) .L) .L) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L))))) (.s0 (.s1 (.s2 (.s2 .L .L) .L) (.s3 (.s0 .L (.s1 .L .L)) .L)) (.s3 (.s1 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) (.s0 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L))) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))))))) (.s0 (.s3 (.s0 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s1 (.s2 (.s2 .L .L) .L) .L) .L))) (.s1 (.s0 .L (.s3 (.s1 (.s0 .L .L) .L) .L)) .L)) (.s3 (.s0 (.s0 (.s3 (.s0 .L .L) (.s1 (.s1 (.s3 .L (.s0 .L .L)) .L) .L)) (.s3 (.s0 .L .L) (.s1 (.s1 (.s0 .L .L) .L) .L))) (.s0 (.s3 .L (.s0 (.s1 .L .L) .L)) (.s3 .L .L))) (.s0 (.s3 (.s1 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s1 (.s3 (.s0 .L .L) .L) .L) .L)) (.s3 (.s0 (.s1 (.s1 (.s0 (.s3 .L (.s0 .L .L)) (.s3 .L .L)) .L) .L) (.s1 (.s3 .L (.s0 (.s0 .L .L) .L)) .L)) (.s1 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)))))) (.s1 (.s3 (.s0 (.s1 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s3 (.s0 .L .L) .L)) (.s2 (.s2 (.s3 (.s0 .L (.s1 .L (.s0 .L .L))) .L) (.s0 .L (.s3 (.s1 .L .L) (.s0 .L .L)))) (.s0 (.s2 (.s3 (.s0 .L .L) .L) (.s3 .L .L)) (.s2 (.s3 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L))))) (.s0 (.s2 (.s2 (.s0 (.s0 .L .L) .L) .L) .L) (.s3 .L (.s2 (.s0 .L .L) .L)))) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s2 (.s0 .L (.s0 .L .L)) (.s1 (.s0 .L .L) .L))) (.s2 (.s0 (.s0 .L .L) .L) .L)) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L))) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s1 .L (.s0 .L .L)))) (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) .L) .L)))) (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) .L) (.s0 (.s0 .L .L) .L)) .L) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L) (.s0 (.s0 (.s3 .L (.s1 (.s0 .L .L) .L)) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s1 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L) (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s3 .L (.s0 (.s3 .L (.s0 (.s0 .L .L) .L)) .L)) .L)))))) (.s1 (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 .L .L))) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 .L (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L (.s0 .L .L))) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s0 .L .L)) .L) .L))) (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s1 .L .L))) (.s2 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L))) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L (.s0 .L .L)))) (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L)))) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s1 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s1 .L .L)) (.s0 .L .L))) (.s0 .L .L)) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s1 .L .L) (.s1 .L .L))) (.s2 (.s0 (.s0 .L .L) .L) .L)) .L) .L) .L) (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s0 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s0 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L))))))) (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s0 .L .L)) .L) .L) .L) (.s0 .L .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) .L))))) (.s1 (.s0 (.s1 (.s2 (.s2 (.s2 .L (.s2 .L (.s3 (.s0 .L (.s2 .L (.s0 .L .L))) .L))) (.s2 (.s2 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s2 .L .L)) (.s0 .L .L)) .L)) .L) (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) .L) .L) (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L))) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) (.s0 .L .L)) .L) (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) .L) .L)))) (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 (.s2 .L (.s1 .L (.s0 .L .L))) (.s2 (.s0 (.s0 .L .L) (.s0 .L .L)) (.s0 .L .L)))) (.s0 .L .L)) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s1 .L (.s0 .L .L)))) (.s2 (.s2 (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L))) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s0 .L .L) .L)) .L) (.s2 (.s2 (.s2 .L (.s2 (.s2 .L (.s1 .L (.s0 .L .L))) (.s2 (.s3 (.s0 .L .L) .L) .L))) .L) .L))) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s1 .L (.s0 .L .L)) (.s1 (.s0 .L .L) (.s0 .L .L)))) (.s2 (.s2 (.s0 (.s0 .L .L) .L) .L) .L)) .L) .L) (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 .L .L)) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L))) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L))))) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 (.s2 (.s1 .L (.s0 .L .L)) (.s0 .L .L)) .L)) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s2 (.s0 .L .L) .L) .L)) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)))))))) (.s0 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s1 .L .L)) (.s2 (.s0 .L .L) .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s0 (.s1 .L .L) (.s2 .L .L))) (.s0 .L .L)) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)))) (.s1 (.s0 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s0 .L .L))))))) (.s0 (.s3 (.s1 (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)))) (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s0 .L .L))) (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L))) (.s1 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)))) (.s0 (.s1 (.s3 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) .L) (.s3 (.s0 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) .L))))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) (.s0 .L .L)) .L) .L) .L) .L) .L) (.s1 (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)))) (.s0 (.s0 .L .L) .L))))))) (.s0 (.s0 (.s3 (.s0 .L .L) (.s3 (.s0 (.s0 (.s0 .L .L) .L) .L) (.s0 (.s1 (.s1 (.s3 .L (.s0 .L .L)) .L) .L) (.s3 .L (.s0 .L .L))))) (.s3 .L (.s0 .L .L))) .L))) (.s1 (.s0 (.s1 (.s2 (.s2 .L (.s2 .L (.s2 .L .L))) (.s0 .L .L)) (.s3 (.s0 .L (.s1 (.s3 (.s0 .L (.s2 (.s2 .L .L) .L)) .L) (.s3 (.s0 .L (.s2 (.s2 .L .L) .L)) .L))) .L)) (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 .L (.s2 (.s2 .L (.s0 .L .L)) .L)) .L) (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s3 (.s0 .L .L) .L)) .L)) (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 .L .L) (.s2 (.s0 .L .L) .L)) .L) (.s2 (.s2 (.s2 .L (.s2 .L (.s2 .L .L))) (.s0 .L .L)) .L)) (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 .L (.s0 .L .L)) .L))) (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 .L (.s0 .L .L))) .L) .L) (.s1 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) .L)) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))))) (.s0 (.s2 (.s2 .L .L) .L) (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s3 (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 .L .L) .L)) (.s0 .L (.s0 .L .L)))))))) (.s0 (.s1 .L (.s0 .L .L)) (.s1 (.s3 (.s0 .L (.s0 .L .L)) .L) (.s3 (.s0 .L (.s0 .L .L)) .L)))) (.s3 (.s0 (.s3 (.s1 (.s0 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s2 (.s2 (.s2 .L (.s1 .L .L)) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s3 (.s0 (.s1 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s0 (.s3 .L (.s0 .L .L)) .L))) (.s0 (.s2 (.s2 .L .L) .L) (.s1 (.s2 (.s2 .L .L) .L) (.s2 (.s2 .L .L) .L)))))) (.s1 (.s0 (.s2 .L .L) (.s3 (.s2 (.s2 .L .L) .L) .L)) (.s0 (.s0 .L .L) (.s3 (.s0 .L (.s1 .L .L)) .L)))) (.s3 (.s0 (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L))) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s0 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)))) (.s0 (.s3 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s0 .L .L))) (.s3 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)))) (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L))) (.s1 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)))) (.s0 (.s3 (.s0 (.s1 .L .L) .L) (.s1 (.s0 (.s3 .L (.s3 .L (.s0 .L .L))) .L) .L)) (.s0 .L .L)))) (.s1 (.s0 (.s3 (.s1 (.s2 (.s2 .L .L) .L) (.s0 (.s3 (.s1 (.s0 .L .L) .L) .L) (.s3 (.s2 (.s2 .L .L) .L) .L))) (.s1 (.s0 .L .L) .L)) (.s3 (.s1 (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L)) (.s0 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L))) (.s1 (.s0 .L (.s0 .L .L)) (.s0 .L .L)))) (.s0 (.s3 (.s0 (.s1 (.s1 (.s0 .L .L) .L) .L) (.s1 (.s3 (.s0 .L (.s0 .L .L)) .L) .L)) (.s0 .L .L)) (.s1 (.s0 (.s3 (.s3 (.s0 (.s0 .L .L) .L) .L) .L) (.s3 .L .L)) .L))))) (.s0 (.s1 (.s0 .L .L) .L) (.s3 (.s1 (.s0 .L .L) (.s0 .L .L)) .L))))) (.s0 (.s3 (.s0 (.s0 .L .L) (.s1 (.s3 (.s0 .L (.s1 (.s3 (.s0 .L .L) .L) .L)) (.s0 .L .L)) .L)) (.s0 .L .L)) (.s0 (.s3 (.s0 (.s3 (.s1 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s1 (.s0 .L .L) .L)) (.s3 (.s0 (.s3 .L (.s0 .L .L)) .L) (.s1 (.s3 (.s0 .L .L) .L) .L))) (.s0 .L .L)) (.s3 (.s0 (.s3 .L .L) .L) (.s0 (.s0 .L .L) .L)))))) (.s1 (.s3 (.s1 (.s3 (.s1 (.s3 (.s1 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s2 .L .L)) .L) .L) .L)) (.s2 (.s2 (.s2 (.s2 (.s2 (.s1 (.s0 .L .L) (.s0 .L .L)) (.s0 (.s0 .L .L) .L)) (.s2 (.s0 .L .L) .L)) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 (.s0 .L .L) (.s0 .L .L))) (.s2 (.s1 .L .L) .L)) .L) .L) (.s0 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) (.s2 .L .L)) .L) .L) .L)) (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)))))) (.s2 (.s2 (.s2 (.s2 (.s0 (.s2 (.s3 (.s0 (.s0 .L .L) .L) (.s0 (.s2 .L .L) (.s1 .L .L))) (.s3 (.s0 .L .L) (.s0 (.s1 (.s0 .L .L) .L) (.s0 .L .L)))) (.s1 (.s2 (.s3 .L .L) .L) .L)) (.s1 (.s0 (.s3 .L .L) .L) .L)) .L) .L) .L)) (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) (.s2 (.s2 .L .L) .L)) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L))) (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L)))) (.s1 (.s2 (.s2 (.s2 .L (.s2 (.s2 .L .L) .L)) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) (.s2 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L))))) (.s0 (.s3 (.s3 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L (.s0 .L .L)) (.s0 (.s1 .L .L) (.s0 .L .L))) (.s2 (.s0 .L .L) .L)) .L) .L) .L) (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) (.s0 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)))) (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L) .L))) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) .L))))) (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)) (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L))) (.s2 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) .L)))))) (.s2 (.s3 (.s0 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s2 (.s0 (.s3 .L (.s0 .L .L)) .L) (.s0 (.s0 .L .L) .L)) .L) .L) .L) .L)) .L)) (.s1 (.s3 (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) (.s3 (.s0 (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L) (.s2 (.s2 (.s2 .L (.s0 .L .L)) .L) .L)) (.s2 (.s2 (.s2 .L (.s2 .L .L)) .L) .L))) (.s1 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s3 (.s0 (.s1 (.s3 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s3 (.s0 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L)))) (.s1 (.s3 (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s3 (.s2 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L) (.s0 (.s2 (.s2 (.s2 (.s1 .L .L) .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)))))) (.s0 (.s1 (.s3 (.s0 (.s2 (.s2 (.s0 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s0 (.s3 (.s1 .L .L) .L) (.s3 (.s3 (.s1 .L .L) .L) .L))) (.s3 (.s0 (.s2 (.s2 (.s1 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s3 (.s0 (.s0 .L .L) (.s1 (.s0 .L .L) .L)) .L))) (.s1 (.s3 (.s1 (.s2 (.s2 .L .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s3 (.s1 .L (.s0 .L .L)) .L)) (.s3 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L))) (.s0 (.s3 (.s3 (.s0 .L .L) .L) .L) (.s0 (.s1 (.s0 .L .L) .L) .L))))))) (.s1 (.s3 (.s0 .L .L) .L) (.s3 (.s0 (.s0 .L .L) (.s1 .L .L)) .L))) (.s3 (.s0 (.s3 (.s0 (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) (.s0 (.s3 .L (.s3 .L (.s0 .L .L))) .L)) (.s1 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s0 (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) (.s2 (.s2 (.s2 .L .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 (.s0 .L .L) .L) .L) .L) .L))) .L) (.s2 (.s2 (.s2 (.s2 (.s2 .L .L) .L) .L) .L) .L)) (.s0 (.s1 (.s3 (.s0 (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s2 (.s2 (.s0 .L .L) .L) .L)) (.s1 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s3 .L .L))) (.s1 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) .L) (.s0 (.s0 .L .L) (.s0 .L .L)))) (.s0 .L .L)) (.s1 (.s3 (.s1 (.s0 (.s2 (.s2 (.s2 .L .L) .L) .L) (.s0 (.s3 .L .L) .L)) .L) (.s1 (.s3 (.s0 (.s0 .L .L) (.s0 .L .L)) .L) .L)) .L))) (.s1 (.s3 .L (.s3 .L (.s0 .L .L))) .L)) (.s0 (.s3 (.s0 (.s1 (.s0 .L .L) .L) (.s1 (.s0 .L .L) .L)) .L) (.s1 (.s3 (.s0 .L .L) .L) .L))))) .L)))) .L)))

/-- **PURE KERNEL REFLECTION (`by rfl`, ZERO AXIOMS)**: Face A exterior tree closes `Φ_{4,2} ≤ 305`! -/
theorem phi42_cert_treeA_305_ok :
    checkTree42AExt phi42CertTreeA305 0 4096 0 4096 0 4096 0 4096 = true := by rfl

/-- **PURE KERNEL REFLECTION (`by rfl`, ZERO AXIOMS)**: Face B direct tree closes `Φ_{4,2} ≤ 305`! -/
theorem phi42_cert_treeB_305_ok :
    checkTree42B305 phi42CertTreeB305 0 4096 0 4096 0 4096 0 4096 = true := by rfl

/-! ### Part 4: Global Main Theorems (`Φ_{4,2} ≤ 305` & Exact Integer Ceiling `⌈max Φ_{4,2}⌉ = 305`) -/

/-- **PILLAR 2 MAIN THEOREM (`Φ_{4,2} ≤ 305`)**:
    For ALL `u ∈ [0, 1]⁴`, `v ∈ [0, 1]²` with `∑ u = ∑ v > 0`, `Φ_{4,2}(u; v) ≤ 305`! -/
theorem phi42_exact_global_le_305 {u0 u1 u2 u3 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu0' : u0 ≤ 1) (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1)
    (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1) (hu3 : 0 ≤ u3) (hu3' : u3 ≤ 1)
    (hv0 : 0 ≤ v0) (hv0' : v0 ≤ 1) (hv1 : 0 ≤ v1) (hv1' : v1 ≤ 1)
    (hS : u0 + u1 + u2 + u3 = v0 + v1) (hSpos : 0 < u0 + u1 + u2 + u3) :
    phi42 u0 u1 u2 u3 v0 v1 ≤ 305 := by
  rw [phi42_factored_exact hu0 hu1 hu2 hu3 hv0 hv1 hS]
  obtain ⟨a0, a1, a2, a3, ha01, ha12, ha23, ha0m, ha1m, ha2m, ha3m, hSa, hfa⟩ := exists_sorted4_u hS
  rw [← hfa]
  have ha0 : 0 ≤ a0 := by rcases ha0m with rfl | rfl | rfl | rfl <;> assumption
  have ha3' : a3 ≤ 1 := by rcases ha3m with rfl | rfl | rfl | rfl <;> assumption
  have hSab : a0 + a1 + a2 + a3 = v0 + v1 := by linarith
  -- Sort `(v0, v1)` into `b0 ≤ b1`
  have hsorted_v : ∃ b0 b1 : ℝ, 0 ≤ b0 ∧ b0 ≤ b1 ∧ b1 ≤ 1 ∧ a0 + a1 + a2 + a3 = b0 + b1 ∧
      phi42Factored a0 a1 a2 a3 b0 b1 = phi42Factored a0 a1 a2 a3 v0 v1 := by
    rcases le_total v0 v1 with hle | hge
    · exact ⟨v0, v1, hv0, hle, hv1', hSab, rfl⟩
    · exact ⟨v1, v0, hv1, hge, hv0', by linarith, phi42Factored_swap_v _ _ _ _ _ _⟩
  obtain ⟨b0, b1, hb0, hb01, hb1', hS', hfb⟩ := hsorted_v
  rw [← hfb]
  have ha1 : 0 ≤ a1 := by linarith
  have ha2 : 0 ≤ a2 := by linarith
  have ha3 : 0 ≤ a3 := by linarith
  have hb1 : 0 ≤ b1 := by linarith
  have h4096_pos : (0 : ℝ) < (4096 : ℝ) ^ 31 := by positivity
  have hT : (phi42ScaledTarget305 : ℝ) = 305 * (4096 : ℝ) ^ 31 := by
    simp only [phi42ScaledTarget305, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases le_total a3 b1 with hFaceA | hFaceB
  · -- Face A: `b1 = max(a3, b1) > 0`, scale by `4096 / b1`
    have hb1_pos : 0 < b1 := by linarith
    have hsc1 := phi42Factored_scale hb1_pos (a0 / b1) (a1 / b1) (a2 / b1) (a3 / b1) (b0 / b1) 1
    have hdiv : ∀ z : ℝ, b1 * (z / b1) = z := fun z => mul_div_cancel₀ z (ne_of_gt hb1_pos)
    simp only [hdiv, mul_one] at hsc1
    rw [hsc1]
    have htree := checkTree42AExt_sound phi42CertTreeA305
      (x0 := 4096 * (a0 / b1)) (x1 := 4096 * (a1 / b1)) (x2 := 4096 * (a2 / b1)) (x3 := 4096 * (a3 / b1))
      (y0 := 4096 * (b0 / b1))
      (mul_nonneg (by norm_num) (div_nonneg ha0 (le_of_lt hb1_pos)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha01 (le_of_lt hb1_pos)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha12 (le_of_lt hb1_pos)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha23 (le_of_lt hb1_pos)) (by norm_num))
      (by have : a3 / b1 ≤ 1 := (div_le_one hb1_pos).mpr hFaceA; linarith)
      (mul_nonneg (by norm_num) (div_nonneg hb0 (le_of_lt hb1_pos)))
      (by have : b0 / b1 ≤ 1 := (div_le_one hb1_pos).mpr hb01; linarith)
      (by field_simp [ne_of_gt hb1_pos]; linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha0 (le_of_lt hb1_pos)))
      (by norm_num; have : a0 / b1 ≤ 1 := (div_le_one hb1_pos).mpr (by linarith); linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha1 (le_of_lt hb1_pos)))
      (by norm_num; have : a1 / b1 ≤ 1 := (div_le_one hb1_pos).mpr (by linarith); linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha2 (le_of_lt hb1_pos)))
      (by norm_num; have : a2 / b1 ≤ 1 := (div_le_one hb1_pos).mpr (by linarith); linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha3 (le_of_lt hb1_pos)))
      (by norm_num; have : a3 / b1 ≤ 1 := (div_le_one hb1_pos).mpr hFaceA; linarith)
      phi42_cert_treeA_305_ok
    have hsc2 := phi42Factored_scale (c := 4096) (by norm_num) (a0 / b1) (a1 / b1) (a2 / b1) (a3 / b1) (b0 / b1) 1
    simp only [mul_one] at hsc2
    rw [hsc2, hT] at htree
    have hbd : phi42Factored (a0 / b1) (a1 / b1) (a2 / b1) (a3 / b1) (b0 / b1) 1 ≤ 305 :=
      le_of_mul_le_mul_left (by linarith : (4096 : ℝ) ^ 31 * phi42Factored (a0 / b1) (a1 / b1) (a2 / b1) (a3 / b1) (b0 / b1) 1 ≤ (4096 : ℝ) ^ 31 * 305) h4096_pos
    have hb1_pow : b1 ^ 31 ≤ 1 := pow_le_one₀ (le_of_lt hb1_pos) hb1'
    have hnn := phi42Factored_nonneg (div_nonneg ha0 (le_of_lt hb1_pos))
      (div_nonneg ha1 (le_of_lt hb1_pos)) (div_nonneg ha2 (le_of_lt hb1_pos))
      (div_nonneg ha3 (le_of_lt hb1_pos)) (div_nonneg hb0 (le_of_lt hb1_pos)) zero_le_one
    calc b1 ^ 31 * phi42Factored (a0 / b1) (a1 / b1) (a2 / b1) (a3 / b1) (b0 / b1) 1
        ≤ 1 * 305 := mul_le_mul hb1_pow hbd hnn (by norm_num)
      _ = 305 := one_mul _
  · -- Face B: `a3 = max(a3, b1) > 0`, scale by `4096 / a3`
    have ha3_pos : 0 < a3 := by linarith
    have hsc1 := phi42Factored_scale ha3_pos (a0 / a3) (a1 / a3) (a2 / a3) 1 (b0 / a3) (b1 / a3)
    have hdiv : ∀ z : ℝ, a3 * (z / a3) = z := fun z => mul_div_cancel₀ z (ne_of_gt ha3_pos)
    simp only [hdiv, mul_one] at hsc1
    rw [hsc1]
    have htree := checkTree42B305_sound phi42CertTreeB305
      (x0 := 4096 * (a0 / a3)) (x1 := 4096 * (a1 / a3)) (x2 := 4096 * (a2 / a3))
      (y0 := 4096 * (b0 / a3)) (y1 := 4096 * (b1 / a3))
      (mul_nonneg (by norm_num) (div_nonneg ha0 (le_of_lt ha3_pos)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha01 (le_of_lt ha3_pos)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha12 (le_of_lt ha3_pos)) (by norm_num))
      (by have : a2 / a3 ≤ 1 := (div_le_one ha3_pos).mpr ha23; linarith)
      (mul_nonneg (by norm_num) (div_nonneg hb0 (le_of_lt ha3_pos)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb01 (le_of_lt ha3_pos)) (by norm_num))
      (by have : b1 / a3 ≤ 1 := (div_le_one ha3_pos).mpr hFaceB; linarith)
      (by field_simp [ne_of_gt ha3_pos]; linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha0 (le_of_lt ha3_pos)))
      (by norm_num; have : a0 / a3 ≤ 1 := (div_le_one ha3_pos).mpr (by linarith); linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha1 (le_of_lt ha3_pos)))
      (by norm_num; have : a1 / a3 ≤ 1 := (div_le_one ha3_pos).mpr (by linarith); linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg ha2 (le_of_lt ha3_pos)))
      (by norm_num; have : a2 / a3 ≤ 1 := (div_le_one ha3_pos).mpr ha23; linarith)
      (by rw [Nat.cast_zero]; exact mul_nonneg (by norm_num) (div_nonneg hb0 (le_of_lt ha3_pos)))
      (by norm_num; have : b0 / a3 ≤ 1 := (div_le_one ha3_pos).mpr (by linarith); linarith)
      phi42_cert_treeB_305_ok
    have hsc2 := phi42Factored_scale (c := 4096) (by norm_num) (a0 / a3) (a1 / a3) (a2 / a3) 1 (b0 / a3) (b1 / a3)
    simp only [mul_one] at hsc2
    rw [hsc2, hT] at htree
    have hbd : phi42Factored (a0 / a3) (a1 / a3) (a2 / a3) 1 (b0 / a3) (b1 / a3) ≤ 305 :=
      le_of_mul_le_mul_left (by linarith : (4096 : ℝ) ^ 31 * phi42Factored (a0 / a3) (a1 / a3) (a2 / a3) 1 (b0 / a3) (b1 / a3) ≤ (4096 : ℝ) ^ 31 * 305) h4096_pos
    have ha3_pow : a3 ^ 31 ≤ 1 := pow_le_one₀ (le_of_lt ha3_pos) ha3'
    have hnn := phi42Factored_nonneg (div_nonneg ha0 (le_of_lt ha3_pos))
      (div_nonneg ha1 (le_of_lt ha3_pos)) (div_nonneg ha2 (le_of_lt ha3_pos))
      zero_le_one (div_nonneg hb0 (le_of_lt ha3_pos)) (div_nonneg hb1 (le_of_lt ha3_pos))
    calc a3 ^ 31 * phi42Factored (a0 / a3) (a1 / a3) (a2 / a3) 1 (b0 / a3) (b1 / a3)
        ≤ 1 * 305 := mul_le_mul ha3_pow hbd hnn (by norm_num)
      _ = 305 := one_mul _

/-- **EXACT INTEGER CEILING `⌈max Φ_{4,2}⌉ = 305`**:
    Combines the certified witness `Φ_{4,2}(w) > 304` with the universal pure-kernel bound `Φ_{4,2} ≤ 305`. -/
theorem phi42_exact_integer_ceiling :
    (∃ u0 u1 u2 u3 v0 v1 : ℝ,
      0 ≤ u0 ∧ u0 ≤ 1 ∧ 0 ≤ u1 ∧ u1 ≤ 1 ∧ 0 ≤ u2 ∧ u2 ≤ 1 ∧ 0 ≤ u3 ∧ u3 ≤ 1 ∧
      0 ≤ v0 ∧ v0 ≤ 1 ∧ 0 ≤ v1 ∧ v1 ≤ 1 ∧
      u0 + u1 + u2 + u3 = v0 + v1 ∧ 0 < u0 + u1 + u2 + u3 ∧ (304 : ℝ) < phi42 u0 u1 u2 u3 v0 v1) ∧
    (∀ u0 u1 u2 u3 v0 v1 : ℝ,
      0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 → 0 ≤ u3 → u3 ≤ 1 →
      0 ≤ v0 → v0 ≤ 1 → 0 ≤ v1 → v1 ≤ 1 →
      u0 + u1 + u2 + u3 = v0 + v1 → 0 < u0 + u1 + u2 + u3 → phi42 u0 u1 u2 u3 v0 v1 ≤ 305) := by
  refine ⟨⟨2 - 3 * (160 / 251), 160 / 251, 160 / 251, 160 / 251, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    phi42_extremal_barrier_304⟩, fun _ _ _ _ _ _ => phi42_exact_global_le_305⟩

end SSRV5
