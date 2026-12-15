/-
Copyright (c) 2026 Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465).
All rights reserved.

SSRV5/PTE6Divisibility.lean
===========================
Pillar 3 (Arithmetic): Exact Universal PTE-6 Divisibility, Sharp Minimum Gap `14400 ≤ |Δe₆|`,
and Complete `k = 6` Non-PTE Divisibility Hierarchy `(1, 2, 6, 48, 360, 14400)`.

Main Theorems (100% kernel-verified, 0 `sorry`, 0 `native_decide`):
  1. `k6_p2_even` (`2 ∣ Δp₂`), `k6_p3_dvd_6` (`6 ∣ Δp₃`), `k6_p4_dvd_48` (`48 ∣ Δp₄`),
     `k6_p5_dvd_360` (`360 ∣ Δp₅`): complete maximal non-PTE divisibility hierarchy for `k = 6`.
  2. `pte6_e6_dvd_3600`: universal divisibility `3600 = 16 · 9 · 25 ∣ Δe₆` for ALL integer PTE-6 pairs.
  3. `pte6_min_gap_14400`: **unbounded-span elimination** of `|Δe₆| ∈ {3600, 7200, 10800}` via
     sextic root interlacing + smooth-divisor enumeration, proving **`14400 ≤ |Δe₆|`** for ALL
     non-trivial integer PTE-6 pairs of ANY span `L ≥ 1`!
  4. `pte6_minimal_witness`: exact verification of the unique minimal witness
     `{0, 3, 5, 11, 13, 16}` vs `{1, 1, 8, 8, 15, 15}` (`Δe₆ = 14400`, `Δp₆ = -86400`).
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import SSRV5.SexticInterlacing

namespace SSRV5

set_option maxHeartbeats 600000

/-! ### Part 1: Power Sums, Elementary Symmetric Polynomials, and Newton Identities (`k = 6`) -/

def p1_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1 + a2 + a3 + a4 + a5 + a6
def p2_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2
def p3_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1^3 + a2^3 + a3^3 + a4^3 + a5^3 + a6^3
def p4_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1^4 + a2^4 + a3^4 + a4^4 + a5^4 + a6^4
def p5_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1^5 + a2^5 + a3^5 + a4^5 + a5^5 + a6^5
def p6_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1^6 + a2^6 + a3^6 + a4^6 + a5^6 + a6^6

def e1_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1 + a2 + a3 + a4 + a5 + a6
def e2_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  a1*a2 + a1*a3 + a1*a4 + a1*a5 + a1*a6 + a2*a3 + a2*a4 + a2*a5 + a2*a6 +
  a3*a4 + a3*a5 + a3*a6 + a4*a5 + a4*a6 + a5*a6
def e3_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  a1*a2*a3 + a1*a2*a4 + a1*a2*a5 + a1*a2*a6 + a1*a3*a4 + a1*a3*a5 + a1*a3*a6 +
  a1*a4*a5 + a1*a4*a6 + a1*a5*a6 + a2*a3*a4 + a2*a3*a5 + a2*a3*a6 + a2*a4*a5 +
  a2*a4*a6 + a2*a5*a6 + a3*a4*a5 + a3*a4*a6 + a3*a5*a6 + a4*a5*a6
def e4_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  a1*a2*a3*a4 + a1*a2*a3*a5 + a1*a2*a3*a6 + a1*a2*a4*a5 + a1*a2*a4*a6 +
  a1*a2*a5*a6 + a1*a3*a4*a5 + a1*a3*a4*a6 + a1*a3*a5*a6 + a1*a4*a5*a6 +
  a2*a3*a4*a5 + a2*a3*a4*a6 + a2*a3*a5*a6 + a2*a4*a5*a6 + a3*a4*a5*a6
def e5_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  a1*a2*a3*a4*a5 + a1*a2*a3*a4*a6 + a1*a2*a3*a5*a6 + a1*a2*a4*a5*a6 +
  a1*a3*a4*a5*a6 + a2*a3*a4*a5*a6
def e6_6 (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ := a1 * a2 * a3 * a4 * a5 * a6

/-- If `p₁..p₄` match, then `e₁..e₄` match and `Δp₅ = 5 · Δe₅`. -/
theorem pte6_elem4_of_power_eq4 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6) :
    e1_6 a1 a2 a3 a4 a5 a6 = e1_6 b1 b2 b3 b4 b5 b6 ∧
    e2_6 a1 a2 a3 a4 a5 a6 = e2_6 b1 b2 b3 b4 b5 b6 ∧
    e3_6 a1 a2 a3 a4 a5 a6 = e3_6 b1 b2 b3 b4 b5 b6 ∧
    e4_6 a1 a2 a3 a4 a5 a6 = e4_6 b1 b2 b3 b4 b5 b6 ∧
    p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6 =
      5 * (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) := by
  have he1 : e1_6 a1 a2 a3 a4 a5 a6 = e1_6 b1 b2 b3 b4 b5 b6 := hp1
  have he2 : e2_6 a1 a2 a3 a4 a5 a6 = e2_6 b1 b2 b3 b4 b5 b6 := by
    have ha : 2 * e2_6 a1 a2 a3 a4 a5 a6 = (p1_6 a1 a2 a3 a4 a5 a6)^2 - p2_6 a1 a2 a3 a4 a5 a6 := by
      unfold e2_6 p1_6 p2_6; ring
    have hb : 2 * e2_6 b1 b2 b3 b4 b5 b6 = (p1_6 b1 b2 b3 b4 b5 b6)^2 - p2_6 b1 b2 b3 b4 b5 b6 := by
      unfold e2_6 p1_6 p2_6; ring
    rw [hp1, hp2] at ha; omega
  have he3 : e3_6 a1 a2 a3 a4 a5 a6 = e3_6 b1 b2 b3 b4 b5 b6 := by
    have ha : 3 * e3_6 a1 a2 a3 a4 a5 a6 = e2_6 a1 a2 a3 a4 a5 a6 * p1_6 a1 a2 a3 a4 a5 a6 -
        p1_6 a1 a2 a3 a4 a5 a6 * p2_6 a1 a2 a3 a4 a5 a6 + p3_6 a1 a2 a3 a4 a5 a6 := by
      unfold e2_6 e3_6 p1_6 p2_6 p3_6; ring
    have hb : 3 * e3_6 b1 b2 b3 b4 b5 b6 = e2_6 b1 b2 b3 b4 b5 b6 * p1_6 b1 b2 b3 b4 b5 b6 -
        p1_6 b1 b2 b3 b4 b5 b6 * p2_6 b1 b2 b3 b4 b5 b6 + p3_6 b1 b2 b3 b4 b5 b6 := by
      unfold e2_6 e3_6 p1_6 p2_6 p3_6; ring
    rw [hp1, hp2, hp3, he2] at ha; omega
  have he4 : e4_6 a1 a2 a3 a4 a5 a6 = e4_6 b1 b2 b3 b4 b5 b6 := by
    have ha : 4 * e4_6 a1 a2 a3 a4 a5 a6 = e3_6 a1 a2 a3 a4 a5 a6 * p1_6 a1 a2 a3 a4 a5 a6 -
        e2_6 a1 a2 a3 a4 a5 a6 * p2_6 a1 a2 a3 a4 a5 a6 +
        p1_6 a1 a2 a3 a4 a5 a6 * p3_6 a1 a2 a3 a4 a5 a6 - p4_6 a1 a2 a3 a4 a5 a6 := by
      unfold e2_6 e3_6 e4_6 p1_6 p2_6 p3_6 p4_6; ring
    have hb : 4 * e4_6 b1 b2 b3 b4 b5 b6 = e3_6 b1 b2 b3 b4 b5 b6 * p1_6 b1 b2 b3 b4 b5 b6 -
        e2_6 b1 b2 b3 b4 b5 b6 * p2_6 b1 b2 b3 b4 b5 b6 +
        p1_6 b1 b2 b3 b4 b5 b6 * p3_6 b1 b2 b3 b4 b5 b6 - p4_6 b1 b2 b3 b4 b5 b6 := by
      unfold e2_6 e3_6 e4_6 p1_6 p2_6 p3_6 p4_6; ring
    rw [hp1, hp2, hp3, hp4, he2, he3] at ha; omega
  have hp5_eq : p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6 =
      5 * (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) := by
    have ha : 5 * e5_6 a1 a2 a3 a4 a5 a6 = e4_6 a1 a2 a3 a4 a5 a6 * p1_6 a1 a2 a3 a4 a5 a6 -
        e3_6 a1 a2 a3 a4 a5 a6 * p2_6 a1 a2 a3 a4 a5 a6 +
        e2_6 a1 a2 a3 a4 a5 a6 * p3_6 a1 a2 a3 a4 a5 a6 -
        p1_6 a1 a2 a3 a4 a5 a6 * p4_6 a1 a2 a3 a4 a5 a6 + p5_6 a1 a2 a3 a4 a5 a6 := by
      unfold e2_6 e3_6 e4_6 e5_6 p1_6 p2_6 p3_6 p4_6 p5_6; ring
    have hb : 5 * e5_6 b1 b2 b3 b4 b5 b6 = e4_6 b1 b2 b3 b4 b5 b6 * p1_6 b1 b2 b3 b4 b5 b6 -
        e3_6 b1 b2 b3 b4 b5 b6 * p2_6 b1 b2 b3 b4 b5 b6 +
        e2_6 b1 b2 b3 b4 b5 b6 * p3_6 b1 b2 b3 b4 b5 b6 -
        p1_6 b1 b2 b3 b4 b5 b6 * p4_6 b1 b2 b3 b4 b5 b6 + p5_6 b1 b2 b3 b4 b5 b6 := by
      unfold e2_6 e3_6 e4_6 e5_6 p1_6 p2_6 p3_6 p4_6 p5_6; ring
    rw [hp1, hp2, hp3, hp4, he2, he3, he4] at ha; linarith
  exact ⟨he1, he2, he3, he4, hp5_eq⟩

/-- If `p₁..p₅` match, then `e₁..e₅` match. -/
theorem pte6_elem_eq_of_power_eq5 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    e1_6 a1 a2 a3 a4 a5 a6 = e1_6 b1 b2 b3 b4 b5 b6 ∧
    e2_6 a1 a2 a3 a4 a5 a6 = e2_6 b1 b2 b3 b4 b5 b6 ∧
    e3_6 a1 a2 a3 a4 a5 a6 = e3_6 b1 b2 b3 b4 b5 b6 ∧
    e4_6 a1 a2 a3 a4 a5 a6 = e4_6 b1 b2 b3 b4 b5 b6 ∧
    e5_6 a1 a2 a3 a4 a5 a6 = e5_6 b1 b2 b3 b4 b5 b6 := by
  obtain ⟨he1, he2, he3, he4, hp5_eq⟩ := pte6_elem4_of_power_eq4 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4
  exact ⟨he1, he2, he3, he4, by linarith⟩

/-- Exact Newton relation `p₆(a) - p₆(b) = 6 · (e₆(b) - e₆(a))` for PTE-6 pairs. -/
theorem pte6_p6_eq_neg_six_e6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    p6_6 a1 a2 a3 a4 a5 a6 - p6_6 b1 b2 b3 b4 b5 b6 =
      6 * (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  obtain ⟨_, he2, he3, he4, he5⟩ := pte6_elem_eq_of_power_eq5 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have hN : ∀ x1 x2 x3 x4 x5 x6 : ℤ,
      p6_6 x1 x2 x3 x4 x5 x6 + 6 * e6_6 x1 x2 x3 x4 x5 x6 =
      p1_6 x1 x2 x3 x4 x5 x6 * p5_6 x1 x2 x3 x4 x5 x6 -
      e2_6 x1 x2 x3 x4 x5 x6 * p4_6 x1 x2 x3 x4 x5 x6 +
      e3_6 x1 x2 x3 x4 x5 x6 * p3_6 x1 x2 x3 x4 x5 x6 -
      e4_6 x1 x2 x3 x4 x5 x6 * p2_6 x1 x2 x3 x4 x5 x6 +
      e5_6 x1 x2 x3 x4 x5 x6 * p1_6 x1 x2 x3 x4 x5 x6 := fun x1 x2 x3 x4 x5 x6 => by
    unfold p1_6 p2_6 p3_6 p4_6 p5_6 p6_6 e2_6 e3_6 e4_6 e5_6 e6_6; ring
  have ha := hN a1 a2 a3 a4 a5 a6
  have hb := hN b1 b2 b3 b4 b5 b6
  rw [hp1, hp2, hp3, hp4, hp5, he2, he3, he4, he5] at ha
  linarith

/-- Sextic shift identity over `ℤ` for `p₁..p₄` matching:
    `∏(x - b_j) - ∏(x - a_i) = (e₅(a) - e₅(b)) · x + (e₆(b) - e₆(a))`. -/
theorem sextic_shift4_int (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6) :
    (x - b1)*(x - b2)*(x - b3)*(x - b4)*(x - b5)*(x - b6) -
    (x - a1)*(x - a2)*(x - a3)*(x - a4)*(x - a5)*(x - a6) =
      (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) * x +
      (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  obtain ⟨he1, he2, he3, he4, _⟩ := pte6_elem4_of_power_eq4 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4
  have hP : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      (x - z1)*(x - z2)*(x - z3)*(x - z4)*(x - z5)*(x - z6) =
      x^6 - e1_6 z1 z2 z3 z4 z5 z6 * x^5 + e2_6 z1 z2 z3 z4 z5 z6 * x^4 -
      e3_6 z1 z2 z3 z4 z5 z6 * x^3 + e4_6 z1 z2 z3 z4 z5 z6 * x^2 -
      e5_6 z1 z2 z3 z4 z5 z6 * x + e6_6 z1 z2 z3 z4 z5 z6 := fun z1 z2 z3 z4 z5 z6 => by
    unfold e1_6 e2_6 e3_6 e4_6 e5_6 e6_6; ring
  rw [hP a1 a2 a3 a4 a5 a6, hP b1 b2 b3 b4 b5 b6, he1, he2, he3, he4]
  ring

/-- Sextic shift identity over `ℤ` for PTE-6 (`p₁..p₅` matching). -/
theorem sextic_shift_identity (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    (x - b1)*(x - b2)*(x - b3)*(x - b4)*(x - b5)*(x - b6) -
    (x - a1)*(x - a2)*(x - a3)*(x - a4)*(x - a5)*(x - a6) =
      e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 := by
  obtain ⟨_, _, _, _, he5⟩ := pte6_elem_eq_of_power_eq5 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have h4 := sextic_shift4_int a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x hp1 hp2 hp3 hp4
  rw [he5] at h4; linarith

/-! ### Part 2: Complete Non-PTE Divisibility Hierarchy `(1, 2, 6, 48, 360)` -/

/-- Level 2: `Δp₁ = 0 ⇒ 2 ∣ Δp₂`. -/
theorem k6_p2_even (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6) :
    2 ∣ (p2_6 a1 a2 a3 a4 a5 a6 - p2_6 b1 b2 b3 b4 b5 b6) := by
  have h2 : ∀ x : ℤ, 2 ∣ (x ^ 2 - x) := fun x => by
    have : (x ^ 2 - x) % 2 = ((x % 2) ^ 2 - x % 2) % 2 := by
      simp only [sq, Int.sub_emod, Int.mul_emod, Int.emod_emod]
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
    exact Int.dvd_of_emod_eq_zero (by interval_cases (x % 2) <;> omega)
  have hdiff : p2_6 a1 a2 a3 a4 a5 a6 - p2_6 b1 b2 b3 b4 b5 b6 =
      (a1^2 - a1) + (a2^2 - a2) + (a3^2 - a3) + (a4^2 - a4) + (a5^2 - a5) + (a6^2 - a6) -
      ((b1^2 - b1) + (b2^2 - b2) + (b3^2 - b3) + (b4^2 - b4) + (b5^2 - b5) + (b6^2 - b6)) := by
    unfold p1_6 p2_6 at *; linarith
  rw [hdiff]
  exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h2 a1) (h2 a2)) (h2 a3)) (h2 a4)) (h2 a5)) (h2 a6))
    (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h2 b1) (h2 b2)) (h2 b3)) (h2 b4)) (h2 b5)) (h2 b6))

/-- Level 3: `Δp₁ = Δp₂ = 0 ⇒ 6 ∣ Δp₃`. -/
theorem k6_p3_dvd_6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6) :
    6 ∣ (p3_6 a1 a2 a3 a4 a5 a6 - p3_6 b1 b2 b3 b4 b5 b6) := by
  have h6 : ∀ x : ℤ, 6 ∣ (x ^ 3 - x) := fun x => by
    have : (x ^ 3 - x) % 6 = ((x % 6) ^ 3 - x % 6) % 6 := by
      simp only [pow_succ, pow_zero, one_mul, Int.sub_emod, Int.mul_emod, Int.emod_emod]
    have h0 : 0 ≤ x % 6 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 6 < 6 := Int.emod_lt_of_pos x (by norm_num)
    exact Int.dvd_of_emod_eq_zero (by interval_cases (x % 6) <;> omega)
  have hdiff : p3_6 a1 a2 a3 a4 a5 a6 - p3_6 b1 b2 b3 b4 b5 b6 =
      (a1^3 - a1) + (a2^3 - a2) + (a3^3 - a3) + (a4^3 - a4) + (a5^3 - a5) + (a6^3 - a6) -
      ((b1^3 - b1) + (b2^3 - b2) + (b3^3 - b3) + (b4^3 - b4) + (b5^3 - b5) + (b6^3 - b6)) := by
    unfold p1_6 p3_6 at *; linarith
  rw [hdiff]
  exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h6 a1) (h6 a2)) (h6 a3)) (h6 a4)) (h6 a5)) (h6 a6))
    (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h6 b1) (h6 b2)) (h6 b3)) (h6 b4)) (h6 b5)) (h6 b6))

private def cntMod (m r : ℤ) (a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  (if a1 % m = r then 1 else 0) + (if a2 % m = r then 1 else 0) +
  (if a3 % m = r then 1 else 0) + (if a4 % m = r then 1 else 0) +
  (if a5 % m = r then 1 else 0) + (if a6 % m = r then 1 else 0)

private lemma cntMod_bounds (m r a1 a2 a3 a4 a5 a6 : ℤ) :
    0 ≤ cntMod m r a1 a2 a3 a4 a5 a6 ∧ cntMod m r a1 a2 a3 a4 a5 a6 ≤ 6 := by
  have h1 : ∀ z : ℤ, (0 : ℤ) ≤ (if z % m = r then 1 else 0) ∧ (if z % m = r then (1 : ℤ) else 0) ≤ 1 :=
    fun z => by split_ifs <;> omega
  unfold cntMod
  have b1 := h1 a1; have b2 := h1 a2; have b3 := h1 a3
  have b4 := h1 a4; have b5 := h1 a5; have b6 := h1 a6
  constructor <;> linarith

private lemma cntMod3_sum (a1 a2 a3 a4 a5 a6 : ℤ) :
    cntMod 3 0 a1 a2 a3 a4 a5 a6 + cntMod 3 1 a1 a2 a3 a4 a5 a6 + cntMod 3 2 a1 a2 a3 a4 a5 a6 = 6 := by
  have h1 : ∀ z : ℤ, (if z % 3 = 0 then (1 : ℤ) else 0) + (if z % 3 = 1 then 1 else 0) +
      (if z % 3 = 2 then 1 else 0) = 1 := fun z => by
    have hr : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hr with h | h | h <;> simp [h]
  unfold cntMod
  linarith [h1 a1, h1 a2, h1 a3, h1 a4, h1 a5, h1 a6]

private lemma sum6_emod (x1 x2 x3 x4 x5 x6 m : ℤ) :
    (x1 + x2 + x3 + x4 + x5 + x6) % m =
      (x1 % m + x2 % m + x3 % m + x4 % m + x5 % m + x6 % m) % m := by
  simp only [Int.add_emod, Int.emod_emod]

/-- Elementary 2-adic count invariant: if `Δp₁ = Δp₂ = Δp₃ = 0` for `k = 6`, then
    the number of odd elements is IDENTICAL (`#odd(a) = #odd(b)`) and `#(≡ 2 mod 4)` has same parity! -/
private lemma k6_odd_count_eq (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6) :
    cntMod 2 1 a1 a2 a3 a4 a5 a6 = cntMod 2 1 b1 b2 b3 b4 b5 b6 ∧
    cntMod 4 2 a1 a2 a3 a4 a5 a6 % 2 = cntMod 4 2 b1 b2 b3 b4 b5 b6 % 2 := by
  have h1_mod : ∀ x : ℤ, (x ^ 3 - x) % 4 = if x % 4 = 2 then 2 else 0 := fun x => by
    have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
    have hm : (x ^ 3 - x) % 4 = ((x % 4) ^ 3 - x % 4) % 4 := by
      simp only [pow_succ, pow_zero, one_mul, Int.sub_emod, Int.mul_emod, Int.emod_emod]
    rw [hm]; interval_cases (x % 4) <;> decide
  have h2_mod : ∀ x : ℤ, x ^ 2 % 8 = (if x % 2 = 1 then 1 else 0) + 4 * (if x % 4 = 2 then 1 else 0) := fun x => by
    have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
    have hm : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp only [sq, Int.mul_emod, Int.emod_emod]
    have h2' : x % 2 = (x % 8) % 2 := by omega
    have h4' : x % 4 = (x % 8) % 4 := by omega
    rw [hm, h2', h4']; interval_cases (x % 8) <;> decide
  have hc2_par : (2 * cntMod 4 2 a1 a2 a3 a4 a5 a6) % 4 = (2 * cntMod 4 2 b1 b2 b3 b4 b5 b6) % 4 := by
    have hsum : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        (p3_6 z1 z2 z3 z4 z5 z6 - p1_6 z1 z2 z3 z4 z5 z6) % 4 = (2 * cntMod 4 2 z1 z2 z3 z4 z5 z6) % 4 := by
      intro z1 z2 z3 z4 z5 z6
      have hrew : p3_6 z1 z2 z3 z4 z5 z6 - p1_6 z1 z2 z3 z4 z5 z6 =
          (z1^3 - z1) + (z2^3 - z2) + (z3^3 - z3) + (z4^3 - z4) + (z5^3 - z5) + (z6^3 - z6) := by
        unfold p1_6 p3_6; ring
      rw [hrew, sum6_emod, h1_mod z1, h1_mod z2, h1_mod z3, h1_mod z4, h1_mod z5, h1_mod z6]
      have h2 : ∀ z : ℤ, (if z % 4 = 2 then (2 : ℤ) else 0) = 2 * (if z % 4 = 2 then 1 else 0) :=
        fun z => by split_ifs <;> ring
      simp_rw [h2]; unfold cntMod; congr 1; ring
    rw [← hsum a1 a2 a3 a4 a5 a6, ← hsum b1 b2 b3 b4 b5 b6, hp1, hp3]
  have hp2_mod8 : (cntMod 2 1 a1 a2 a3 a4 a5 a6 + 4 * cntMod 4 2 a1 a2 a3 a4 a5 a6) % 8 =
      (cntMod 2 1 b1 b2 b3 b4 b5 b6 + 4 * cntMod 4 2 b1 b2 b3 b4 b5 b6) % 8 := by
    have hsum : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        p2_6 z1 z2 z3 z4 z5 z6 % 8 = (cntMod 2 1 z1 z2 z3 z4 z5 z6 + 4 * cntMod 4 2 z1 z2 z3 z4 z5 z6) % 8 := by
      intro z1 z2 z3 z4 z5 z6
      unfold p2_6 cntMod
      rw [sum6_emod, h2_mod z1, h2_mod z2, h2_mod z3, h2_mod z4, h2_mod z5, h2_mod z6]
      congr 1; ring
    rw [← hsum a1 a2 a3 a4 a5 a6, ← hsum b1 b2 b3 b4 b5 b6, hp2]
  have ha_bd := cntMod_bounds 2 1 a1 a2 a3 a4 a5 a6
  have hb_bd := cntMod_bounds 2 1 b1 b2 b3 b4 b5 b6
  omega

/-- Level 4: `Δp₁ = Δp₂ = Δp₃ = 0 ⇒ 48 ∣ Δp₄`. -/
theorem k6_p4_dvd_48 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6) :
    48 ∣ (p4_6 a1 a2 a3 a4 a5 a6 - p4_6 b1 b2 b3 b4 b5 b6) := by
  have hd3 : 3 ∣ (p4_6 a1 a2 a3 a4 a5 a6 - p4_6 b1 b2 b3 b4 b5 b6) := by
    have h3 : ∀ x : ℤ, 3 ∣ (x ^ 4 - x ^ 2) := fun x => by
      have hm : (x ^ 4 - x ^ 2) % 3 = ((x % 3) ^ 4 - (x % 3) ^ 2) % 3 := by
        simp only [pow_succ, pow_zero, one_mul, Int.sub_emod, Int.mul_emod, Int.emod_emod]
      have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
      have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
      exact Int.dvd_of_emod_eq_zero (by interval_cases (x % 3) <;> omega)
    have hdiff : p4_6 a1 a2 a3 a4 a5 a6 - p4_6 b1 b2 b3 b4 b5 b6 =
        (a1^4 - a1^2) + (a2^4 - a2^2) + (a3^4 - a3^2) + (a4^4 - a4^2) + (a5^4 - a5^2) + (a6^4 - a6^2) -
        ((b1^4 - b1^2) + (b2^4 - b2^2) + (b3^4 - b3^2) + (b4^4 - b4^2) + (b5^4 - b5^2) + (b6^4 - b6^2)) := by
      unfold p2_6 p4_6 at *; linarith
    rw [hdiff]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h3 a1) (h3 a2)) (h3 a3)) (h3 a4)) (h3 a5)) (h3 a6))
      (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h3 b1) (h3 b2)) (h3 b3)) (h3 b4)) (h3 b5)) (h3 b6))
  have hd16 : 16 ∣ (p4_6 a1 a2 a3 a4 a5 a6 - p4_6 b1 b2 b3 b4 b5 b6) := by
    have hodd := (k6_odd_count_eq a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3).1
    have h4 : ∀ x : ℤ, x ^ 4 % 16 = if x % 2 = 1 then 1 else 0 := fun x => by
      have h0 : 0 ≤ x % 16 := Int.emod_nonneg x (by norm_num)
      have h1 : x % 16 < 16 := Int.emod_lt_of_pos x (by norm_num)
      have hm : x ^ 4 % 16 = (x % 16) ^ 4 % 16 := by
        simp only [pow_succ, pow_zero, one_mul, Int.mul_emod, Int.emod_emod]
      have h2' : x % 2 = (x % 16) % 2 := by omega
      rw [hm, h2']; interval_cases (x % 16) <;> decide
    have hsum : ∀ z1 z2 z3 z4 z5 z6 : ℤ, p4_6 z1 z2 z3 z4 z5 z6 % 16 = cntMod 2 1 z1 z2 z3 z4 z5 z6 % 16 := by
      intro z1 z2 z3 z4 z5 z6; unfold p4_6 cntMod
      rw [sum6_emod, h4 z1, h4 z2, h4 z3, h4 z4, h4 z5, h4 z6]
    exact Int.dvd_of_emod_eq_zero (by
      have ha := hsum a1 a2 a3 a4 a5 a6
      have hb := hsum b1 b2 b3 b4 b5 b6
      omega)
  have hcop : IsCoprime (16 : ℤ) 3 := ⟨1, -5, by norm_num⟩
  have h48 := hcop.mul_dvd hd16 hd3
  simpa using h48

/-- Exact mod-3 residue count equality: for `k = 6`, equal `p₁..p₄` forces
    `(c₀, c₁, c₂) = (d₀, d₁, d₂)` IDENTICALLY via `p₄ + p₂ ≡ 2(c₁ + c₂) (mod 9)` and `p₃ ≡ c₁ - c₂ (mod 9)`! -/
private lemma k6_mod3_counts_eq (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6) :
    cntMod 3 0 a1 a2 a3 a4 a5 a6 = cntMod 3 0 b1 b2 b3 b4 b5 b6 ∧
    cntMod 3 1 a1 a2 a3 a4 a5 a6 = cntMod 3 1 b1 b2 b3 b4 b5 b6 ∧
    cntMod 3 2 a1 a2 a3 a4 a5 a6 = cntMod 3 2 b1 b2 b3 b4 b5 b6 := by
  have h42 : ∀ x : ℤ, (x ^ 4 + x ^ 2) % 9 = 2 * ((if x % 3 = 1 then 1 else 0) + (if x % 3 = 2 then 1 else 0)) := fun x => by
    have h0 : 0 ≤ x % 9 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 9 < 9 := Int.emod_lt_of_pos x (by norm_num)
    have hm : (x ^ 4 + x ^ 2) % 9 = ((x % 9) ^ 4 + (x % 9) ^ 2) % 9 := by
      simp only [pow_succ, pow_zero, one_mul, Int.add_emod, Int.mul_emod, Int.emod_emod]
    have h3' : x % 3 = (x % 9) % 3 := by omega
    rw [hm, h3']; interval_cases (x % 9) <;> decide
  have h3m : ∀ x : ℤ, x ^ 3 % 9 = ((if x % 3 = 1 then 1 else 0) - (if x % 3 = 2 then 1 else 0)) % 9 := fun x => by
    have h0 : 0 ≤ x % 9 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 9 < 9 := Int.emod_lt_of_pos x (by norm_num)
    have hm : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := by
      simp only [pow_succ, pow_zero, one_mul, Int.mul_emod, Int.emod_emod]
    have h3' : x % 3 = (x % 9) % 3 := by omega
    rw [hm, h3']; interval_cases (x % 9) <;> decide
  have hsum42 : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      (p4_6 z1 z2 z3 z4 z5 z6 + p2_6 z1 z2 z3 z4 z5 z6) % 9 =
        (2 * (cntMod 3 1 z1 z2 z3 z4 z5 z6 + cntMod 3 2 z1 z2 z3 z4 z5 z6)) % 9 := by
    intro z1 z2 z3 z4 z5 z6
    have hrew : p4_6 z1 z2 z3 z4 z5 z6 + p2_6 z1 z2 z3 z4 z5 z6 =
        (z1^4 + z1^2) + (z2^4 + z2^2) + (z3^4 + z3^2) + (z4^4 + z4^2) + (z5^4 + z5^2) + (z6^4 + z6^2) := by
      unfold p2_6 p4_6; ring
    rw [hrew, sum6_emod, h42 z1, h42 z2, h42 z3, h42 z4, h42 z5, h42 z6]
    unfold cntMod; congr 1; ring
  have hsum3 : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      p3_6 z1 z2 z3 z4 z5 z6 % 9 =
        (cntMod 3 1 z1 z2 z3 z4 z5 z6 - cntMod 3 2 z1 z2 z3 z4 z5 z6) % 9 := by
    intro z1 z2 z3 z4 z5 z6; unfold p3_6 cntMod
    rw [sum6_emod, h3m z1, h3m z2, h3m z3, h3m z4, h3m z5, h3m z6, ← sum6_emod]
    congr 1; ring
  have htot : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      cntMod 3 0 z1 z2 z3 z4 z5 z6 + cntMod 3 1 z1 z2 z3 z4 z5 z6 + cntMod 3 2 z1 z2 z3 z4 z5 z6 = 6 ∧
      0 ≤ cntMod 3 0 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 3 1 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 3 2 z1 z2 z3 z4 z5 z6 :=
    fun z1 z2 z3 z4 z5 z6 =>
      ⟨cntMod3_sum z1 z2 z3 z4 z5 z6, (cntMod_bounds 3 0 z1 z2 z3 z4 z5 z6).1,
       (cntMod_bounds 3 1 z1 z2 z3 z4 z5 z6).1, (cntMod_bounds 3 2 z1 z2 z3 z4 z5 z6).1⟩
  have h1 := hsum42 a1 a2 a3 a4 a5 a6
  have h2 := hsum42 b1 b2 b3 b4 b5 b6
  have h3 := hsum3 a1 a2 a3 a4 a5 a6
  have h4 := hsum3 b1 b2 b3 b4 b5 b6
  have hta := htot a1 a2 a3 a4 a5 a6
  have htb := htot b1 b2 b3 b4 b5 b6
  rw [hp2, hp4] at h1
  rw [hp3] at h3
  omega

/-- Helper: if at least 2 of `z₁..z₆` are `≡ r (mod m)`, then `m² ∣ ∏ (r - z_i)`. -/
private lemma sq_dvd_prod6_of_two_congr {m r z1 z2 z3 z4 z5 z6 : ℤ}
    (hcnt : 2 ≤ cntMod m r z1 z2 z3 z4 z5 z6) :
    m ^ 2 ∣ (r - z1)*(r - z2)*(r - z3)*(r - z4)*(r - z5)*(r - z6) := by
  have hv : ∀ z : ℤ, m ^ (if z % m = r then 1 else 0) ∣ (r - z) := fun z => by
    split_ifs with hz
    · rw [pow_one]
      have hrm : r % m = r := by have := Int.emod_emod z m; rwa [hz] at this
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hrm, hz, sub_self, Int.zero_emod])
    · rw [pow_zero]; exact one_dvd _
  set e1 : ℕ := if z1 % m = r then 1 else 0
  set e2 : ℕ := if z2 % m = r then 1 else 0
  set e3 : ℕ := if z3 % m = r then 1 else 0
  set e4 : ℕ := if z4 % m = r then 1 else 0
  set e5 : ℕ := if z5 % m = r then 1 else 0
  set e6 : ℕ := if z6 % m = r then 1 else 0
  have hprod_dvd : m ^ (e1 + e2 + e3 + e4 + e5 + e6) ∣
      (r - z1)*(r - z2)*(r - z3)*(r - z4)*(r - z5)*(r - z6) := by
    have hmul := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (hv z1) (hv z2)) (hv z3)) (hv z4)) (hv z5)) (hv z6)
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    exact hmul
  have he_ge : 2 ≤ e1 + e2 + e3 + e4 + e5 + e6 := by
    have hpt : ∀ z : ℤ, ((if z % m = r then (1 : ℕ) else 0 : ℕ) : ℤ) = if z % m = r then 1 else 0 :=
      fun z => by split_ifs <;> rfl
    have hsum_z : ((e1 + e2 + e3 + e4 + e5 + e6 : ℕ) : ℤ) = cntMod m r z1 z2 z3 z4 z5 z6 := by
      simp only [e1, e2, e3, e4, e5, e6, Nat.cast_add, hpt]; rfl
    omega
  exact dvd_trans (pow_dvd_pow m he_ge) hprod_dvd

/-- Helper: if at least 3 of `z₁..z₆` are `≡ 0 (mod 3)`, then `9 ∣ e₅(z)`. -/
private lemma nine_dvd_e5_of_three_dvd3 {z1 z2 z3 z4 z5 z6 : ℤ}
    (hcnt : 3 ≤ cntMod 3 0 z1 z2 z3 z4 z5 z6) :
    9 ∣ e5_6 z1 z2 z3 z4 z5 z6 := by
  have hv : ∀ z : ℤ, (3 : ℤ) ^ (if z % 3 = 0 then 1 else 0) ∣ z := fun z => by
    split_ifs with hz
    · rw [pow_one]; exact Int.dvd_of_emod_eq_zero hz
    · rw [pow_zero]; exact one_dvd _
  have h5 : ∀ x1 x2 x3 x4 x5 : ℤ,
      (if x1 % 3 = 0 then (1 : ℤ) else 0) + (if x2 % 3 = 0 then 1 else 0) +
      (if x3 % 3 = 0 then 1 else 0) + (if x4 % 3 = 0 then 1 else 0) +
      (if x5 % 3 = 0 then 1 else 0) ≥ 2 → 9 ∣ (x1 * x2 * x3 * x4 * x5) := by
    intro x1 x2 x3 x4 x5 hc
    set e1 : ℕ := if x1 % 3 = 0 then 1 else 0
    set e2 : ℕ := if x2 % 3 = 0 then 1 else 0
    set e3 : ℕ := if x3 % 3 = 0 then 1 else 0
    set e4 : ℕ := if x4 % 3 = 0 then 1 else 0
    set e5 : ℕ := if x5 % 3 = 0 then 1 else 0
    have hmul : (3 : ℤ) ^ (e1 + e2 + e3 + e4 + e5) ∣ x1 * x2 * x3 * x4 * x5 := by
      rw [pow_add, pow_add, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (hv x1) (hv x2)) (hv x3)) (hv x4)) (hv x5)
    have hge : 2 ≤ e1 + e2 + e3 + e4 + e5 := by
      have hpt : ∀ z : ℤ, ((if z % 3 = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) = if z % 3 = 0 then 1 else 0 :=
        fun z => by split_ifs <;> rfl
      have hs : ((e1 + e2 + e3 + e4 + e5 : ℕ) : ℤ) =
          (if x1 % 3 = 0 then 1 else 0) + (if x2 % 3 = 0 then 1 else 0) +
          (if x3 % 3 = 0 then 1 else 0) + (if x4 % 3 = 0 then 1 else 0) + (if x5 % 3 = 0 then 1 else 0) := by
        simp only [e1, e2, e3, e4, e5, Nat.cast_add, hpt]
      omega
    exact dvd_trans (pow_dvd_pow (3 : ℤ) hge) hmul
  have hb : ∀ z : ℤ, (if z % 3 = 0 then (1 : ℤ) else 0) ≤ 1 := fun z => by split_ifs <;> omega
  unfold cntMod at hcnt
  unfold e5_6
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
    (h5 z1 z2 z3 z4 z5 (by linarith [hb z6]))
    (h5 z1 z2 z3 z4 z6 (by linarith [hb z5])))
    (h5 z1 z2 z3 z5 z6 (by linarith [hb z4])))
    (h5 z1 z2 z4 z5 z6 (by linarith [hb z3])))
    (h5 z1 z3 z4 z5 z6 (by linarith [hb z2])))
    (h5 z2 z3 z4 z5 z6 (by linarith [hb z1]))

/-- Level 5: `Δp₁ = Δp₂ = Δp₃ = Δp₄ = 0 ⇒ 360 ∣ Δp₅`. -/
theorem k6_p5_dvd_360 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6) :
    360 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := by
  obtain ⟨_, _, _, _, hp5_eq⟩ := pte6_elem4_of_power_eq4 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4
  have hd5 : 5 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := ⟨_, hp5_eq⟩
  have hd8 : 8 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := by
    have h8 : ∀ x : ℤ, 8 ∣ (x ^ 5 - x ^ 3) := fun x => by
      have hm : (x ^ 5 - x ^ 3) % 8 = ((x % 8) ^ 5 - (x % 8) ^ 3) % 8 := by
        simp only [pow_succ, pow_zero, one_mul, Int.sub_emod, Int.mul_emod, Int.emod_emod]
      have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
      have h1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
      exact Int.dvd_of_emod_eq_zero (by interval_cases (x % 8) <;> omega)
    have hdiff : p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6 =
        (a1^5 - a1^3) + (a2^5 - a2^3) + (a3^5 - a3^3) + (a4^5 - a4^3) + (a5^5 - a5^3) + (a6^5 - a6^3) -
        ((b1^5 - b1^3) + (b2^5 - b2^3) + (b3^5 - b3^3) + (b4^5 - b4^3) + (b5^5 - b5^3) + (b6^5 - b6^3)) := by
      unfold p3_6 p5_6 at *; linarith
    rw [hdiff]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h8 a1) (h8 a2)) (h8 a3)) (h8 a4)) (h8 a5)) (h8 a6))
      (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h8 b1) (h8 b2)) (h8 b3)) (h8 b4)) (h8 b5)) (h8 b6))
  have hd9_e5 : 9 ∣ (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) := by
    obtain ⟨hc0, hc1, hc2⟩ := k6_mod3_counts_eq a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp2 hp3 hp4
    set c0 := cntMod 3 0 a1 a2 a3 a4 a5 a6
    set c1 := cntMod 3 1 a1 a2 a3 a4 a5 a6
    set c2 := cntMod 3 2 a1 a2 a3 a4 a5 a6
    have hsum : c0 + c1 + c2 = 6 ∧ 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 :=
      ⟨cntMod3_sum a1 a2 a3 a4 a5 a6, (cntMod_bounds 3 0 a1 a2 a3 a4 a5 a6).1,
       (cntMod_bounds 3 1 a1 a2 a3 a4 a5 a6).1, (cntMod_bounds 3 2 a1 a2 a3 a4 a5 a6).1⟩
    -- Helper: if `2 ≤ c_r`, then `9 ∣ Δe₅ * r + Δe₆`
    have hat : ∀ r : ℤ, 2 ≤ cntMod 3 r a1 a2 a3 a4 a5 a6 → 2 ≤ cntMod 3 r b1 b2 b3 b4 b5 b6 →
        9 ∣ ((e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) * r +
             (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6)) := fun r ha hb => by
      have hsh := sextic_shift4_int a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 r hp1 hp2 hp3 hp4
      rw [← hsh]
      have ha9 : (3 : ℤ) ^ 2 ∣ (r - a1)*(r - a2)*(r - a3)*(r - a4)*(r - a5)*(r - a6) := sq_dvd_prod6_of_two_congr ha
      have hb9 : (3 : ℤ) ^ 2 ∣ (r - b1)*(r - b2)*(r - b3)*(r - b4)*(r - b5)*(r - b6) := sq_dvd_prod6_of_two_congr hb
      simpa using dvd_sub hb9 ha9
    -- Shift-invariance of `Δe₅` under `z ↦ z - s` (since `p₁..p₄` agree ⇒ `p₅` diff is shift-invariant!)
    have hshift : ∀ s : ℤ, 3 ≤ cntMod 3 s a1 a2 a3 a4 a5 a6 → 3 ≤ cntMod 3 s b1 b2 b3 b4 b5 b6 →
        9 ∣ (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6) := by
      intro s ha hb
      have hsh_cnt : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
          cntMod 3 0 (z1 - s) (z2 - s) (z3 - s) (z4 - s) (z5 - s) (z6 - s) ≥
          cntMod 3 s z1 z2 z3 z4 z5 z6 := by
        intro z1 z2 z3 z4 z5 z6; unfold cntMod
        have h1 : ∀ z : ℤ, (if z % 3 = s then (1 : ℤ) else 0) ≤ (if (z - s) % 3 = 0 then 1 else 0) := fun z => by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; omega
          · norm_num
          · exact le_rfl
        linarith [h1 z1, h1 z2, h1 z3, h1 z4, h1 z5, h1 z6]
      have ha9 := nine_dvd_e5_of_three_dvd3 (le_trans ha (hsh_cnt a1 a2 a3 a4 a5 a6))
      have hb9 := nine_dvd_e5_of_three_dvd3 (le_trans hb (hsh_cnt b1 b2 b3 b4 b5 b6))
      have hdiff9 : 9 ∣ (e5_6 (a1-s) (a2-s) (a3-s) (a4-s) (a5-s) (a6-s) -
                         e5_6 (b1-s) (b2-s) (b3-s) (b4-s) (b5-s) (b6-s)) := dvd_sub ha9 hb9
      have heq_shift : e5_6 (a1-s) (a2-s) (a3-s) (a4-s) (a5-s) (a6-s) -
          e5_6 (b1-s) (b2-s) (b3-s) (b4-s) (b5-s) (b6-s) =
          e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6 := by
        obtain ⟨he1, he2, he3, he4, _⟩ := pte6_elem4_of_power_eq4 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4
        have hexp : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
            e5_6 (z1-s) (z2-s) (z3-s) (z4-s) (z5-s) (z6-s) =
            e5_6 z1 z2 z3 z4 z5 z6 - 2*s*e4_6 z1 z2 z3 z4 z5 z6 + 3*s^2*e3_6 z1 z2 z3 z4 z5 z6 -
            4*s^3*e2_6 z1 z2 z3 z4 z5 z6 + 5*s^4*e1_6 z1 z2 z3 z4 z5 z6 - 6*s^5 := fun z1 z2 z3 z4 z5 z6 => by
          unfold e1_6 e2_6 e3_6 e4_6 e5_6; ring
        rw [hexp a1 a2 a3 a4 a5 a6, hexp b1 b2 b3 b4 b5 b6, he1, he2, he3, he4]; ring
      rwa [← heq_shift]
    rcases hsum with ⟨hs6, hc0_nn, hc1_nn, hc2_nn⟩
    by_cases h01 : 2 ≤ c0 ∧ 2 ≤ c1
    · have d0 := hat 0 h01.1 (hc0 ▸ h01.1)
      have d1 := hat 1 h01.2 (hc1 ▸ h01.2)
      have hsub := dvd_sub d1 d0
      simpa using hsub
    · by_cases h02 : 2 ≤ c0 ∧ 2 ≤ c2
      · have d0 := hat 0 h02.1 (hc0 ▸ h02.1)
        have d2 := hat 2 h02.2 (hc2 ▸ h02.2)
        have hsub : 9 ∣ (2 * (e5_6 a1 a2 a3 a4 a5 a6 - e5_6 b1 b2 b3 b4 b5 b6)) := by
          convert dvd_sub d2 d0 using 1; ring
        exact (IsCoprime.dvd_of_dvd_mul_left (show IsCoprime (9 : ℤ) 2 from ⟨1, -4, by norm_num⟩) hsub)
      · by_cases h12 : 2 ≤ c1 ∧ 2 ≤ c2
        · have d1 := hat 1 h12.1 (hc1 ▸ h12.1)
          have d2 := hat 2 h12.2 (hc2 ▸ h12.2)
          have hsub := dvd_sub d2 d1
          convert hsub using 1; ring
        · -- Otherwise one of `c0, c1, c2` is `≥ 4` (hence `≥ 3`)!
          have hbig : 3 ≤ c0 ∨ 3 ≤ c1 ∨ 3 ≤ c2 := by omega
          rcases hbig with h | h | h
          · exact hshift 0 h (hc0 ▸ h)
          · exact hshift 1 h (hc1 ▸ h)
          · exact hshift 2 h (hc2 ▸ h)
  have hd9 : 9 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := by
    rw [hp5_eq]; exact dvd_mul_of_dvd_right hd9_e5 5
  have hd40 : 40 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := by
    simpa using (show IsCoprime (8 : ℤ) 5 from ⟨2, -3, by norm_num⟩).mul_dvd hd8 hd5
  have hd360 : 360 ∣ (p5_6 a1 a2 a3 a4 a5 a6 - p5_6 b1 b2 b3 b4 b5 b6) := by
    simpa using (show IsCoprime (40 : ℤ) 9 from ⟨-2, 9, by norm_num⟩).mul_dvd hd40 hd9
  exact hd360

/-! ### Part 3: Universal PTE-6 Divisibility `3600 = 16 · 9 · 25 ∣ Δe₆` -/

/-- `9 ∣ Δe₆` for EVERY integer PTE-6 pair (instant corollary of `k6_mod3_counts_eq`). -/
theorem pte6_e6_dvd_9 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    9 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  obtain ⟨hc0, hc1, hc2⟩ := k6_mod3_counts_eq a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp2 hp3 hp4
  have hsum : cntMod 3 0 a1 a2 a3 a4 a5 a6 + cntMod 3 1 a1 a2 a3 a4 a5 a6 + cntMod 3 2 a1 a2 a3 a4 a5 a6 = 6 :=
    cntMod3_sum a1 a2 a3 a4 a5 a6
  have hex : ∃ r : ℤ, 2 ≤ cntMod 3 r a1 a2 a3 a4 a5 a6 ∧ 2 ≤ cntMod 3 r b1 b2 b3 b4 b5 b6 := by
    by_cases h0 : 2 ≤ cntMod 3 0 a1 a2 a3 a4 a5 a6
    · exact ⟨0, h0, hc0 ▸ h0⟩
    · by_cases h1 : 2 ≤ cntMod 3 1 a1 a2 a3 a4 a5 a6
      · exact ⟨1, h1, hc1 ▸ h1⟩
      · exact ⟨2, by omega, hc2 ▸ (by omega)⟩
  rcases hex with ⟨r, ha, hb⟩
  have hsh := sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 r hp1 hp2 hp3 hp4 hp5
  rw [← hsh]
  simpa using dvd_sub (sq_dvd_prod6_of_two_congr hb) (sq_dvd_prod6_of_two_congr ha)

/-- Elementary 4-line arithmetic lemma for `16 ∣ Δe₆` (replaces any case enumeration):
    equal total `6`, equal odd count `c₁+c₃ = d₁+d₃`, and equal parity `c₂ ≡ d₂ (mod 2)`
    ALWAYS guarantee some `r ∈ {0, 1, 2}` with `2 c_r + c_{r+2} ≥ 4` AND `2 d_r + d_{r+2} ≥ 4`! -/
private lemma mod4_shared_16_witness
    {c0 c1 c2 c3 d0 d1 d2 d3 : ℤ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hcs : c0 + c1 + c2 + c3 = 6) (hds : d0 + d1 + d2 + d3 = 6)
    (hodd : c1 + c3 = d1 + d3) (hc2p : c2 % 2 = d2 % 2) :
    (2 * c0 + c2 ≥ 4 ∧ 2 * d0 + d2 ≥ 4) ∨
    (2 * c1 + c3 ≥ 4 ∧ 2 * d1 + d3 ≥ 4) ∨
    (2 * c2 + c0 ≥ 4 ∧ 2 * d2 + d0 ≥ 4) := by
  by_cases h4 : c1 + c3 ≥ 4
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · by_cases h2 : c1 + c3 ≤ 2
    · exact Or.inl ⟨by omega, by omega⟩
    · by_cases hp : c2 % 2 = 1
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega⟩

/-- Helper: if `2 * cntMod 4 r + cntMod 4 ((r+2)%4) ≥ 4`, then `16 ∣ ∏ (r - z_i)`. -/
private lemma dvd16_prod6_of_mod4 {r z1 z2 z3 z4 z5 z6 : ℤ}
    (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3)
    (hcnt : 4 ≤ 2 * cntMod 4 r z1 z2 z3 z4 z5 z6 + cntMod 4 ((r + 2) % 4) z1 z2 z3 z4 z5 z6) :
    16 ∣ (r - z1)*(r - z2)*(r - z3)*(r - z4)*(r - z5)*(r - z6) := by
  have hv : ∀ z : ℤ,
      2 ^ (if z % 4 = r then 2 else if z % 4 = (r + 2) % 4 then 1 else 0) ∣ (r - z) := fun z => by
    split_ifs with h1 h2
    · exact Int.dvd_of_emod_eq_zero (by rcases hr with rfl | rfl | rfl | rfl <;> omega)
    · exact Int.dvd_of_emod_eq_zero (by rcases hr with rfl | rfl | rfl | rfl <;> omega)
    · exact one_dvd _
  set e1 : ℕ := if z1 % 4 = r then 2 else if z1 % 4 = (r + 2) % 4 then 1 else 0
  set e2 : ℕ := if z2 % 4 = r then 2 else if z2 % 4 = (r + 2) % 4 then 1 else 0
  set e3 : ℕ := if z3 % 4 = r then 2 else if z3 % 4 = (r + 2) % 4 then 1 else 0
  set e4 : ℕ := if z4 % 4 = r then 2 else if z4 % 4 = (r + 2) % 4 then 1 else 0
  set e5 : ℕ := if z5 % 4 = r then 2 else if z5 % 4 = (r + 2) % 4 then 1 else 0
  set e6 : ℕ := if z6 % 4 = r then 2 else if z6 % 4 = (r + 2) % 4 then 1 else 0
  have hprod_dvd : (2 : ℤ) ^ (e1 + e2 + e3 + e4 + e5 + e6) ∣
      (r - z1)*(r - z2)*(r - z3)*(r - z4)*(r - z5)*(r - z6) := by
    have hmul := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (hv z1) (hv z2)) (hv z3)) (hv z4)) (hv z5)) (hv z6)
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    exact hmul
  have he_ge : 4 ≤ e1 + e2 + e3 + e4 + e5 + e6 := by
    have hpt : ∀ z : ℤ, ((if z % 4 = r then (2 : ℕ) else if z % 4 = (r + 2) % 4 then 1 else 0 : ℕ) : ℤ) =
        2 * (if z % 4 = r then 1 else 0) + (if z % 4 = (r + 2) % 4 then 1 else 0) := fun z => by
      have hne : r ≠ (r + 2) % 4 := by rcases hr with rfl | rfl | rfl | rfl <;> omega
      split_ifs with h1 h2 <;> omega
    have hsum_z : ((e1 + e2 + e3 + e4 + e5 + e6 : ℕ) : ℤ) =
        2 * cntMod 4 r z1 z2 z3 z4 z5 z6 + cntMod 4 ((r + 2) % 4) z1 z2 z3 z4 z5 z6 := by
      simp only [e1, e2, e3, e4, e5, e6, Nat.cast_add, hpt]; unfold cntMod; ring
    omega
  exact dvd_trans (pow_dvd_pow (2 : ℤ) he_ge) hprod_dvd

/-- `16 ∣ Δe₆` for EVERY integer PTE-6 pair. -/
theorem pte6_e6_dvd_16 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    16 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  have hodd_c2 := k6_odd_count_eq a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3
  have htot4 : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      cntMod 4 0 z1 z2 z3 z4 z5 z6 + cntMod 4 1 z1 z2 z3 z4 z5 z6 +
      cntMod 4 2 z1 z2 z3 z4 z5 z6 + cntMod 4 3 z1 z2 z3 z4 z5 z6 = 6 ∧
      0 ≤ cntMod 4 0 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 4 1 z1 z2 z3 z4 z5 z6 ∧
      0 ≤ cntMod 4 2 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 4 3 z1 z2 z3 z4 z5 z6 ∧
      cntMod 4 1 z1 z2 z3 z4 z5 z6 + cntMod 4 3 z1 z2 z3 z4 z5 z6 = cntMod 2 1 z1 z2 z3 z4 z5 z6 ∧
      p1_6 z1 z2 z3 z4 z5 z6 % 4 =
        (cntMod 4 1 z1 z2 z3 z4 z5 z6 + 2 * cntMod 4 2 z1 z2 z3 z4 z5 z6 + 3 * cntMod 4 3 z1 z2 z3 z4 z5 z6) % 4 := by
    intro z1 z2 z3 z4 z5 z6
    have hpt : ∀ z : ℤ,
        ((if z % 4 = 0 then (1:ℤ) else 0) + (if z % 4 = 1 then 1 else 0) +
         (if z % 4 = 2 then 1 else 0) + (if z % 4 = 3 then 1 else 0) = 1) ∧
        ((if z % 4 = 1 then (1:ℤ) else 0) + (if z % 4 = 3 then 1 else 0) = if z % 2 = 1 then 1 else 0) ∧
        (z % 4 = (if z % 4 = 1 then 1 else 0) + 2 * (if z % 4 = 2 then 1 else 0) + 3 * (if z % 4 = 3 then 1 else 0)) := fun z => by
      have h0 : 0 ≤ z % 4 := Int.emod_nonneg z (by norm_num)
      have h1 : z % 4 < 4 := Int.emod_lt_of_pos z (by norm_num)
      have h2' : z % 2 = (z % 4) % 2 := by omega
      rw [h2']; interval_cases (z % 4) <;> decide
    have p1 := hpt z1; have p2 := hpt z2; have p3 := hpt z3
    have p4 := hpt z4; have p5 := hpt z5; have p6 := hpt z6
    refine ⟨by unfold cntMod; linarith, (cntMod_bounds 4 0 z1 z2 z3 z4 z5 z6).1,
      (cntMod_bounds 4 1 z1 z2 z3 z4 z5 z6).1, (cntMod_bounds 4 2 z1 z2 z3 z4 z5 z6).1,
      (cntMod_bounds 4 3 z1 z2 z3 z4 z5 z6).1, by unfold cntMod; linarith, ?_⟩
    have hL : p1_6 z1 z2 z3 z4 z5 z6 % 4 =
        ((z1 % 4) + (z2 % 4) + (z3 % 4) + (z4 % 4) + (z5 % 4) + (z6 % 4)) % 4 :=
      sum6_emod z1 z2 z3 z4 z5 z6 4
    rw [p1.2.2, p2.2.2, p3.2.2, p4.2.2, p5.2.2, p6.2.2] at hL
    rw [hL]; unfold cntMod; congr 1; ring
  obtain ⟨ha_sum, ha0, ha1, ha2, ha3, ha_odd, _⟩ := htot4 a1 a2 a3 a4 a5 a6
  obtain ⟨hb_sum, hb0, hb1, hb2, hb3, hb_odd, _⟩ := htot4 b1 b2 b3 b4 b5 b6
  have hrow := mod4_shared_16_witness ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha_sum hb_sum
    (by linarith [hodd_c2.1]) hodd_c2.2
  have hfrom : ∀ r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) →
      4 ≤ 2 * cntMod 4 r a1 a2 a3 a4 a5 a6 + cntMod 4 ((r + 2) % 4) a1 a2 a3 a4 a5 a6 →
      4 ≤ 2 * cntMod 4 r b1 b2 b3 b4 b5 b6 + cntMod 4 ((r + 2) % 4) b1 b2 b3 b4 b5 b6 →
      16 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := fun r hr ha hb => by
    rw [← sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 r hp1 hp2 hp3 hp4 hp5]
    exact dvd_sub (dvd16_prod6_of_mod4 hr hb) (dvd16_prod6_of_mod4 hr ha)
  rcases hrow with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hfrom 0 (Or.inl rfl) (by norm_num; omega) (by norm_num; omega)
  · exact hfrom 1 (Or.inr (Or.inl rfl)) (by norm_num; omega) (by norm_num; omega)
  · exact hfrom 2 (Or.inr (Or.inr (Or.inl rfl))) (by norm_num; omega) (by norm_num; omega)

/-- 5-line Vandermonde proof over `𝔽₅` (replaces any case enumeration):
    no disjoint pair of size-6 multisets in `𝔽₅` can match `p₁, p₂, p₃, p₄ (mod 5)`!
    Indeed, inverting the `5×5` Vandermonde system mod 5 gives `c_r ≡ d_r (mod 5)` for all `r`,
    and disjointness `c_r = 0 ∨ d_r = 0` forces `5 ∣ c_r` for every `r`, contradicting `∑ c_r = 6`! -/
private lemma mod5_disjoint_contradiction
    {c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 : ℤ}
    (hcs : c0 + c1 + c2 + c3 + c4 = 6) (hds : d0 + d1 + d2 + d3 + d4 = 6)
    (hz0 : c0 = 0 ∨ d0 = 0) (hz1 : c1 = 0 ∨ d1 = 0) (hz2 : c2 = 0 ∨ d2 = 0)
    (hz3 : c3 = 0 ∨ d3 = 0) (hz4 : c4 = 0 ∨ d4 = 0)
    (hp1 : (c1 + 2*c2 + 3*c3 + 4*c4) % 5 = (d1 + 2*d2 + 3*d3 + 4*d4) % 5)
    (hp2 : (c1 + 4*c2 + 4*c3 + c4) % 5 = (d1 + 4*d2 + 4*d3 + d4) % 5)
    (hp3 : (c1 + 3*c2 + 2*c3 + 4*c4) % 5 = (d1 + 3*d2 + 2*d3 + 4*d4) % 5)
    (hp4 : (c1 + c2 + c3 + c4) % 5 = (d1 + d2 + d3 + d4) % 5) : False := by
  have h5 : ∀ x y : ℤ, 4 * x = 5 * y → x % 5 = 0 := fun x y h => by omega
  have h5d : ∀ x y : ℤ, x % 5 = y % 5 → 5 ∣ (x - y) := fun x y h => Int.dvd_of_emod_eq_zero (by omega)
  have q1 : 5 ∣ ((c1 - d1) + 2*(c2 - d2) + 3*(c3 - d3) + 4*(c4 - d4)) := by
    convert h5d _ _ hp1 using 1; ring
  have q2 : 5 ∣ ((c1 - d1) + 4*(c2 - d2) + 4*(c3 - d3) + (c4 - d4)) := by
    convert h5d _ _ hp2 using 1; ring
  have q3 : 5 ∣ ((c1 - d1) + 3*(c2 - d2) + 2*(c3 - d3) + 4*(c4 - d4)) := by
    convert h5d _ _ hp3 using 1; ring
  have q4 : 5 ∣ ((c1 - d1) + (c2 - d2) + (c3 - d3) + (c4 - d4)) := by
    convert h5d _ _ hp4 using 1; ring
  rcases q1 with ⟨k1, hk1⟩; rcases q2 with ⟨k2, hk2⟩; rcases q3 with ⟨k3, hk3⟩; rcases q4 with ⟨k4, hk4⟩
  have e0 : (c0 - d0) % 5 = 0 := by
    have : c0 - d0 = 5 * (-k4) := by linarith
    omega
  have e1 : (c1 - d1) % 5 = 0 :=
    h5 _ _ (by linarith : 4*(c1 - d1) = 5*(k1 + k2 + k3 + k4 - 2*(c2 - d2) - 2*(c3 - d3) - 2*(c4 - d4)))
  have e2 : (c2 - d2) % 5 = 0 :=
    h5 _ _ (by linarith : 4*(c2 - d2) = 5*(3*k1 + 4*k2 + 2*k3 + k4 - 2*(c1 - d1) - 5*(c2 - d2) - 6*(c3 - d3) - 5*(c4 - d4)))
  have e3 : (c3 - d3) % 5 = 0 :=
    h5 _ _ (by linarith : 4*(c3 - d3) = 5*(2*k1 + 4*k2 + 3*k3 + k4 - 2*(c1 - d1) - 6*(c2 - d2) - 5*(c3 - d3) - 5*(c4 - d4)))
  have e4 : (c4 - d4) % 5 = 0 :=
    h5 _ _ (by linarith : 4*(c4 - d4) = 5*(4*k1 + k2 + 4*k3 + k4 - 2*(c1 - d1) - 5*(c2 - d2) - 5*(c3 - d3) - 6*(c4 - d4)))
  have hd : ∀ a b : ℤ, (a = 0 ∨ b = 0) → (a - b) % 5 = 0 → a % 5 = 0 := fun a b h he => by
    rcases h with rfl | rfl <;> omega
  have g0 := hd c0 d0 hz0 e0
  have g1 := hd c1 d1 hz1 e1
  have g2 := hd c2 d2 hz2 e2
  have g3 := hd c3 d3 hz3 e3
  have g4 := hd c4 d4 hz4 e4
  clear hp1 hp2 hp3 hp4 hk1 hk2 hk3 hk4 k1 k2 k3 k4 e0 e1 e2 e3 e4 hz0 hz1 hz2 hz3 hz4 hds
  omega

/-- `5 ∣ Δe₆` for EVERY integer PTE-6 pair (disjoint-support contradiction mod 5). -/
theorem pte6_e6_dvd_5 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    5 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  by_contra hndvd
  -- If `5 ∤ Δe₆`, then NO residue `r ∈ {0..4}` can occur in BOTH `a` and `b`!
  have hdisj : ∀ r : ℤ, 0 ≤ r → r < 5 →
      ¬ (0 < cntMod 5 r a1 a2 a3 a4 a5 a6 ∧ 0 < cntMod 5 r b1 b2 b3 b4 b5 b6) := by
    intro r hr0 hr5 ⟨ha, hb⟩
    have hdvd_of_pos : ∀ z1 z2 z3 z4 z5 z6 : ℤ, 0 < cntMod 5 r z1 z2 z3 z4 z5 z6 →
        5 ∣ (r - z1)*(r - z2)*(r - z3)*(r - z4)*(r - z5)*(r - z6) := by
      intro z1 z2 z3 z4 z5 z6 hpos
      have h1 : ∀ z : ℤ, z % 5 = r → 5 ∣ (r - z) := fun z hz => Int.dvd_of_emod_eq_zero (by omega)
      unfold cntMod at hpos
      by_cases e1 : z1 % 5 = r
      · rcases h1 z1 e1 with ⟨k, hk⟩; exact ⟨k*(r-z2)*(r-z3)*(r-z4)*(r-z5)*(r-z6), by rw [hk]; ring⟩
      · by_cases e2 : z2 % 5 = r
        · rcases h1 z2 e2 with ⟨k, hk⟩; exact ⟨k*(r-z1)*(r-z3)*(r-z4)*(r-z5)*(r-z6), by rw [hk]; ring⟩
        · by_cases e3 : z3 % 5 = r
          · rcases h1 z3 e3 with ⟨k, hk⟩; exact ⟨k*(r-z1)*(r-z2)*(r-z4)*(r-z5)*(r-z6), by rw [hk]; ring⟩
          · by_cases e4 : z4 % 5 = r
            · rcases h1 z4 e4 with ⟨k, hk⟩; exact ⟨k*(r-z1)*(r-z2)*(r-z3)*(r-z5)*(r-z6), by rw [hk]; ring⟩
            · by_cases e5 : z5 % 5 = r
              · rcases h1 z5 e5 with ⟨k, hk⟩; exact ⟨k*(r-z1)*(r-z2)*(r-z3)*(r-z4)*(r-z6), by rw [hk]; ring⟩
              · by_cases e6 : z6 % 5 = r
                · rcases h1 z6 e6 with ⟨k, hk⟩; exact ⟨k*(r-z1)*(r-z2)*(r-z3)*(r-z4)*(r-z5), by rw [hk]; ring⟩
                · simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte] at hpos; omega
    apply hndvd
    rw [← sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 r hp1 hp2 hp3 hp4 hp5]
    exact dvd_sub (hdvd_of_pos b1 b2 b3 b4 b5 b6 hb) (hdvd_of_pos a1 a2 a3 a4 a5 a6 ha)
  have htot5 : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
      cntMod 5 0 z1 z2 z3 z4 z5 z6 + cntMod 5 1 z1 z2 z3 z4 z5 z6 +
      cntMod 5 2 z1 z2 z3 z4 z5 z6 + cntMod 5 3 z1 z2 z3 z4 z5 z6 +
      cntMod 5 4 z1 z2 z3 z4 z5 z6 = 6 ∧
      0 ≤ cntMod 5 0 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 5 1 z1 z2 z3 z4 z5 z6 ∧
      0 ≤ cntMod 5 2 z1 z2 z3 z4 z5 z6 ∧ 0 ≤ cntMod 5 3 z1 z2 z3 z4 z5 z6 ∧
      0 ≤ cntMod 5 4 z1 z2 z3 z4 z5 z6 ∧
      p1_6 z1 z2 z3 z4 z5 z6 % 5 =
        (cntMod 5 1 z1 z2 z3 z4 z5 z6 + 2 * cntMod 5 2 z1 z2 z3 z4 z5 z6 +
         3 * cntMod 5 3 z1 z2 z3 z4 z5 z6 + 4 * cntMod 5 4 z1 z2 z3 z4 z5 z6) % 5 ∧
      p2_6 z1 z2 z3 z4 z5 z6 % 5 =
        (cntMod 5 1 z1 z2 z3 z4 z5 z6 + 4 * cntMod 5 2 z1 z2 z3 z4 z5 z6 +
         4 * cntMod 5 3 z1 z2 z3 z4 z5 z6 + cntMod 5 4 z1 z2 z3 z4 z5 z6) % 5 ∧
      p3_6 z1 z2 z3 z4 z5 z6 % 5 =
        (cntMod 5 1 z1 z2 z3 z4 z5 z6 + 3 * cntMod 5 2 z1 z2 z3 z4 z5 z6 +
         2 * cntMod 5 3 z1 z2 z3 z4 z5 z6 + 4 * cntMod 5 4 z1 z2 z3 z4 z5 z6) % 5 ∧
      p4_6 z1 z2 z3 z4 z5 z6 % 5 =
        (cntMod 5 1 z1 z2 z3 z4 z5 z6 + cntMod 5 2 z1 z2 z3 z4 z5 z6 +
         cntMod 5 3 z1 z2 z3 z4 z5 z6 + cntMod 5 4 z1 z2 z3 z4 z5 z6) % 5 := by
    intro z1 z2 z3 z4 z5 z6
    have hpt : ∀ z : ℤ,
        ((if z % 5 = 0 then (1:ℤ) else 0) + (if z % 5 = 1 then 1 else 0) +
         (if z % 5 = 2 then 1 else 0) + (if z % 5 = 3 then 1 else 0) + (if z % 5 = 4 then 1 else 0) = 1) ∧
        (z % 5 = (if z % 5 = 1 then 1 else 0) + 2*(if z % 5 = 2 then 1 else 0) +
                 3*(if z % 5 = 3 then 1 else 0) + 4*(if z % 5 = 4 then 1 else 0)) ∧
        (z^2 % 5 = ((if z % 5 = 1 then 1 else 0) + 4*(if z % 5 = 2 then 1 else 0) +
                    4*(if z % 5 = 3 then 1 else 0) + (if z % 5 = 4 then 1 else 0)) % 5) ∧
        (z^3 % 5 = ((if z % 5 = 1 then 1 else 0) + 3*(if z % 5 = 2 then 1 else 0) +
                    2*(if z % 5 = 3 then 1 else 0) + 4*(if z % 5 = 4 then 1 else 0)) % 5) ∧
        (z^4 % 5 = ((if z % 5 = 1 then 1 else 0) + (if z % 5 = 2 then 1 else 0) +
                    (if z % 5 = 3 then 1 else 0) + (if z % 5 = 4 then 1 else 0)) % 5) := fun z => by
      have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by norm_num)
      have h1 : z % 5 < 5 := Int.emod_lt_of_pos z (by norm_num)
      have m2 : z^2 % 5 = (z % 5)^2 % 5 := by simp only [sq, Int.mul_emod, Int.emod_emod]
      have m3 : z^3 % 5 = (z % 5)^3 % 5 := by simp only [pow_succ, pow_zero, one_mul, Int.mul_emod, Int.emod_emod]
      have m4 : z^4 % 5 = (z % 5)^4 % 5 := by simp only [pow_succ, pow_zero, one_mul, Int.mul_emod, Int.emod_emod]
      rw [m2, m3, m4]; interval_cases (z % 5) <;> decide
    have p1 := hpt z1; have p2 := hpt z2; have p3 := hpt z3
    have p4 := hpt z4; have p5 := hpt z5; have p6 := hpt z6
    refine ⟨by unfold cntMod; linarith, (cntMod_bounds 5 0 z1 z2 z3 z4 z5 z6).1,
      (cntMod_bounds 5 1 z1 z2 z3 z4 z5 z6).1, (cntMod_bounds 5 2 z1 z2 z3 z4 z5 z6).1,
      (cntMod_bounds 5 3 z1 z2 z3 z4 z5 z6).1, (cntMod_bounds 5 4 z1 z2 z3 z4 z5 z6).1, ?_, ?_, ?_, ?_⟩
    · have hL : p1_6 z1 z2 z3 z4 z5 z6 % 5 =
          ((z1 % 5) + (z2 % 5) + (z3 % 5) + (z4 % 5) + (z5 % 5) + (z6 % 5)) % 5 :=
        sum6_emod z1 z2 z3 z4 z5 z6 5
      rw [p1.2.1, p2.2.1, p3.2.1, p4.2.1, p5.2.1, p6.2.1] at hL
      rw [hL]; unfold cntMod; congr 1; ring
    · have hL : p2_6 z1 z2 z3 z4 z5 z6 % 5 =
          ((z1^2 % 5) + (z2^2 % 5) + (z3^2 % 5) + (z4^2 % 5) + (z5^2 % 5) + (z6^2 % 5)) % 5 :=
        sum6_emod (z1^2) (z2^2) (z3^2) (z4^2) (z5^2) (z6^2) 5
      rw [p1.2.2.1, p2.2.2.1, p3.2.2.1, p4.2.2.1, p5.2.2.1, p6.2.2.1, ← sum6_emod] at hL
      rw [hL]; unfold cntMod; congr 1; ring
    · have hL : p3_6 z1 z2 z3 z4 z5 z6 % 5 =
          ((z1^3 % 5) + (z2^3 % 5) + (z3^3 % 5) + (z4^3 % 5) + (z5^3 % 5) + (z6^3 % 5)) % 5 :=
        sum6_emod (z1^3) (z2^3) (z3^3) (z4^3) (z5^3) (z6^3) 5
      rw [p1.2.2.2.1, p2.2.2.2.1, p3.2.2.2.1, p4.2.2.2.1, p5.2.2.2.1, p6.2.2.2.1, ← sum6_emod] at hL
      rw [hL]; unfold cntMod; congr 1; ring
    · have hL : p4_6 z1 z2 z3 z4 z5 z6 % 5 =
          ((z1^4 % 5) + (z2^4 % 5) + (z3^4 % 5) + (z4^4 % 5) + (z5^4 % 5) + (z6^4 % 5)) % 5 :=
        sum6_emod (z1^4) (z2^4) (z3^4) (z4^4) (z5^4) (z6^4) 5
      rw [p1.2.2.2.2, p2.2.2.2.2, p3.2.2.2.2, p4.2.2.2.2, p5.2.2.2.2, p6.2.2.2.2, ← sum6_emod] at hL
      rw [hL]; unfold cntMod; congr 1; ring
  obtain ⟨ha_sum, _, _, _, _, _, hap1, hap2, hap3, hap4⟩ := htot5 a1 a2 a3 a4 a5 a6
  obtain ⟨hb_sum, _, _, _, _, _, hbp1, hbp2, hbp3, hbp4⟩ := htot5 b1 b2 b3 b4 b5 b6
  exact mod5_disjoint_contradiction ha_sum hb_sum
    (by have := hdisj 0 (by norm_num) (by norm_num); omega)
    (by have := hdisj 1 (by norm_num) (by norm_num); omega)
    (by have := hdisj 2 (by norm_num) (by norm_num); omega)
    (by have := hdisj 3 (by norm_num) (by norm_num); omega)
    (by have := hdisj 4 (by norm_num) (by norm_num); omega)
    (by rw [← hap1, ← hbp1, hp1]) (by rw [← hap2, ← hbp2, hp2])
    (by rw [← hap3, ← hbp3, hp3]) (by rw [← hap4, ← hbp4, hp4])

/-- `25 ∣ Δe₆` for EVERY integer PTE-6 pair (`5 ∣ Δe₆` forces equal polynomials in `(ZMod 5)[X]` ⇒
    identical mod-5 root multisets ⇒ Pigeonhole `∃ r, c_r = d_r ≥ 2` ⇒ `25 ∣ Δe₆`). -/
theorem pte6_e6_dvd_25 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    25 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  have h5 := pte6_e6_dvd_5 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  obtain ⟨he1, he2, he3, he4, he5⟩ := pte6_elem_eq_of_power_eq5 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  open Polynomial in
  have hpoly_eq :
      ((X - C (a1 : ZMod 5))*(X - C (a2 : ZMod 5))*(X - C (a3 : ZMod 5))*
       (X - C (a4 : ZMod 5))*(X - C (a5 : ZMod 5))*(X - C (a6 : ZMod 5))) =
      ((X - C (b1 : ZMod 5))*(X - C (b2 : ZMod 5))*(X - C (b3 : ZMod 5))*
       (X - C (b4 : ZMod 5))*(X - C (b5 : ZMod 5))*(X - C (b6 : ZMod 5))) := by
    have he6_5 : ((e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ZMod 5) = ((e6_6 b1 b2 b3 b4 b5 b6 : ℤ) : ZMod 5) := by
      have h0 : ((e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 : ℤ) : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
      rw [Int.cast_sub] at h0; exact (sub_eq_zero.mp h0).symm
    have hexp : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        (X - C (z1 : ZMod 5))*(X - C (z2 : ZMod 5))*(X - C (z3 : ZMod 5))*
        (X - C (z4 : ZMod 5))*(X - C (z5 : ZMod 5))*(X - C (z6 : ZMod 5)) =
        X^6 - C ((e1_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) * X^5 +
        C ((e2_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) * X^4 -
        C ((e3_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) * X^3 +
        C ((e4_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) * X^2 -
        C ((e5_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) * X +
        C ((e6_6 z1 z2 z3 z4 z5 z6 : ℤ) : ZMod 5) := fun z1 z2 z3 z4 z5 z6 => by
      simp only [e1_6, e2_6, e3_6, e4_6, e5_6, e6_6, Int.cast_add, Int.cast_mul, map_add, map_mul]
      ring
    rw [hexp a1 a2 a3 a4 a5 a6, hexp b1 b2 b3 b4 b5 b6, he1, he2, he3, he4, he5, he6_5]
  -- Equal polynomials in `(ZMod 5)[X]` have equal root multisets ⇒ equal residue counts mod 5!
  have hroots_eq : ([(a1 : ZMod 5), a2, a3, a4, a5, a6] : Multiset (ZMod 5)) =
      ([(b1 : ZMod 5), b2, b3, b4, b5, b6] : Multiset (ZMod 5)) := by
    have hrm : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        ((Polynomial.X - Polynomial.C (z1 : ZMod 5))*(Polynomial.X - Polynomial.C (z2 : ZMod 5))*
         (Polynomial.X - Polynomial.C (z3 : ZMod 5))*(Polynomial.X - Polynomial.C (z4 : ZMod 5))*
         (Polynomial.X - Polynomial.C (z5 : ZMod 5))*(Polynomial.X - Polynomial.C (z6 : ZMod 5))).roots =
        ([(z1 : ZMod 5), z2, z3, z4, z5, z6] : Multiset (ZMod 5)) := fun z1 z2 z3 z4 z5 z6 => by
      have h1 : Polynomial.X - Polynomial.C (z1 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h2 : Polynomial.X - Polynomial.C (z2 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h3 : Polynomial.X - Polynomial.C (z3 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h4 : Polynomial.X - Polynomial.C (z4 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h5 : Polynomial.X - Polynomial.C (z5 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h6 : Polynomial.X - Polynomial.C (z6 : ZMod 5) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h12 := mul_ne_zero h1 h2
      have h123 := mul_ne_zero h12 h3
      have h1234 := mul_ne_zero h123 h4
      have h12345 := mul_ne_zero h1234 h5
      rw [Polynomial.roots_mul (mul_ne_zero h12345 h6),
          Polynomial.roots_mul (mul_ne_zero h1234 h5),
          Polynomial.roots_mul (mul_ne_zero h123 h4),
          Polynomial.roots_mul (mul_ne_zero h12 h3),
          Polynomial.roots_mul (mul_ne_zero h1 h2)]
      simp only [Polynomial.roots_X_sub_C]
      rfl
    rw [← hrm a1 a2 a3 a4 a5 a6, ← hrm b1 b2 b3 b4 b5 b6, hpoly_eq]
  have hcnt_eq : ∀ r : ℤ, 0 ≤ r → r < 5 →
      cntMod 5 r a1 a2 a3 a4 a5 a6 = cntMod 5 r b1 b2 b3 b4 b5 b6 := by
    intro r hr0 hr5
    have hc : ∀ z1 z2 z3 z4 z5 z6 : ℤ,
        cntMod 5 r z1 z2 z3 z4 z5 z6 =
        ((([(z1 : ZMod 5), z2, z3, z4, z5, z6] : Multiset (ZMod 5)).count (r : ZMod 5) : ℕ) : ℤ) := by
      intro z1 z2 z3 z4 z5 z6
      have hiff : ∀ z : ℤ, z % 5 = r ↔ (r : ZMod 5) = (z : ZMod 5) := fun z => by
        rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
        constructor
        · intro h; exact Int.dvd_of_emod_eq_zero (by omega)
        · intro ⟨k, hk⟩; omega
      unfold cntMod
      simp only [Multiset.coe_count, List.count_cons, List.count_nil, Nat.cast_add, Nat.cast_zero]
      have hb : ∀ z : ℤ, ((if (z : ZMod 5) == (r : ZMod 5) then (1 : ℕ) else 0 : ℕ) : ℤ) =
          if z % 5 = r then 1 else 0 := fun z => by
        by_cases h : z % 5 = r
        · have heq : (z : ZMod 5) = (r : ZMod 5) := ((hiff z).mp h).symm
          simp [h, heq]
        · have hne : (z : ZMod 5) ≠ (r : ZMod 5) := fun e => h ((hiff z).mpr e.symm)
          simp [h, hne]
      simp only [beq_iff_eq]
      have h0' : ∀ z : ℤ, ((if (z : ZMod 5) = (r : ZMod 5) then (1 : ℕ) else 0 : ℕ) : ℤ) =
          if z % 5 = r then 1 else 0 := fun z => by simpa [beq_iff_eq] using hb z
      simp only [h0']; ring
    rw [hc a1 a2 a3 a4 a5 a6, hc b1 b2 b3 b4 b5 b6, hroots_eq]
  -- Pigeonhole on `c0 + c1 + c2 + c3 + c4 = 6`: some `r ∈ {0..4}` has `c_r = d_r ≥ 2`!
  have hsum : cntMod 5 0 a1 a2 a3 a4 a5 a6 + cntMod 5 1 a1 a2 a3 a4 a5 a6 +
      cntMod 5 2 a1 a2 a3 a4 a5 a6 + cntMod 5 3 a1 a2 a3 a4 a5 a6 + cntMod 5 4 a1 a2 a3 a4 a5 a6 = 6 := by
    unfold cntMod
    have hpt : ∀ z : ℤ, (if z % 5 = 0 then (1:ℤ) else 0) + (if z % 5 = 1 then 1 else 0) +
        (if z % 5 = 2 then 1 else 0) + (if z % 5 = 3 then 1 else 0) + (if z % 5 = 4 then 1 else 0) = 1 := fun z => by
      have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by norm_num)
      have h1 : z % 5 < 5 := Int.emod_lt_of_pos z (by norm_num)
      interval_cases (z % 5) <;> decide
    linarith [hpt a1, hpt a2, hpt a3, hpt a4, hpt a5, hpt a6]
  have hex : ∃ r : ℤ, 2 ≤ cntMod 5 r a1 a2 a3 a4 a5 a6 ∧ 2 ≤ cntMod 5 r b1 b2 b3 b4 b5 b6 := by
    by_cases h0 : 2 ≤ cntMod 5 0 a1 a2 a3 a4 a5 a6
    · exact ⟨0, h0, hcnt_eq 0 (by norm_num) (by norm_num) ▸ h0⟩
    · by_cases h1 : 2 ≤ cntMod 5 1 a1 a2 a3 a4 a5 a6
      · exact ⟨1, h1, hcnt_eq 1 (by norm_num) (by norm_num) ▸ h1⟩
      · by_cases h2 : 2 ≤ cntMod 5 2 a1 a2 a3 a4 a5 a6
        · exact ⟨2, h2, hcnt_eq 2 (by norm_num) (by norm_num) ▸ h2⟩
        · by_cases h3 : 2 ≤ cntMod 5 3 a1 a2 a3 a4 a5 a6
          · exact ⟨3, h3, hcnt_eq 3 (by norm_num) (by norm_num) ▸ h3⟩
          · exact ⟨4, by omega, hcnt_eq 4 (by norm_num) (by norm_num) ▸ (by omega)⟩
  rcases hex with ⟨r, ha, hb⟩
  rw [← sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 r hp1 hp2 hp3 hp4 hp5]
  simpa using dvd_sub (sq_dvd_prod6_of_two_congr hb) (sq_dvd_prod6_of_two_congr ha)

/-- **UNIVERSAL PTE-6 DIVISIBILITY (`3600 ∣ Δe₆`)**:
    For EVERY integer PTE-6 pair (`p₁..p₅` matching), `3600 = 16 · 9 · 25 ∣ Δe₆`. -/
theorem pte6_e6_dvd_3600 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6) :
    3600 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
  have d16 := pte6_e6_dvd_16 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have d9  := pte6_e6_dvd_9  a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have d25 := pte6_e6_dvd_25 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5
  have d144 : 144 ∣ (e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6) := by
    simpa using (show IsCoprime (16 : ℤ) 9 from ⟨4, -7, by norm_num⟩).mul_dvd d16 d9
  simpa using (show IsCoprime (144 : ℤ) 25 from ⟨4, -23, by norm_num⟩).mul_dvd d144 d25

/-! ### Part 4: Unbounded-Span Elimination of `{3600, 7200, 10800}` & Sharp Minimum Gap `14400` -/

/-- Exact list of all `{2, 3, 5}`-smooth divisors of `2^a · 3^b · 5^c`. -/
def smoothDivs (a b c : ℕ) : List ℕ :=
  (List.range (a + 1)).flatMap fun i =>
  (List.range (b + 1)).flatMap fun j =>
  (List.range (c + 1)).map fun k => 2^i * 3^j * 5^k

private lemma prime_pow_dvd_factor {p n a b : ℕ} (hp : Nat.Prime p) (_hcop : Nat.Coprime p b)
    (hdvd : n ∣ p ^ a * b) : ∃ i ≤ a, ∃ m, n = p ^ i * m ∧ m ∣ b := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero, one_mul] at hdvd
    exact ⟨0, le_rfl, n, by simp, hdvd⟩
  | succ a ih =>
    by_cases hp_n : p ∣ n
    · rcases hp_n with ⟨n', rfl⟩
      have hd' : n' ∣ p ^ a * b := by
        have : p * n' ∣ p * (p ^ a * b) := by simpa [pow_succ, mul_assoc, mul_left_comm] using hdvd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
      rcases ih hd' with ⟨i, hi, m, hn', hm⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, m, by rw [hn', pow_succ]; ring, hm⟩
    · have hcop_np : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hp_n).symm
      have hcop_npa : Nat.Coprime n (p ^ (a + 1)) := hcop_np.pow_right (a + 1)
      have hnb : n ∣ b := hcop_npa.dvd_of_dvd_mul_left hdvd
      exact ⟨0, Nat.zero_le _, n, by simp, hnb⟩

private lemma dvd_smooth_mem {a b c d : ℕ} (hd : d ∣ 2^a * 3^b * 5^c) :
    d ∈ smoothDivs a b c := by
  have hd' : d ∣ 2^a * (3^b * 5^c) := by rwa [← mul_assoc]
  have hcop2 : Nat.Coprime 2 (3^b * 5^c) :=
    Nat.Coprime.mul_right ((show Nat.Coprime 2 3 by decide).pow_right b)
      ((show Nat.Coprime 2 5 by decide).pow_right c)
  rcases prime_pow_dvd_factor (by decide : Nat.Prime 2) hcop2 hd' with ⟨i, hi, m1, rfl, hm1⟩
  have hcop3 : Nat.Coprime 3 (5^c) := (show Nat.Coprime 3 5 by decide).pow_right c
  rcases prime_pow_dvd_factor (by decide : Nat.Prime 3) hcop3 hm1 with ⟨j, hj, m2, rfl, hm2⟩
  rcases prime_pow_dvd_factor (by decide : Nat.Prime 5) (by decide : Nat.Coprime 5 1)
    (by simpa using hm2) with ⟨k, hk, m3, rfl, hm3⟩
  have hm3_eq : m3 = 1 := Nat.dvd_one.mp hm3
  subst hm3_eq
  unfold smoothDivs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, by omega, j, by omega, k, by omega, by ring⟩

/-- Pure-`Nat` unbounded-span PTE-6 eliminator: checks that NO interlaced 6-factorization
    `d₁ ≤ d₂ < d₂+2 ≤ d₃ ≤ d₄ < d₄+2 ≤ d₅ ≤ d₆` of `C = 2^a · 3^b · 5^c` has integer solutions
    to `∏(x - d_j) = C` in BOTH `(d₂, d₃)` and `(d₄, d₅)`. -/
def checkNoPTE6Smooth (a b c : ℕ) : Bool :=
  let C := 2^a * 3^b * 5^c
  let ds := smoothDivs a b c
  ds.all fun d1 =>
  if d1^6 > C then true else
  ds.all fun d2 =>
  if d2 < d1 || d1 * d2^5 > C || C % (d1 * d2) != 0 then true else
  ds.all fun d3 =>
  if d3 < d2 + 2 || d1 * d2 * d3^4 > C || C % (d1 * d2 * d3) != 0 then true else
  ds.all fun d4 =>
  if d4 < d3 || d1 * d2 * d3 * d4^3 > C || C % (d1 * d2 * d3 * d4) != 0 then true else
  ds.all fun d5 =>
  if d5 < d4 + 2 || d1 * d2 * d3 * d4 * d5^2 > C || C % (d1 * d2 * d3 * d4 * d5) != 0 then true else
    let p5 := d1 * d2 * d3 * d4 * d5
    let d6 := C / p5
    if d6 < d5 then true else
    let has2 := (List.range (d3 - d2 - 1)).any fun t =>
      let x := d2 + 1 + t
      (x - d1) * (x - d2) * (d3 - x) * (d4 - x) * (d5 - x) * (d6 - x) == C
    let has4 := (List.range (d5 - d4 - 1)).any fun t =>
      let x := d4 + 1 + t
      (x - d1) * (x - d2) * (x - d3) * (x - d4) * (d5 - x) * (d6 - x) == C
    !(has2 && has4)

private theorem no_pte6_3600_ok  : checkNoPTE6Smooth 4 2 2 = true := by rfl
private theorem no_pte6_7200_ok  : checkNoPTE6Smooth 5 2 2 = true := by rfl
private theorem no_pte6_10800_ok : checkNoPTE6Smooth 4 3 2 = true := by rfl

private lemma checkNoPTE6Smooth_sound {a b c : ℕ} (hchk : checkNoPTE6Smooth a b c = true)
    {d1 d2 d3 d4 d5 d6 u2 u4 : ℕ}
    (h12 : d1 ≤ d2) (h2u : d2 < u2) (hu3 : u2 < d3) (h34 : d3 ≤ d4)
    (h4u : d4 < u4) (hu5 : u4 < d5) (h56 : d5 ≤ d6)
    (hprod : d1 * d2 * d3 * d4 * d5 * d6 = 2^a * 3^b * 5^c)
    (hroot2 : (u2 - d1) * (u2 - d2) * (d3 - u2) * (d4 - u2) * (d5 - u2) * (d6 - u2) = 2^a * 3^b * 5^c)
    (hroot4 : (u4 - d1) * (u4 - d2) * (u4 - d3) * (u4 - d4) * (d5 - u4) * (d6 - u4) = 2^a * 3^b * 5^c) :
    False := by
  set C := 2^a * 3^b * 5^c
  have hm1 : d1 ∈ smoothDivs a b c := dvd_smooth_mem ⟨d2*d3*d4*d5*d6, by dsimp only [C] at hprod; rw [← hprod]; ring⟩
  have hm2 : d2 ∈ smoothDivs a b c := dvd_smooth_mem ⟨d1*d3*d4*d5*d6, by dsimp only [C] at hprod; rw [← hprod]; ring⟩
  have hm3 : d3 ∈ smoothDivs a b c := dvd_smooth_mem ⟨d1*d2*d4*d5*d6, by dsimp only [C] at hprod; rw [← hprod]; ring⟩
  have hm4 : d4 ∈ smoothDivs a b c := dvd_smooth_mem ⟨d1*d2*d3*d5*d6, by dsimp only [C] at hprod; rw [← hprod]; ring⟩
  have hm5 : d5 ∈ smoothDivs a b c := dvd_smooth_mem ⟨d1*d2*d3*d4*d6, by dsimp only [C] at hprod; rw [← hprod]; ring⟩
  have h1le : d1 ^ 6 ≤ C := by
    calc d1 ^ 6 = d1 * d1 * d1 * d1 * d1 * d1 := by ring
      _ ≤ d1 * d2 * d3 * d4 * d5 * d6 := by
          gcongr <;> omega
      _ = C := hprod
  have h2le : d1 * d2 ^ 5 ≤ C := by
    calc d1 * d2 ^ 5 = d1 * d2 * d2 * d2 * d2 * d2 := by ring
      _ ≤ d1 * d2 * d3 * d4 * d5 * d6 := by gcongr <;> omega
      _ = C := hprod
  have h3le : d1 * d2 * d3 ^ 4 ≤ C := by
    calc d1 * d2 * d3 ^ 4 = d1 * d2 * d3 * d3 * d3 * d3 := by ring
      _ ≤ d1 * d2 * d3 * d4 * d5 * d6 := by gcongr <;> omega
      _ = C := hprod
  have h4le : d1 * d2 * d3 * d4 ^ 3 ≤ C := by
    calc d1 * d2 * d3 * d4 ^ 3 = d1 * d2 * d3 * d4 * d4 * d4 := by ring
      _ ≤ d1 * d2 * d3 * d4 * d5 * d6 := by gcongr <;> omega
      _ = C := hprod
  have h5le : d1 * d2 * d3 * d4 * d5 ^ 2 ≤ C := by
    calc d1 * d2 * d3 * d4 * d5 ^ 2 = d1 * d2 * d3 * d4 * d5 * d5 := by ring
      _ ≤ d1 * d2 * d3 * d4 * d5 * d6 := by gcongr
      _ = C := hprod
  have hmod2 : C % (d1 * d2) = 0 := Nat.mod_eq_zero_of_dvd ⟨d3*d4*d5*d6, by rw [← hprod]; ring⟩
  have hmod3 : C % (d1 * d2 * d3) = 0 := Nat.mod_eq_zero_of_dvd ⟨d4*d5*d6, by rw [← hprod]; ring⟩
  have hmod4 : C % (d1 * d2 * d3 * d4) = 0 := Nat.mod_eq_zero_of_dvd ⟨d5*d6, by rw [← hprod]; ring⟩
  have hmod5 : C % (d1 * d2 * d3 * d4 * d5) = 0 := Nat.mod_eq_zero_of_dvd ⟨d6, by rw [← hprod]⟩
  have hp5_pos : 0 < d1 * d2 * d3 * d4 * d5 := by
    have hCpos : 0 < C := by positivity
    by_contra h0; push Not at h0
    have hz : d1 * d2 * d3 * d4 * d5 = 0 := by omega
    rw [hz, zero_mul] at hprod; omega
  have hd6_eq : C / (d1 * d2 * d3 * d4 * d5) = d6 := by
    rw [← hprod, Nat.mul_div_cancel_left d6 hp5_pos]
  unfold checkNoPTE6Smooth at hchk
  simp only [List.all_eq_true] at hchk
  have hstep1 := hchk d1 hm1
  have f1 : ¬ (d1 ^ 6 > 2^a * 3^b * 5^c) := by omega
  simp only [f1, ↓reduceIte, List.all_eq_true] at hstep1
  have hstep2 := hstep1 d2 hm2
  have f2 : (decide (d2 < d1) || decide (d1 * d2 ^ 5 > 2^a * 3^b * 5^c) || ((2^a * 3^b * 5^c) % (d1 * d2) != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; exact ⟨⟨by omega, by omega⟩, hmod2⟩
  simp only [f2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hstep2
  have hstep3 := hstep2 d3 hm3
  have f3 : (decide (d3 < d2 + 2) || decide (d1 * d2 * d3 ^ 4 > 2^a * 3^b * 5^c) || ((2^a * 3^b * 5^c) % (d1 * d2 * d3) != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; exact ⟨⟨by omega, by omega⟩, hmod3⟩
  simp only [f3, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hstep3
  have hstep4 := hstep3 d4 hm4
  have f4 : (decide (d4 < d3) || decide (d1 * d2 * d3 * d4 ^ 3 > 2^a * 3^b * 5^c) || ((2^a * 3^b * 5^c) % (d1 * d2 * d3 * d4) != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; exact ⟨⟨by omega, by omega⟩, hmod4⟩
  simp only [f4, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hstep4
  have hstep5 := hstep4 d5 hm5
  have f5 : (decide (d5 < d4 + 2) || decide (d1 * d2 * d3 * d4 * d5 ^ 2 > 2^a * 3^b * 5^c) ||
      ((2^a * 3^b * 5^c) % (d1 * d2 * d3 * d4 * d5) != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; exact ⟨⟨by omega, by omega⟩, hmod5⟩
  simp only [f5, Bool.false_eq_true, ↓reduceIte, show (2^a * 3^b * 5^c) / (d1 * d2 * d3 * d4 * d5) = d6 from hd6_eq] at hstep5
  have f6 : ¬ (d6 < d5) := by omega
  simp only [f6, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hstep5
  have hhas2 : (List.range (d3 - d2 - 1)).any (fun t =>
      let x := d2 + 1 + t
      (x - d1) * (x - d2) * (d3 - x) * (d4 - x) * (d5 - x) * (d6 - x) == 2^a * 3^b * 5^c) = true := by
    rw [List.any_eq_true]
    refine ⟨u2 - d2 - 1, List.mem_range.mpr (by omega), ?_⟩
    simp only [beq_iff_eq]
    have hx : d2 + 1 + (u2 - d2 - 1) = u2 := by omega
    rw [hx]; exact hroot2
  have hhas4 : (List.range (d5 - d4 - 1)).any (fun t =>
      let x := d4 + 1 + t
      (x - d1) * (x - d2) * (x - d3) * (x - d4) * (d5 - x) * (d6 - x) == 2^a * 3^b * 5^c) = true := by
    rw [List.any_eq_true]
    refine ⟨u4 - d4 - 1, List.mem_range.mpr (by omega), ?_⟩
    simp only [beq_iff_eq]
    have hx : d4 + 1 + (u4 - d4 - 1) = u4 := by omega
    rw [hx]; exact hroot4
  rcases hstep5 with h | h
  · rw [h] at hhas2; exact Bool.false_ne_true hhas2
  · rw [h] at hhas4; exact Bool.false_ne_true hhas4

/-- Sorting helper for 6-tuples over `ℤ` preserving all power sums `p₁..p₅`, `e₆`, and any function sum. -/
theorem exists_sorted6 (x1 x2 x3 x4 x5 x6 : ℤ) :
    ∃ y1 y2 y3 y4 y5 y6 : ℤ, y1 ≤ y2 ∧ y2 ≤ y3 ∧ y3 ≤ y4 ∧ y4 ≤ y5 ∧ y5 ≤ y6 ∧
      (∀ f : ℤ → ℝ, f y1 + f y2 + f y3 + f y4 + f y5 + f y6 = f x1 + f x2 + f x3 + f x4 + f x5 + f x6) ∧
      p1_6 y1 y2 y3 y4 y5 y6 = p1_6 x1 x2 x3 x4 x5 x6 ∧
      p2_6 y1 y2 y3 y4 y5 y6 = p2_6 x1 x2 x3 x4 x5 x6 ∧
      p3_6 y1 y2 y3 y4 y5 y6 = p3_6 x1 x2 x3 x4 x5 x6 ∧
      p4_6 y1 y2 y3 y4 y5 y6 = p4_6 x1 x2 x3 x4 x5 x6 ∧
      p5_6 y1 y2 y3 y4 y5 y6 = p5_6 x1 x2 x3 x4 x5 x6 ∧
      e6_6 y1 y2 y3 y4 y5 y6 = e6_6 x1 x2 x3 x4 x5 x6 := by
  let L : List ℤ := [x1, x2, x3, x4, x5, x6]
  have hperm : (L.mergeSort (· ≤ ·)).Perm L := List.mergeSort_perm L (· ≤ ·)
  have hlen : (L.mergeSort (· ≤ ·)).length = 6 := by rw [hperm.length_eq]; rfl
  have hpw : (L.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  generalize hS_eq : L.mergeSort (· ≤ ·) = S at hperm hlen hpw
  match S with
  | [y1, y2, y3, y4, y5, y6] =>
    have h12 : y1 ≤ y2 := (List.pairwise_cons.mp hpw).1 y2 (by simp)
    have h23 : y2 ≤ y3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 y3 (by simp)
    have h34 : y3 ≤ y4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 y4 (by simp)
    have h45 : y4 ≤ y5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 y5 (by simp)
    have h56 : y5 ≤ y6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2).1 y6 (by simp)
    have hsumR : ∀ f : ℤ → ℝ, f y1 + f y2 + f y3 + f y4 + f y5 + f y6 = f x1 + f x2 + f x3 + f x4 + f x5 + f x6 := fun f => by
      have := (hperm.map f).sum_eq
      simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      linarith
    have hsumZ : ∀ f : ℤ → ℤ, f y1 + f y2 + f y3 + f y4 + f y5 + f y6 = f x1 + f x2 + f x3 + f x4 + f x5 + f x6 := fun f => by
      have := (hperm.map f).sum_eq
      simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      linarith
    have hprodZ : e6_6 y1 y2 y3 y4 y5 y6 = e6_6 x1 x2 x3 x4 x5 x6 := by
      have := hperm.prod_eq
      simp only [L, List.prod_cons, List.prod_nil, mul_one] at this
      unfold e6_6; linarith
    exact ⟨y1, y2, y3, y4, y5, y6, h12, h23, h34, h45, h56, hsumR,
      hsumZ id, hsumZ (· ^ 2), hsumZ (· ^ 3), hsumZ (· ^ 4), hsumZ (· ^ 5), hprodZ⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _::_::_::_::_::_::_::_ =>
    simp at hlen

/-- Helper eliminating `e₆(b) - e₆(a) = 2^pa · 3^pb · 5^pc` for sorted PTE-6 pairs of ANY span `L ≥ 1`. -/
private lemma no_pte6_with_gap {pa pb pc : ℕ} (hchk : checkNoPTE6Smooth pa pb pc = true)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (ha34 : a3 ≤ a4) (ha45 : a4 ≤ a5) (ha56 : a5 ≤ a6)
    (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hb34 : b3 ≤ b4) (hb45 : b4 ≤ b5) (hb56 : b5 ≤ b6)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6)
    (hgap : e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6 = ((2^pa * 3^pb * 5^pc : ℕ) : ℤ)) :
    False := by
  have hCpos : (0 : ℤ) < ((2^pa * 3^pb * 5^pc : ℕ) : ℤ) := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    sextic_interlacing_of_shift a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
      (by exact_mod_cast ha12) (by exact_mod_cast ha23) (by exact_mod_cast ha34)
      (by exact_mod_cast ha45) (by exact_mod_cast ha56)
      (by exact_mod_cast hb12) (by exact_mod_cast hb23) (by exact_mod_cast hb34)
      (by exact_mod_cast hb45) (by exact_mod_cast hb56)
      (by exact_mod_cast hp1) (by exact_mod_cast hp2) (by exact_mod_cast hp3)
      (by exact_mod_cast hp4) (by exact_mod_cast hp5) (by exact_mod_cast (by unfold e6_6 at hgap; linarith : a1*a2*a3*a4*a5*a6 < b1*b2*b3*b4*b5*b6))
  -- Convert strict real inequalities back to `ℤ`
  have i1 : a1 < b1 := by exact_mod_cast h1
  have i3 : b2 < a2 := by exact_mod_cast h3
  have i5 : a3 < b3 := by exact_mod_cast h5
  have i7 : b4 < a4 := by exact_mod_cast h7
  have i9 : a5 < b5 := by exact_mod_cast h9
  have i11 : b6 < a6 := by exact_mod_cast h11
  obtain ⟨d1, hd1z⟩ : ∃ n : ℕ, (n : ℤ) = b1 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨d2, hd2z⟩ : ∃ n : ℕ, (n : ℤ) = b2 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨d3, hd3z⟩ : ∃ n : ℕ, (n : ℤ) = b3 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨d4, hd4z⟩ : ∃ n : ℕ, (n : ℤ) = b4 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨d5, hd5z⟩ : ∃ n : ℕ, (n : ℤ) = b5 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨d6, hd6z⟩ : ∃ n : ℕ, (n : ℤ) = b6 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨u2, hu2z⟩ : ∃ n : ℕ, (n : ℤ) = a2 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨u4, hu4z⟩ : ∃ n : ℕ, (n : ℤ) = a4 - a1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hsh0 := sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 a1 hp1 hp2 hp3 hp4 hp5
  have hsh2 := sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 a2 hp1 hp2 hp3 hp4 hp5
  have hsh4 := sextic_shift_identity a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 a4 hp1 hp2 hp3 hp4 hp5
  have hprod_z : (d1 : ℤ) * d2 * d3 * d4 * d5 * d6 = ((2^pa * 3^pb * 5^pc : ℕ) : ℤ) := by
    rw [hd1z, hd2z, hd3z, hd4z, hd5z, hd6z]
    have : (b1 - a1)*(b2 - a1)*(b3 - a1)*(b4 - a1)*(b5 - a1)*(b6 - a1) =
        (a1 - b1)*(a1 - b2)*(a1 - b3)*(a1 - b4)*(a1 - b5)*(a1 - b6) -
        (a1 - a1)*(a1 - a2)*(a1 - a3)*(a1 - a4)*(a1 - a5)*(a1 - a6) := by ring
    linarith
  have hroot2_z : ((u2 - d1 : ℕ) : ℤ) * ((u2 - d2 : ℕ) : ℤ) * ((d3 - u2 : ℕ) : ℤ) *
      ((d4 - u2 : ℕ) : ℤ) * ((d5 - u2 : ℕ) : ℤ) * ((d6 - u2 : ℕ) : ℤ) = ((2^pa * 3^pb * 5^pc : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        hd1z, hd2z, hd3z, hd4z, hd5z, hd6z, hu2z]
    have : ((a2 - a1) - (b1 - a1))*((a2 - a1) - (b2 - a1))*((b3 - a1) - (a2 - a1))*
        ((b4 - a1) - (a2 - a1))*((b5 - a1) - (a2 - a1))*((b6 - a1) - (a2 - a1)) =
        (a2 - b1)*(a2 - b2)*(a2 - b3)*(a2 - b4)*(a2 - b5)*(a2 - b6) -
        (a2 - a1)*(a2 - a2)*(a2 - a3)*(a2 - a4)*(a2 - a5)*(a2 - a6) := by ring
    linarith
  have hroot4_z : ((u4 - d1 : ℕ) : ℤ) * ((u4 - d2 : ℕ) : ℤ) * ((u4 - d3 : ℕ) : ℤ) *
      ((u4 - d4 : ℕ) : ℤ) * ((d5 - u4 : ℕ) : ℤ) * ((d6 - u4 : ℕ) : ℤ) = ((2^pa * 3^pb * 5^pc : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        hd1z, hd2z, hd3z, hd4z, hd5z, hd6z, hu4z]
    have : ((a4 - a1) - (b1 - a1))*((a4 - a1) - (b2 - a1))*((a4 - a1) - (b3 - a1))*
        ((a4 - a1) - (b4 - a1))*((b5 - a1) - (a4 - a1))*((b6 - a1) - (a4 - a1)) =
        (a4 - b1)*(a4 - b2)*(a4 - b3)*(a4 - b4)*(a4 - b5)*(a4 - b6) -
        (a4 - a1)*(a4 - a2)*(a4 - a3)*(a4 - a4)*(a4 - a5)*(a4 - a6) := by ring
    linarith
  exact checkNoPTE6Smooth_sound hchk (d1 := d1) (d2 := d2) (d3 := d3) (d4 := d4) (d5 := d5) (d6 := d6)
    (u2 := u2) (u4 := u4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hprod_z) (by exact_mod_cast hroot2_z) (by exact_mod_cast hroot4_z)

/-- **PILLAR 3A — SHARP UNIVERSAL PTE-6 MINIMUM GAP (`14400 ≤ |Δe₆|` FOR ALL SPANS `L ≥ 1`)**:
    For EVERY non-trivial integer PTE-6 pair `(a, b)` of ANY span `L ≥ 1`:
      `14400 ≤ |e₆(b) - e₆(a)|`! -/
theorem pte6_min_gap_14400 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℤ)
    (hp1 : p1_6 a1 a2 a3 a4 a5 a6 = p1_6 b1 b2 b3 b4 b5 b6)
    (hp2 : p2_6 a1 a2 a3 a4 a5 a6 = p2_6 b1 b2 b3 b4 b5 b6)
    (hp3 : p3_6 a1 a2 a3 a4 a5 a6 = p3_6 b1 b2 b3 b4 b5 b6)
    (hp4 : p4_6 a1 a2 a3 a4 a5 a6 = p4_6 b1 b2 b3 b4 b5 b6)
    (hp5 : p5_6 a1 a2 a3 a4 a5 a6 = p5_6 b1 b2 b3 b4 b5 b6)
    (hne : e6_6 a1 a2 a3 a4 a5 a6 ≠ e6_6 b1 b2 b3 b4 b5 b6) :
    14400 ≤ |e6_6 b1 b2 b3 b4 b5 b6 - e6_6 a1 a2 a3 a4 a5 a6| := by
  -- Helper when `e₆(a) < e₆(b)`
  have hpos : ∀ x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℤ,
      p1_6 x1 x2 x3 x4 x5 x6 = p1_6 y1 y2 y3 y4 y5 y6 →
      p2_6 x1 x2 x3 x4 x5 x6 = p2_6 y1 y2 y3 y4 y5 y6 →
      p3_6 x1 x2 x3 x4 x5 x6 = p3_6 y1 y2 y3 y4 y5 y6 →
      p4_6 x1 x2 x3 x4 x5 x6 = p4_6 y1 y2 y3 y4 y5 y6 →
      p5_6 x1 x2 x3 x4 x5 x6 = p5_6 y1 y2 y3 y4 y5 y6 →
      e6_6 x1 x2 x3 x4 x5 x6 < e6_6 y1 y2 y3 y4 y5 y6 →
      14400 ≤ e6_6 y1 y2 y3 y4 y5 y6 - e6_6 x1 x2 x3 x4 x5 x6 := by
    intro x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 q1 q2 q3 q4 q5 hlt
    rcases exists_sorted6 x1 x2 x3 x4 x5 x6 with ⟨u1, u2, u3, u4, u5, u6, hu12, hu23, hu34, hu45, hu56, _, up1, up2, up3, up4, up5, ue6⟩
    rcases exists_sorted6 y1 y2 y3 y4 y5 y6 with ⟨v1, v2, v3, v4, v5, v6, hv12, hv23, hv34, hv45, hv56, _, vp1, vp2, vp3, vp4, vp5, ve6⟩
    have sp1 : p1_6 u1 u2 u3 u4 u5 u6 = p1_6 v1 v2 v3 v4 v5 v6 := by linarith
    have sp2 : p2_6 u1 u2 u3 u4 u5 u6 = p2_6 v1 v2 v3 v4 v5 v6 := by linarith
    have sp3 : p3_6 u1 u2 u3 u4 u5 u6 = p3_6 v1 v2 v3 v4 v5 v6 := by linarith
    have sp4 : p4_6 u1 u2 u3 u4 u5 u6 = p4_6 v1 v2 v3 v4 v5 v6 := by linarith
    have sp5 : p5_6 u1 u2 u3 u4 u5 u6 = p5_6 v1 v2 v3 v4 v5 v6 := by linarith
    have hdvd := pte6_e6_dvd_3600 u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 sp1 sp2 sp3 sp4 sp5
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by omega
    by_cases hk4 : 4 ≤ k
    · omega
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exfalso; exact no_pte6_with_gap no_pte6_3600_ok u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
          hu12 hu23 hu34 hu45 hu56 hv12 hv23 hv34 hv45 hv56 sp1 sp2 sp3 sp4 sp5 (by norm_num; omega)
      · exfalso; exact no_pte6_with_gap no_pte6_7200_ok u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
          hu12 hu23 hu34 hu45 hu56 hv12 hv23 hv34 hv45 hv56 sp1 sp2 sp3 sp4 sp5 (by norm_num; omega)
      · exfalso; exact no_pte6_with_gap no_pte6_10800_ok u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6
          hu12 hu23 hu34 hu45 hu56 hv12 hv23 hv34 hv45 hv56 sp1 sp2 sp3 sp4 sp5 (by norm_num; omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_pos (by omega)]
    exact hpos a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hp1 hp2 hp3 hp4 hp5 hlt
  · rw [abs_sub_comm, abs_of_pos (by omega)]
    exact hpos b1 b2 b3 b4 b5 b6 a1 a2 a3 a4 a5 a6 hp1.symm hp2.symm hp3.symm hp4.symm hp5.symm hgt

/-- **SHARPNESS WITNESS (`L = 16`, UNIQUE MINIMAL PTE-6 PAIR)**:
    `u = {0, 3, 5, 11, 13, 16}` vs `v = {1, 1, 8, 8, 15, 15}` achieves `Δe₆ = 14400`, `Δp₆ = -86400`. -/
theorem pte6_minimal_witness :
    p1_6 0 3 5 11 13 16 = p1_6 1 1 8 8 15 15 ∧
    p2_6 0 3 5 11 13 16 = p2_6 1 1 8 8 15 15 ∧
    p3_6 0 3 5 11 13 16 = p3_6 1 1 8 8 15 15 ∧
    p4_6 0 3 5 11 13 16 = p4_6 1 1 8 8 15 15 ∧
    p5_6 0 3 5 11 13 16 = p5_6 1 1 8 8 15 15 ∧
    e6_6 1 1 8 8 15 15 - e6_6 0 3 5 11 13 16 = 14400 ∧
    p6_6 1 1 8 8 15 15 - p6_6 0 3 5 11 13 16 = -86400 := by
  unfold p1_6 p2_6 p3_6 p4_6 p5_6 p6_6 e6_6; norm_num

end SSRV5
