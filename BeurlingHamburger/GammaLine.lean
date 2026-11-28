/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib

/-!
# Beurling–Hamburger project, step L0a (block D): `Γ` on the line `Re w = 1`

By the reflection formula `Γ(z) Γ(1 - z) = π / sin (π z)` the size of `Γ` on the line `Re w = 1`
is known exactly:

  `|Γ(1 + iy)|² = π y / sinh (π y)`.

No Stirling formula is needed.  For the contour shift we only use the crude consequence
`(1 + y²) |Γ(1 + iy)| ≤ 22`.
-/

@[expose] public section

namespace BeurlingHamburger

open Complex

/-- `|Γ(1 + iy)|² = π y / sinh (π y)`. -/
theorem norm_Gamma_one_add_I_sq (y : ℝ) (hy : y ≠ 0) :
    ‖Gamma (1 + y * I)‖ ^ 2 = Real.pi * y / Real.sinh (Real.pi * y) := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
  have h1 : Gamma (1 + y * I) = y * I * Gamma (y * I) := by
    rw [add_comm, Gamma_add_one _ hyI]
  have h2 : (starRingEnd ℂ) (Gamma (1 + y * I)) = Gamma (1 - y * I) := by
    rw [← Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have h3 := Gamma_mul_Gamma_one_sub ((y : ℂ) * I)
  have h4 : sin ((Real.pi : ℂ) * (y * I)) = sinh (Real.pi * y) * I := by
    rw [← mul_assoc, sin_mul_I]
  have hs : sinh ((Real.pi : ℂ) * y) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sinh]
    exact ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy))
  have key : ((‖Gamma (1 + y * I)‖ ^ 2 : ℝ) : ℂ)
      = ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', h2]
    nth_rewrite 1 [h1]
    rw [mul_assoc, h3, h4]
    field_simp
  exact_mod_cast key

/-- `sinh u ≥ (u + u⁵/120) / 2` for `u ≥ 0`. -/
theorem sinh_lower {u : ℝ} (hu : 0 ≤ u) : (u + u ^ 5 / 120) / 2 ≤ Real.sinh u := by
  have h1 := Real.sum_le_exp_of_nonneg hu 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have h3 : 0 ≤ u ^ 2 := by positivity
  have h4 : 0 ≤ u ^ 3 := by positivity
  have h5 : 0 ≤ u ^ 4 := by positivity
  rw [Real.sinh_eq]
  norm_num at h1
  linarith

/-- **Block D.** `(1 + y²) |Γ(1 + iy)| ≤ 22`: quadratic decay of `Γ` on the line `Re w = 1`. -/
theorem norm_Gamma_one_add_I_le (y : ℝ) : (1 + y ^ 2) * ‖Gamma (1 + y * I)‖ ≤ 22 := by
  -- positive `y`
  have hpos : ∀ y : ℝ, 0 < y → (1 + y ^ 2) * ‖Gamma (1 + y * I)‖ ≤ 22 := by
    intro y hy
    set u : ℝ := Real.pi * y with hu
    have hu0 : 0 < u := mul_pos Real.pi_pos hy
    have hu3 : 3 * y ≤ u := by
      have := Real.pi_gt_three
      nlinarith
    have hu4 : (3 * y) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu3 4
    have hsinh := sinh_lower hu0.le
    have hsinh0 : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
    have hsq := norm_Gamma_one_add_I_sq y hy.ne'
    rw [← hu] at hsq
    have hy4 : 2 * y ^ 2 ≤ 1 + y ^ 4 := by nlinarith [sq_nonneg (y ^ 2 - 1)]
    have hfac : (1 + y ^ 2) ^ 2 ≤ 242 * (1 + u ^ 4 / 120) := by nlinarith
    have hmain : ((1 + y ^ 2) * ‖Gamma (1 + y * I)‖) ^ 2 ≤ 22 ^ 2 := by
      rw [mul_pow, hsq, ← mul_div_assoc, div_le_iff₀ hsinh0]
      calc (1 + y ^ 2) ^ 2 * u ≤ 242 * (1 + u ^ 4 / 120) * u :=
            mul_le_mul_of_nonneg_right hfac hu0.le
        _ = 484 * ((u + u ^ 5 / 120) / 2) := by ring
        _ ≤ 484 * Real.sinh u := by linarith
        _ = 22 ^ 2 * Real.sinh u := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hmain
  rcases lt_trichotomy y 0 with hy | hy | hy
  · -- negative `y`: conjugation symmetry
    have h := hpos (-y) (neg_pos.mpr hy)
    have hconj : Gamma (1 + ((-y : ℝ) : ℂ) * I) = (starRingEnd ℂ) (Gamma (1 + y * I)) := by
      rw [← Gamma_conj]
      congr 1
      simp
    rw [hconj, Complex.norm_conj] at h
    simpa using h
  · subst hy
    simp
  · exact hpos y hy

end BeurlingHamburger
