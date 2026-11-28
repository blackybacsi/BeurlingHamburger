/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.MellinPsi
public import BeurlingHamburger.GammaLine

/-!
# Beurling–Hamburger project, step L0a (block C): Mellin inversion on the line `Re w = 1`

Write `M w = ∫_0^∞ ψ(t) t^{w-1} dt`.  On the line `Re w = 1` (that is `Re s = 2`, `s = 2w`)

  `M (1 + iy) = π^{-(1+iy)} Γ(1+iy) ζ_N(2+2iy)`,   `(1 + y²) |M (1 + iy)| ≤ 22 ζ_N(2)`,

so `M` is integrable along the line and the Mellin inversion theorem gives, for `x > 0`,

  `ψ x = (1 / 2π) ∫ x^{-(1+iy)} M (1 + iy) dy`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Complex

variable {ι : Type*}

/-- On the line `Re s = 2` the terms of `ζ_N` have absolute value `n_A⁻²`. -/
theorem norm_term_zetaN (p : ι → ℝ) (hpos : ∀ A, 0 < val p A) {s : ℂ} (hs : s.re = 2)
    (A : ι →₀ ℕ) : ‖(1 : ℂ) / ((val p A : ℝ) : ℂ) ^ s‖ = ((val p A) ^ 2)⁻¹ := by
  rw [norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (hpos A), hs, one_div]
  norm_cast

theorem summable_line (p : ι → ℝ) (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹)
    {s : ℂ} (hs : s.re = 2) : Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ s.re := by
  refine hconv.congr fun A => ?_
  rw [hs, one_div]
  norm_cast

/-- `|ζ_N(s)| ≤ ζ_N(2)` on the line `Re s = 2`. -/
theorem norm_zetaN_le (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {s : ℂ} (hs : s.re = 2) :
    ‖zetaN p s‖ ≤ ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by
  have hn : Summable fun A : ι →₀ ℕ => ‖(1 : ℂ) / ((val p A : ℝ) : ℂ) ^ s‖ :=
    hconv.congr fun A => (norm_term_zetaN p hpos hs A).symm
  refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq ?_)
  exact tsum_congr fun A => norm_term_zetaN p hpos hs A

theorem two_w_re (y : ℝ) : (2 * (1 + (y : ℂ) * I)).re = 2 := by simp

/-- `M (1 + iy) = π^{-(1+iy)} Γ(1+iy) ζ_N(2+2iy)`. -/
theorem mellin_psi_line (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (y : ℝ) :
    mellin (psi p) (1 + y * I)
      = (Real.pi : ℂ) ^ (-(1 + (y : ℂ) * I)) * Gamma (1 + y * I)
        * zetaN p (2 * (1 + y * I)) := by
  have hs : (2 * (1 + (y : ℂ) * I)).re = 2 := two_w_re y
  have h := mellin_psi p hpos hconv (s := 2 * (1 + (y : ℂ) * I)) (by rw [hs]; norm_num)
    (summable_line p hconv hs)
  have h2 : 2 * (1 + (y : ℂ) * I) / 2 = 1 + y * I := by ring
  have h3 : -(2 * (1 + (y : ℂ) * I)) / 2 = -(1 + y * I) := by ring
  rw [h2, Gammaℝ_def, h2, h3] at h
  exact h

/-- **Decay on the line.** `(1 + y²) |M (1 + iy)| ≤ 22 ζ_N(2)`. -/
theorem norm_mellin_psi_line_le (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (y : ℝ) :
    (1 + y ^ 2) * ‖mellin (psi p) (1 + y * I)‖ ≤ 22 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by
  have hZ : 0 ≤ ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ :=
    tsum_nonneg fun A => by have := hpos A; positivity
  have hpi : ‖(Real.pi : ℂ) ^ (-(1 + (y : ℂ) * I))‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have : (-(1 + (y : ℂ) * I)).re = -1 := by simp
    rw [this, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hG := norm_Gamma_one_add_I_le y
  have hz := norm_zetaN_le p hpos hconv (two_w_re y)
  have hG0 : 0 ≤ (1 + y ^ 2) * ‖Gamma (1 + y * I)‖ := by positivity
  rw [mellin_psi_line p hpos hconv y, norm_mul, norm_mul]
  calc (1 + y ^ 2) * (‖(Real.pi : ℂ) ^ (-(1 + (y : ℂ) * I))‖ * ‖Gamma (1 + y * I)‖
          * ‖zetaN p (2 * (1 + y * I))‖)
      = ‖(Real.pi : ℂ) ^ (-(1 + (y : ℂ) * I))‖ * ((1 + y ^ 2) * ‖Gamma (1 + y * I)‖)
          * ‖zetaN p (2 * (1 + y * I))‖ := by ring
    _ ≤ 1 * 22 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by gcongr
    _ = 22 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by ring

/-- `y ↦ M (1 + iy)` is continuous. -/
theorem continuous_mellin_psi_line (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) :
    Continuous fun y : ℝ => mellin (psi p) (1 + y * I) := by
  have hw : Continuous fun y : ℝ => (1 : ℂ) + y * I := by fun_prop
  have h1 : Continuous fun y : ℝ => (Real.pi : ℂ) ^ (-(1 + (y : ℂ) * I)) :=
    Continuous.const_cpow hw.neg (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : Continuous fun y : ℝ => Gamma (1 + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    refine (differentiableAt_Gamma _ fun m => ?_).continuousAt.comp hw.continuousAt
    intro h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h3 : Continuous fun y : ℝ => zetaN p (2 * (1 + y * I)) := by
    unfold zetaN
    refine continuous_tsum (u := fun A => ((val p A) ^ 2)⁻¹) (fun A => ?_) hconv
      (fun A y => (norm_term_zetaN p hpos (two_w_re y) A).le)
    have hne : ((val p A : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hpos A).ne'
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hne)) fun y => ?_
    exact (cpow_ne_zero_iff.mpr (Or.inl hne))
  have h := (h1.mul h2).mul h3
  refine h.congr fun y => ?_
  exact (mellin_psi_line p hpos hconv y).symm

/-- `M` is integrable along the line `Re w = 1`. -/
theorem verticalIntegrable_mellin_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) :
    VerticalIntegrable (mellin (psi p)) 1 := by
  unfold VerticalIntegrable
  simp only [ofReal_one]
  refine Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (22 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹))
    (continuous_mellin_psi_line p hpos hconv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h := norm_mellin_psi_line_le p hpos hconv y
  have hy : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  linarith

/-- **Block C: Mellin inversion.** For `x > 0`,
`ψ x = (1 / 2π) ∫ x^{-(1+iy)} M (1 + iy) dy`. -/
theorem mellinInv_mellin_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    mellinInv 1 (mellin (psi p)) x = psi p x := by
  have h2 : ((2 : ℂ)).re = 2 := by simp
  have hf : MellinConvergent (psi p) ((1 : ℝ) : ℂ) := by
    have h := mellinConvergent_psi p hpos hconv (s := 2) (by simp) (summable_line p hconv h2)
    have h1 : (2 : ℂ) / 2 = ((1 : ℝ) : ℂ) := by norm_num
    rwa [h1] at h
  exact mellinInv_mellin_eq 1 (psi p) hx hf (verticalIntegrable_mellin_psi p hpos hconv)
    ((continuousOn_psi p hpos hconv).continuousAt (Ioi_mem_nhds hx))

/-- The inversion formula written out. -/
theorem psi_eq_integral (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    psi p x = ((1 / (2 * Real.pi) : ℝ) : ℂ)
      * ∫ y : ℝ, (x : ℂ) ^ (-(1 + (y : ℂ) * I)) * mellin (psi p) (1 + y * I) := by
  rw [← mellinInv_mellin_psi p hpos hconv hx, mellinInv]
  simp only [ofReal_one, smul_eq_mul, real_smul]

end BeurlingHamburger
