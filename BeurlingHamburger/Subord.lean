/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib

/-!
# Beurling–Hamburger project, Ryavec's route (block R1): the subordination integral

For `t, n > 0`,

  `∫_0^∞ 2 t exp (-π t² y² - π n² / y²) dy = exp (-2 π n t)`.

This turns the Gaussians `exp (-π n² x)` of the theta relation into the exponentials
`exp (-2 π n t)`, whose frequencies are linear in `n`.

Proof: the substitution `y = a e^v` with `a² = n / t` gives
`2 b e^{-2π b²} ∫_ℝ e^v exp (-4π b² sinh² v) dv` with `b² = n t`; by symmetry `e^v` may be replaced
by `cosh v`, and `w = sinh v` reduces the integral to a Gaussian.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Real Filter

/-- `∫_ℝ cosh v · exp (-λ sinh² v) dv = √(π/λ)`, by the substitution `w = sinh v`. -/
theorem integral_cosh_gauss {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun v : ℝ => cosh v * exp (-lam * sinh v ^ 2)) ∧
      ∫ v : ℝ, cosh v * exp (-lam * sinh v ^ 2) = √(π / lam) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt sinh (cosh x) univ x :=
    fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt
  have hinj : InjOn sinh (univ : Set ℝ) := sinh_injective.injOn
  have himg : sinh '' (univ : Set ℝ) = univ := image_univ_of_surjective sinh_surjective
  have habs : ∀ x : ℝ, |cosh x| = cosh x := fun x => abs_of_pos (cosh_pos x)
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj
      (fun w => exp (-lam * w ^ 2))).mp
      (by rw [himg]; exact (integrable_exp_neg_mul_sq hl).integrableOn)
    simpa only [habs, smul_eq_mul, integrableOn_univ] using h
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj
      (fun w => exp (-lam * w ^ 2))
    rw [himg] at h
    simp only [habs, smul_eq_mul, Measure.restrict_univ] at h
    rw [← h, integral_gaussian]

/-- `∫_ℝ e^v · exp (-λ sinh² v) dv = √(π/λ)`: the odd part `sinh v` integrates to `0`. -/
theorem integral_exp_gauss {lam : ℝ} (hl : 0 < lam) :
    ∫ v : ℝ, exp v * exp (-lam * sinh v ^ 2) = √(π / lam) := by
  obtain ⟨hc, hci⟩ := integral_cosh_gauss hl
  have hs : Integrable (fun v : ℝ => sinh v * exp (-lam * sinh v ^ 2)) := by
    refine hc.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [Real.norm_eq_abs, abs_le, sinh_eq, cosh_eq]
    constructor <;> linarith [exp_pos v, exp_pos (-v)]
  have h0 : ∫ v : ℝ, sinh v * exp (-lam * sinh v ^ 2) = 0 := by
    have h := integral_neg_eq_self (fun v : ℝ => sinh v * exp (-lam * sinh v ^ 2)) volume
    simp only [sinh_neg, neg_mul, neg_sq, integral_neg] at h
    simp only [neg_mul]
    linarith
  have hsum : ∀ v : ℝ, exp v * exp (-lam * sinh v ^ 2)
      = cosh v * exp (-lam * sinh v ^ 2) + sinh v * exp (-lam * sinh v ^ 2) := by
    intro v
    rw [← add_mul, cosh_add_sinh]
  simp only [hsum]
  rw [integral_add hc hs, hci, h0, add_zero]

/-- **The subordination integral.** -/
theorem integral_subord {t n : ℝ} (ht : 0 < t) (hn : 0 < n) :
    ∫ y in Ioi (0 : ℝ), 2 * t * exp (-(π * t ^ 2 * y ^ 2) - π * n ^ 2 / y ^ 2)
      = exp (-(2 * π * n * t)) := by
  set a : ℝ := √(n / t) with ha
  have ha0 : 0 < a := sqrt_pos.mpr (div_pos hn ht)
  have ha2 : a ^ 2 = n / t := sq_sqrt (div_pos hn ht).le
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun v : ℝ => a * exp v) (a * exp x) univ x :=
    fun x _ => ((Real.hasDerivAt_exp x).const_mul a).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => a * exp v) (univ : Set ℝ) := by
    intro x _ y _ hxy
    exact exp_injective (mul_left_cancel₀ ha0.ne' hxy)
  have himg : (fun v : ℝ => a * exp v) '' (univ : Set ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨v, -, rfl⟩
      exact mul_pos ha0 (exp_pos v)
    · intro hy
      refine ⟨log (y / a), mem_univ _, ?_⟩
      change a * exp (log (y / a)) = y
      rw [exp_log (div_pos hy ha0)]
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj
    (fun y => 2 * t * exp (-(π * t ^ 2 * y ^ 2) - π * n ^ 2 / y ^ 2))
  rw [himg] at h
  rw [h, Measure.restrict_univ]
  have hnt : 0 < n * t := mul_pos hn ht
  -- the integrand after the substitution
  have hpt : ∀ v : ℝ, |a * exp v| • (2 * t * exp (-(π * t ^ 2 * (a * exp v) ^ 2)
      - π * n ^ 2 / (a * exp v) ^ 2))
      = 2 * (t * a) * exp (-(2 * π * n * t))
        * (exp v * exp (-(4 * π * (n * t)) * sinh v ^ 2)) := by
    intro v
    have hE : 0 < exp v := exp_pos v
    have hexp : -(π * t ^ 2 * (a * exp v) ^ 2) - π * n ^ 2 / (a * exp v) ^ 2
        = -(2 * π * n * t) + -(4 * π * (n * t)) * sinh v ^ 2 := by
      rw [mul_pow, ha2, sinh_eq, exp_neg]
      field_simp
      ring
    rw [hexp, exp_add, abs_of_pos (mul_pos ha0 hE), smul_eq_mul]
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_exp_gauss (by positivity)]
  -- `2 t a · √(π / (4 π n t)) = 1`, because `(t a)² = n t`
  have hta : (t * a) ^ 2 = n * t := by
    rw [mul_pow, ha2]
    field_simp
  have hsq : √(π / (4 * π * (n * t))) = (2 * (t * a))⁻¹ := by
    rw [show π / (4 * π * (n * t)) = ((2 * (t * a))⁻¹) ^ 2 by
      rw [inv_pow, mul_pow, hta]; field_simp; ring]
    exact sqrt_sq (by positivity)
  rw [hsq]
  have : 2 * (t * a) ≠ 0 := by positivity
  field_simp

/-- The integrand of the subordination integral is integrable. -/
theorem integrableOn_subord {t n : ℝ} (ht : 0 < t) (hn : 0 < n) :
    IntegrableOn (fun y : ℝ => 2 * t * exp (-(π * t ^ 2 * y ^ 2) - π * n ^ 2 / y ^ 2)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_subord ht hn]; exact (exp_pos _).ne')

end BeurlingHamburger
