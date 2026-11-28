/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Subord
public import BeurlingHamburger.Theta

/-!
# Beurling–Hamburger project, Ryavec's route (block R2): equation (1) for real `t`

From the theta relation `θ(1/x) = √x θ(x)` (`ThetaRel`), multiplied by `2 t exp (-π t² y²)` at
`x = y²` and integrated over `y ∈ (0, ∞)`, we get for every real `t > 0`

  `c + 2 ∑_A exp (-2π n_A t) = c / (π t) + (2/π) ∑_A t / (t² + n_A²)`.

The left side comes from the subordination integral (block R1), the right side from
`∫_0^∞ y exp (-b y²) dy = 1 / (2b)`.  This is equation (1) of C. Ryavec, Illinois J. Math. 17
(1973), 608–618 (twice it), for real `t`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Filter

variable {ι : Type*}

/-- `e^{-u} ≤ 2 / u²` for `u > 0`. -/
theorem exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 2 / u ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hu.le
  have h2 : u ^ 2 / 2 ≤ Real.exp u := by nlinarith
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (by positivity) h2

/-- `∑_A exp (-2π n_A δ) < ∞` for `δ > 0`. -/
theorem summable_exp_lin (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun A : ι →₀ ℕ => Real.exp (-(2 * Real.pi * val p A * δ)) := by
  refine Summable.of_nonneg_of_le (fun A => (Real.exp_pos _).le) (fun A => ?_)
    (hconv.mul_left (2 / (2 * Real.pi * δ) ^ 2))
  have hn := hpos A
  have h := exp_neg_le_two_div_sq (u := 2 * Real.pi * val p A * δ) (by positivity)
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `∑_A t / (t² + n_A²) < ∞`. -/
theorem summable_cauchy (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {t : ℝ} (ht : 0 < t) :
    Summable fun A : ι →₀ ℕ => t / (t ^ 2 + (val p A) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun A => by positivity) (fun A => ?_) (hconv.mul_left t)
  have hn := hpos A
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) ht.le

/-- `∫_0^∞ y exp (-b y²) dy = 1 / (2b)`. -/
theorem integral_mul_gauss {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-b * y ^ 2) = (2 * b)⁻¹ := by
  have h := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
  have hc : ∀ y : ℝ, (y : ℂ) * Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2)
      = ((y * Real.exp (-b * y ^ 2) : ℝ) : ℂ) := by
    intro y
    push_cast
    ring_nf
  simp only [hc] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Equation (1) for real `t`** (the sums are real, the constant `c` is complex). -/
theorem eq1_real {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {t : ℝ} (ht : 0 < t) :
    c + 2 * ((∑' A : ι →₀ ℕ, Real.exp (-(2 * Real.pi * val p A * t)) : ℝ) : ℂ)
      = c / (Real.pi * t)
        + 2 / Real.pi * ((∑' A : ι →₀ ℕ, t / (t ^ 2 + (val p A) ^ 2) : ℝ) : ℂ) := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  have hcount : Countable (ι →₀ ℕ) := countable_of_summable p hpos hconv
  have hpi := Real.pi_pos
  -- the four kernels
  set K0 : ℝ → ℝ := fun y => 2 * t * Real.exp (-(Real.pi * t ^ 2) * y ^ 2) with hK0
  set K1 : ℝ → ℝ := fun y => 2 * t * (y * Real.exp (-(Real.pi * t ^ 2) * y ^ 2)) with hK1
  set F : (ι →₀ ℕ) → ℝ → ℝ := fun A y =>
    2 * t * Real.exp (-(Real.pi * t ^ 2 * y ^ 2) - Real.pi * (val p A) ^ 2 / y ^ 2) with hF
  set G : (ι →₀ ℕ) → ℝ → ℝ := fun A y =>
    2 * t * (y * Real.exp (-(Real.pi * (t ^ 2 + (val p A) ^ 2)) * y ^ 2)) with hG
  -- their integrals over `(0, ∞)`
  have iK0 : ∫ y in Ioi (0 : ℝ), K0 y = 1 := by
    simp only [hK0]
    rw [integral_const_mul, integral_gaussian_Ioi]
    have : Real.pi / (Real.pi * t ^ 2) = (t⁻¹) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
  have iK1 : ∫ y in Ioi (0 : ℝ), K1 y = 1 / (Real.pi * t) := by
    simp only [hK1]
    rw [integral_const_mul, integral_mul_gauss (by positivity)]
    field_simp
  have iF : ∀ A, ∫ y in Ioi (0 : ℝ), F A y = Real.exp (-(2 * Real.pi * val p A * t)) :=
    fun A => integral_subord ht (hpos A)
  have iG : ∀ A, ∫ y in Ioi (0 : ℝ), G A y = (1 / Real.pi) * (t / (t ^ 2 + (val p A) ^ 2)) := by
    intro A
    simp only [hG]
    rw [integral_const_mul, integral_mul_gauss (by positivity)]
    have := hpos A
    field_simp
  -- integrability
  have nK0 : IntegrableOn K0 (Ioi 0) := Integrable.of_integral_ne_zero (by rw [iK0]; norm_num)
  have nK1 : IntegrableOn K1 (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [iK1]; positivity)
  have nF : ∀ A, IntegrableOn (F A) (Ioi 0) := fun A => integrableOn_subord ht (hpos A)
  have nG : ∀ A, IntegrableOn (G A) (Ioi 0) := fun A =>
    Integrable.of_integral_ne_zero (by rw [iG]; have := hpos A; positivity)
  have F0 : ∀ A y, 0 ≤ F A y := fun A y => by simp only [hF]; positivity
  -- the two sums, integrated termwise
  have sF := summable_exp_lin p hpos hconv ht
  have sG : Summable fun A : ι →₀ ℕ => (1 / Real.pi) * (t / (t ^ 2 + (val p A) ^ 2)) :=
    (summable_cauchy p hpos hconv ht).mul_left _
  have hsumF : HasSum (fun A => ∫ y in Ioi (0 : ℝ), ((F A y : ℝ) : ℂ))
      (∫ y in Ioi (0 : ℝ), ∑' A, ((F A y : ℝ) : ℂ)) := by
    refine hasSum_integral_of_summable_integral_norm (fun A => (nF A).ofReal) ?_
    have : ∀ A, ∫ y in Ioi (0 : ℝ), ‖((F A y : ℝ) : ℂ)‖
        = Real.exp (-(2 * Real.pi * val p A * t)) := by
      intro A
      rw [← iF A]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (F0 A y)]
    simp only [this]
    exact sF
  have hsumG : HasSum (fun A => ∫ y in Ioi (0 : ℝ), ((G A y : ℝ) : ℂ))
      (∫ y in Ioi (0 : ℝ), ∑' A, ((G A y : ℝ) : ℂ)) := by
    refine hasSum_integral_of_summable_integral_norm (fun A => (nG A).ofReal) ?_
    have : ∀ A, ∫ y in Ioi (0 : ℝ), ‖((G A y : ℝ) : ℂ)‖
        = (1 / Real.pi) * (t / (t ^ 2 + (val p A) ^ 2)) := by
      intro A
      rw [← iG A]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg]
      have hy0 : (0 : ℝ) < y := hy
      simp only [hG]
      positivity
    simp only [this]
    exact sG
  have vF : ∫ y in Ioi (0 : ℝ), ∑' A, ((F A y : ℝ) : ℂ)
      = ((∑' A : ι →₀ ℕ, Real.exp (-(2 * Real.pi * val p A * t)) : ℝ) : ℂ) := by
    rw [← hsumF.tsum_eq, Complex.ofReal_tsum]
    exact tsum_congr fun A => by rw [integral_complex_ofReal, iF A]
  have vG : ∫ y in Ioi (0 : ℝ), ∑' A, ((G A y : ℝ) : ℂ)
      = ((∑' A : ι →₀ ℕ, (1 / Real.pi) * (t / (t ^ 2 + (val p A) ^ 2)) : ℝ) : ℂ) := by
    rw [← hsumG.tsum_eq, Complex.ofReal_tsum]
    exact tsum_congr fun A => by rw [integral_complex_ofReal, iG A]
  have nSF : IntegrableOn (fun y => ∑' A, ((F A y : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [vF, Complex.ofReal_ne_zero]
    exact (sF.tsum_pos (fun A => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'
  have nSG : IntegrableOn (fun y => ∑' A, ((G A y : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [vG, Complex.ofReal_ne_zero]
    exact (sG.tsum_pos (fun A => by have := hpos A; positivity) 0
      (by have := hpos 0; positivity)).ne'
  -- the theta relation at `x = y²`, multiplied by `K0 y`
  have hpt : ∀ y ∈ Ioi (0 : ℝ), c * ((K0 y : ℝ) : ℂ) + 2 * ∑' A, ((F A y : ℝ) : ℂ)
      = c * ((K1 y : ℝ) : ℂ) + 2 * ∑' A, ((G A y : ℝ) : ℂ) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have hθ := h (y ^ 2) (by positivity)
    rw [Real.sqrt_sq hy0.le] at hθ
    simp only [theta] at hθ
    have e1 : ∑' A, ((F A y : ℝ) : ℂ)
        = ((K0 y : ℝ) : ℂ) * ∑' A : ι →₀ ℕ, gauss (1 / y ^ 2) (val p A) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun A => ?_
      rw [gauss_eq_ofReal, ← Complex.ofReal_mul]
      congr 1
      simp only [hF, hK0]
      rw [show -(Real.pi * t ^ 2 * y ^ 2) - Real.pi * val p A ^ 2 / y ^ 2
          = -(Real.pi * t ^ 2) * y ^ 2 + -(Real.pi * (1 / y ^ 2) * val p A ^ 2) by ring,
        Real.exp_add]
      ring
    have e2 : ∑' A, ((G A y : ℝ) : ℂ)
        = ((K0 y : ℝ) : ℂ) * (y : ℂ) * ∑' A : ι →₀ ℕ, gauss (y ^ 2) (val p A) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun A => ?_
      rw [gauss_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      simp only [hG, hK0]
      rw [show -(Real.pi * (t ^ 2 + val p A ^ 2)) * y ^ 2
          = -(Real.pi * t ^ 2) * y ^ 2 + -(Real.pi * y ^ 2 * val p A ^ 2) by ring, Real.exp_add]
      ring
    have e3 : ((K1 y : ℝ) : ℂ) = ((K0 y : ℝ) : ℂ) * (y : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [hK0, hK1]
      ring
    rw [e1, e2, e3]
    linear_combination ((K0 y : ℝ) : ℂ) * hθ
  -- integrate both sides
  have hint := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  have i1 : IntegrableOn (fun y : ℝ => c * ((K0 y : ℝ) : ℂ)) (Ioi 0) := nK0.ofReal.const_mul c
  have i2 : IntegrableOn (fun y : ℝ => (2 : ℂ) * ∑' A, ((F A y : ℝ) : ℂ)) (Ioi 0) :=
    nSF.const_mul 2
  have i3 : IntegrableOn (fun y : ℝ => c * ((K1 y : ℝ) : ℂ)) (Ioi 0) := nK1.ofReal.const_mul c
  have i4 : IntegrableOn (fun y : ℝ => (2 : ℂ) * ∑' A, ((G A y : ℝ) : ℂ)) (Ioi 0) :=
    nSG.const_mul 2
  have hL : ∫ y in Ioi (0 : ℝ), (c * ((K0 y : ℝ) : ℂ) + 2 * ∑' A, ((F A y : ℝ) : ℂ))
      = c + 2 * ((∑' A : ι →₀ ℕ, Real.exp (-(2 * Real.pi * val p A * t)) : ℝ) : ℂ) := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_complex_ofReal,
      iK0, vF, Complex.ofReal_one, mul_one]
  have hR : ∫ y in Ioi (0 : ℝ), (c * ((K1 y : ℝ) : ℂ) + 2 * ∑' A, ((G A y : ℝ) : ℂ))
      = c * ((1 / (Real.pi * t) : ℝ) : ℂ) + 2 * ((∑' A : ι →₀ ℕ,
        (1 / Real.pi) * (t / (t ^ 2 + (val p A) ^ 2)) : ℝ) : ℂ) := by
    rw [integral_add i3 i4, integral_const_mul, integral_const_mul, integral_complex_ofReal,
      iK1, vG]
  rw [hL, hR, tsum_mul_left] at hint
  rw [hint]
  have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp

end BeurlingHamburger
