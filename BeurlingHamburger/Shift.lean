/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.FE
public import BeurlingHamburger.Poles

/-!
# Beurling–Hamburger project, step L0a (block F, part 2): the contour shift

Fix `x > 0` and put `K w = x^{-w} H w`.  The integrand of the Mellin inversion formula is
`x^{-w} M w = K w / (w (2w - 1))`; it has simple poles at `w = 0` and `w = 1/2`.  The function

  `R w = (K w - K (1/2)) / (w - 1/2) - (K w - K 0) / w`

is analytic for `Re w > -1`, and `R w = K w / (w (2w - 1)) - K (1/2) / (w - 1/2) + K 0 / w`.
Cauchy's theorem for `R` on the rectangle `[-1/2, 1] × [-T, T]`, with `T → ∞`, gives

  `ψ x = x^{-1/2} ψ (1/x) + (E 1 / 2) (x^{-1/2} - 1)`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Complex Filter Topology
open scoped Interval

variable {ι : Type*}

/-- `K w = x^{-w} H w`. -/
noncomputable def Kfun (E : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ := (x : ℂ) ^ (-w) * Hfun E w

/-- `R w = (K w - K (1/2)) / (w - 1/2) - (K w - K 0) / w`, with the removable singularities
filled in. -/
noncomputable def Rfun (E : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  dslope (Kfun E x) (1 / 2) w - dslope (Kfun E x) 0 w

/-- The integrand of the inversion formula on the line `Re w = 1`. -/
noncomputable def Gline (p : ι → ℝ) (x : ℝ) (y : ℝ) : ℂ :=
  (x : ℂ) ^ (-(1 + (y : ℂ) * I)) * mellin (psi p) (1 + y * I)

theorem isOpen_halfPlane : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re

theorem differentiableOn_Kfun {E : ℂ → ℂ} (hE : Differentiable ℂ E) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (Kfun E x) {w : ℂ | -1 < w.re} := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1 : Differentiable ℂ fun w : ℂ => (x : ℂ) ^ (-w) := fun w =>
    differentiableAt_id.neg.const_cpow (Or.inl hx0)
  exact h1.differentiableOn.mul (differentiableOn_Hfun hE)

theorem differentiableOn_Rfun {E : ℂ → ℂ} (hE : Differentiable ℂ E) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (Rfun E x) {w : ℂ | -1 < w.re} := by
  have hK := differentiableOn_Kfun hE hx
  have m1 : {w : ℂ | -1 < w.re} ∈ 𝓝 (1 / 2 : ℂ) :=
    isOpen_halfPlane.mem_nhds (by change (-1 : ℝ) < _; norm_num)
  have m0 : {w : ℂ | -1 < w.re} ∈ 𝓝 (0 : ℂ) :=
    isOpen_halfPlane.mem_nhds (by change (-1 : ℝ) < _; norm_num)
  exact ((differentiableOn_dslope m1).mpr hK).sub ((differentiableOn_dslope m0).mpr hK)

/-- Away from the two poles, `R w = K w / (w (2w - 1)) - K (1/2) / (w - 1/2) + K 0 / w`. -/
theorem Rfun_eq (E : ℂ → ℂ) (x : ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    Rfun E x w = Kfun E x w / (w * (2 * w - 1)) - Kfun E x (1 / 2) * (w - 1 / 2)⁻¹
      + Kfun E x 0 * w⁻¹ := by
  have h1 : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hw1
  have h2 : 2 * w - 1 ≠ 0 := by
    intro h
    apply h1
    linear_combination (1 / 2 : ℂ) * h
  rw [Rfun, dslope_of_ne _ hw1, dslope_of_ne _ hw0, slope_def_field, slope_def_field, sub_zero]
  field_simp
  ring

section bounds

variable {p : ι → ℝ} {E : ℂ → ℂ}

/-- `|K w| ≤ (x^{1/2} + x^{-1}) · 44 ζ_N(2)` in the strip `-1/2 ≤ Re w ≤ 1`. -/
theorem norm_Kfun_le (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) {w : ℂ}
    (hw0 : -1 / 2 ≤ w.re) (hw1 : w.re ≤ 1) :
    ‖Kfun E x w‖ ≤ (x ^ (1 / 2 : ℝ) + x⁻¹) * (44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹) := by
  have hH := norm_Hfun_le h hpos hconv hw0 hw1
  have hx1 : ‖(x : ℂ) ^ (-w)‖ ≤ x ^ (1 / 2 : ℝ) + x⁻¹ := by
    rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]
    have p1 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have p2 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
    rcases le_total 1 x with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show -w.re ≤ (1 / 2 : ℝ) by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hx h1 (show (-1 : ℝ) ≤ -w.re by linarith)
      rw [Real.rpow_neg_one] at this
      linarith
  rw [Kfun, norm_mul]
  gcongr

/-- `|R w| ≤ 3 B / |Im w|` in the strip, for `|Im w| ≥ 1`. -/
theorem norm_Rfun_le (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) {w : ℂ}
    (hw0 : -1 / 2 ≤ w.re) (hw1 : w.re ≤ 1) (hT : 1 ≤ |w.im|) :
    ‖Rfun E x w‖ ≤
      3 * ((x ^ (1 / 2 : ℝ) + x⁻¹) * (44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹)) / |w.im| := by
  set B : ℝ := (x ^ (1 / 2 : ℝ) + x⁻¹) * (44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹) with hB
  set t : ℝ := |w.im| with ht
  have ht0 : 0 < t := by linarith
  have him : w.im ≠ 0 := by
    intro h0
    rw [ht, h0, abs_zero] at hT
    linarith
  have hne0 : w ≠ 0 := fun h0 => him (by rw [h0]; rfl)
  have hne1 : w ≠ 1 / 2 := fun h0 => him (by rw [h0]; simp)
  have kw := norm_Kfun_le h hpos hconv hx hw0 hw1
  have k1 := norm_Kfun_le h hpos hconv hx (w := 1 / 2) (by simp; norm_num) (by simp; norm_num)
  have k0 := norm_Kfun_le h hpos hconv hx (w := 0) (by norm_num) (by simp)
  rw [← hB] at kw k1 k0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans k0
  have n1 : t ≤ ‖w‖ := abs_im_le_norm w
  have n2 : t ≤ ‖w - 1 / 2‖ := by
    have := abs_im_le_norm (w - 1 / 2)
    simpa using this
  have n3 : t ≤ ‖2 * w - 1‖ := by
    have h3 := abs_im_le_norm (2 * w - 1)
    have e : (2 * w - 1).im = 2 * w.im := by simp
    rw [e, abs_mul, abs_two] at h3
    linarith
  rw [Rfun_eq E x hne0 hne1]
  have b1 : ‖Kfun E x w / (w * (2 * w - 1))‖ ≤ B / t := by
    rw [norm_div, norm_mul]
    have : t * 1 ≤ ‖w‖ * ‖2 * w - 1‖ := mul_le_mul n1 (hT.trans n3) zero_le_one (norm_nonneg _)
    rw [mul_one] at this
    exact div_le_div₀ hB0 kw ht0 this
  have b2 : ‖Kfun E x (1 / 2) * (w - 1 / 2)⁻¹‖ ≤ B / t := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div₀ hB0 k1 ht0 n2
  have b3 : ‖Kfun E x 0 * w⁻¹‖ ≤ B / t := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div₀ hB0 k0 ht0 n1
  calc ‖Kfun E x w / (w * (2 * w - 1)) - Kfun E x (1 / 2) * (w - 1 / 2)⁻¹ + Kfun E x 0 * w⁻¹‖
      ≤ ‖Kfun E x w / (w * (2 * w - 1))‖ + ‖Kfun E x (1 / 2) * (w - 1 / 2)⁻¹‖
          + ‖Kfun E x 0 * w⁻¹‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ B / t + B / t + B / t := by gcongr
    _ = 3 * B / t := by ring

/-- The horizontal sides of the rectangle do not contribute in the limit. -/
theorem tendsto_horizontal (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x)
    (g : ℝ → ℝ) (hg : ∀ T, |g T| = |T|) :
    Tendsto (fun T : ℝ => ∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + (g T : ℂ) * I)) atTop (𝓝 0) := by
  set B : ℝ := (x ^ (1 / 2 : ℝ) + x⁻¹) * (44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹) with hB
  have hlim : Tendsto (fun T : ℝ => 3 * B / T * |(1 : ℝ) - (-1 / 2)|) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := 3 * B)).div_atTop tendsto_id
    simpa using this.mul_const (|(1 : ℝ) - (-1 / 2)|)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  rw [uIoc_of_le (by norm_num)] at hu
  have him : ((u : ℂ) + (g T : ℂ) * I).im = g T := by simp
  have hre : ((u : ℂ) + (g T : ℂ) * I).re = u := by simp
  have hgT : |g T| = T := by rw [hg, abs_of_nonneg (by linarith)]
  have := norm_Rfun_le h hpos hconv hx (w := (u : ℂ) + (g T : ℂ) * I)
    (by rw [hre]; exact hu.1.le) (by rw [hre]; exact hu.2) (by rw [him, hgT]; exact hT)
  rwa [him, hgT] at this

end bounds

section lines

variable {p : ι → ℝ} {E : ℂ → ℂ}

theorem continuous_Gline (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    Continuous (Gline p x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  exact (Continuous.const_cpow (by fun_prop) (Or.inl hx0)).mul
    (continuous_mellin_psi_line p hpos hconv)

theorem integrable_Gline (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    Integrable (Gline p x) := by
  have hv := verticalIntegrable_mellin_psi p hpos hconv
  unfold VerticalIntegrable at hv
  simp only [ofReal_one] at hv
  refine Integrable.mono' (hv.norm.const_mul x⁻¹)
    (continuous_Gline p hpos hconv hx).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Gline, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have : (-(1 + (y : ℂ) * I)).re = -1 := by simp
  rw [this, Real.rpow_neg_one]

/-- `∫ x^{-(1+iy)} M (1+iy) dy = 2π ψ x`. -/
theorem integral_Gline (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ, Gline p x y = 2 * Real.pi * psi p x := by
  have h := psi_eq_integral p hpos hconv hx
  have hpi : (Real.pi : ℂ) ≠ 0 := pi_ne_zero'
  have e : (2 : ℂ) * Real.pi * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  unfold Gline
  rw [h, ← mul_assoc, e, one_mul]

theorem tendsto_integral_Gline (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, Gline p x y) atTop
      (𝓝 (2 * Real.pi * psi p x)) := by
  rw [← integral_Gline p hpos hconv hx]
  exact intervalIntegral_tendsto_integral (integrable_Gline p hpos hconv hx)
    tendsto_neg_atTop_atBot tendsto_id

/-- `R` on the right line `Re w = 1`. -/
theorem Rfun_right (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (x : ℝ) (y : ℝ) :
    Rfun E x (1 + y * I) = Gline p x y - Kfun E x (1 / 2) * (((1 / 2 : ℝ) : ℂ) + y * I)⁻¹
      + Kfun E x 0 * (((1 : ℝ) : ℂ) + y * I)⁻¹ := by
  have hw0 : (1 : ℂ) + y * I ≠ 0 := line_ne_zero y
  have hw2 : 2 * ((1 : ℂ) + y * I) - 1 ≠ 0 := two_line_sub_one_ne_zero y
  have hw1 : (1 : ℂ) + y * I ≠ 1 / 2 := by
    intro h0
    apply hw2
    rw [h0]
    ring
  rw [Rfun_eq E x hw0 hw1]
  have e1 : Kfun E x (1 + y * I) / ((1 + y * I) * (2 * (1 + y * I) - 1)) = Gline p x y := by
    rw [Kfun, Hfun_line h hpos hconv y, Gline, mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hw0 hw2)]
  have e2 : (1 : ℂ) + y * I - 1 / 2 = ((1 / 2 : ℝ) : ℂ) + y * I := by
    push_cast
    ring
  rw [e1, e2, ofReal_one]

/-- `R` on the left line `Re w = -1/2`. -/
theorem Rfun_left (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Rfun E x (-1 / 2 + y * I) = (x : ℂ) ^ (-(1 / 2 : ℂ)) * Gline p (1 / x) (-y)
      - Kfun E x (1 / 2) * (((-1 : ℝ) : ℂ) + y * I)⁻¹
      + Kfun E x 0 * (((-1 / 2 : ℝ) : ℂ) + y * I)⁻¹ := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = -1 / 2 + (y : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℂ, w' = 1 + ((-y : ℝ) : ℂ) * I := ⟨_, rfl⟩
  rw [← hw]
  have hwre : w.re = -1 / 2 := by simp [hw]
  have hww' : 1 / 2 - w = w' := by
    rw [hw, hw']
    push_cast
    ring
  have hw'0 : w' ≠ 0 := hw' ▸ line_ne_zero (-y)
  have hw'2 : 2 * w' - 1 ≠ 0 := hw' ▸ two_line_sub_one_ne_zero (-y)
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hwre] at this
    norm_num at this
  have hw1 : w ≠ 1 / 2 := by
    intro h0
    apply hw'0
    rw [← hww', h0, sub_self]
  have hl : Hfun E w' = w' * (2 * w' - 1) * mellin (psi p) w' := by
    rw [hw']
    exact Hfun_line h hpos hconv (-y)
  have hg : Gline p (1 / x) (-y) = (((1 / x : ℝ) : ℂ)) ^ (-w') * mellin (psi p) w' := by
    rw [Gline, hw']
  have e1 : Kfun E x w / (w * (2 * w - 1))
      = (x : ℂ) ^ (-(1 / 2 : ℂ)) * Gline p (1 / x) (-y) := by
    have hsym : Hfun E w = Hfun E w' := by
      rw [← hww']
      exact Hfun_symm h (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
    have hprod : w * (2 * w - 1) = w' * (2 * w' - 1) := by
      rw [← hww']
      ring
    have hpow : (x : ℂ) ^ (-w) = (x : ℂ) ^ (-(1 / 2 : ℂ)) * (((1 / x : ℝ) : ℂ)) ^ (-w') := by
      have a1 : -w = -(1 / 2 : ℂ) + w' := by
        rw [← hww']
        ring
      have a2 : (((1 / x : ℝ) : ℂ)) ^ (-w') = (x : ℂ) ^ w' := by
        have : ((1 / x : ℝ) : ℂ) = (x : ℂ)⁻¹ := by push_cast; ring
        rw [this, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
          cpow_neg, inv_inv]
      rw [a1, cpow_add _ _ hx0, a2]
    rw [Kfun, hsym, hprod, hpow, hl, hg, mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hw'0 hw'2), mul_assoc]
  have e2 : w - 1 / 2 = ((-1 : ℝ) : ℂ) + y * I := by
    rw [hw]
    push_cast
    ring
  have e3 : ((-1 / 2 : ℝ) : ℂ) + y * I = w := by
    rw [hw]
    push_cast
    ring
  rw [Rfun_eq E x hw0 hw1, e1, e2, e3]

/-- The limit of the integral of `R` over the right side. -/
theorem tendsto_right (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, Rfun E x (1 + y * I)) atTop
      (𝓝 (2 * Real.pi * psi p x - Kfun E x (1 / 2) * Real.pi + Kfun E x 0 * Real.pi)) := by
  have c1 := continuous_Gline p hpos hconv hx
  have c2 : Continuous fun y : ℝ => Kfun E x (1 / 2) * (((1 / 2 : ℝ) : ℂ) + y * I)⁻¹ :=
    continuous_const.mul (continuous_inv_line (by norm_num))
  have c3 : Continuous fun y : ℝ => Kfun E x 0 * (((1 : ℝ) : ℂ) + y * I)⁻¹ :=
    continuous_const.mul (continuous_inv_line (by norm_num))
  have hint : ∀ T : ℝ, ∫ y in (-T)..T, Rfun E x (1 + y * I)
      = (∫ y in (-T)..T, Gline p x y)
        - Kfun E x (1 / 2) * (∫ y in (-T)..T, (((1 / 2 : ℝ) : ℂ) + y * I)⁻¹)
        + Kfun E x 0 * ∫ y in (-T)..T, (((1 : ℝ) : ℂ) + y * I)⁻¹ := by
    intro T
    have i1 : IntervalIntegrable (fun y : ℝ => Gline p x y) volume (-T) T :=
      c1.intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun y : ℝ => Kfun E x (1 / 2) * (((1 / 2 : ℝ) : ℂ) + y * I)⁻¹) volume (-T) T :=
      c2.intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun y : ℝ => Kfun E x 0 * (((1 : ℝ) : ℂ) + y * I)⁻¹) volume (-T) T :=
      c3.intervalIntegrable _ _
    simp_rw [Rfun_right h hpos hconv x]
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hint]
  exact ((tendsto_integral_Gline p hpos hconv hx).sub
    ((tendsto_integral_inv_line_pos (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)).add
    ((tendsto_integral_inv_line_pos (by norm_num : (0 : ℝ) < 1)).const_mul _)

/-- The limit of the integral of `R` over the left side. -/
theorem tendsto_left (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, Rfun E x (-1 / 2 + y * I)) atTop
      (𝓝 ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi * psi p (1 / x))
        - Kfun E x (1 / 2) * (-(Real.pi : ℂ)) + Kfun E x 0 * (-(Real.pi : ℂ)))) := by
  have hx' : 0 < 1 / x := by positivity
  have c0 := continuous_Gline p hpos hconv hx'
  have c1 : Continuous fun y : ℝ => (x : ℂ) ^ (-(1 / 2 : ℂ)) * Gline p (1 / x) (-y) :=
    continuous_const.mul (c0.comp continuous_neg)
  have c2 : Continuous fun y : ℝ => Kfun E x (1 / 2) * (((-1 : ℝ) : ℂ) + y * I)⁻¹ :=
    continuous_const.mul (continuous_inv_line (by norm_num))
  have c3 : Continuous fun y : ℝ => Kfun E x 0 * (((-1 / 2 : ℝ) : ℂ) + y * I)⁻¹ :=
    continuous_const.mul (continuous_inv_line (by norm_num))
  have hint : ∀ T : ℝ, ∫ y in (-T)..T, Rfun E x (-1 / 2 + y * I)
      = (x : ℂ) ^ (-(1 / 2 : ℂ)) * (∫ y in (-T)..T, Gline p (1 / x) y)
        - Kfun E x (1 / 2) * (∫ y in (-T)..T, (((-1 : ℝ) : ℂ) + y * I)⁻¹)
        + Kfun E x 0 * ∫ y in (-T)..T, (((-1 / 2 : ℝ) : ℂ) + y * I)⁻¹ := by
    intro T
    have i1 : IntervalIntegrable
        (fun y : ℝ => (x : ℂ) ^ (-(1 / 2 : ℂ)) * Gline p (1 / x) (-y)) volume (-T) T :=
      c1.intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun y : ℝ => Kfun E x (1 / 2) * (((-1 : ℝ) : ℂ) + y * I)⁻¹) volume (-T) T :=
      c2.intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun y : ℝ => Kfun E x 0 * (((-1 / 2 : ℝ) : ℂ) + y * I)⁻¹) volume (-T) T :=
      c3.intervalIntegrable _ _
    simp_rw [Rfun_left h hpos hconv hx]
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (a := -T) (b := T) (Gline p (1 / x)), neg_neg]
  simp_rw [hint]
  exact (((tendsto_integral_Gline p hpos hconv hx').const_mul _).sub
    ((tendsto_integral_inv_line_neg (by norm_num : (-1 : ℝ) < 0)).const_mul _)).add
    ((tendsto_integral_inv_line_neg (by norm_num : (-1 / 2 : ℝ) < 0)).const_mul _)

end lines

/-- Cauchy's theorem for `R` on the rectangle `[-1/2, 1] × [-T, T]`. -/
theorem rect_Rfun {E : ℂ → ℂ} (hE : Differentiable ℂ E) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + ((-T : ℝ) : ℂ) * I))
      - (∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + (T : ℂ) * I))
      + I * (∫ y in (-T)..T, Rfun E x (1 + y * I))
      - I * (∫ y in (-T)..T, Rfun E x (-1 / 2 + y * I)) = 0 := by
  have H : DifferentiableOn ℂ (Rfun E x)
      ([[(⟨-1 / 2, -T⟩ : ℂ).re, (⟨1, T⟩ : ℂ).re]] ×ℂ
        [[(⟨-1 / 2, -T⟩ : ℂ).im, (⟨1, T⟩ : ℂ).im]]) := by
    refine (differentiableOn_Rfun hE hx).mono fun z hz => ?_
    have h1 : z.re ∈ [[(-1 / 2 : ℝ), 1]] := hz.1
    rw [uIcc_of_le (by norm_num)] at h1
    change (-1 : ℝ) < z.re
    linarith [h1.1]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (Rfun E x) ⟨-1 / 2, -T⟩ ⟨1, T⟩ H
  have e1 : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  simp only [smul_eq_mul, ofReal_one, e1] at h
  exact h

end BeurlingHamburger
