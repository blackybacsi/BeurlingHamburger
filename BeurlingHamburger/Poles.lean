/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib

/-!
# Beurling–Hamburger project, step L0a (block F, part 1): the pole terms

For real `c ≠ 0`,  `∫_{-T}^{T} dy / (c + iy) = 2 arctan (T / c)`, which tends to `π` for `c > 0`
and to `-π` for `c < 0` as `T → ∞`.  This replaces the residue theorem in the contour shift.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Complex Filter Topology

/-- The integral of an odd function over a symmetric interval vanishes. -/
theorem integral_odd_eq_zero (f : ℝ → ℝ) (hodd : ∀ y, f (-y) = -f y) (T : ℝ) :
    ∫ y in (-T)..T, f y = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) f
  simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
  linarith

theorem line_ne_zero' {c : ℝ} (hc : c ≠ 0) (y : ℝ) : (c : ℂ) + y * I ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, zero_re] at h1
  exact hc h1

theorem continuous_inv_line {c : ℝ} (hc : c ≠ 0) :
    Continuous fun y : ℝ => ((c : ℂ) + y * I)⁻¹ :=
  Continuous.inv₀ (by fun_prop) (line_ne_zero' hc)

/-- `∫_{-T}^{T} dy / (c + iy) = 2 arctan (T / c)`. -/
theorem integral_inv_line {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ y in (-T)..T, ((c : ℂ) + y * I)⁻¹ = ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
  have hpos : ∀ y : ℝ, (0 : ℝ) < c ^ 2 + y ^ 2 := fun y => by positivity
  have key : ∀ y : ℝ, ((c : ℂ) + y * I)⁻¹
      = ((c * (c ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) - I * ((y * (c ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro y
    apply inv_eq_of_mul_eq_one_right
    have hne : ((c : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos y).ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hc1 : Continuous fun y : ℝ => c * (c ^ 2 + y ^ 2)⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => (hpos y).ne')
  have hc2 : Continuous fun y : ℝ => y * (c ^ 2 + y ^ 2)⁻¹ :=
    continuous_id.mul (Continuous.inv₀ (by fun_prop) fun y => (hpos y).ne')
  have i1 : IntervalIntegrable (fun y : ℝ => ((c * (c ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ)) volume (-T) T :=
    (continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y : ℝ => I * ((y * (c ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ)) volume (-T) T :=
    (continuous_const.mul (continuous_ofReal.comp hc2)).intervalIntegrable _ _
  simp_rw [key]
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,
    integral_odd_eq_zero (fun y => y * (c ^ 2 + y ^ 2)⁻¹) (fun y => by simp) T,
    intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc, neg_div, Real.arctan_neg]
  simp only [ofReal_zero, mul_zero, sub_zero]
  congr 1
  field_simp
  ring

theorem tendsto_integral_inv_line_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, ((c : ℂ) + y * I)⁻¹) atTop (𝓝 (Real.pi : ℂ)) := by
  simp_rw [integral_inv_line hc.ne']
  have h1 : Tendsto (fun T : ℝ => Real.arctan (T / c)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hc)
  have h2 : Tendsto (fun T : ℝ => 2 * Real.arctan (T / c)) atTop (𝓝 (2 * (Real.pi / 2))) :=
    h1.const_mul 2
  have h3 := (continuous_ofReal.tendsto (2 * (Real.pi / 2))).comp h2
  have e : ((2 * (Real.pi / 2) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  rw [e] at h3
  exact h3

theorem tendsto_integral_inv_line_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun T : ℝ => ∫ y in (-T)..T, ((c : ℂ) + y * I)⁻¹) atTop (𝓝 (-(Real.pi : ℂ))) := by
  have h := (tendsto_integral_inv_line_pos (neg_pos.mpr hc)).neg
  refine h.congr fun T => ?_
  rw [integral_inv_line hc.ne, integral_inv_line (neg_pos.mpr hc).ne', div_neg, Real.arctan_neg]
  push_cast
  ring

end BeurlingHamburger
