/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.HalfPlane
public import BeurlingHamburger.FejerKernel

/-!
# Beurling–Hamburger project, Ryavec's route (block R5): the generalized integers are integers

Take the real part of equation (1) at `t = δ + i u`:

  `c + 2 ∑_A e^{-2π n_A δ} cos (2π n_A u) = (c/π) δ/(δ² + u²) + (2/π) ∑_A gker n_A δ u`.

Multiply by the Fejér weight `1 - u` and integrate over `0 ≤ u ≤ 1`.  As `δ → 0+` the two
`c`-terms cancel (`c/2` on each side), the last sum tends to `0`, and what is left is

  `∑_A (1 - cos 2π n_A) / (2π n_A)² = 0`.

All terms are `≥ 0`, hence `cos 2π n_A = 1`, i.e. every generalized integer is an integer.
This is the argument of C. Ryavec, Illinois J. Math. 17 (1973), p. 610–611; positivity of the
coefficients (here: they are multiplicities) is used exactly at this point.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Filter Topology

variable {ι : Type*}

/-- The real part of `t / (t² + n²)` at `t = δ + i u` is `gker n δ u`. -/
theorem re_cauchy (n : ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (((δ : ℂ) + u * Complex.I) / (((δ : ℂ) + u * Complex.I) ^ 2 + (n : ℂ) ^ 2)).re
      = gker n δ u := by
  have hz : ((δ : ℂ) + u * Complex.I) ^ 2 + (n : ℂ) ^ 2
      = ((δ ^ 2 - u ^ 2 + n ^ 2 : ℝ) : ℂ) + ((2 * δ * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((u : ℂ) ^ 2) * Complex.I_sq
  have hN : (δ ^ 2 - u ^ 2 + n ^ 2) ^ 2 + (2 * δ * u) ^ 2
      = (δ ^ 2 + (n - u) ^ 2) * (δ ^ 2 + (n + u) ^ 2) := by ring
  have hNpos : 0 < (δ ^ 2 - u ^ 2 + n ^ 2) ^ 2 + (2 * δ * u) ^ 2 := by
    rw [hN]; positivity
  rw [hz, Complex.div_re, Complex.normSq_add_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]
  unfold gker
  rw [← hN, ← add_div]
  congr 1
  ring

/-- **The real part of equation (1) at `t = δ + i u`.** -/
theorem fejer_identity {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {cr : ℝ} (hc : c = (cr : ℂ))
    {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    cr + 2 * ∑' A : ι →₀ ℕ,
        Real.exp (-(2 * Real.pi * val p A * δ)) * Real.cos (2 * Real.pi * val p A * u)
      = cr / Real.pi * (δ / (δ ^ 2 + u ^ 2)) + 2 / Real.pi * ∑' A : ι →₀ ℕ, gker (val p A) δ u := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  have hone : ∀ A, 1 ≤ val p A := one_le_val p fun j => (hp j).le
  set t : ℂ := (δ : ℂ) + u * Complex.I with ht
  have htre : 0 < t.re := by simpa [ht] using hδ
  have e := congrArg Complex.re (Lser_eq_Rser h hp hconv htre)
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have hL : (Lser p (c) t).re = cr + 2 * ∑' A : ι →₀ ℕ,
      Real.exp (-(2 * Real.pi * val p A * δ)) * Real.cos (2 * Real.pi * val p A * u) := by
    rw [Lser, hc, Complex.add_re, Complex.ofReal_re, h2,
      Complex.re_tsum (summable_cexp_lin p hpos hconv htre)]
    congr 2
    refine tsum_congr fun A => ?_
    rw [Complex.exp_re]
    have hz : -(2 * (Real.pi : ℂ) * ((val p A : ℝ) : ℂ) * t)
        = ((-(2 * Real.pi * val p A * δ) : ℝ) : ℂ)
          + ((-(2 * Real.pi * val p A * u) : ℝ) : ℂ) * Complex.I := by
      rw [ht]; push_cast; ring
    rw [hz]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add, Real.cos_neg]
  have hR : (Rser p (c) t).re = cr / Real.pi * (δ / (δ ^ 2 + u ^ 2))
      + 2 / Real.pi * ∑' A : ι →₀ ℕ, gker (val p A) δ u := by
    have h1 : (cr : ℂ) / ((Real.pi : ℂ) * t) = ((cr / Real.pi : ℝ) : ℂ) * t⁻¹ := by
      push_cast
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    have h3 : (2 : ℂ) / (Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [Rser, hc, Complex.add_re, h1, h3, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_tsum (summable_cauchyC p hone hconv htre), Complex.inv_re, ht,
      Complex.normSq_add_mul_I]
    congr 2
    · simp
    · exact tsum_congr fun A => re_cauchy (val p A) hδ u
  rw [hL, hR] at e
  exact e

/-- The bound for the Fejér-weighted exponential sum. -/
noncomputable def fejerBound (S cr δ : ℝ) : ℝ :=
  24 * S / Real.pi * (δ + Hlog δ) - cr / 2 + cr / Real.pi * (Real.arctan (1 / δ) - Hlog δ)

theorem tendsto_fejerBound (S cr : ℝ) : Tendsto (fejerBound S cr) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((hid.add tendsto_Hlog).const_mul (24 * S / Real.pi)).sub
    (tendsto_const_nhds (x := cr / 2))).add
    ((tendsto_arctan_inv.sub tendsto_Hlog).const_mul (cr / Real.pi))
  have hv : 24 * S / Real.pi * (0 + 0) - cr / 2 + cr / Real.pi * (Real.pi / 2 - 0) = 0 := by
    have hpi := Real.pi_ne_zero
    field_simp
    ring
  rw [hv] at h
  exact h

/-- **The Fejér-weighted integral of equation (1).** -/
theorem fejer_sum_le {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {cr : ℝ} (hc : c = (cr : ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun A : ι →₀ ℕ => Real.exp (-(2 * Real.pi * val p A * δ))
        * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2)) ∧
      2 * ∑' A : ι →₀ ℕ, Real.exp (-(2 * Real.pi * val p A * δ))
        * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2)
      ≤ fejerBound (∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹) cr δ := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  have hone : ∀ A, 1 ≤ val p A := one_le_val p fun j => (hp j).le
  have hcount : Countable (ι →₀ ℕ) := countable_of_summable p hpos hconv
  have hpi := Real.pi_pos
  set S : ℝ := ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ with hS
  have sE := summable_exp_lin p hpos hconv hδ
  -- the exponential sum `Φ`
  set Φ : ℝ → ℝ := fun u => ∑' A : ι →₀ ℕ,
    Real.exp (-(2 * Real.pi * val p A * δ)) * Real.cos (2 * Real.pi * val p A * u) with hΦ
  have hΦc : Continuous Φ := by
    refine continuous_tsum (fun A => by fun_prop) sE fun A u => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hPc : Continuous fun u : ℝ => δ / (δ ^ 2 + u ^ 2) :=
    continuous_const.div (by fun_prop) fun u => by positivity
  have hQc : Continuous fun u : ℝ => u * δ / (δ ^ 2 + u ^ 2) :=
    (continuous_id.mul continuous_const).div (by fun_prop) fun u => by positivity
  -- the integrand
  set W : ℝ → ℝ := fun u => (1 - u) * (cr + 2 * Φ u - cr / Real.pi * (δ / (δ ^ 2 + u ^ 2)))
    with hW
  have hWc : Continuous W := by
    simp only [hW]
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_const.mul hΦc)).sub (continuous_const.mul hPc))
  -- pointwise bound of the integrand, from the identity and the bound of `gker`
  have hWle : ∀ u ∈ Icc (0 : ℝ) 1, W u
      ≤ 24 * S / Real.pi * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) := by
    intro u hu
    have hid := fejer_identity h hp hconv hc hδ u
    have hb : ∀ A : ι →₀ ℕ, (1 - u) * gker (val p A) δ u
        ≤ 12 * ((val p A) ^ 2)⁻¹ * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
      fun A => gker_bound (hone A) hδ hu.1 hu.2
    have hv : 0 ≤ 1 - u := by linarith [hu.2]
    have sg : Summable fun A : ι →₀ ℕ =>
        12 * ((val p A) ^ 2)⁻¹ * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
      (hconv.mul_left 12).mul_right _
    have sf : Summable fun A : ι →₀ ℕ => (1 - u) * gker (val p A) δ u :=
      Summable.of_nonneg_of_le (fun A => mul_nonneg hv (gker_nonneg hδ.le)) hb sg
    have hsum := sf.tsum_le_tsum hb sg
    rw [tsum_mul_left, tsum_mul_right, tsum_mul_left] at hsum
    have hWu : W u = 2 / Real.pi * ((1 - u) * ∑' A : ι →₀ ℕ, gker (val p A) δ u) := by
      simp only [hW, hΦ]
      linear_combination (1 - u) * hid
    rw [hWu]
    calc 2 / Real.pi * ((1 - u) * ∑' A : ι →₀ ℕ, gker (val p A) δ u)
        ≤ 2 / Real.pi * (12 * S * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 24 * S / Real.pi * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) := by ring
  -- the termwise integrals `τ_A = ∫_0^1 (1 - u) cos (2π n_A u) du`
  have hτ : ∀ A : ι →₀ ℕ, ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * Real.pi * val p A * u)
      = (1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2 := fun A =>
    integral_fejer_cos (by have := hpos A; positivity)
  have hτ0 : ∀ A : ι →₀ ℕ,
      0 ≤ (1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2 := fun A =>
    div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * val p A)]) (sq_nonneg _)
  -- interchange of the sum and the integral
  set F : (ι →₀ ℕ) → ℝ → ℝ := fun A u =>
    (1 - u) * (Real.exp (-(2 * Real.pi * val p A * δ)) * Real.cos (2 * Real.pi * val p A * u))
    with hF
  have hFc : ∀ A, Continuous (F A) := fun A => by simp only [hF]; fun_prop
  have hFint : ∀ A, ∫ u in Ioc (0 : ℝ) 1, F A u = Real.exp (-(2 * Real.pi * val p A * δ))
      * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2) := by
    intro A
    rw [← intervalIntegral.integral_of_le zero_le_one, ← hτ A,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [hF]; ring
  have hFnorm : ∀ A, ∫ u in Ioc (0 : ℝ) 1, ‖F A u‖ ≤ Real.exp (-(2 * Real.pi * val p A * δ)) := by
    intro A
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hle : ∀ u ∈ Icc (0 : ℝ) 1, ‖F A u‖ ≤ Real.exp (-(2 * Real.pi * val p A * δ)) := by
      intro u hu
      simp only [hF]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      calc (1 - u) * (Real.exp (-(2 * Real.pi * val p A * δ))
            * |Real.cos (2 * Real.pi * val p A * u)|)
          ≤ 1 * (Real.exp (-(2 * Real.pi * val p A * δ)) * 1) :=
            mul_le_mul (by linarith [hu.1])
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
              (by positivity) zero_le_one
        _ = Real.exp (-(2 * Real.pi * val p A * δ)) := by ring
    have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hFc A).norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := Real.exp (-(2 * Real.pi * val p A * δ)))) hle
    simpa using this
  have hsumF : HasSum (fun A => ∫ u in Ioc (0 : ℝ) 1, F A u)
      (∫ u in Ioc (0 : ℝ) 1, ∑' A, F A u) :=
    hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := F)
      (fun A => (hFc A).integrableOn_Ioc)
      (Summable.of_nonneg_of_le (fun A => integral_nonneg fun u => norm_nonneg _) hFnorm sE)
  have sτ : Summable (fun A : ι →₀ ℕ => Real.exp (-(2 * Real.pi * val p A * δ))
      * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2)) := by
    have := hsumF.summable
    simpa only [hFint] using this
  refine ⟨sτ, ?_⟩
  have hΦint : ∫ u in (0 : ℝ)..1, (1 - u) * Φ u = ∑' A : ι →₀ ℕ,
      Real.exp (-(2 * Real.pi * val p A * δ))
        * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have : ∀ u : ℝ, (1 - u) * Φ u = ∑' A, F A u := fun u => by
      simp only [hΦ, hF]
      rw [tsum_mul_left]
    simp only [this]
    rw [← hsumF.tsum_eq]
    exact tsum_congr hFint
  -- the integral of `W`
  have j1 : IntervalIntegrable (fun u : ℝ => cr * (1 - u)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ => cr * (1 - u)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun u : ℝ => 2 * ((1 - u) * Φ u)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul hΦc)).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun u : ℝ => cr / Real.pi * (δ / (δ ^ 2 + u ^ 2))) volume 0 1 :=
    (continuous_const.mul hPc).intervalIntegrable _ _
  have j4 : IntervalIntegrable (fun u : ℝ => cr / Real.pi * (u * δ / (δ ^ 2 + u ^ 2)))
      volume 0 1 := (continuous_const.mul hQc).intervalIntegrable _ _
  have hlin : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id]
    simp
    norm_num
  have hWint : ∫ u in (0 : ℝ)..1, W u = cr / 2 + 2 * (∑' A : ι →₀ ℕ,
      Real.exp (-(2 * Real.pi * val p A * δ))
        * ((1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2))
      - cr / Real.pi * (Real.arctan (1 / δ) - Hlog δ) := by
    have hWeq : ∀ u ∈ uIcc (0 : ℝ) 1, W u = cr * (1 - u) + 2 * ((1 - u) * Φ u)
        - cr / Real.pi * (δ / (δ ^ 2 + u ^ 2)) + cr / Real.pi * (u * δ / (δ ^ 2 + u ^ 2)) := by
      intro u _
      have : δ ^ 2 + u ^ 2 ≠ 0 := by positivity
      simp only [hW]
      field_simp
      ring
    rw [intervalIntegral.integral_congr hWeq,
      intervalIntegral.integral_add ((j1.add j2).sub j3) j4,
      intervalIntegral.integral_sub (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hlin, hΦint, integral_poisson hδ, ← Hlog]
    ring
  -- the integral of the bound
  have hBc : Continuous fun u : ℝ => 24 * S / Real.pi * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
    continuous_const.mul (continuous_const.add
      (((continuous_const.sub continuous_id).mul continuous_const).div (by fun_prop)
        fun u => by positivity))
  have hBint : ∫ u in (0 : ℝ)..1, 24 * S / Real.pi * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2))
      = 24 * S / Real.pi * (δ + Hlog δ) := by
    have k1 : IntervalIntegrable (fun _ : ℝ => δ) volume 0 1 := intervalIntegrable_const
    have k2 : IntervalIntegrable (fun u : ℝ => (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) volume 0 1 :=
      (((continuous_const.sub continuous_id).mul continuous_const).div (by fun_prop)
        fun u => by positivity).intervalIntegrable _ _
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ => v * δ / (δ ^ 2 + v ^ 2)) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at hsub
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add k1 k2, hsub, ← Hlog]
    simp
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hWc.intervalIntegrable 0 1)
    (hBc.intervalIntegrable 0 1) hWle
  rw [hWint, hBint] at hmono
  unfold fejerBound
  linarith

/-- **Ryavec's lemma: every generalized integer is an integer.** -/
theorem val_isInt {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (A : ι →₀ ℕ) :
    ∃ k : ℤ, val p A = k := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  obtain ⟨cr, hc⟩ := h.exists_real
  set S : ℝ := ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ with hS
  set τ : ℝ := (1 - Real.cos (2 * Real.pi * val p A)) / (2 * Real.pi * val p A) ^ 2 with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * val p A)])
    (sq_nonneg _)
  -- one term of the sum is below the bound, for every `δ > 0`
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      2 * (Real.exp (-(2 * Real.pi * val p A * δ)) * τ) ≤ fejerBound S cr δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨hs, hb⟩ := fejer_sum_le h hp hconv hc (δ := δ) hδ
    have h1 := hs.le_tsum A fun B _ => mul_nonneg (Real.exp_pos _).le
      (div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * val p B)]) (sq_nonneg _))
    linarith
  have hlim : Tendsto (fun δ : ℝ => 2 * (Real.exp (-(2 * Real.pi * val p A * δ)) * τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * τ)) := by
    have hc' : Continuous fun δ : ℝ => 2 * (Real.exp (-(2 * Real.pi * val p A * δ)) * τ) := by
      fun_prop
    have := hc'.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : 2 * τ ≤ 0 := le_of_tendsto_of_tendsto hlim (tendsto_fejerBound S cr) hle
  have hτz : τ = 0 := by linarith
  -- `cos (2π n) = 1`
  have hcos : Real.cos (2 * Real.pi * val p A) = 1 := by
    have hden : (2 * Real.pi * val p A) ^ 2 ≠ 0 := by
      have := hpos A
      have := Real.pi_pos
      positivity
    rw [hτ, div_eq_zero_iff] at hτz
    rcases hτz with h1 | h1
    · linarith
    · exact absurd h1 hden
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos
  refine ⟨k, ?_⟩
  have hpi := Real.pi_pos
  have : (k : ℝ) * (2 * Real.pi) = val p A * (2 * Real.pi) := by rw [hk]; ring
  exact (mul_right_cancel₀ (by positivity) this).symm

end BeurlingHamburger
