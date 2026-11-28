/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Laplace

/-!
# Beurling–Hamburger project, Ryavec's route (block R3): equation (1) on the right half-plane

Both sides of equation (1),

  `L(t) = c + 2 ∑_A exp (-2π n_A t)`,   `R(t) = c / (π t) + (2/π) ∑_A t / (t² + n_A²)`,

are analytic for `Re t > 0`, and they agree for real `t > 0` (block R2).  By the identity theorem
`L = R` on the whole half-plane.  This is what lets us look at the imaginary direction, where `L`
is almost periodic and `R` has its poles `± i n_A`.
-/

@[expose] public section

namespace BeurlingHamburger

open Complex Set Filter Topology

variable {ι : Type*}

/-- The left side of equation (1). -/
noncomputable def Lser (p : ι → ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c + 2 * ∑' A : ι →₀ ℕ, cexp (-(2 * Real.pi * (val p A : ℝ) * t))

/-- The right side of equation (1). -/
noncomputable def Rser (p : ι → ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c / (Real.pi * t) + 2 / Real.pi * ∑' A : ι →₀ ℕ, t / (t ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)

theorem norm_cexp_lin (n : ℝ) (t : ℂ) :
    ‖cexp (-(2 * Real.pi * n * t))‖ = Real.exp (-(2 * Real.pi * n * t.re)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -(2 * (Real.pi : ℂ) * (n : ℂ) * t) = ((-(2 * Real.pi * n) : ℝ) : ℂ) * t by
    push_cast; ring, Complex.re_ofReal_mul]
  ring

theorem summable_cexp_lin (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {t : ℂ} (ht : 0 < t.re) :
    Summable fun A : ι →₀ ℕ => cexp (-(2 * Real.pi * (val p A : ℝ) * t)) := by
  refine Summable.of_norm ?_
  simp only [norm_cexp_lin]
  exact summable_exp_lin p hpos hconv ht

/-- The exponential sum is analytic on `Re t > δ`. -/
theorem differentiableOn_expSum (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (fun t : ℂ => ∑' A : ι →₀ ℕ, cexp (-(2 * Real.pi * (val p A : ℝ) * t)))
      {t : ℂ | δ < t.re} := by
  refine differentiableOn_tsum_of_summable_norm (summable_exp_lin p hpos hconv hδ)
    (fun A => ?_) (isOpen_lt continuous_const continuous_re) (fun A w hw => ?_)
  · fun_prop
  · rw [norm_cexp_lin]
    have hw' : δ < w.re := hw
    have := hpos A
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hw'.le (by positivity)))

/-- `t² + n² = (t - i n)(t + i n)`. -/
theorem sq_add_sq_eq (w : ℂ) (n : ℝ) : w ^ 2 + (n : ℂ) ^ 2 = (w - n * I) * (w + n * I) := by
  linear_combination ((n : ℂ) ^ 2) * Complex.I_sq

/-- Away from the imaginary axis `|t² + n²| ≥ (Re t)²`. -/
theorem sq_le_norm_sq_add_sq {w : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hw : δ ≤ w.re) (n : ℝ) :
    δ ^ 2 ≤ ‖w ^ 2 + (n : ℂ) ^ 2‖ := by
  rw [sq_add_sq_eq, norm_mul, sq]
  have h1 : δ ≤ ‖w - n * I‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [show (w - n * I).re = w.re by simp]
    exact hw.trans (le_abs_self _)
  have h2 : δ ≤ ‖w + n * I‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [show (w + n * I).re = w.re by simp]
    exact hw.trans (le_abs_self _)
  exact mul_le_mul h1 h2 hδ (hδ.trans h1)

/-- A lower bound `|t² + n²| ≥ κ n²` on `δ ≤ Re t`, `|t| ≤ M`, uniform in `n ≥ 1`. -/
theorem lower_sq_add_sq {w : ℂ} {δ M n : ℝ} (hδ : 0 < δ) (hw : δ ≤ w.re) (hM : ‖w‖ ≤ M)
    (hn : 1 ≤ n) : min (1 / 2) (δ ^ 2 / (2 * M ^ 2)) * n ^ 2 ≤ ‖w ^ 2 + (n : ℂ) ^ 2‖ := by
  have hM0 : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le hδ (hw.trans (Complex.re_le_norm w))) hM
  rcases le_or_gt (2 * M ^ 2) (n ^ 2) with hbig | hsmall
  · -- far out: `|t² + n²| ≥ n² - M²`
    have h1 : ‖(n : ℂ) ^ 2‖ - ‖w ^ 2‖ ≤ ‖w ^ 2 + (n : ℂ) ^ 2‖ := by
      have := norm_sub_norm_le ((n : ℂ) ^ 2) (-(w ^ 2))
      rwa [norm_neg, sub_neg_eq_add, add_comm] at this
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h2 : ‖w‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
    have h3 : min (1 / 2) (δ ^ 2 / (2 * M ^ 2)) * n ^ 2 ≤ 1 / 2 * n ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  · -- close in: `|t² + n²| ≥ δ²`
    have h1 := sq_le_norm_sq_add_sq hδ.le hw n
    have h3 : min (1 / 2) (δ ^ 2 / (2 * M ^ 2)) * n ^ 2 ≤ δ ^ 2 / (2 * M ^ 2) * n ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h4 : δ ^ 2 / (2 * M ^ 2) * n ^ 2 ≤ δ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    linarith

/-- The Cauchy-kernel sum is analytic on `Re t > δ`, `|t| < M`. -/
theorem differentiableOn_cauchySum (p : ι → ℝ) (hone : ∀ A, 1 ≤ val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {δ M : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (fun t : ℂ => ∑' A : ι →₀ ℕ, t / (t ^ 2 + ((val p A : ℝ) : ℂ) ^ 2))
      ({t : ℂ | δ < t.re} ∩ Metric.ball 0 M) := by
  set κ : ℝ := min (1 / 2) (δ ^ 2 / (2 * M ^ 2)) with hκ
  have hlow : ∀ A, ∀ w ∈ ({t : ℂ | δ < t.re} ∩ Metric.ball (0 : ℂ) M),
      κ * (val p A) ^ 2 ≤ ‖w ^ 2 + ((val p A : ℝ) : ℂ) ^ 2‖ := by
    intro A w hw
    have h1 : δ < w.re := hw.1
    have h2 : ‖w‖ < M := by simpa using hw.2
    exact lower_sq_add_sq hδ h1.le h2.le (hone A)
  have hMpos : ∀ w ∈ ({t : ℂ | δ < t.re} ∩ Metric.ball (0 : ℂ) M), 0 < M := by
    intro w hw
    have h2 : ‖w‖ < M := by simpa using hw.2
    exact lt_of_le_of_lt (norm_nonneg _) h2
  have hκpos : ∀ w ∈ ({t : ℂ | δ < t.re} ∩ Metric.ball (0 : ℂ) M), 0 < κ := by
    intro w hw
    have := hMpos w hw
    exact lt_min (by norm_num) (by positivity)
  refine differentiableOn_tsum_of_summable_norm (hconv.mul_left (M / κ)) (fun A => ?_)
    ((isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball) (fun A w hw => ?_)
  · have hd : DifferentiableOn ℂ (fun t : ℂ => t ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)
        ({t : ℂ | δ < t.re} ∩ Metric.ball 0 M) := by fun_prop
    refine differentiableOn_id.div hd (fun w hw => ?_)
    have h := hlow A w hw
    have hn := hone A
    have hk := hκpos w hw
    intro h0
    rw [h0, norm_zero] at h
    nlinarith [mul_pos hk (by positivity : (0 : ℝ) < (val p A) ^ 2)]
  · have h := hlow A w hw
    have hn := hone A
    have hk := hκpos w hw
    have h2 : ‖w‖ < M := by simpa using hw.2
    have hden : 0 < (val p A) ^ 2 * κ := by positivity
    rw [norm_div, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    exact div_le_div₀ (hMpos w hw).le h2.le hden (by rw [mul_comm]; exact h)

/-- The Cauchy-kernel sum converges absolutely for `Re t > 0`. -/
theorem summable_cauchyC (p : ι → ℝ) (hone : ∀ A, 1 ≤ val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {t : ℂ} (ht : 0 < t.re) :
    Summable fun A : ι →₀ ℕ => t / (t ^ 2 + ((val p A : ℝ) : ℂ) ^ 2) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr fun h0 => by
    rw [h0, Complex.zero_re] at ht
    exact lt_irrefl _ ht
  set κ : ℝ := min (1 / 2) (t.re ^ 2 / (2 * ‖t‖ ^ 2)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  refine Summable.of_norm_bounded (hconv.mul_left (‖t‖ / κ)) fun A => ?_
  have h := lower_sq_add_sq ht le_rfl le_rfl (hone A)
  have hn := hone A
  rw [norm_div, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
  exact div_le_div₀ (norm_nonneg _) le_rfl (by positivity) (by rw [mul_comm]; exact h)

/-- On the positive real axis the two sides are those of block R2. -/
theorem Lser_ofReal (p : ι → ℝ) (c : ℂ) (x : ℝ) :
    Lser p c x = c + 2 * ((∑' A : ι →₀ ℕ, Real.exp (-(2 * Real.pi * val p A * x)) : ℝ) : ℂ) := by
  rw [Lser, Complex.ofReal_tsum]
  congr 2
  exact tsum_congr fun A => by push_cast; rfl

theorem Rser_ofReal (p : ι → ℝ) (c : ℂ) (x : ℝ) :
    Rser p c x = c / (Real.pi * x)
      + 2 / Real.pi * ((∑' A : ι →₀ ℕ, x / (x ^ 2 + (val p A) ^ 2) : ℝ) : ℂ) := by
  rw [Rser, Complex.ofReal_tsum]
  congr 2
  exact tsum_congr fun A => by push_cast; rfl

/-- **Equation (1) on the right half-plane.** -/
theorem Lser_eq_Rser {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {t : ℂ} (ht : 0 < t.re) :
    Lser p (c) t = Rser p (c) t := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  have hone : ∀ A, 1 ≤ val p A := one_le_val p fun j => (hp j).le
  set δ : ℝ := min t.re 1 / 2 with hδ
  set M : ℝ := ‖t‖ + 2 with hM
  have hδ0 : 0 < δ := by
    have : 0 < min t.re 1 := lt_min ht one_pos
    positivity
  have hδt : δ < t.re := by
    have := min_le_left t.re 1
    rw [hδ]; linarith
  have hδ1 : δ < 1 := by
    have := min_le_right t.re 1
    rw [hδ]; linarith
  set V : Set ℂ := {w : ℂ | δ < w.re} ∩ Metric.ball 0 M with hV
  have hVopen : IsOpen V := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hVconn : IsPreconnected V :=
    ((convex_halfSpace_re_gt δ).inter (convex_ball 0 M)).isPreconnected
  have htV : t ∈ V := ⟨hδt, by simp [hM]⟩
  have h1V : (1 : ℂ) ∈ V := ⟨by simpa using hδ1, by
    simp only [Metric.mem_ball, dist_zero_right, norm_one, hM]
    linarith [norm_nonneg t]⟩
  have hne : ∀ w ∈ V, (Real.pi : ℂ) * w ≠ 0 := by
    intro w hw
    have hw' : δ < w.re := hw.1
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (fun h0 => ?_)
    rw [h0, Complex.zero_re] at hw'
    linarith
  have hf : AnalyticOnNhd ℂ (Lser p (c)) V := by
    refine DifferentiableOn.analyticOnNhd ?_ hVopen
    exact (differentiableOn_const _).add
      ((differentiableOn_const _).mul
        ((differentiableOn_expSum p hpos hconv hδ0).mono inter_subset_left))
  have hg : AnalyticOnNhd ℂ (Rser p (c)) V := by
    refine DifferentiableOn.analyticOnNhd ?_ hVopen
    refine DifferentiableOn.add ?_
      ((differentiableOn_const _).mul (differentiableOn_cauchySum p hone hconv hδ0))
    exact (differentiableOn_const _).div
      ((differentiableOn_const _).mul differentiableOn_id) hne
  -- the two sides agree on the positive reals, which accumulate at `1`
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), Lser p (c) z = Rser p (c) z := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => ?_
      simpa using hx
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), Lser p (c) (x : ℂ) = Rser p (c) (x : ℂ) := by
      have hmem : {x : ℝ | 0 < x} ∈ 𝓝[≠] (1 : ℝ) :=
        nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [hmem] with x hx
      rw [Lser_ofReal, Rser_ofReal]
      exact eq1_real h hp hconv hx
    exact h1.frequently h2.frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hVconn h1V hfreq htV

end BeurlingHamburger
