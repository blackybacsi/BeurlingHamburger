/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib

/-!
# Beurling–Hamburger project, Ryavec's route (block R4): the Fejér weight, real analysis

Elementary integrals and bounds behind Ryavec's argument (Illinois J. Math. 17 (1973), p. 610–611):

* `∫_0^1 (1 - u) cos (a u) du = (1 - cos a) / a²` — the Fejér kernel, `≥ 0`, zero iff
  `a ∈ 2π ℤ`;
* `∫_0^1 δ / (δ² + u²) du = arctan (1/δ) → π/2`  as `δ → 0+`;
* `H δ = ∫_0^1 u δ / (δ² + u²) du = (δ/2) log (δ² + 1) - δ log δ → 0`;
* the real part of `t / (t² + n²)` at `t = δ + i u`, called `gker n δ u`, satisfies
  `(1 - u) gker n δ u ≤ 12 n⁻² (δ + (1-u) δ / (δ² + (1-u)²))` for `δ > 0`, `0 ≤ u ≤ 1`, `n ≥ 1`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Filter Topology Real

/-- `∫_0^1 (1 - u) cos (a u) du = (1 - cos a) / a²`. -/
theorem integral_fejer_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..1, (1 - u) * cos (a * u) = (1 - cos a) / a ^ 2 := by
  have hF : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (1 - u) * sin (a * u) / a - cos (a * u) / a ^ 2)
      ((1 - u) * cos (a * u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => a * u) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) * sin (a * u))
        ((-1) * sin (a * u) + (1 - u) * (cos (a * u) * a)) u :=
      HasDerivAt.mul (c := fun u : ℝ => 1 - u) ((hasDerivAt_id' u).const_sub 1) h1.sin
    have h3 : HasDerivAt (fun u : ℝ => (1 - u) * sin (a * u) / a - cos (a * u) / a ^ 2)
        (((-1) * sin (a * u) + (1 - u) * (cos (a * u) * a)) / a
          - (-sin (a * u) * a) / a ^ 2) u :=
      (h2.div_const a).sub (h1.cos.div_const (a ^ 2))
    refine h3.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_zero, sin_zero, cos_zero, sub_self, zero_mul, zero_div, sub_zero]
  field_simp
  ring

/-- `∫_0^1 δ / (δ² + u²) du = arctan (1/δ)`. -/
theorem integral_poisson {δ : ℝ} (hδ : 0 < δ) :
    ∫ u in (0 : ℝ)..1, δ / (δ ^ 2 + u ^ 2) = arctan (1 / δ) := by
  have hF : ∀ u : ℝ, HasDerivAt (fun u : ℝ => arctan (u / δ)) (δ / (δ ^ 2 + u ^ 2)) u := by
    intro u
    have h := ((hasDerivAt_id' u).div_const δ).arctan
    convert h using 1
    have : δ ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp
  have hc : Continuous fun u : ℝ => δ / (δ ^ 2 + u ^ 2) :=
    continuous_const.div (by fun_prop) fun u => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u) (hc.intervalIntegrable _ _)]
  simp

/-- `H δ = ∫_0^1 u δ / (δ² + u²) du`. -/
noncomputable def Hlog (δ : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, u * δ / (δ ^ 2 + u ^ 2)

theorem Hlog_eq {δ : ℝ} (hδ : 0 < δ) :
    Hlog δ = δ / 2 * log (δ ^ 2 + 1) - δ * log δ := by
  have hF : ∀ u : ℝ, HasDerivAt (fun u : ℝ => δ / 2 * log (δ ^ 2 + u ^ 2))
      (u * δ / (δ ^ 2 + u ^ 2)) u := by
    intro u
    have hne : δ ^ 2 + u ^ 2 ≠ 0 := by positivity
    have h := (((hasDerivAt_pow 2 u).const_add (δ ^ 2)).log hne).const_mul (δ / 2)
    convert h using 1
    field_simp
    simp
    ring
  have hc : Continuous fun u : ℝ => u * δ / (δ ^ 2 + u ^ 2) :=
    (continuous_id.mul continuous_const).div (by fun_prop) fun u => by positivity
  rw [Hlog, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    (hc.intervalIntegrable _ _)]
  simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [log_pow]
  push_cast
  ring

theorem tendsto_Hlog : Tendsto Hlog (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => δ / 2 * log (δ ^ 2 + 1) - δ * log δ) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have ha : ContinuousAt (fun δ : ℝ => δ / 2 * log (δ ^ 2 + 1)) 0 :=
      ContinuousAt.mul (by fun_prop)
        (ContinuousAt.log (by fun_prop) (by norm_num))
    have hb : ContinuousAt (fun δ : ℝ => δ * log δ) 0 := continuous_mul_log.continuousAt
    have := ha.tendsto.sub hb.tendsto
    simpa using this
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (Hlog_eq hδ).symm

theorem tendsto_arctan_inv :
    Tendsto (fun δ : ℝ => arctan (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 (π / 2)) := by
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero
  simpa [one_div, Function.comp_def] using h

/-- The real part of `t / (t² + n²)` at `t = δ + i u`. -/
noncomputable def gker (n δ u : ℝ) : ℝ :=
  δ * (δ ^ 2 + u ^ 2 + n ^ 2) / ((δ ^ 2 + (n - u) ^ 2) * (δ ^ 2 + (n + u) ^ 2))

theorem gker_nonneg {n δ u : ℝ} (hδ : 0 ≤ δ) : 0 ≤ gker n δ u := by
  unfold gker
  positivity

/-- The key bound: `(1 - u) gker n δ u ≤ 12 n⁻² (δ + (1-u) δ / (δ² + (1-u)²))`. -/
theorem gker_bound {n δ u : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * gker n δ u
      ≤ 12 * (n ^ 2)⁻¹ * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) := by
  have hv : 0 ≤ 1 - u := by linarith
  have hD1 : 0 < δ ^ 2 + (n - u) ^ 2 := by positivity
  have hD2 : 0 < δ ^ 2 + (n + u) ^ 2 := by positivity
  have hn2 : 0 < n ^ 2 := by positivity
  have hh : 0 ≤ (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2) := by positivity
  -- first: `gker ≤ 3 δ / (δ² + (n - u)²)`
  have hg : gker n δ u ≤ 3 * δ / (δ ^ 2 + (n - u) ^ 2) := by
    unfold gker
    rw [div_le_div_iff₀ (by positivity) hD1]
    have h1 : δ ^ 2 + u ^ 2 + n ^ 2 ≤ 3 * (δ ^ 2 + (n + u) ^ 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ.le hD1.le)]
  rcases le_or_gt 2 n with h2 | h2
  · -- `n ≥ 2`: no singularity
    have h3 : 3 * δ / (δ ^ 2 + (n - u) ^ 2) ≤ 12 * (n ^ 2)⁻¹ * δ := by
      rw [div_le_iff₀ hD1, ← div_eq_mul_inv]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn2]
      have : n ^ 2 ≤ 4 * (n - u) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hδ.le, sq_nonneg δ]
    have h4 : (1 - u) * gker n δ u ≤ gker n δ u :=
      mul_le_of_le_one_left (gker_nonneg hδ.le) (by linarith)
    have h5 : 12 * (n ^ 2)⁻¹ * δ
        ≤ 12 * (n ^ 2)⁻¹ * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · -- `1 ≤ n < 2`: compare with the pole at `u = 1`
    have h3 : (1 - u) * (3 * δ / (δ ^ 2 + (n - u) ^ 2))
        ≤ 3 * ((1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) := by
      have hD3 : 0 < δ ^ 2 + (1 - u) ^ 2 := by positivity
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hD1 hD3]
      have : δ ^ 2 + (1 - u) ^ 2 ≤ δ ^ 2 + (n - u) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hv hδ.le)]
    have h4 : (1 - u) * gker n δ u ≤ (1 - u) * (3 * δ / (δ ^ 2 + (n - u) ^ 2)) :=
      mul_le_mul_of_nonneg_left hg hv
    have h5 : (3 : ℝ) ≤ 12 * (n ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hn2]
      nlinarith
    have h6 : 3 * ((1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2))
        ≤ 12 * (n ^ 2)⁻¹ * ((1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
      mul_le_mul_of_nonneg_right h5 hh
    have h7 : 12 * (n ^ 2)⁻¹ * ((1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2))
        ≤ 12 * (n ^ 2)⁻¹ * (δ + (1 - u) * δ / (δ ^ 2 + (1 - u) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end BeurlingHamburger
