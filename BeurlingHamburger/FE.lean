/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.MellinInv

/-!
# Beurling–Hamburger project, step L0a (block E): the functional equation in the strip

Hypotheses on `ζ_N` (`FEHyp`): there is an entire function `E` with `E(s) = (s - 1) ζ_N(s)` on the
line `Re s = 2`, of finite order in the strip `-1 ≤ Re s ≤ 2`, and with the functional equation
`Γ_ℝ(s) E(s)/(s - 1) = Γ_ℝ(1 - s) E(1 - s)/(-s)` in the critical strip `0 < Re s < 1`.

With `w = s/2` put `H w = π^{-w} Γ(w + 1) E(2w)`; it is analytic for `Re w > -1`, and
`M w = H w / (w (2w - 1))` on the line `Re w = 1`.  We prove

* `H w = H (1/2 - w)` for `-1 < Re w < 3/2` (identity theorem);
* `|H w| ≤ 44 ζ_N(2)` in the closed strip `-1/2 ≤ Re w ≤ 1` (Phragmén–Lindelöf).
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Complex Filter Topology

variable {ι : Type*}

/-- The hypotheses on `ζ_N`: analytic continuation, finite order, functional equation. -/
structure FEHyp (p : ι → ℝ) (E : ℂ → ℂ) : Prop where
  /-- `E` is entire. -/
  diff : Differentiable ℂ E
  /-- `E(s) = (s - 1) ζ_N(s)` on the line `Re s = 2`. -/
  line : ∀ s : ℂ, s.re = 2 → E s = (s - 1) * zetaN p s
  /-- `E` has finite order in the strip `-1 ≤ Re s ≤ 2`. -/
  order : ∃ C : ℝ, ∃ k : ℕ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖E s‖ ≤ C * Real.exp (‖s‖ ^ k)
  /-- The functional equation `Λ(s) = Λ(1 - s)` in the critical strip. -/
  fe : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    Gammaℝ s * E s / (s - 1) = Gammaℝ (1 - s) * E (1 - s) / (-s)

/-- `H w = π^{-w} Γ(w + 1) E(2w)`. -/
noncomputable def Hfun (E : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-w) * Gamma (w + 1) * E (2 * w)

theorem pi_ne_zero' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

theorem add_one_ne_neg_nat {w : ℂ} (hw : -1 < w.re) (m : ℕ) : w + 1 ≠ -(m : ℂ) := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := by
  intro h
  simp [h] at hw

/-- `H` is analytic on `Re w > -1`. -/
theorem differentiableOn_Hfun {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    DifferentiableOn ℂ (Hfun E) {w : ℂ | -1 < w.re} := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl pi_ne_zero')
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Gamma (w + 1)) w :=
    (differentiableAt_Gamma _ (add_one_ne_neg_nat hw)).comp w (differentiableAt_id.add_const 1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => E (2 * w)) w :=
    (hE (2 * w)).comp w (differentiableAt_id.const_mul 2)
  exact ((h1.mul h2).mul h3).differentiableWithinAt

/-- The functional equation in terms of `H`, in the open strip `0 < Re w < 1/2`. -/
theorem Hfun_symm_critical {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) {w : ℂ} (hw0 : 0 < w.re)
    (hw1 : w.re < 1 / 2) : Hfun E w = Hfun E (1 / 2 - w) := by
  have hfe := h.fe (2 * w) (by simp; linarith) (by simp; linarith)
  have hw : w ≠ 0 := ne_zero_of_re_pos hw0
  have hw' : 1 / 2 - w ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have h2w : 2 * w - 1 ≠ 0 := by
    intro h0
    apply hw'
    linear_combination (-1 / 2 : ℂ) * h0
  rw [Gammaℝ_def, Gammaℝ_def] at hfe
  have e1 : -(2 * w) / 2 = -w := by ring
  have e2 : 2 * w / 2 = w := by ring
  have e3 : -(1 - 2 * w) / 2 = -(1 / 2 - w) := by ring
  have e4 : (1 - 2 * w) / 2 = 1 / 2 - w := by ring
  rw [e1, e2, e3, e4] at hfe
  have g1 : Gamma (w + 1) = w * Gamma w := Gamma_add_one w hw
  have g2 : Gamma (1 / 2 - w + 1) = (1 / 2 - w) * Gamma (1 / 2 - w) := Gamma_add_one _ hw'
  have e5 : (2 : ℂ) * (1 / 2 - w) = 1 - 2 * w := by ring
  unfold Hfun
  rw [g1, g2, e5]
  have h2w' : -(2 * w) ≠ 0 := by simpa using hw
  have hfe' : (Real.pi : ℂ) ^ (-w) * Gamma w * E (2 * w) * (-(2 * w))
      = (Real.pi : ℂ) ^ (-(1 / 2 - w)) * Gamma (1 / 2 - w) * E (1 - 2 * w) * (2 * w - 1) :=
    (div_eq_div_iff h2w h2w').mp hfe
  linear_combination (-1 / 2 : ℂ) * hfe'

/-- **Symmetry.** `H w = H (1/2 - w)` for `-1 < Re w < 3/2`. -/
theorem Hfun_symm {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) {w : ℂ} (hw0 : -1 < w.re)
    (hw1 : w.re < 3 / 2) : Hfun E w = Hfun E (1 / 2 - w) := by
  set U : Set ℂ := {w : ℂ | -1 < w.re} ∩ {w : ℂ | w.re < 3 / 2} with hU
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt (3 / 2))).isPreconnected
  have hf : AnalyticOnNhd ℂ (Hfun E) U :=
    ((differentiableOn_Hfun h.diff).mono inter_subset_left).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => Hfun E (1 / 2 - w)) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUopen
    refine (differentiableOn_Hfun h.diff).comp
      (differentiableOn_id.const_sub (1 / 2 : ℂ)) fun z hz => ?_
    have hz2 : z.re < 3 / 2 := hz.2
    change -1 < (1 / 2 - z).re
    simp
    linarith
  have h0 : (1 / 4 : ℂ) ∈ U := by
    constructor <;> change _ < _ <;> norm_num
  have hV : IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1 / 2}) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hloc : Hfun E =ᶠ[𝓝 (1 / 4 : ℂ)] fun w : ℂ => Hfun E (1 / 2 - w) := by
    have hmem : ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1 / 2}) ∈ 𝓝 (1 / 4 : ℂ) :=
      hV.mem_nhds (by constructor <;> change _ < _ <;> norm_num)
    filter_upwards [hmem] with z hz
    exact Hfun_symm_critical h hz.1 hz.2
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUconn h0 hloc ⟨hw0, hw1⟩

theorem line_ne_zero (y : ℝ) : (1 : ℂ) + y * I ≠ 0 := ne_zero_of_re_pos (by simp)

theorem two_line_sub_one_ne_zero (y : ℝ) : 2 * ((1 : ℂ) + y * I) - 1 ≠ 0 :=
  ne_zero_of_re_pos (by simp)

/-- On the line `Re w = 1`: `H w = w (2w - 1) M w`. -/
theorem Hfun_line {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (y : ℝ) :
    Hfun E (1 + y * I) = (1 + y * I) * (2 * (1 + y * I) - 1) * mellin (psi p) (1 + y * I) := by
  rw [mellin_psi_line p hpos hconv y, Hfun, h.line _ (two_w_re y),
    Gamma_add_one _ (line_ne_zero y)]
  ring

/-- `|H w| ≤ 44 ζ_N(2)` on the line `Re w = 1`. -/
theorem norm_Hfun_line_le {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (y : ℝ) :
    ‖Hfun E (1 + y * I)‖ ≤ 44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by
  have hM := norm_mellin_psi_line_le p hpos hconv y
  have hfac : ‖(1 : ℂ) + y * I‖ * ‖2 * ((1 : ℂ) + y * I) - 1‖ ≤ 2 * (1 + y ^ 2) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  rw [Hfun_line h hpos hconv y, norm_mul, norm_mul]
  calc ‖(1 : ℂ) + y * I‖ * ‖2 * ((1 : ℂ) + y * I) - 1‖ * ‖mellin (psi p) (1 + y * I)‖
      ≤ 2 * (1 + y ^ 2) * ‖mellin (psi p) (1 + y * I)‖ := by gcongr
    _ = 2 * ((1 + y ^ 2) * ‖mellin (psi p) (1 + y * I)‖) := by ring
    _ ≤ 2 * (22 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹) := by gcongr
    _ = 44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by ring

/-- `|Γ(z)| ≤ Γ(Re z)` for `Re z > 0`. -/
theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp,
    norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]

/-- `Γ` is bounded in the strip `1/2 ≤ Re z ≤ 2`. -/
theorem exists_Gamma_bound : ∃ C : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → ‖Gamma z‖ ≤ C := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) 2) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx => by
      have := hx.1
      change (0 : ℝ) < x
      linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun z h1 h2 => ?_⟩
  refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
  exact (le_abs_self _).trans (hC z.re ⟨h1, h2⟩)

/-- `u^k ≤ k! e^u` for `u ≥ 0`. -/
theorem pow_le_factorial_mul_exp {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
  have h1 := Real.sum_le_exp_of_nonneg hu (k + 1)
  have h2 : u ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.self_mem_range_succ k)
  have h3 : (0 : ℝ) < k.factorial := by positivity
  have h4 := h2.trans h1
  rwa [div_le_iff₀ h3, mul_comm] at h4

/-- **Block E: Phragmén–Lindelöf.** `|H w| ≤ 44 ζ_N(2)` in the closed strip `-1/2 ≤ Re w ≤ 1`. -/
theorem norm_Hfun_le {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {w : ℂ} (hw0 : -1 / 2 ≤ w.re)
    (hw1 : w.re ≤ 1) : ‖Hfun E w‖ ≤ 44 * ∑' A : ι →₀ ℕ, ((val p A) ^ 2)⁻¹ := by
  obtain ⟨C, k, hord⟩ := h.order
  obtain ⟨CΓ, hΓ⟩ := exists_Gamma_bound
  have hC0 : 0 ≤ C := by
    have h0 := hord 0 (by simp) (by simp)
    have h1 : 0 ≤ C * Real.exp (‖(0 : ℂ)‖ ^ k) := (norm_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hCΓ0 : 0 ≤ CΓ := (norm_nonneg _).trans (hΓ 1 (by simp; norm_num) (by simp))
  refine PhragmenLindelof.vertical_strip (a := -1 / 2) (b := 1) (f := Hfun E) ?_ ?_ ?_ ?_ hw0 hw1
  · -- analytic on the strip, continuous on its closure
    refine DifferentiableOn.diffContOnCl ((differentiableOn_Hfun h.diff).mono fun z hz => ?_)
    rw [closure_preimage_re, closure_Ioo (by norm_num)] at hz
    have := hz.1
    change (-1 : ℝ) < z.re
    linarith
  · -- growth in the strip
    refine ⟨1, ?_, (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 1, ?_⟩
    · have := Real.pi_gt_three
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.pi * CΓ * C, eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)⟩
    have hz1 : -1 / 2 < z.re := hz.1
    have hz2 : z.re < 1 := hz.2
    have b1 : ‖(Real.pi : ℂ) ^ (-z)‖ ≤ Real.pi := by
      rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_re]
      calc Real.pi ^ (-z.re) ≤ Real.pi ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
        _ = Real.pi := Real.rpow_one _
    have b2 : ‖Gamma (z + 1)‖ ≤ CΓ := hΓ _ (by simp; linarith) (by simp; linarith)
    have b3 : ‖E (2 * z)‖ ≤ C * Real.exp (‖2 * z‖ ^ k) :=
      hord _ (by simp; linarith) (by simp; linarith)
    have b4 : ‖2 * z‖ ≤ 2 * (1 + |z.im|) := by
      rw [norm_mul]
      have h5 := norm_le_abs_re_add_abs_im z
      have h6 : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [Complex.norm_ofNat]
      linarith
    have b5 : ‖2 * z‖ ^ k
        ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.exp (1 * |z.im|) := by
      calc ‖2 * z‖ ^ k ≤ (2 * (1 + |z.im|)) ^ k := pow_le_pow_left₀ (norm_nonneg _) b4 k
        _ = (2 : ℝ) ^ k * (1 + |z.im|) ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (1 + |z.im|)) := by
            gcongr
            exact pow_le_factorial_mul_exp (by positivity) k
        _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.exp (1 * |z.im|) := by
            rw [Real.exp_add, one_mul]
            ring
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold Hfun
    rw [norm_mul, norm_mul]
    calc ‖(Real.pi : ℂ) ^ (-z)‖ * ‖Gamma (z + 1)‖ * ‖E (2 * z)‖
        ≤ Real.pi * CΓ * (C * Real.exp (‖2 * z‖ ^ k)) := by gcongr
      _ ≤ Real.pi * CΓ * (C * Real.exp ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 1
            * Real.exp (1 * |z.im|))) := by
          have hpi := Real.pi_pos
          gcongr
      _ = Real.pi * CΓ * C * Real.exp ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp 1
            * Real.exp (1 * |z.im|)) := by ring
  · -- the left boundary line: by symmetry it is the right one
    intro z hz
    have hsym := Hfun_symm h (w := z) (by rw [hz]; norm_num) (by rw [hz]; norm_num)
    have hz' : 1 / 2 - z = 1 + ((-z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
      norm_num
    rw [hsym, hz']
    exact norm_Hfun_line_le h hpos hconv _
  · -- the right boundary line
    intro z hz
    have hz' : z = 1 + ((z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    rw [hz']
    exact norm_Hfun_line_le h hpos hconv _

end BeurlingHamburger
