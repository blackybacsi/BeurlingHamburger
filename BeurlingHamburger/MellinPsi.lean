/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Theta

/-!
# Beurling–Hamburger project, step L0a (block B): the Mellin transform of `ψ`

Let `ψ x = ∑_A exp (-π x n_A²)`, so that `θ x = c + 2 ψ x`, and `ζ_N s = ∑_A n_A^{-s}`.
For `Re s > 0` with `∑_A n_A^{-Re s} < ∞`,

  `∫_0^∞ ψ(t) t^{s/2 - 1} dt = π^{-s/2} Γ(s/2) ζ_N(s)`,

and the integral converges absolutely.  The termwise computation and the interchange of sum and
integral are Mathlib's `hasSum_mellin_pi_mul_sq`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set

variable {ι : Type*}

/-- `ψ x = ∑_A exp (-π x n_A²)`. -/
noncomputable def psi (p : ι → ℝ) (x : ℝ) : ℂ := ∑' A : ι →₀ ℕ, gauss x (val p A)

theorem theta_eq_psi (p : ι → ℝ) (c : ℂ) (x : ℝ) : theta p c x = c + 2 * psi p x := rfl

/-- The Dirichlet series `ζ_N s = ∑_A n_A^{-s}`. -/
noncomputable def zetaN (p : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' A : ι →₀ ℕ, 1 / ((val p A : ℝ) : ℂ) ^ s

theorem hasSum_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    HasSum (fun A : ι →₀ ℕ => gauss x (val p A)) (psi p x) := by
  refine (Summable.of_norm ?_).hasSum
  simp only [gauss_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  exact summable_exp_sq p hpos hconv hx

/-- `ψ` is continuous on `(0, ∞)`. -/
theorem continuousOn_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) : ContinuousOn (psi p) (Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hc : ContinuousOn (fun y : ℝ => ∑' A : ι →₀ ℕ, gauss y (val p A)) (Ioi (x / 2)) := by
    refine continuousOn_tsum (fun A => ?_) (summable_exp_sq p hpos hconv (half_pos hx0))
      (fun A y hy => ?_)
    · unfold gauss
      fun_prop
    · have hy' : x / 2 < y := hy
      have hn := hpos A
      rw [gauss_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (by gcongr))
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds (half_lt_self hx0))).continuousWithinAt

/-- **Block B.** The Mellin transform of `ψ` at `s / 2` is `π^{-s/2} Γ(s/2) ζ_N(s)`. -/
theorem hasSum_mellin_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ s.re) :
    HasSum (fun A : ι →₀ ℕ => Complex.Gammaℝ s * (1 / ((val p A : ℝ) : ℂ) ^ s))
      (mellin (psi p) (s / 2)) := by
  have hcount : Countable (ι →₀ ℕ) := countable_of_summable p hpos hconv
  have h := hasSum_mellin_pi_mul_sq (a := fun _ : ι →₀ ℕ => (1 : ℂ)) (r := fun A => val p A)
    (F := psi p) hs (fun t ht => ?_) ?_
  · refine h.congr_fun fun A => ?_
    rw [abs_of_pos (hpos A), mul_one_div, mul_one]
  · have h1 := hasSum_psi p hpos hconv ht
    refine h1.congr_fun fun A => ?_
    rw [ite_eq_right (hpos A).ne', one_mul, gauss_eq_ofReal]
    congr 2
    ring
  · refine hsum.congr fun A => ?_
    rw [norm_one, abs_of_pos (hpos A)]

theorem mellin_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ s.re) :
    mellin (psi p) (s / 2) = Complex.Gammaℝ s * zetaN p s := by
  rw [zetaN, ← tsum_mul_left]
  exact (hasSum_mellin_psi p hpos hconv hs hsum).tsum_eq.symm

/-- The Mellin integral of `ψ` at `s / 2` converges absolutely. -/
theorem mellinConvergent_psi (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ s.re) :
    MellinConvergent (psi p) (s / 2) := by
  have hmeas : AEStronglyMeasurable (psi p) (volume.restrict (Ioi 0)) :=
    (continuousOn_psi p hpos hconv).aestronglyMeasurable measurableSet_Ioi
  -- it suffices to treat the real exponent `σ = Re s`
  have hre : (((s.re : ℝ) : ℂ) / 2).re = (s / 2).re := by simp
  have hσ : 0 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsumσ : Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ ((s.re : ℝ) : ℂ).re := by
    simpa using hsum
  suffices hreal : MellinConvergent (psi p) (((s.re : ℝ) : ℂ) / 2) by
    unfold MellinConvergent at hreal ⊢
    rw [mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas] at hreal ⊢
    rwa [hre] at hreal
  -- for a real exponent all terms are positive: a divergent integral would have value `0`,
  -- but the value is `Γ_ℝ(σ) ζ_N(σ) ≠ 0`
  by_contra hnot
  have h0 : mellin (psi p) (((s.re : ℝ) : ℂ) / 2) = 0 := integral_undef hnot
  have h1 := mellin_psi p hpos hconv hσ hsumσ
  rw [h0] at h1
  have hterm : ∀ A : ι →₀ ℕ, (1 : ℂ) / ((val p A : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)
      = ((1 / (val p A) ^ s.re : ℝ) : ℂ) := by
    intro A
    rw [← Complex.ofReal_cpow (hpos A).le]
    push_cast
    rfl
  have hz : zetaN p ((s.re : ℝ) : ℂ) = ((∑' A : ι →₀ ℕ, 1 / (val p A) ^ s.re : ℝ) : ℂ) := by
    rw [zetaN, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hpos' : 0 < ∑' A : ι →₀ ℕ, 1 / (val p A) ^ s.re :=
    hsum.tsum_pos (fun A => by have := hpos A; positivity) 0
      (by have := hpos 0; positivity)
  rw [hz] at h1
  rcases mul_eq_zero.mp h1.symm with hG | hZ
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hσ hG
  · exact hpos'.ne' (Complex.ofReal_eq_zero.mp hZ)

end BeurlingHamburger
