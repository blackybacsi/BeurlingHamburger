/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Val

/-!
# Beurling–Hamburger project: real generalized integers, Gaussians and the theta function

For real generalized primes `p j` and generalized integers `n_A = val p A`:

* `n_A > 0` if all `p j > 0`, and `n_A ≥ 1` if all `p j ≥ 1`;
* `∑_A n_A⁻² < ∞` forces the index set of the `n_A` to be countable;
* `gauss x t = exp (-π x t²)` and `θ x = c + 2 ∑_A exp (-π x n_A²)`;
* `∑_A exp (-π δ n_A²) < ∞` for `δ > 0`.
-/

@[expose] public section

namespace BeurlingHamburger

variable {ι : Type*}

/-- Generalized integers built from positive generalized primes are positive. -/
theorem val_pos (p : ι → ℝ) (hp : ∀ j, 0 < p j) (A : ι →₀ ℕ) : 0 < val p A := by
  simp only [val, Finsupp.prod]
  exact Finset.prod_pos fun j _ => pow_pos (hp j) _

/-- Generalized integers built from generalized primes `≥ 1` are `≥ 1`. -/
theorem one_le_val (p : ι → ℝ) (hp : ∀ j, 1 ≤ p j) (A : ι →₀ ℕ) : 1 ≤ val p A := by
  simp only [val, Finsupp.prod]
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun j _ => one_le_pow₀ (hp j))

/-- `∑_A n_A⁻² < ∞` forces the index set of the generalized integers to be countable. -/
theorem countable_of_summable (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) : Countable (ι →₀ ℕ) := by
  have h1 := hconv.countable_support
  have h2 : Function.support (fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) = Set.univ := by
    ext A
    simp [(hpos A).ne']
  rw [h2] at h1
  exact Set.countable_univ_iff.mp h1

/-- The Gaussian `t ↦ exp (-π x t²)`. -/
noncomputable def gauss (x : ℝ) (t : ℝ) : ℂ := Complex.exp (-(Real.pi * x * t ^ 2 : ℝ))

theorem gauss_eq_ofReal (x t : ℝ) : gauss x t = ((Real.exp (-(Real.pi * x * t ^ 2)) : ℝ) : ℂ) := by
  rw [gauss, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The theta function `θ x = c + 2 ∑_A exp (-π x n_A²)`. -/
noncomputable def theta (p : ι → ℝ) (c : ℂ) (x : ℝ) : ℂ :=
  c + 2 * ∑' A : ι →₀ ℕ, gauss x (val p A)

/-- The theta relation `θ(1/t) = √t · θ(t)` for all `t > 0`, where
`θ x = c + 2 ∑_A exp (-π x n_A²)`. -/
def ThetaRel (p : ι → ℝ) (c : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → theta p c (1 / t) = ((Real.sqrt t : ℝ) : ℂ) * theta p c t

/-- The imaginary part of `θ` is that of the constant: the Gaussian sum is real. -/
theorem theta_im (p : ι → ℝ) (c : ℂ) (x : ℝ) : (theta p c x).im = c.im := by
  simp only [theta, gauss_eq_ofReal, ← Complex.ofReal_tsum]
  simp

/-- The constant in the theta relation is real: compare imaginary parts at `t = 4`. -/
theorem ThetaRel.exists_real {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) : ∃ cr : ℝ, c = (cr : ℂ) := by
  have h4 := congrArg Complex.im (h 4 (by norm_num))
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Complex.im_ofReal_mul, theta_im, theta_im, hs] at h4
  exact ⟨c.re, Complex.ext rfl (by simp; linarith)⟩

theorem exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

/-- `∑_A exp (-π δ n_A²) < ∞` for `δ > 0`. -/
theorem summable_exp_sq (p : ι → ℝ) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun A : ι →₀ ℕ => Real.exp (-(Real.pi * δ * (val p A) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun A => (Real.exp_pos _).le) (fun A => ?_)
    (hconv.mul_left (Real.pi * δ)⁻¹)
  have h2 : 0 < (val p A) ^ 2 := pow_pos (hpos A) 2
  have h := exp_neg_le_inv (y := Real.pi * δ * (val p A) ^ 2) (by positivity)
  rwa [mul_inv] at h

end BeurlingHamburger
