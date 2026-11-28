/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Shift

/-!
# Beurling–Hamburger project, step L0a (block F, part 3): the functional equation of `ψ`

Letting `T → ∞` in Cauchy's theorem for `R` on the rectangle `[-1/2, 1] × [-T, T]`:

  `ψ x = x^{-1/2} ψ (1/x) + (E 1 / 2) (x^{-1/2} - 1)`   for all `x > 0`.
-/

@[expose] public section

namespace BeurlingHamburger

open MeasureTheory Set Complex Filter Topology

variable {ι : Type*} {p : ι → ℝ} {E : ℂ → ℂ}

/-- `H (1/2) = E 1 / 2`. -/
theorem Hfun_half (E : ℂ → ℂ) : Hfun E (1 / 2) = E 1 / 2 := by
  unfold Hfun
  have e1 : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  have e2 : Gamma ((1 / 2 : ℂ) + 1) = (1 / 2) * Gamma (1 / 2) := Gamma_add_one _ (by norm_num)
  have e3 : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ pi_ne_zero']
    simp
  rw [e1, e2, Gamma_one_half_eq]
  linear_combination (E 1 / 2) * e3

/-- The residue at `w = 1/2`. -/
theorem Kfun_half (E : ℂ → ℂ) (x : ℝ) :
    Kfun E x (1 / 2) = (x : ℂ) ^ (-(1 / 2 : ℂ)) * (E 1 / 2) := by
  rw [Kfun, Hfun_half]

/-- The residue at `w = 0`; here the symmetry `H 0 = H (1/2)` is used. -/
theorem Kfun_zero (h : FEHyp p E) (x : ℝ) : Kfun E x 0 = E 1 / 2 := by
  have hs := Hfun_symm h (w := 0) (by norm_num) (by norm_num)
  rw [Kfun, neg_zero, cpow_zero, one_mul, hs, sub_zero, Hfun_half]

/-- **Block F: the functional equation of `ψ`.** -/
theorem psi_functional_equation (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) {x : ℝ} (hx : 0 < x) :
    psi p x = (x : ℂ) ^ (-(1 / 2 : ℂ)) * psi p (1 / x)
      + E 1 / 2 * ((x : ℂ) ^ (-(1 / 2 : ℂ)) - 1) := by
  -- the four sides of the rectangle, as `T → ∞`
  have t1 : Tendsto (fun T : ℝ => ∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) :=
    tendsto_horizontal h hpos hconv hx (fun T => -T) (fun T => abs_neg T)
  have t2 : Tendsto (fun T : ℝ => ∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + (T : ℂ) * I))
      atTop (𝓝 0) :=
    tendsto_horizontal h hpos hconv hx (fun T => T) (fun T => rfl)
  have t3 := (tendsto_right h hpos hconv hx).const_mul I
  have t4 := (tendsto_left h hpos hconv hx).const_mul I
  have tall := ((t1.sub t2).add t3).sub t4
  have hz : (fun T : ℝ => (∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + ((-T : ℝ) : ℂ) * I))
      - (∫ u in (-1 / 2 : ℝ)..1, Rfun E x (u + (T : ℂ) * I))
      + I * (∫ y in (-T)..T, Rfun E x (1 + y * I))
      - I * (∫ y in (-T)..T, Rfun E x (-1 / 2 + y * I))) = fun _ => 0 :=
    funext fun T => rect_Rfun h.diff hx T
  rw [hz] at tall
  have key := tendsto_nhds_unique tendsto_const_nhds tall
  rw [Kfun_half, Kfun_zero h] at key
  -- solve for `ψ x`
  have hI : I * ((2 * Real.pi * psi p x - (x : ℂ) ^ (-(1 / 2 : ℂ)) * (E 1 / 2) * Real.pi
        + E 1 / 2 * Real.pi)
      - ((x : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi * psi p (1 / x))
        - (x : ℂ) ^ (-(1 / 2 : ℂ)) * (E 1 / 2) * (-(Real.pi : ℂ))
        + E 1 / 2 * (-(Real.pi : ℂ)))) = 0 := by
    linear_combination -key
  have hL := (mul_eq_zero.mp hI).resolve_left I_ne_zero
  have h2pi : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero'
  apply mul_left_cancel₀ h2pi
  linear_combination hL

/-- `(1/t)^{-1/2} = √t` for `t > 0`. -/
theorem inv_cpow_neg_half {t : ℝ} (ht : 0 < t) :
    (((1 / t : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt t : ℝ) : ℂ) := by
  have h1 : (-(1 / 2 : ℂ)) = (((-(1 / 2) : ℝ)) : ℂ) := by push_cast; ring
  rw [h1, ← ofReal_cpow (by positivity)]
  congr 1
  rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow ht.le, inv_inv, Real.sqrt_eq_rpow]

/-- **Step L0a: the functional equation implies the theta relation**, with `c = E 1`
(the residue of `ζ_N` at `s = 1`). -/
theorem theta_of_FE {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) (hpos : ∀ A, 0 < val p A)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (t : ℝ) (ht : 0 < t) :
    theta p (E 1) (1 / t) = ((Real.sqrt t : ℝ) : ℂ) * theta p (E 1) t := by
  have hpsi := psi_functional_equation h hpos hconv (x := 1 / t) (by positivity)
  rw [inv_cpow_neg_half ht, one_div_one_div] at hpsi
  rw [theta_eq_psi, theta_eq_psi, hpsi]
  ring

end BeurlingHamburger
