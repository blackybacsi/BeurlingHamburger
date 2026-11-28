/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.PsiFE
public import BeurlingHamburger.Final

/-!
# Beurling–Hamburger project: the main theorem in its classical form (functional equation)

A corollary of the theta form `primes_of_theta`: if the zeta function `ζ_N s = ∑_A n_A^{-s}` of
the generalized primes `p j > 1` continues to the plane with at most a simple pole at `s = 1`,
`E(s) = (s - 1) ζ_N(s)` is entire of finite order, and `Λ(s) = π^{-s/2} Γ(s/2) ζ_N(s)` satisfies
`Λ(s) = Λ(1 - s)`, then the `p j` are exactly the rational primes, each occurring once.

The functional equation enters only through the theta relation (step L0a, `theta_of_FE`).  Two
versions are given: `primes_of_FE` with the hypotheses `FEHyp` that the proof uses, and
`primes_of_FE_classical` with the hypotheses in their customary form.  No normalization of the
residue is assumed.
-/

@[expose] public section

namespace BeurlingHamburger

open Complex

variable {ι : Type*}

/-- The functional equation gives the theta relation with `c = E 1`. -/
theorem thetaRel_of_FE {p : ι → ℝ} {E : ℂ → ℂ} (h : FEHyp p E) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) : ThetaRel p (E 1) :=
  fun t ht => theta_of_FE h (val_pos p fun j => lt_trans one_pos (hp j)) hconv t ht

/-- **Main theorem, functional equation form, minimal hypotheses.**  If the zeta function of the
generalized primes `p j > 1` satisfies Riemann's functional equation (`FEHyp`), then the `p j` are
exactly the rational primes, each occurring once. -/
theorem primes_of_FE (p : ι → ℝ) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹)
    (E : ℂ → ℂ) (hFE : FEHyp p E) :
    (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
      Function.Injective p :=
  primes_of_theta p hp hconv (E 1) (thetaRel_of_FE hFE hp hconv)

/-- **Main theorem (Beurling–Hamburger rigidity), hypotheses in the customary form.**

* `hsum`: the Dirichlet series `ζ_N(s) = ∑_A n_A^{-s}` converges absolutely for `Re s > 1`;
* `hE`, `hζ`: `E` is entire and `E(s) = (s - 1) ζ_N(s)` for `Re s > 1`, i.e. `ζ_N` continues
  meromorphically to the plane with at most a simple pole at `s = 1`;
* `hord`: `E` has finite order;
* `hfe`: the functional equation `Λ(s) = Λ(1 - s)` for `Λ(s) = π^{-s/2} Γ(s/2) ζ_N(s)`, stated
  in the critical strip `0 < Re s < 1` (elsewhere it follows by analytic continuation; Mathlib's
  `Γ` takes the value `0` at its poles, so the equation is not asserted there). -/
theorem primes_of_FE_classical (p : ι → ℝ) (hp : ∀ j, 1 < p j)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ σ)
    (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (hζ : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * zetaN p s)
    (hord : ∃ C : ℝ, ∃ k : ℕ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ k))
    (hfe : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      Gammaℝ s * E s / (s - 1) = Gammaℝ (1 - s) * E (1 - s) / (-s)) :
    (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
      Function.Injective p := by
  have hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹ := by
    refine (hsum 2 (by norm_num)).congr fun A => ?_
    rw [Real.rpow_two, one_div]
  obtain ⟨C, k, hCk⟩ := hord
  exact primes_of_FE p hp hconv E
    { diff := hE
      line := fun s hs => hζ s (by rw [hs]; norm_num)
      order := ⟨C, k, fun s _ _ => hCk s⟩
      fe := hfe }

end BeurlingHamburger
