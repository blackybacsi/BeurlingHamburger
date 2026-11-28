/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
import BeurlingHamburger

/-!
# The main theorems, restated in one place

This file proves nothing new.  It restates the two main theorems by hand, with every hypothesis
written out, so that a reader can check what is claimed without opening the library, and it prints
the axioms they depend on.

1. `primes_characterization`: the theta form, an equivalence, with real numbers only.
2. `beurling_hamburger_classical`: the classical form with the functional equation (a corollary).

Check with `lake env lean MainTheorems.lean`.
-/

open BeurlingHamburger Complex

variable {ι : Type*}

/-- **The primes are characterized by Jacobi's identity.**
Here `n_A = val p A = ∏ j, p j ^ A j` runs over all finite products of the `p j`, counted with
multiplicity (`A : ι →₀ ℕ` is an exponent vector). -/
theorem primes_characterization (p : ι → ℝ) :
    -- `p` enumerates exactly the rational primes, each of them once
    ((∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
        Function.Injective p)
      ↔
    -- every `p j > 1`, the series `∑ n_A⁻²` converges,
    (∀ j, 1 < p j) ∧ (Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) ∧
      -- and for some real `c` the theta relation holds for all `t > 0`
      ∃ c : ℝ, ∀ t : ℝ, 0 < t →
        c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-Real.pi * (val p A) ^ 2 / t) =
          Real.sqrt t * (c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-Real.pi * t * (val p A) ^ 2)) :=
  primes_iff_jacobi p

/-- **Beurling–Hamburger rigidity, classical form** (a corollary of the theta form). -/
theorem beurling_hamburger_classical
    -- the generalized primes: `p j > 1`
    (p : ι → ℝ) (hp : ∀ j, 1 < p j)
    -- the Dirichlet series `ζ_N(s) = ∑ n_A^{-s}` converges absolutely for `Re s > 1`
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun A : ι →₀ ℕ => 1 / (val p A) ^ σ)
    -- `E(s) = (s - 1) ζ_N(s)` is entire of finite order
    (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (hζ : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * zetaN p s)
    (hord : ∃ C : ℝ, ∃ k : ℕ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ k))
    -- the functional equation `Λ(s) = Λ(1 - s)`, `Λ(s) = π^{-s/2} Γ(s/2) ζ_N(s)`
    (hfe : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      Gammaℝ s * E s / (s - 1) = Gammaℝ (1 - s) * E (1 - s) / (-s)) :
    -- every `p j` is a prime, every prime occurs, none of them twice
    (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
      Function.Injective p :=
  primes_of_FE_classical p hp hsum E hE hζ hord hfe

#check @primes_characterization
#print axioms primes_characterization
#print axioms beurling_hamburger_classical

-- the two directions of the equivalence
#check @primes_of_theta
#check @thetaRel_primeFam
#print axioms primes_of_theta
#print axioms thetaRel_primeFam
