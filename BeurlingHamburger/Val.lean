/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Beurling–Hamburger project: generalized integers

The "generalized primes" are an arbitrary family `p : ι → M` in a commutative monoid, a
factorization is an exponent vector `A : ι →₀ ℕ`, and its value is the generalized integer
`val p A = ∏ j, p j ^ A j`.
-/

@[expose] public section

namespace BeurlingHamburger

variable {ι M : Type*} [CommMonoid M]

/-- The generalized integer with exponent vector `A`: `∏ j, p j ^ A j`. -/
def val (p : ι → M) (A : ι →₀ ℕ) : M :=
  A.prod fun j e => p j ^ e

theorem val_add (p : ι → M) (A B : ι →₀ ℕ) :
    val p (A + B) = val p A * val p B :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

end BeurlingHamburger
