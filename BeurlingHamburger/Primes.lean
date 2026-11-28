/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Theta

/-!
# Beurling–Hamburger project: the rational primes satisfy the theta relation

The converse of the main theorem.  For the family of all rational primes, the generalized integers
are the positive integers, each exactly once (unique factorization), so
`θ x = 1 + 2 ∑_{n ≥ 1} exp (-π x n²) = ∑_{n ∈ ℤ} exp (-π x n²)`, and the theta relation is Jacobi's
identity (`Real.tsum_exp_neg_mul_int_sq`, proved in Mathlib by Poisson summation).
-/

@[expose] public section

namespace BeurlingHamburger

open Real

/-- The family of all rational primes, as real numbers. -/
def primeFam : Nat.Primes → ℝ := fun q => ((q : ℕ) : ℝ)

/-- An exponent vector on the primes, as a multiset of primes. -/
noncomputable def toPM (A : Nat.Primes →₀ ℕ) : PrimeMultiset := Finsupp.toMultiset A

theorem toPM_zero : toPM 0 = 0 := Finsupp.toMultiset_zero

theorem toPM_add (A B : Nat.Primes →₀ ℕ) : toPM (A + B) = toPM A + toPM B :=
  map_add Finsupp.toMultiset A B

theorem toPM_single (q : Nat.Primes) (k : ℕ) :
    toPM (Finsupp.single q k) = k • PrimeMultiset.ofPrime q :=
  Finsupp.toMultiset_single q k

/-- Unique factorization: exponent vectors on the primes correspond to positive integers. -/
noncomputable def factEquiv : (Nat.Primes →₀ ℕ) ≃ ℕ+ :=
  (Multiset.toFinsupp (α := Nat.Primes)).symm.toEquiv.trans PNat.factorMultisetEquiv.symm

theorem factEquiv_apply (A : Nat.Primes →₀ ℕ) : factEquiv A = (toPM A).prod := rfl

/-- The value of an exponent vector on the primes is the corresponding positive integer. -/
theorem val_primeFam (A : Nat.Primes →₀ ℕ) : val primeFam A = ((factEquiv A : ℕ) : ℝ) := by
  induction A using Finsupp.induction_linear with
  | zero => rw [factEquiv_apply, toPM_zero, PrimeMultiset.prod_zero]; simp [val]
  | add A B hA hB =>
    rw [val_add, hA, hB, factEquiv_apply, factEquiv_apply, factEquiv_apply, toPM_add,
      PrimeMultiset.prod_add]
    push_cast
    rfl
  | single q k =>
    rw [factEquiv_apply, toPM_single, PrimeMultiset.prod_smul, PrimeMultiset.prod_ofPrime]
    simp [val, primeFam, Nat.Primes.coe_pnat_nat]

theorem summable_exp_neg_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-π * a * (n : ℝ) ^ 2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * a)).mpr (by simpa using ha)
  have h2 : (fun n : ℤ => jacobiTheta₂_term n 0 (Complex.I * a)) =
      fun n : ℤ => ((Real.exp (-π * a * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    funext n
    rw [jacobiTheta₂_term]
    push_cast
    congr 1
    linear_combination (π : ℂ) * a * (n : ℂ) ^ 2 * Complex.I_sq
  rw [h2] at h
  exact Complex.summable_ofReal.mp h

/-- For the primes, `∑_A f(n_A) = ∑_{n ≥ 1} f(n)`. -/
theorem tsum_val_primeFam {G : Type*} [AddCommMonoid G] [TopologicalSpace G] (f : ℝ → G) :
    ∑' A : Nat.Primes →₀ ℕ, f (val primeFam A) = ∑' n : ℕ+, f ((n : ℕ) : ℝ) := by
  rw [← Equiv.tsum_eq factEquiv fun n : ℕ+ => f ((n : ℕ) : ℝ)]
  exact tsum_congr fun A => by rw [val_primeFam]

/-- `∑_A n_A⁻² < ∞` for the primes. -/
theorem summable_primeFam : Summable fun A : Nat.Primes →₀ ℕ => ((val primeFam A) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ+ => (((n : ℕ) : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).subtype _
  refine (factEquiv.summable_iff.mpr h).congr fun A => ?_
  rw [Function.comp_apply, val_primeFam]

/-- For the primes, `θ x = ∑_{n ∈ ℤ} exp (-π x n²)` (with `c = 1`). -/
theorem theta_primeFam {x : ℝ} (hx : 0 < x) :
    theta primeFam 1 x = ((∑' n : ℤ, Real.exp (-π * x * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
  have heven : Function.Even fun n : ℤ => Real.exp (-π * x * (n : ℝ) ^ 2) := fun n => by simp
  have hsum : ∑' n : ℕ+, gauss x ((n : ℕ) : ℝ) =
      ((∑' n : ℕ+, Real.exp (-π * x * (((n : ℕ+) : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [gauss_eq_ofReal]
    congr 2
    push_cast
    ring
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_exp_neg_int_sq hx), theta,
    tsum_val_primeFam, hsum]
  simp

/-- **The converse: the rational primes satisfy the theta relation**, with `c = 1`.  This is
Jacobi's identity `∑_n exp (-π n²/t) = √t ∑_n exp (-π t n²)`. -/
theorem thetaRel_primeFam : ThetaRel primeFam 1 := by
  intro t ht
  rw [theta_primeFam ht, theta_primeFam (one_div_pos.mpr ht), ← Complex.ofReal_mul,
    Real.tsum_exp_neg_mul_int_sq (one_div_pos.mpr ht)]
  congr 1
  have h1 : (1 : ℝ) / (1 / t) ^ (1 / 2 : ℝ) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, one_div, one_div, Real.inv_rpow ht.le, inv_inv]
  rw [h1]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  field_simp

end BeurlingHamburger
