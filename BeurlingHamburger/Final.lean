/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.L9
public import BeurlingHamburger.Residue

/-!
# Beurling–Hamburger project: the main theorem in theta form

Let `p j > 1` be generalized primes (Beurling primes), `n_A = ∏ p j ^ A j` the generalized
integers, with `∑_A n_A⁻² < ∞`, and `θ x = c + 2 ∑_A exp (-π x n_A²)`.  If `θ` satisfies Jacobi's
relation `θ(1/t) = √t · θ(t)` for all `t > 0` (`ThetaRel`), then the `p j` are exactly the rational
primes, each occurring once (`primes_of_theta`).  No value of the constant `c` is assumed: `c = 1`
is a consequence (`const_eq_one`).

The proof follows C. Ryavec, *The analytic continuation of Euler products with applications to
asymptotic formulae*, Illinois J. Math. 17 (1973), 608–618, Theorem 1:

* theta relation ⇒ equation (1) on `Re t > 0` (blocks R1–R3, `Lser_eq_Rser`);
* Fejér weight ⇒ every `n_A` is an integer (blocks R4–R5, `val_isInt`);
* periodicity and residues ⇒ every integer `m ≥ 1` occurs exactly once (block R6, `fiber_sum`);
* unique factorization of `ℕ` ⇒ the `p j` are the primes (step L9).
-/

@[expose] public section

namespace BeurlingHamburger

open Complex

variable {ι : Type*}

/-- Only the empty product has value `1`. -/
theorem val_eq_one_iff (p : ι → ℝ) (hp : ∀ j, 1 < p j) (A : ι →₀ ℕ) : val p A = 1 ↔ A = 0 := by
  constructor
  · intro h1
    by_contra hA
    obtain ⟨j, hj⟩ : ∃ j, A j ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hA (Finsupp.ext hno)
    have hle : Finsupp.single j 1 ≤ A :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
    have hv := val_add p (Finsupp.single j 1) (A - Finsupp.single j 1)
    rw [add_tsub_cancel_of_le hle] at hv
    have hsingle : val p (Finsupp.single j 1) = p j := by simp [val]
    have hrest := one_le_val p (fun j => (hp j).le) (A - Finsupp.single j 1)
    rw [hsingle, h1] at hv
    nlinarith [hp j]
  · rintro rfl
    simp [val]

/-- The constant is `c = 1`. -/
theorem const_eq_one {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) : c = 1 := by
  have h1 := fiber_sum h hp hconv 1 le_rfl
  have hs : ∑' A : ι →₀ ℕ, (if val p A = ((1 : ℕ) : ℝ) then (1 / 2 : ℂ) else 0) = 1 / 2 := by
    rw [tsum_eq_single (0 : ι →₀ ℕ) fun A hA => ?_]
    · simp [val]
    · rw [Nat.cast_one]
      exact ite_eq_right ((val_eq_one_iff p hp A).not.mpr hA)
  rw [hs] at h1
  linear_combination (-2 : ℂ) * h1

/-- **Every integer `m ≥ 1` is a generalized integer in exactly one way.** -/
theorem existsUnique_val_eq {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (m : ℕ) (hm : 1 ≤ m) :
    ∃! A : ι →₀ ℕ, val p A = (m : ℝ) := by
  classical
  have hs := fiber_sum h hp hconv m hm
  rw [const_eq_one h hp hconv] at hs
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the fibre over `m` is finite
  have hfin : {A : ι →₀ ℕ | val p A = (m : ℝ)}.Finite := by
    have hev := hconv.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < ((m : ℝ) ^ 2)⁻¹ by positivity))
    refine (Filter.eventually_cofinite.mp hev).subset fun A hA => ?_
    have hA' : val p A = (m : ℝ) := hA
    simp only [Set.mem_ofPred_eq, hA', lt_irrefl, not_false_eq_true]
  -- its cardinality is `1`
  have hsum : ∑' A : ι →₀ ℕ, (if val p A = (m : ℝ) then (1 / 2 : ℂ) else 0)
      = (hfin.toFinset.card : ℂ) * (1 / 2) := by
    rw [tsum_eq_sum (s := hfin.toFinset) fun A hA =>
      ite_eq_right (by simpa using hA),
      Finset.sum_congr rfl fun A hA => ite_eq_left (by simpa using hA),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hs
  have hcard : hfin.toFinset.card = 1 := by
    have : (hfin.toFinset.card : ℂ) = 1 := by linear_combination (2 : ℂ) * hs
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ B : ι →₀ ℕ, val p B = (m : ℝ) ↔ B = a := by
    intro B
    have : B ∈ hfin.toFinset ↔ B ∈ ({a} : Finset (ι →₀ ℕ)) := by rw [ha]
    simpa using this
  exact ⟨a, (hmem a).mpr rfl, fun B hB => (hmem B).mp hB⟩

/-- **Main theorem (Beurling–Hamburger rigidity), theta form.**  If the theta function of the
generalized primes `p j > 1` satisfies Jacobi's relation `θ(1/t) = √t · θ(t)` (`ThetaRel`), then
the `p j` are exactly the rational primes, each occurring once. -/
theorem primes_of_theta (p : ι → ℝ) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹)
    (c : ℂ) (hθ : ThetaRel p c) :
    (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
      Function.Injective p := by
  have hone : ∀ A, 1 ≤ val p A := one_le_val p fun j => (hp j).le
  have huniq := existsUnique_val_eq hθ hp hconv
  -- every generalized integer is a natural number `≥ 1`
  have hnat : ∀ A : ι →₀ ℕ, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) = val p A := by
    intro A
    obtain ⟨k, hk⟩ := val_isInt hθ hp hconv A
    have hk1 : (1 : ℤ) ≤ k := by
      have := hone A
      rw [hk] at this
      exact_mod_cast this
    refine ⟨k.toNat, by omega, ?_⟩
    rw [hk]
    have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  refine primes_of_genInts_eq_nat p ?_ ?_
  · intro A B hAB
    obtain ⟨m, hm, hmA⟩ := hnat A
    exact (huniq m hm).unique hmA.symm (by rw [← hAB]; exact hmA.symm)
  · intro x
    constructor
    · rintro ⟨A, rfl⟩
      exact hnat A
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨A, hA, -⟩ := huniq n hn
      exact ⟨A, hA⟩

end BeurlingHamburger
