/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Val

/-!
# Beurling–Hamburger project: step L9

(generalized integers = ℕ with unique factorization ⇒ the generalized primes are the primes).
-/

@[expose] public section

namespace BeurlingHamburger

variable {ι : Type*}

/-- **L9.** Let `p : ι → ℝ` be generalized primes with unique factorization (`val p` injective)
whose generalized integers are exactly the positive integers. Then every `p j` is a rational
prime, every rational prime is some `p j`, and no prime is repeated. -/
theorem primes_of_genInts_eq_nat (p : ι → ℝ)
    (hinj : Function.Injective (val p))
    (hrange : ∀ x : ℝ, (∃ A, val p A = x) ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = x) :
    (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
      Function.Injective p := by
  classical
  have hsingle : ∀ j, val p (Finsupp.single j 1) = p j := by
    intro j
    simp [val]
  have hzero : val p 0 = 1 := by simp [val]
  have hpinj : Function.Injective p := by
    intro i j hij
    have : Finsupp.single i 1 = Finsupp.single j 1 := hinj (by rw [hsingle, hsingle, hij])
    exact Finsupp.single_left_injective one_ne_zero this
  refine ⟨?_, ?_, hpinj⟩
  · intro j
    obtain ⟨n, hn1, hn⟩ := (hrange (p j)).mp ⟨_, hsingle j⟩
    refine ⟨n, ?_, hn.symm⟩
    -- `n ≠ 1`, otherwise `single j 1` and `0` have the same value
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge 1 n with h | h
      · exact h
      · have h1 : n = 1 := le_antisymm h hn1
        have : Finsupp.single j 1 = (0 : ι →₀ ℕ) :=
          hinj (by rw [hsingle, hzero, ← hn, h1]; simp)
        simp at this
    by_contra hnp
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn2).mp hnp
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; omega
      · exact h
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; omega
      · exact h
    obtain ⟨A, hA⟩ := (hrange a).mpr ⟨a, ha1, rfl⟩
    obtain ⟨B, hB⟩ := (hrange b).mpr ⟨b, hb1, rfl⟩
    have hAB : A + B = Finsupp.single j 1 := by
      apply hinj
      rw [val_add, hA, hB, hsingle, ← hn, ← hab]
      push_cast
      ring
    have hj : A j + B j = 1 := by
      have := DFunLike.congr_fun hAB j
      simpa using this
    have hoff : ∀ i, i ≠ j → A i = 0 ∧ B i = 0 := by
      intro i hi
      have := DFunLike.congr_fun hAB i
      simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hi, ↓reduceIte] at this
      omega
    rcases Nat.eq_zero_or_pos (A j) with hAj | hAj
    · -- `A = 0`, so `a = 1` and `b = n`
      have hA0 : A = 0 := by
        ext i
        by_cases hi : i = j
        · simpa [hi] using hAj
        · simpa using (hoff i hi).1
      have : (a : ℝ) = 1 := by rw [← hA, hA0, hzero]
      have ha' : a = 1 := by exact_mod_cast this
      subst ha'
      omega
    · have hB0 : B = 0 := by
        ext i
        by_cases hi : i = j
        · have : B j = 0 := by omega
          simpa [hi] using this
        · simpa using (hoff i hi).2
      have : (b : ℝ) = 1 := by rw [← hB, hB0, hzero]
      have hb' : b = 1 := by exact_mod_cast this
      subst hb'
      omega
  · intro q hq
    obtain ⟨A, hA⟩ := (hrange q).mpr ⟨q, hq.one_lt.le, rfl⟩
    have hA0 : A ≠ 0 := by
      rintro rfl
      rw [hzero] at hA
      have : q = 1 := by exact_mod_cast hA.symm
      exact hq.one_lt.ne' this
    obtain ⟨j, hj⟩ : ∃ j, A j ≠ 0 := by
      by_contra hall
      exact hA0 (Finsupp.ext fun i => by_contra fun h => hall ⟨i, h⟩)
    -- split off one factor `p j`
    obtain ⟨A', hA'⟩ : ∃ A' : ι →₀ ℕ, A = Finsupp.single j 1 + A' := by
      refine ⟨A - Finsupp.single j 1, ?_⟩
      ext i
      by_cases hi : i = j
      · subst hi
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Ne.symm hi]
    obtain ⟨n, hn1, hn⟩ := (hrange (p j)).mp ⟨_, hsingle j⟩
    obtain ⟨m, hm1, hm⟩ := (hrange (val p A')).mp ⟨A', rfl⟩
    have hprod : (q : ℝ) = n * m := by
      rw [← hA, hA', val_add, hsingle, hn, hm]
    have hprod' : q = n * m := by exact_mod_cast hprod
    have hn_ne : n ≠ 1 := by
      rintro rfl
      have : Finsupp.single j 1 = (0 : ι →₀ ℕ) :=
        hinj (by rw [hsingle, hzero, ← hn]; simp)
      simp at this
    have hdvd : n ∣ q := ⟨m, hprod'⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · exact absurd h hn_ne
    · exact ⟨j, by rw [← hn, h]⟩

end BeurlingHamburger

