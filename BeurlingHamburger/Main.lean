/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Final
public import BeurlingHamburger.Primes

/-!
# Beurling–Hamburger project: the characterization of the primes by the theta relation

`primes_iff_theta`: a family `p : ι → ℝ` enumerates the rational primes, each exactly once, if and
only if `p j > 1`, `∑_A n_A⁻² < ∞` and the theta function `θ x = c + 2 ∑_A exp (-π x n_A²)`
satisfies Jacobi's relation `θ(1/t) = √t · θ(t)` for some constant `c`.

* `⇐` is the rigidity theorem `primes_of_theta` (Ryavec's argument);
* `⇒` is Jacobi's identity `thetaRel_primeFam`, transported along the enumeration.

`primes_iff_jacobi` is the same statement written out with real numbers only.
-/

@[expose] public section

namespace BeurlingHamburger

open Real

variable {ι κ : Type*}

/-- `p` enumerates the rational primes, each exactly once. -/
def IsPrimeEnum (p : ι → ℝ) : Prop :=
  (∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧ Function.Injective p

theorem val_comp_equiv (q : κ → ℝ) (e : ι ≃ κ) (A : ι →₀ ℕ) :
    val (q ∘ e) A = val q (Finsupp.equivMapDomain e A) := by
  rw [val, val, Finsupp.prod_equivMapDomain]
  rfl

/-- Sums over generalized integers do not depend on the indexing of the generalized primes. -/
theorem tsum_val_comp_equiv {G : Type*} [AddCommMonoid G] [TopologicalSpace G] (q : κ → ℝ)
    (e : ι ≃ κ) (f : ℝ → G) :
    ∑' A : ι →₀ ℕ, f (val (q ∘ e) A) = ∑' B : κ →₀ ℕ, f (val q B) := by
  rw [← Equiv.tsum_eq (Finsupp.domCongr e).toEquiv fun B : κ →₀ ℕ => f (val q B)]
  exact tsum_congr fun A => by rw [val_comp_equiv]; rfl

theorem thetaRel_comp_equiv (q : κ → ℝ) (e : ι ≃ κ) (c : ℂ) :
    ThetaRel (q ∘ e) c ↔ ThetaRel q c := by
  simp only [ThetaRel, theta, tsum_val_comp_equiv]

theorem summable_comp_equiv (q : κ → ℝ) (e : ι ≃ κ) :
    (Summable fun A : ι →₀ ℕ => ((val (q ∘ e) A) ^ 2)⁻¹) ↔
      Summable fun B : κ →₀ ℕ => ((val q B) ^ 2)⁻¹ := by
  rw [← (Finsupp.domCongr e).toEquiv.summable_iff]
  refine summable_congr fun A => ?_
  rw [Function.comp_apply, val_comp_equiv]
  rfl

/-- An enumeration of the primes is the standard family up to reindexing. -/
theorem IsPrimeEnum.exists_equiv {p : ι → ℝ} (h : IsPrimeEnum p) :
    ∃ e : ι ≃ Nat.Primes, p = primeFam ∘ e := by
  obtain ⟨h1, h2, h3⟩ := h
  choose f hf hpf using h1
  let g : ι → Nat.Primes := fun j => ⟨f j, hf j⟩
  have hg : ∀ j, primeFam (g j) = p j := fun j => (hpf j).symm
  have hinj : Function.Injective g := fun i j hij => h3 (by rw [← hg, ← hg, hij])
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨j, hj⟩ := h2 q q.prop
    refine ⟨j, Subtype.ext ?_⟩
    have : ((f j : ℕ) : ℝ) = ((q : ℕ) : ℝ) := by rw [← hpf j, hj]
    exact_mod_cast this
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, funext fun j => (hg j).symm⟩

/-- An enumeration of the primes satisfies the theta relation with `c = 1`. -/
theorem IsPrimeEnum.thetaRel {p : ι → ℝ} (h : IsPrimeEnum p) :
    (∀ j, 1 < p j) ∧ (Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) ∧ ThetaRel p 1 := by
  obtain ⟨e, rfl⟩ := h.exists_equiv
  refine ⟨fun j => ?_, (summable_comp_equiv primeFam e).mpr summable_primeFam,
    (thetaRel_comp_equiv primeFam e 1).mpr thetaRel_primeFam⟩
  have := (e j).prop.one_lt
  simp only [Function.comp_apply, primeFam]
  exact_mod_cast this

/-- **The primes are characterized by the theta relation.** -/
theorem primes_iff_theta (p : ι → ℝ) :
    IsPrimeEnum p ↔
      (∀ j, 1 < p j) ∧ (Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) ∧ ∃ c : ℂ, ThetaRel p c :=
  ⟨fun h => ⟨h.thetaRel.1, h.thetaRel.2.1, 1, h.thetaRel.2.2⟩,
    fun ⟨hp, hconv, c, hθ⟩ => primes_of_theta p hp hconv c hθ⟩

/-- The theta relation with a real constant, written with real numbers only. -/
theorem thetaRel_ofReal_iff (p : ι → ℝ) (c : ℝ) :
    ThetaRel p (c : ℂ) ↔ ∀ t : ℝ, 0 < t →
      c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-π * (val p A) ^ 2 / t) =
        Real.sqrt t * (c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-π * t * (val p A) ^ 2)) := by
  have key : ∀ x : ℝ, theta p (c : ℂ) x =
      ((c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-(π * x * (val p A) ^ 2)) : ℝ) : ℂ) := by
    intro x
    simp only [theta, gauss_eq_ofReal, ← Complex.ofReal_tsum]
    push_cast
    rfl
  simp only [ThetaRel, key, ← Complex.ofReal_mul, Complex.ofReal_inj]
  refine forall₂_congr fun t ht => ?_
  have e1 : ∀ A : ι →₀ ℕ, -(π * (1 / t) * (val p A) ^ 2) = -π * (val p A) ^ 2 / t := fun A => by
    field_simp
  have e2 : ∀ A : ι →₀ ℕ, -(π * t * (val p A) ^ 2) = -π * t * (val p A) ^ 2 := fun A => by ring
  simp only [e1, e2]

/-- **The primes are characterized by Jacobi's identity** (real numbers only).  A family
`p : ι → ℝ` enumerates the rational primes, each exactly once, if and only if `p j > 1`,
`∑_A n_A⁻² < ∞`, and for some real `c` and all `t > 0`

  `c + 2 ∑_A exp (-π n_A² / t) = √t · (c + 2 ∑_A exp (-π t n_A²))`,

where `n_A = ∏ p j ^ A j` runs over all finite products of the `p j`, with multiplicity. -/
theorem primes_iff_jacobi (p : ι → ℝ) :
    ((∀ j, ∃ q : ℕ, q.Prime ∧ p j = q) ∧ (∀ q : ℕ, q.Prime → ∃ j, p j = q) ∧
        Function.Injective p) ↔
      (∀ j, 1 < p j) ∧ (Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) ∧
        ∃ c : ℝ, ∀ t : ℝ, 0 < t →
          c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-π * (val p A) ^ 2 / t) =
            Real.sqrt t * (c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-π * t * (val p A) ^ 2)) := by
  constructor
  · intro h
    have h' : IsPrimeEnum p := h
    refine ⟨h'.thetaRel.1, h'.thetaRel.2.1, 1, (thetaRel_ofReal_iff p 1).mp ?_⟩
    simpa using h'.thetaRel.2.2
  · rintro ⟨hp, hconv, c, hc⟩
    exact primes_of_theta p hp hconv c ((thetaRel_ofReal_iff p c).mpr hc)

end BeurlingHamburger
