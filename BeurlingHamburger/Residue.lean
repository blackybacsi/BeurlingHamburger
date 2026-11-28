/-
Copyright (c) 2026 Fekete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fekete
-/
module

public import Mathlib
public import BeurlingHamburger.Fejer

/-!
# Beurling–Hamburger project, Ryavec's route (block R6): every integer occurs exactly once

Once all `n_A` are integers (block R5), the left side `L` of equation (1) has period `i`, hence so
has the right side `R`.  Compare `δ R(δ + i m)` and `δ R(δ)` as `δ → 0+`:

* `δ R(δ) → c / π` (the pole of `c / (π t)` at `t = 0`),
* `δ R(δ + i m) → (1/π) · #{A | n_A = m}` (the pole of `t / (t² + m²)` at `t = i m`).

So every integer `m ≥ 1` is a generalized integer exactly `c` times.  Since `n_A = 1` only for the
empty product, `c = 1`: the generalized integers are the positive integers, each exactly once.
This is Hamburger's argument in the self-dual case.
-/

@[expose] public section

namespace BeurlingHamburger

open Complex Filter Topology Set

variable {ι : Type*}

/-- With integer frequencies the left side of equation (1) has period `i`. -/
theorem Lser_periodic {p : ι → ℝ} (hint : ∀ A : ι →₀ ℕ, ∃ k : ℤ, val p A = k) (c : ℂ) (δ : ℝ)
    (m : ℕ) : Lser p c ((δ : ℂ) + m * I) = Lser p c δ := by
  simp only [Lser]
  congr 2
  refine tsum_congr fun A => ?_
  obtain ⟨k, hk⟩ := hint A
  rw [show -(2 * (Real.pi : ℂ) * ((val p A : ℝ) : ℂ) * ((δ : ℂ) + m * I))
      = -(2 * (Real.pi : ℂ) * ((val p A : ℝ) : ℂ) * (δ : ℂ))
        + ((-(k * m) : ℤ) : ℂ) * (2 * Real.pi * I) by
    rw [hk]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `n² - |w|² ≤ |w² + n²|`. -/
theorem sub_sq_le_norm_sq_add_sq (w : ℂ) (n : ℝ) : n ^ 2 - ‖w‖ ^ 2 ≤ ‖w ^ 2 + (n : ℂ) ^ 2‖ := by
  have h1 := norm_sub_norm_le ((n : ℂ) ^ 2) (-(w ^ 2))
  rw [norm_neg, sub_neg_eq_add, add_comm, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h1
  exact h1

/-- A summable bound for the terms of `δ R(δ + i y)`, uniform in `0 < δ ≤ 1`. -/
theorem norm_res_term_le {δ y n : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hy : 0 ≤ y) (hn : 1 ≤ n) :
    ‖(δ : ℂ) * (((δ : ℂ) + y * I) / (((δ : ℂ) + y * I) ^ 2 + (n : ℂ) ^ 2))‖
      ≤ 2 * (y + 1) ^ 2 * (n ^ 2)⁻¹ := by
  set t : ℂ := (δ : ℂ) + y * I with ht
  have htre : t.re = δ := by simp [ht]
  have htn : ‖t‖ ≤ y + 1 := by
    have h := norm_add_le (δ : ℂ) ((y : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg hy] at h
    linarith
  have htpos : 0 < ‖t‖ := lt_of_lt_of_le hδ (by rw [← htre]; exact Complex.re_le_norm t)
  have hn2 : 0 < n ^ 2 := by positivity
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← mul_div_assoc]
  rcases le_or_gt (2 * (y + 1) ^ 2) (n ^ 2) with hbig | hsmall
  · -- far out
    have h1 := sub_sq_le_norm_sq_add_sq t n
    have h2 : ‖t‖ ^ 2 ≤ (y + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htn 2
    have h3 : n ^ 2 / 2 ≤ ‖t ^ 2 + (n : ℂ) ^ 2‖ := by linarith
    have h4 : δ * ‖t‖ ≤ y + 1 := by nlinarith [norm_nonneg t]
    have h5 := div_le_div₀ (by linarith : (0 : ℝ) ≤ y + 1) h4
      (by positivity : (0 : ℝ) < n ^ 2 / 2) h3
    refine h5.trans ?_
    rw [div_div_eq_mul_div, ← div_eq_mul_inv, div_le_div_iff_of_pos_right hn2]
    nlinarith
  · -- close in: `|t² + n²| = |t - i n| |t + i n| ≥ δ |t|`
    have h1 : δ ≤ ‖t - n * I‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [show (t - n * I).re = δ by simp [ht]]
      exact le_abs_self _
    have h2 : ‖t‖ ≤ ‖t + n * I‖ := by
      have e1 : t + n * I = (δ : ℂ) + ((y + n : ℝ) : ℂ) * I := by rw [ht]; push_cast; ring
      rw [e1, ht, Complex.norm_add_mul_I, Complex.norm_add_mul_I]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h3 : δ * ‖t‖ ≤ ‖t ^ 2 + (n : ℂ) ^ 2‖ := by
      rw [sq_add_sq_eq, norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (hδ.le.trans h1)
    have h4 : δ * ‖t‖ / ‖t ^ 2 + (n : ℂ) ^ 2‖ ≤ 1 :=
      div_le_one_of_le₀ h3 (norm_nonneg _)
    refine h4.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hn2]
    linarith

/-- **The residue comparison.** Every integer `m ≥ 1` is a generalized integer exactly `c`
times: `∑_A [n_A = m] · (1/2) = c / 2`. -/
theorem fiber_sum {p : ι → ℝ} {c : ℂ} (h : ThetaRel p c) (hp : ∀ j, 1 < p j)
    (hconv : Summable fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) (m : ℕ) (hm : 1 ≤ m) :
    ∑' A : ι →₀ ℕ, (if val p A = (m : ℝ) then (1 / 2 : ℂ) else 0) = c / 2 := by
  have hpos : ∀ A, 0 < val p A := val_pos p fun j => lt_trans one_pos (hp j)
  have hone : ∀ A, 1 ≤ val p A := one_le_val p fun j => (hp j).le
  have hint := val_isInt h hp hconv
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by
    have : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_ne_zero]
    linarith
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set f : ℝ → (ι →₀ ℕ) → ℂ := fun δ A =>
    (δ : ℂ) * (((δ : ℂ) + m * I) / (((δ : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)) with hf
  set g : ℝ → (ι →₀ ℕ) → ℂ := fun δ A =>
    (δ : ℂ) * ((δ : ℂ) / ((δ : ℂ) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)) with hg
  -- the identity `δ R(δ + i m) = δ R(δ)`, cleared of `π`
  have key : ∀ δ : ℝ, 0 < δ →
      c * δ / (2 * ((δ : ℂ) + m * I)) + ∑' A, f δ A = c / 2 + ∑' A, g δ A := by
    intro δ hδ
    have ht : 0 < ((δ : ℂ) + m * I).re := by simpa using hδ
    have hδre : 0 < ((δ : ℂ)).re := by simpa using hδ
    have e : Rser p c ((δ : ℂ) + m * I) = Rser p c δ :=
      (Lser_eq_Rser h hp hconv ht).symm.trans
        ((Lser_periodic hint c δ m).trans (Lser_eq_Rser h hp hconv hδre))
    simp only [Rser] at e
    have ht0 : (δ : ℂ) + m * I ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at ht
      exact lt_irrefl _ ht
    have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    simp only [hf, hg]
    rw [tsum_mul_left, tsum_mul_left]
    calc c * δ / (2 * ((δ : ℂ) + m * I)) + (δ : ℂ) * ∑' A : ι →₀ ℕ,
          ((δ : ℂ) + m * I) / (((δ : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)
        = (Real.pi * δ / 2) * (c / (Real.pi * ((δ : ℂ) + m * I)) + 2 / Real.pi * ∑' A : ι →₀ ℕ,
          ((δ : ℂ) + m * I) / (((δ : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)) := by
          field_simp
      _ = (Real.pi * δ / 2) * (c / (Real.pi * (δ : ℂ)) + 2 / Real.pi * ∑' A : ι →₀ ℕ,
          (δ : ℂ) / ((δ : ℂ) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2)) := by rw [e]
      _ = c / 2 + (δ : ℂ) * ∑' A : ι →₀ ℕ,
          (δ : ℂ) / ((δ : ℂ) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2) := by
          field_simp
  -- the limit of the pole term at `0`
  have T1 : Tendsto (fun δ : ℝ => c * δ / (2 * ((δ : ℂ) + m * I))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hca : ContinuousAt (fun δ : ℝ => c * δ / (2 * ((δ : ℂ) + m * I))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hmC])
    have := hca.tendsto
    simp only [Complex.ofReal_zero, mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the limit of the sum on the left: only the terms with `n_A = m` survive
  have T2 : Tendsto (fun δ : ℝ => ∑' A, f δ A) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' A : ι →₀ ℕ, (if val p A = (m : ℝ) then (1 / 2 : ℂ) else 0))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun A : ι →₀ ℕ => 2 * ((m : ℝ) + 1) ^ 2 * ((val p A) ^ 2)⁻¹)
      (hconv.mul_left _) (fun A => ?_) ?_
    · by_cases hAm : val p A = (m : ℝ)
      · simp only [hAm, ↓reduceIte]
        have hca : ContinuousAt (fun δ : ℝ => ((δ : ℂ) + m * I) / ((δ : ℂ) + 2 * m * I)) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hmC])
        have h0 := hca.tendsto
        have hv : (((0 : ℝ) : ℂ) + m * I) / (((0 : ℝ) : ℂ) + 2 * m * I) = 1 / 2 := by
          rw [Complex.ofReal_zero, zero_add, zero_add]
          field_simp
        rw [hv] at h0
        refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ' : (0 : ℝ) < δ := hδ
        have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ'.ne'
        have hd : (δ : ℂ) + 2 * m * I ≠ 0 := fun h0 => by
          have hre : ((δ : ℂ) + 2 * m * I).re = δ := by simp
          rw [h0, Complex.zero_re] at hre
          exact hδ'.ne' hre.symm
        have hsq : ((δ : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2
            = (δ : ℂ) * ((δ : ℂ) + 2 * m * I) := by
          rw [hAm]
          push_cast
          linear_combination ((m : ℂ) ^ 2) * Complex.I_sq
        simp only [hf]
        rw [hsq]
        field_simp
      · simp only [hAm, ↓reduceIte]
        have hne : (((0 : ℝ) : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2 ≠ 0 := by
          have e1 : (((0 : ℝ) : ℂ) + m * I) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2
              = (((val p A) ^ 2 - (m : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast
            linear_combination ((m : ℂ) ^ 2) * Complex.I_sq
          rw [e1, Complex.ofReal_ne_zero, sub_ne_zero]
          intro hsq
          exact hAm ((pow_left_inj₀ (hpos A).le (by positivity) two_ne_zero).mp hsq)
        have hca : ContinuousAt (fun δ : ℝ => f δ A) 0 := by
          simp only [hf]
          exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
        have h0 := hca.tendsto
        simp only [hf, Complex.ofReal_zero, zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ A
      have := norm_res_term_le hδ.1 hδ.2 (Nat.cast_nonneg m) (hone A)
      simpa only [hf, Complex.ofReal_natCast] using this
  -- the limit of the sum on the right
  have T3 : Tendsto (fun δ : ℝ => ∑' A, g δ A) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := g) (g := fun _ : ι →₀ ℕ => (0 : ℂ))
      (𝓕 := 𝓝[>] (0 : ℝ)) (bound := fun A : ι →₀ ℕ => ((val p A) ^ 2)⁻¹) hconv (fun A => ?_) ?_
    · simpa using this
    · have hne : (((0 : ℝ) : ℂ)) ^ 2 + ((val p A : ℝ) : ℂ) ^ 2 ≠ 0 := by
        have hn := hpos A
        rw [Complex.ofReal_zero, zero_pow two_ne_zero, zero_add, ← Complex.ofReal_pow,
          Complex.ofReal_ne_zero]
        positivity
      have hca : ContinuousAt (fun δ : ℝ => g δ A) 0 := by
        simp only [hg]
        exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
      have h0 := hca.tendsto
      simp only [hg, Complex.ofReal_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ A
      have hn := hone A
      have hδ0 : (0 : ℝ) < δ := hδ.1
      have e1 : g δ A = ((δ * (δ / (δ ^ 2 + (val p A) ^ 2)) : ℝ) : ℂ) := by
        simp only [hg]; push_cast; rfl
      rw [e1, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
        div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : δ * δ ≤ 1 := by nlinarith [hδ.2]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (val p A)), sq_nonneg δ]
  -- uniqueness of the limit
  have hEq : (fun δ : ℝ => c * δ / (2 * ((δ : ℂ) + m * I)) + ∑' A, f δ A)
      =ᶠ[𝓝[>] (0 : ℝ)] fun δ : ℝ => c / 2 + ∑' A, g δ A := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact key δ hδ
  have hl := tendsto_nhds_unique ((T1.add T2).congr' hEq) (tendsto_const_nhds.add T3)
  rw [zero_add, add_zero] at hl
  exact hl

end BeurlingHamburger
