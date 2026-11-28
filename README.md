# BeurlingHamburger

A Lean 4 / Mathlib formalization of one theorem:

> A family of real numbers `p j > 1` is an enumeration of the rational primes (each prime exactly
> once) **if and only if** the theta function built from all finite products of the `p j`
> satisfies Jacobi's identity.

Complete, with no `sorry`. The main theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

**The mathematics is not new.** One direction is a 1973 theorem of C. Ryavec, the other is
Jacobi's identity. What this repository adds is a machine-checked proof and this particular way of
stating the result. See [What is known](#what-is-known-and-what-is-not-claimed).

## The theorem

For `p : ι → ℝ` and an exponent vector `A : ι →₀ ℕ` write `n_A = val p A = ∏ j, p j ^ A j`. These
are the "generalized integers" of Beurling: all finite products of the `p j`, counted with
multiplicity.

```lean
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
          Real.sqrt t * (c + 2 * ∑' A : ι →₀ ℕ, Real.exp (-Real.pi * t * (val p A) ^ 2))
```

In words: the `p j` are exactly the primes if and only if, for some constant `c` and all `t > 0`,

$$c+2\sum_A e^{-\pi n_A^2/t}\;=\;\sqrt t\,\Bigl(c+2\sum_A e^{-\pi t\,n_A^2}\Bigr).$$

The statement uses real numbers only and one definition of ours (`val`). The value of `c` is not
assumed; `c = 1` is a consequence.

This is `primes_iff_jacobi` in `BeurlingHamburger/Main.lean`; `MainTheorems.lean` restates it by
hand, as above, and prints its axioms.

- **`⇐` (rigidity)** is `primes_of_theta`. The proof follows Ryavec's argument: a Laplace
  transform of the theta relation, analytic continuation to a half-plane, a Fejér weight that
  forces every `n_A` to be an integer, and a comparison of residues that forces every positive
  integer to occur exactly once.
- **`⇒` (the primes do satisfy it)** is `thetaRel_primeFam`: by unique factorization the `n_A` are
  the positive integers, each once, and the relation is Jacobi's identity, which Mathlib proves by
  Poisson summation (`Real.tsum_exp_neg_mul_int_sq`).

Because both directions are proved, the hypotheses of the rigidity theorem are known to be
satisfiable: the statement cannot be vacuous.

### The classical form

The same rigidity statement with Riemann's functional equation in place of the theta relation is
kept as a corollary (`primes_of_FE_classical`, restated as `beurling_hamburger_classical`): if the
Beurling zeta function `ζ_N(s) = ∑_A n_A^{-s}` converges absolutely for `Re s > 1`, if
`(s - 1) ζ_N(s)` extends to an entire function of finite order, and if
`π^{-s/2} Γ(s/2) ζ_N(s)` is invariant under `s ↦ 1 - s`, then the `p j` are exactly the primes.

Caveat: for this form we have **not** formalized that the ordinary primes satisfy the hypotheses
(this needs a growth bound for the Riemann zeta function that we did not find ready-made in
Mathlib). It is a classical fact, but it is not checked here.

### A pitfall worth knowing

The convergence hypothesis `∑ n_A⁻² < ∞` cannot be dropped from the Lean statement. Lean's `∑'`
of a divergent series is `0`, so for a family with divergent Gaussian sums the relation holds
trivially with `c = 0`.

## What is known, and what is not claimed

- **Ryavec 1973.** C. Ryavec, *The analytic continuation of Euler products with applications to
  asymptotic formulae*, Illinois J. Math. 17 (1973), 608–618. Theorem 1 characterizes `ζ` by the
  functional equation among general Dirichlet series with nonnegative coefficients; the remark on
  p. 611 states the consequence for perturbed Euler products ("the factors `u_p` simply permute
  the primes among themselves"). Our `⇐` direction is the Beurling case of that theorem, and our
  proof follows his.
- The equivalence between the functional equation and the theta (modular) relation is classical:
  Riemann, Hamburger (1921), Siegel (1922), Hecke, Bochner (1951).
- We searched for the equivalence stated in this form and did not find it. That is not evidence
  that it is absent from the literature; for an expert it is an immediate consequence of the
  above. We could not consult MathSciNet, zbMATH or citation indices.
- We are **not aware** of an earlier formalization of Hamburger's or Ryavec's theorem. We do not
  claim that this is the first.
- **Related formalization.** [`zeta-rigidity`](https://github.com/TintifaxTheGreat/zeta-rigidity)
  (Lean 4, autumn 2026) proves that if the Dirichlet series of an abstract prime system *equals*
  `ζ(k)` at every integer `k ≥ 2`, then the system is the primes. That hypothesis is much stronger
  than a functional equation; its conclusion corresponds to the last, easy step of our chain.
- This repository has nothing to say about the Riemann hypothesis.

## Layout

| Part | Files (`BeurlingHamburger/`) | Lines |
|---|---|---|
| Rigidity: theta relation ⇒ primes | `Val`, `Theta`, `Subord`, `Laplace`, `HalfPlane`, `FejerKernel`, `Fejer`, `Residue`, `L9`, `Final` | 1703 |
| Converse and the equivalence | `Primes`, `Main` | 251 |
| Classical corollary: functional equation ⇒ theta relation | `MellinPsi`, `GammaLine`, `MellinInv`, `FE`, `Poles`, `Shift`, `PsiFE`, `FinalFE` | 1312 |

The first two parts do not import the third.

| Step | File | Main statement |
|---|---|---|
| Subordination integral `∫₀^∞ 2t·exp(−πt²y² − πn²/y²) dy = exp(−2πnt)` | `Subord` | `integral_subord` |
| Equation (1) of Ryavec for real `t > 0` | `Laplace` | `eq1_real` |
| … for `Re t > 0` (identity theorem) | `HalfPlane` | `Lser_eq_Rser` |
| Fejér weight: every `n_A` is an integer | `FejerKernel`, `Fejer` | `val_isInt` |
| Residues: every `m ≥ 1` occurs exactly once | `Residue`, `Final` | `fiber_sum`, `existsUnique_val_eq` |
| Generalized integers `= ℕ` ⇒ the `p j` are the primes | `L9` | `primes_of_genInts_eq_nat` |
| The primes satisfy the theta relation | `Primes` | `thetaRel_primeFam` |
| The equivalence | `Main` | `primes_iff_theta`, `primes_iff_jacobi` |
| Functional equation ⇒ theta relation | `MellinPsi` … `PsiFE` | `theta_of_FE` |

File names such as `L9` and the labels "R1–R6", "L0a" in comments are leftovers of the working
notes.

## Building

Lean `v4.37.0-rc1`, Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (pinned in
`lakefile.toml` and `lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean MainTheorems.lean
```

Expected: `Build completed successfully`, and for both restated theorems

```
'primes_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'beurling_hamburger_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How this came about

A personal note; none of it is a mathematical claim.

For about nine months I worked on the Riemann hypothesis together with AI assistants. We never
got near a proof, and there were many dead ends. This theorem is something we came upon along the
way: a rigidity statement for Beurling's generalized primes. Our
first proof was long and rested on a deep theorem that we could only cite. Formalizing it in Lean
forced the argument to become much simpler. Then a literature check showed that the theorem had
been proved by Ryavec in 1973, by a shorter argument than ours; the proof here follows his. By
then a good deal of work had gone into it, and I did not want that work to be lost. That is why
this repository exists.

One more thing from those months, recorded here because it is the part I am glad about. On
5 October 2026 we compared the proofs of the Riemann hypothesis for curves over finite fields
with what is available over the integers. Our notes of that day name what is missing over ℚ (a
Frobenius map that multiplies zeros "for free"), and list, as one of two possible directions
(translated): *gluing — there is a Frobenius prime by prime; the question is whether the
prime-by-prime pieces can be put together.* We had named the kind of gap and a possible
direction. We were far from the idea
that makes it work, and we got no further.

In November 2026 a Lean proof of the Riemann hypothesis for Dirichlet L-functions was made public
(Alpöge, with Claude; shortened by L. Sernau as
[`grh-lean`](https://github.com/lsernau/grh-lean)). I compiled the shortened version on my own
machine (details: [GRH_REPRODUCTION.md](GRH_REPRODUCTION.md)); its main theorems depend only on the three standard axioms. Reading its module
documentation (not its proofs), we found that it uses a Frobenius congruence for the theta
function of an elliptic curve with complex multiplication at each non-split prime, carried
through a chain of theta lifts, and that the prime-by-prime divisibilities are added up with
weights `log p` through the product formula. So the question we had written down was a
reasonable one. We contributed nothing to that proof and claim nothing about it; theta lifts
were nowhere in our notes.

## AI disclosure

The Lean code in this repository was written by an AI assistant (Claude, Anthropic) in dialogue
with me. I directed the work, decided what to pursue, and compiled the result on my own machine.
A second assistant (ChatGPT, OpenAI) was a research partner throughout and audited the statement
of the classical form from the source; an earlier phase of the project also used Gemini (Google)
as a critic. The literature
search was done by the assistants and is limited as described above.

The correctness of the proofs rests on the Lean kernel, not on any of us. Whether the statements
say what they are meant to say is a matter of reading them; that is what `MainTheorems.lean` is
for.

## References

- C. Ryavec, *The analytic continuation of Euler products with applications to asymptotic
  formulae*, Illinois J. Math. 17 (1973), 608–618.
- C. Ryavec, *Riemann's functional equation*, Rocky Mountain J. Math. 5 (1975), 623–627.
- H. Hamburger, *Über die Riemannsche Funktionalgleichung der ζ-Funktion*, Math. Z. 10 (1921),
  240–254.
- S. Bochner, *Some properties of modular relations*, Ann. of Math. 53 (1951), 332–363.
- A. Beurling, *Analyse de la loi asymptotique de la distribution des nombres premiers
  généralisés*, Acta Math. 68 (1937), 255–291.
- D. Loeffler, M. Stoll, *Formalizing zeta and L-functions in Lean*, arXiv:2503.00959.

## License

Apache 2.0, see `LICENSE`.
