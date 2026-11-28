# Reproduction note: building `grh-lean` on a home PC

This note is not about the code in this repository. It records that I built the shortened Lean
proof of the Riemann hypothesis for Dirichlet L-functions,
[`grh-lean`](https://github.com/lsernau/grh-lean), on my own machine, and what came out.

The proof is not mine and not ours. It is Levent Alpöge's, with Claude; the shortened version was
published by Luke Sernau and colleagues. I only ran the build.

## What was built

| | |
|---|---|
| Repository | <https://github.com/lsernau/grh-lean> |
| Commit | `72fead102f663d5c7a407964a13dc0cf9d977207` |
| Edition | `grh/` (the readable edition; `grh-compact/` was not built) |
| Lean | `leanprover/lean4:v4.35.0` (from `lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`, from the official cache (9031 files) |
| Date | 27 November 2026 |

## Machine

- Intel Core i5-10500T, 6 cores / 12 threads, 32 GB RAM
- Windows with WSL (Ubuntu), the WSL disk on an SSD

One practical remark: I started a first attempt with the WSL memory limit at 16 GB and stopped it
myself after 24 files, as a precaution, because I was not sure that would be enough. I raised the
limit in `.wslconfig` before the run reported here. So I do not know whether 16 GB would have
been sufficient.

## Commands and output

```
$ cd grh-lean/grh
$ lake exe cache get
$ time lake build
...
✔ [9847/9852] Built New.Reduction.MainInequality (9.7s)
✔ [9848/9852] Built New.Reduction.OneSidedBound (7.5s)
✔ [9849/9852] Built New.Main (4.0s)
✔ [9851/9852] Built Main (4.2s)
Build completed successfully (9852 jobs).

real    92m56.727s
user    1030m50.354s
sys     50m10.383s
```

About 1 hour 33 minutes of wall-clock time and about 17 CPU-hours.

```
$ lake env lean scripts/PrintAxioms.lean
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What this shows

- On this machine, Lean 4.35.0 accepted every file of the `grh/` edition at the commit above.
- The five main theorems depend only on the three standard axioms. There is no `sorryAx` and no
  additional axiom.
- The first of them is stated in `src/Main.lean` as `theorem riemannHypothesis : RiemannHypothesis`,
  where `RiemannHypothesis` is Mathlib's own definition.
- A home PC with 32 GB of RAM is enough for this edition.

## What this does not show

- No independent checker was run here (no `lean4checker` replay, no nanoda, no Comparator). This
  is the ordinary `lake build`: the elaborator and the kernel of one Lean installation.
- Nobody here read the proofs. We read the guide and module documentation, and a few statements.
- The original package (about 17 million lines) was not reproduced here.
- It says nothing about the mathematics beyond "this Lean version accepts it".

## Who did what

I ran the commands and copied the output. This note was written by Claude from those logs.
