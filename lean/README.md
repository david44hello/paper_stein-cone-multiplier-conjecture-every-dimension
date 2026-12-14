# Unconditional stopped binary-tree, planar Schur, and Chang–Wilson–Wolff core for Stein's cone multiplier conjecture

The [single compared theorem](RegistryChallenge.lean) proves the stopped inorder binary-tree multilinear polynomial construction with ancestor-first triangularity, uniform `[-1, 1]^N` bound `≤ B`, and exact `2^{N-m}` fiber-lifted Kolmogorov stopping bound (§5.1, Lemma 5.1 & Proposition 5.2), the planar `AA*` averaging Schur kernel majorant and `40 log(2 + L)` row integral (§2.2, Lemma 2.1), and the binary-tree Chang–Wilson–Wolff sub-Gaussian good-`λ` inequality together with the direct `√(log(2 + H₀))` `L^p` norm absorption (§3.2, Lemma 3.2, Eq. (3.4)), formalizing the three core unconditional engines of [*Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension*](https://doi.org/10.5281/zenodo.25188787) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `ConeMultiplier.StoppedTreePoly`, `ConeMultiplier.PlanarSchur`, and `ConeMultiplier.CWWSupermartingale` (backed by `ConeMultiplier.Core` and `ConeMultiplier.StoppedBinaryTree`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [7 mapped declarations](CLAIM_MAP.tsv). External harmonic-analysis inputs (Euclidean wave local smoothing, Fefferman–Stein vector maximal inequality, Marcinkiewicz product Littlewood–Paley theory, Schwartz Fourier realization on `ℝ^{n+1}`, stationary phase on `S^{n-1}`, and full `L^p(ℝ^{n+1})` operator bounds of Theorems 1.1–1.4) remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 7 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
