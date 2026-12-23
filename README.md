# Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel (version 3, [doi:10.5281/zenodo.25546900](https://doi.org/10.5281/zenodo.25546900)). No result of another author is assumed.

For an aperture $`a > 0`$ and an order $`\lambda \ge 0`$ the cone multiplier $`T_a^\lambda`$ on $`\mathbb{R}^{n+1}`$, $`n \ge 2`$, has the symbol $`(1 - |\xi|^2/(a\tau)^2)_+^\lambda`$. Stein conjectured in 1979 that it is bounded on $`L^p`$ for $`1 < p < \infty`$ as soon as $`\lambda > \max\{0, n|1/p - 1/2| - 1/2\}`$. The paper proves this in every dimension, and it determines what happens when the aperture varies.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and fifteen theorems. It imports Mathlib only. The library in `lean/ConeMultiplier/` proves the theorems, and `lean/RegistrySolution.lean` collects them. Everywhere $`n \ge 2`$, and $`\lambda_{\max}(n, p)`$ is $`\max\{0, (n-1)/2 - n/p\}`$ for $`p \ge 2`$ and $`(n+1)(1/p - 1/2)`$ for $`p < 2`$.

1. **Theorem 1.1, Stein's conjecture.** For $`1 < p < \infty`$ and $`\lambda > \max\{0, n|1/p - 1/2| - 1/2\}`$ the operator $`T_a^\lambda`$ extends to a bounded operator on $`L^p`$, with one norm for all apertures (`theorem_1_1_sufficiency`). For $`p \ne 2`$ and every other $`\lambda \ge 0`$ there is no bound (`theorem_1_1_necessity`).
2. **Theorem 1.2, the maximal operator over a set $`E`$ of apertures.** Let $`1 < p < \infty`$ and $`\lambda > \lambda_{\max}(n, p)`$, let $`E`$ be a nonempty set of positive apertures, and let $`D`$ be the number of dyadic octaves $`[2^j, 2^{j+1})`$ that $`E`$ meets. The norms on $`L^p`$ and into weak $`L^p`$ are both comparable to $`\sqrt{\log(1 + D)}`$, with constants that do not depend on $`E`$ (`theorem_1_2_law`). They are finite if and only if $`D`$ is finite (`theorem_1_2_bounded_iff`), and then the bounds hold on all of $`L^p`$ for representatives that are continuous in the aperture (`theorem_1_2_extension`). For $`0 \le \lambda \le \lambda_{\max}(n, p)`$ there is no strong bound on any interval $`[a_0, a_1]`$ with $`0 < a_0 < a_1`$, even for temporal frequencies in a slab (`theorem_1_2_sharp`). The maximal functions are measurable (`maxOp_measurable`, `canonicalFamily_measurable`).
3. **Theorem 1.3, temporal frequencies in a slab $`c_1 \le |\tau| \le c_2`$, $`0 < c_1 < c_2`$.** For $`1 < p < \infty`$ and $`\lambda > \lambda_{\max}(n, p)`$ the maximal operator over all apertures is bounded on $`L^p`$ (`existsUnique_slabProjection`, `theorem_1_3_bound`), and $`T_a^\lambda f \to f`$ almost everywhere as $`a \to \infty`$ (`theorem_1_3_convergence`).
4. **Proposition 5.2.** The lower bound $`c\sqrt{\log(1 + D)}`$ with a constant $`c > 0`$ holds for the weak norm, for every $`\lambda > 0`$ and every finite $`p \ge 1`$ (`proposition_5_2`).
5. **Theorem 1.4, divergence.** For every sequence of apertures that tends to infinity or to zero there is a continuous, rapidly decreasing function $`f`$ such that at almost every point the numbers $`T_{a_k}^\lambda f`$ are unbounded, for all $`\lambda > 0`$ at the same time (`theorem_1_4`). So both parts of Conjecture 1 of Chen, He, Li and Yan are false for every $`\lambda > 0`$ (`conjecture_1_convergence_false`, `conjecture_1_boundedness_false`).

The paper takes two deep theorems from the literature, and both are proved in this package. Local smoothing for the wave equation in all dimensions comes from the public library [openai/math](https://github.com/openai/math), whose files are in `lean/OAI/`. C. Fefferman's theorem of 1971, that the ball is not a multiplier of $`L^p`$ for $`p \ne 2`$, is proved in `lean/ConeMultiplier/Fefferman/`.

The library consists of 121 files written for this paper, in `lean/ConeMultiplier`, and of 2,049 files of two public libraries, in `lean/OAI` and `lean/TauCeti`.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they take another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The folders `lean/OAI/` and `lean/TauCeti/` are files of public libraries under the same license; see `NOTICE`.
