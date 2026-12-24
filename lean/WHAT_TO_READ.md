# What to read

## The short way

1. `ConeMultiplier/MainTheorems.lean` holds the 15 compared statements.
2. `ConeMultiplier/Defs.lean` holds every definition that these statements use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `OTHER FORM` or `NOT FORMALIZED`) and a note on its form.

`ConeMultiplier/Supporting.lean` holds Theorem 6.1, Propositions A.1 and A.2 and a remark on each of Propositions 5.2 and A.1. The other folders of `ConeMultiplier/` hold the proofs. All numbers are those of version 3 of the paper.

## What is proved

| Paper | Lean |
| --- | --- |
| Theorem 1.1, Stein's conjecture | `theorem_1_1_sufficiency` |
| Theorem 1.1, the condition is necessary | `theorem_1_1_necessity` |
| Theorem 1.2, the two-sided bound | `theorem_1_2_law` |
| Theorem 1.2, bounded if and only if `D(E)` is finite | `theorem_1_2_bounded_iff` |
| Theorem 1.2, extension to `L^p` | `theorem_1_2_extension` |
| Theorem 1.2, the threshold is sharp | `theorem_1_2_sharp` |
| Section 1.2, measurability | `maxOp_measurable`, `canonicalFamily_measurable` |
| Theorem 1.3, the maximal bound | `existsUnique_slabProjection`, `theorem_1_3_bound` |
| Theorem 1.3, convergence | `theorem_1_3_convergence` |
| Proposition 5.2 | `proposition_5_2`, and on one cube `proposition_5_2_local` |
| Theorem 1.4 | `theorem_1_4` |
| Theorem 1.4, both parts of Conjecture 1 of Chen, He, Li and Yan are false | `conjecture_1_convergence_false`, `conjecture_1_boundedness_false` |
| Theorem 6.1 | `theorem_6_1` |
| Proposition A.1, and the same for inputs in a slab | `proposition_A_1`, `proposition_A_1_slab` |
| Proposition A.2, strong and weak bound | `proposition_A_2`, `proposition_A_2_weak` |

None of these theorems has a result of another author as a hypothesis, and none has an open step of the paper as a hypothesis. The paper takes these two deep theorems from the literature, and both are proved here:

| Result | Lean |
| --- | --- |
| Local smoothing for the wave equation in all dimensions | `OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing`, in files of the public library openai/math |
| C. Fefferman (1971): for `n ≥ 2` and `p ≠ 2` the ball is not a multiplier of `L^p` | `ballMultiplierTheorem` |

Not formalized: Table 1, the figures and the discussion in Section 7, and Lemmas 2.3 and 3.1, which have no statement of their own because the proofs use other forms of these bounds. Lemmas 2.1, 2.2 and 5.1 are proved in another form, see `CLAIM_MAP.tsv`. Some steps, for example `shell_lp`, take local smoothing as a hypothesis `hls`. `MainTheorems.lean` puts in the proof.

## How the statements express the paper

- **Space and Fourier transform.** `Spacetime n` is `ℝ^{n+1}`. Theorems 1.1 to 1.4 and Proposition 5.2 are for `n ≥ 2`. The last coordinate is `t`, or `τ` for frequencies. Mathlib's Fourier transform has the kernel `e^{-2πi w·z}`, the paper's has `e^{-i w·z}`. The symbol of the cone multiplier is homogeneous of degree 0, so the operators are the same.
- **The operator.** `coneOp lam a f` is the inverse Fourier integral of the symbol times the Fourier transform of a Schwartz function `f`. This is a continuous function, defined at every point. For the order 0 the symbol is the indicator function of the open cone `|ξ| < a|τ|`.
- **Bounded on `L^p`.** `IsConeExtension p lam a T` says that the bounded operator `T` on `L^p` agrees with `coneOp lam a` on all Schwartz functions. They are dense for `p < ∞`, so there is at most one such `T`. In the negative statements no constant works for all Schwartz functions, so there is no bounded extension.
- **Maximal operators.** `maxOp lam E f` is the supremum over the apertures in `E`, with values in `[0, ∞]`. For `p ≥ 1`, `maxNorm` and `maxNormWeak` are the least constants in the strong and the weak bound for Schwartz functions, also in `[0, ∞]`. If no finite constant works, they are `∞`.
- **Octaves.** `octaveCount E` is `D(E)`, a natural number or `∞`. `entropyGrowth D` is `√log(1 + D)`, and `∞` for `D = ∞`.
- **Representatives.** `IsCanonicalFamily p lam f U` says that `U a` is `T_a^λ f` in `L^p` for each `a > 0`, and that `a ↦ U a z` is continuous on `(0, ∞)` for almost every point `z`. For `1 < p < ∞` and `λ > λ_max(n, p)` `theorem_1_2_extension` gives such a family for each `f ∈ L^p`. Two such families agree at almost every point for all `a` at the same time, so the statements that take any such family lose nothing.
- **Slabs.** In `theorem_1_3_bound` the function `g` is `P_slab f`, given by `𝓕 g = ψ(τ) 𝓕 f`. `HasSlabSpectrum c₁ c₂ f` says that the distributional Fourier transform of `f` vanishes outside the slab `c₁ ≤ |τ| ≤ c₂`. The two conventions for the Fourier transform change `c₁` and `c₂` by the factor `2π`, and both numbers are arbitrary.
- **Theorem 1.4.** `IsConeImage lam a f u` says that `f` and `u` are in `L²` and that the Fourier transform of `u` is the symbol times the one of `f`. `u a lam` in `theorem_1_4` is the only continuous function with this property. The infimum over `[λ₀, λ₁]` is one of real numbers that are bounded below by 0. "Unbounded" is written as: for every `M` infinitely many `k` have `M < |u (a k) lam z|`.
- **Conjecture 1.** Its range is `2 ≤ p < ∞` and `λ > λ_St(n, p)`. The two theorems are about every `λ > 0`. The first has one function for all `p`, the second holds for every finite `p ≥ 1` and excludes also a weak bound.
- **Values that Lean fills in.** The integral of a function that is not integrable is `0` in Lean. For `λ ≥ 0`, the orders of the paper, the Fourier integrals in the definitions are integrals of integrable functions: the symbol is bounded and the Fourier transform of a Schwartz function decreases rapidly. `canonicalFamily_measurable` has no condition on `λ`, because its hypothesis speaks of bounded operators on `L^p`. The quotient in the symbol is used only where `a|τ| > 0`. The norms are integrals of functions with values in `[0, ∞]`, which always exist.

## The structure of the proof

1. **One shell and one scale** (`Upper/`). The symbol is cut into shells near the boundary of the cone and a smooth interior. A shell is an average of half waves (`WavePointwise.lean`). The estimate in the plane (`Planar.lean`) and local smoothing give the bound for one shell (`ShellLp.lean`).
2. **All scales, one octave of apertures** (`Upper/Octave.lean`). Theorem 1.1 follows for `p ≥ 2` with one aperture, and for `p < 2` by duality (`Upper/Theorem11.lean`).
3. **Many octaves** (`Many/`). The interior costs the factor `√log(1 + D)` by the inequality of Chang, Wilson and Wolff in time (`TemporalMax.lean`, `Interior.lean`). For `p ≥ 2` the shells cost no such factor (`ShellsGeTwo.lean`). For `p < 2` they cost the same factor again (`ShellsLtTwo.lean`), and the order of the sum does not change. Theorem 1.2 is in `Many/Theorem12.lean`.
4. **Slabs** (`Slab/`). The same estimates with finitely many temporal scales and all octaves at once, and the limits for functions in `L^p`.
5. **Lower bound and divergence** (`Div/`). The stopped polynomials on a binary tree (`StoppedBinaryTree.lean`, `StoppedTreePoly.lean`), the finite block (`Block.lean`), Proposition 5.2 (`WeakLower.lean`) and the sum of blocks (`Glue.lean`, `Theorem14.lean`).
6. **The thresholds are necessary** (`Sharp/`, `Fefferman/`). Restriction to a hyperplane `τ = const` after de Leeuw (`DeLeeuw.lean`), the kernel of the ball at infinity (`BallKernel.lean`), Fefferman's theorem for the order 0, and the wedge of Appendix A (`Wedge.lean`).

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Lemma 2.1.** The estimate in the plane is proved for averages of positive functions over neighbourhoods of lines, for finite sets of apertures and uniformly in the set. The case `p > 2` follows from `p = 2` by Jensen's inequality.
- **Lemma 3.1 and the shells for `p ≥ 2`.** For `p > 2` the supremum over the apertures is part of the values of the functions, and all temporal scales are summed inside the norm. One estimate with the sharp maximal function (`Upper/SumSharp.lean`) replaces the square function lemma, the grid of apertures and the inequality in time for the shells. For `p = 2` an energy estimate over the aperture is enough (`Upper/FamilyTwo.lean`, `Many/OctaveTwo.lean`).
- **The interior.** The supremum over the apertures in one octave is bounded by an integral of the derivative in the aperture, which has a symbol of the same kind. No grid is needed.
- **Lemma 3.2.** The inequality of Chang, Wilson and Wolff is proved on finite binary trees, with an exponential supermartingale that is frozen when it reaches the level, and carried over to the line.
- **Lemma 5.1.** The signs are approximated by an iterated cubic polynomial of the cosine instead of Fejér means. The carrier frequencies are powers of one large number. The function `η` is positive everywhere.
- **Fefferman's theorem.** Translated and dilated balls fill half spaces. For functions with disjoint supports, averages over signs and Hölder's inequality replace the vector valued inequality of Meyer. The set is a union of tubes along the lines of a binary tree, whose continuations are disjoint. A shear in one variable gives all dimensions `n ≥ 2` at once.
- **Appendix A, `p ≤ 2`.** The Fourier transform of the input does not depend on `ξ` where the symbol lives, so the expansion of the kernel of the ball at infinity, proved in `Sharp/RadialKernel.lean`, gives the lower bound on the wedge.

## The two public libraries

- `OAI/` has 2,044 files of [openai/math](https://github.com/openai/math), commit `25d68c0`. They are the proof of local smoothing and tools of harmonic analysis, such as the Hardy–Littlewood maximal function and Littlewood–Paley theory. All files were turned into Lean modules, and some were repaired for Lean 4.35.0. The first line of each file says so, and `REPAIRS.diff` lists every repair.
- `TauCeti/` has five files of [Tau Ceti](https://github.com/TauCetiProject/TauCeti), commit `040e460d`, unchanged. They prove the interpolation theorem of Marcinkiewicz.

The compared statements use neither library: `RegistryChallenge.lean` imports Mathlib only.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 15 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 15 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `MainTheorems.lean` and `Defs.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
