# Reading the unconditional stopped binary-tree, planar Schur, and Chang–Wilson–Wolff theorem

[ConeMultiplierTarget.cone_multiplier_stopped_tree_planar_schur_and_cww](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the three core unconditional harmonic-analysis and probability engines of [*Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension*](https://doi.org/10.5281/zenodo.25188787). See the [public v1.03 source](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/blob/6ae8fd42045bf76bfba36e812184c639db95f19b/P_128A_v1.03.tex), Section 2.2 (Lemma 2.1, lines 379–400), Section 3.2 (Lemma 3.2 and Eq. (3.4), lines 525–548), and Section 5.1 (Lemma 5.1 and Proposition 5.2, lines 754–796).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.MvPolynomial.Basic`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Data.Fin.Basic`, `Mathlib.Data.Finset.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same eight Mathlib public imports and privately imports only the unconditional modules `ConeMultiplier.StoppedTreePoly`, `ConeMultiplier.PlanarSchur`, and `ConeMultiplier.CWWSupermartingale` (backed by `ConeMultiplier.Core` and `ConeMultiplier.StoppedBinaryTree`), plus `Mathlib.Tactic.Ring`.

## Structure of the theorem and proof

1. **Stopped inorder binary-tree multilinear polynomials and Kolmogorov stopping (`StoppedTreePoly` & `StoppedBinaryTree`, §5.1, Lemma 5.1 & Proposition 5.2).**
   - Constructs the `N = 2^m - 1` multilinear polynomials `h : Fin N → MvPolynomial (Fin N) ℝ` indexed in inorder with ancestor-first bijection `ord : Fin N ≃ Fin N`, proving multilinearity, strict linearity in carrier variable `j`, and ancestor-first triangularity.
   - Establishes the deterministic uniform stopped-walk envelope `|∑_j h_j(s)| ≤ B` on `[-1, 1]^N` by depth induction, the deterministic inorder prefix peak `max_{k < N} |∑_{j ≤ k} h_j(ε)| ≥ m / 3` for unstopped sign vectors, and the exact `2^{N-m}`-to-1 fiber lift of the discrete Kolmogorov maximal inequality yielding `bad.card * B^2 ≤ m * 2^N` over all `2^N` fair sign vectors.
2. **Planar `AA*` averaging Schur kernel and logarithmic row integral (`PlanarSchur`, §2.2, Lemma 2.1).**
   - Proves the small-slope (`16 (1 + h)^{-3}` for `L b ≤ h / 2`) and uniform piecewise radial majorant (`16 (1 + h)^{-1}` on `h ≤ 2 L`, `16 (1 + h)^{-3}` on `h > 2 L`) bounds for `L⁻¹ ∫_{-L}^L (1 + |h - u b|)^{-3} du`, and integrates the majorant on `[0, M]` to obtain the uniform `40 log(2 + L)` row bound.
3. **Chang–Wilson–Wolff binary-tree sub-Gaussian good-`λ` inequality and `√(log(2 + H₀))` `L^p` absorption (`CWWSupermartingale`, §3.2, Lemma 3.2, Eq. (3.4)).**
   - Proves `cosh(x) ≤ exp(x^2 / 2)`, the stopped binary-tree exponential supermartingale inequality, exact one- and two-sided good-`λ` bounds `≤ 2 exp(-1 / (8 ε^2)) · 2^n`, and the direct `L^p` absorption concluding `IA^{1/p} ≤ 2^{1/p} √(8 (log(4 · 2^p) + 1)) √(log(2 + H₀)) IB^{1/p}` for all `p > 1` and `H₀ ≥ 1`.

## Scope boundary

External harmonic-analysis inputs (Euclidean wave local smoothing, Fefferman–Stein vector maximal inequality, Marcinkiewicz product Littlewood–Paley theory, Schwartz Fourier realization on `ℝ^{n+1}`, stationary phase on `S^{n-1}`, and full `L^p(ℝ^{n+1})` operator bounds of Theorems 1.1–1.4) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 6 unconditional component declarations in `ConeMultiplier`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 61 / line 106) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 7 proof modules (`ConeMultiplier`, its 5 submodules `Core`, `StoppedBinaryTree`, `PlanarSchur`, `CWWSupermartingale`, `StoppedTreePoly`, and `RegistrySolution`; 6 replayed modules and 1 confirmed declaration-free parent `ConeMultiplier`). All 309 requested safe names (308 distinct safe names; 231 private) were covered with 0 missing; 4 compiler-generated unsafe auxiliaries (`ConeMultiplier.treeNodes._unsafe_rec`, `ConeMultiplier.inorder._unsafe_rec`, `ConeMultiplier.pathLiveFrom._unsafe_rec`, `ConeMultiplier.activePath._unsafe_rec`, in `Core` only) were skipped from export and covered by native replay.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (41,390 declarations), `con-leche` (41,393 declarations), `con-ron` (41,393 declarations), and bundled NanoDa (43,275 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `ConeMultiplier_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `95147e65bf7faf6412d3eb3707b2c5dda6c0fc5284ca0393f92a6e11c5e311ce` (41,393 declaration records, 259,261,373 bytes). Both versions of NanoDa reported 43,275 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`7` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
