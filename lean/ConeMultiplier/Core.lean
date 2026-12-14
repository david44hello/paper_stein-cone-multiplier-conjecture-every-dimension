/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Pure-Mathlib Definitions for Stein's Cone Multiplier Conjecture (All Dimensions)

Pure Mathlib `v4.35.0` definitions backing the formalization of:
*Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension* (`v1.03`).

Contents:
1. Critical smoothness thresholds `lamSt`, `lamMax`, `lamCHLY`, dyadic octave count `dyadicOctaveCount`,
   and the homogeneous cone multiplier symbol `coneSymbol` (`§1.1`--`§1.2`).
2. Planar `AA*` Schur kernel `planarKernel` and piecewise radial majorant `planarMajorant` (`§2.2`, Lemma 2.1).
3. Finite binary-tree martingale `martM` and quadratic variation `quadV` for Chang--Wilson--Wolff (`§3.2`, Lemma 3.2).
4. Stopped inorder binary tree `treeNodes`, `inorder`, `pathLiveFrom`, `branchWeight`, `treeH`,
   `activePath`, and finite random-walk stopping `walkSum` / `hitsBarrier` (`§5.1`, Lemma 5.1).
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators

/-! ### Section 1: Critical Thresholds, Dyadic Aperture Count, and Cone Symbol (§1.1--§1.2) -/

/-- Stein's critical smoothness threshold `λ_St(n, p) = max(0, n |1/p - 1/2| - 1/2)`. -/
noncomputable def lamSt (n : ℕ) (p : ℝ) : ℝ :=
  max 0 ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2)

/-- Sharp maximal-interval threshold `λ_max(n, p)`: equals `λ_St(n, p)` for `p ≥ 2` and
`(n + 1)(1/p - 1/2)` for `1 < p < 2`. -/
noncomputable def lamMax (n : ℕ) (p : ℝ) : ℝ :=
  if 2 ≤ p then max 0 (((n : ℝ) - 1) / 2 - (n : ℝ) / p)
  else ((n : ℝ) + 1) * (1 / p - 1 / 2)

/-- Prior frequency-slab threshold of Chen--He--Li--Yan (2025) for `p ≥ 2`:
`max(0, (n + 1)(1/2 - 1/p) - 1/2)`. -/
noncomputable def lamCHLY (n : ℕ) (p : ℝ) : ℝ :=
  max 0 (((n : ℝ) + 1) * (1 / 2 - 1 / p) - 1 / 2)

/-- Homogeneous cone multiplier symbol `m_a^λ(ξ, τ) = (1 - |ξ|² / (a τ)²)_+^λ` (`0` at `τ = 0`). -/
noncomputable def coneSymbol (lam a : ℝ) {n : ℕ} (ξ : Fin n → ℝ) (τ : ℝ) : ℝ :=
  if τ = 0 then 0
  else (max 0 (1 - (∑ i : Fin n, (ξ i) ^ 2) / (a * τ) ^ 2)) ^ lam

/-- Whether an aperture set `E ⊆ (0, ∞)` meets the `j`-th dyadic octave `[2^j, 2^(j+1))`. -/
def meetsOctave (E : Set ℝ) (j : ℤ) : Prop :=
  ∃ a ∈ E, (2 : ℝ) ^ j ≤ a ∧ a < (2 : ℝ) ^ (j + 1)

/-! ### Section 2: Planar `AA*` Schur Kernel and Majorant (§2.2, Lemma 2.1) -/

/-- Planar `AA*` averaged kernel `L⁻¹ ∫_{-L}^L (1 + |h - u b|)^{-3} du` from Lemma 2.1. -/
noncomputable def planarKernel (L h b : ℝ) : ℝ :=
  L⁻¹ * ∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹

/-- Piecewise radial majorant dominating `planarKernel L h b` uniformly for `0 ≤ b ≤ 1`:
`16 (1 + h)^{-1}` on `0 ≤ h ≤ 2 L` and `16 (1 + h)^{-3}` for `h > 2 L`. -/
noncomputable def planarMajorant (L h : ℝ) : ℝ :=
  if h ≤ 2 * L then 16 * (1 + h)⁻¹ else 16 * ((1 + h) ^ 3)⁻¹

/-! ### Section 3: Discrete Binary-Tree Martingale for Chang--Wilson--Wolff (§3.2, Lemma 3.2) -/

/-- Sign `{±1}` in `ℤ` associated to a boolean (`true ↦ +1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Sign `{±1}` in `ℝ` associated to a boolean (`true ↦ +1`, `false ↦ -1`). -/
def boolSignR (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Prefix restriction of a length-`n` binary path `ω : Fin n → Bool` to its first `k` coordinates. -/
def prefixFin {n : ℕ} (k : Fin n) (ω : Fin n → Bool) : Fin k → Bool :=
  fun i => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩

/-- Finite binary-tree martingale `M_j(ω) = ∑_{k < j} ± u_k(ω|_k)` (`§3.2`, Lemma 3.2). -/
def martM {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (j : ℕ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < j then boolSignR (ω k) * u k (prefixFin k ω) else 0

/-- Accumulated quadratic variation `V_j(ω) = ∑_{k < j} u_k(ω|_k)²` (`§3.2`, Lemma 3.2). -/
def quadV {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (j : ℕ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < j then (u k (prefixFin k ω)) ^ 2 else 0

/-! ### Section 4: Stopped Inorder Binary-Tree Polynomials & Kolmogorov Stopping (§5.1) -/

/-- All vertices of the full rooted binary tree `T_m` of depth `m` (`2^m - 1` nodes),
encoded by root-to-node boolean paths of length `< m` (`false` = left, `true` = right). -/
def treeNodes : ℕ → List (List Bool)
  | 0 => []
  | m + 1 => [] :: ((treeNodes m).map (false :: ·) ++ (treeNodes m).map (true :: ·))

/-- Inorder label in `{1, ..., 2^m - 1}` of a path of length `< m` in `T_m`. -/
def inorder : ℕ → List Bool → ℕ
  | 0, _ => 0
  | m + 1, [] => 2 ^ m
  | m + 1, false :: bs => inorder m bs
  | m + 1, true :: bs => 2 ^ m + inorder m bs

/-- Liveness predicate along a path starting from ancestor sign-sum `s0`: true iff every
cumulative ancestor sign-sum along the path stays strictly below barrier `B`. -/
def pathLiveFrom (B : ℕ) : ℤ → List Bool → Bool
  | s0, [] => decide (s0.natAbs < B)
  | s0, b :: bs => decide (s0.natAbs < B) && pathLiveFrom B (s0 + boolSign b) bs

/-- Multilinear branch weight `∏_{i ∈ Anc(p)} (1 + σ_{ip} s_i) / 2` starting at prefix `pref`. -/
noncomputable def branchWeight (s : List Bool → ℝ) : List Bool → List Bool → ℝ
  | _, [] => 1
  | pref, b :: bs => ((1 + boolSignR b * s pref) / 2) * branchWeight s (pref ++ [b]) bs

/-- Stopped binary-tree multilinear polynomial `h_p(s)` of Lemma 5.1 (`§5.1`). -/
noncomputable def treeH (B : ℕ) (s : List Bool → ℝ) (p : List Bool) : ℝ :=
  if pathLiveFrom B 0 p then s p * branchWeight s [] p else 0

/-- Active root-to-node path of length `k` traced by a sign assignment `ε : List Bool → Bool`. -/
def activePath (ε : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => let p := activePath ε k; p ++ [ε p]

/-- Cumulative sum of the first `k` steps of a length-`m` symmetric simple random walk `ω`. -/
def walkSum {m : ℕ} (ω : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < k then boolSign (ω i) else 0

/-- Event that the `m`-step simple random walk `ω` hits barrier `B` at some step `k ≤ m`. -/
def hitsBarrier {m : ℕ} (B : ℕ) (ω : Fin m → Bool) : Prop :=
  ∃ k : Fin (m + 1), B ≤ (walkSum ω k).natAbs

instance instDecidableHitsBarrier {m : ℕ} (B : ℕ) (ω : Fin m → Bool) :
    Decidable (hitsBarrier B ω) :=
  inferInstanceAs (Decidable (∃ k : Fin (m + 1), B ≤ (walkSum ω k).natAbs))

/-- Mean-value smoothness constant `C_I(λ) = (16/63) * λ * max(1, (3/4)^(λ - 1))` of Lemma 5.1. -/
noncomputable def blockConst (lam : ℝ) : ℝ :=
  (16 / 63 : ℝ) * (lam * max 1 ((3 / 4 : ℝ) ^ (lam - 1)))

end ConeMultiplier
