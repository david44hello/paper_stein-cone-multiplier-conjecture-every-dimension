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
# Binary trees, their martingales and stopped random walks: definitions

* The martingale `martM` of a function on a finite binary tree and its square function `quadV`, for the inequality of
  Chang, Wilson and Wolff (Lemma 3.2).
* The full binary tree with its inorder labels, the stopped branch polynomials `treeH`, and the simple random walk with
  its barrier (Lemma 5.1).
-/

@[expose] public section

namespace ConeMultiplier

open scoped BigOperators

/-! ### The martingale on a binary tree -/

/-- Sign `{±1}` in `ℤ` associated to a boolean (`true ↦ +1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Sign `{±1}` in `ℝ` associated to a boolean (`true ↦ +1`, `false ↦ -1`). -/
def boolSignR (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Prefix restriction of a length-`n` binary path `ω : Fin n → Bool` to its first `k` coordinates. -/
def prefixFin {n : ℕ} (k : Fin n) (ω : Fin n → Bool) : Fin k → Bool :=
  fun i => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩

/-- Finite binary-tree martingale `M_j(ω) = ∑_{k < j} ± u_k(ω|_k)` (Lemma 3.2). -/
def martM {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (j : ℕ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < j then boolSignR (ω k) * u k (prefixFin k ω) else 0

/-- Accumulated quadratic variation `V_j(ω) = ∑_{k < j} u_k(ω|_k)²` (Lemma 3.2). -/
def quadV {n : ℕ} (u : (k : Fin n) → (Fin k → Bool) → ℝ) (ω : Fin n → Bool) (j : ℕ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < j then (u k (prefixFin k ω)) ^ 2 else 0

/-! ### The stopped polynomials on a binary tree and the random walk -/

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

/-- Stopped binary-tree multilinear polynomial `h_p(s)` of Lemma 5.1. -/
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
