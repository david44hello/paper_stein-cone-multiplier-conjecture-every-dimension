/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import ConeMultiplier.StoppedTreePoly
import ConeMultiplier.PlanarSchur
import ConeMultiplier.CWWSupermartingale
import Mathlib.Tactic.Ring

/-!
# Proof of the Standalone `ConeMultiplierTarget` Comparison Theorem

Proves `ConeMultiplierTarget.cone_multiplier_stopped_tree_planar_schur_and_cww` with zero
open proofs and zero custom axioms by privately importing the unconditional `ConeMultiplier`
proof modules (`StoppedTreePoly`, `PlanarSchur`, `CWWSupermartingale`, backed by `Core` and
`StoppedBinaryTree`).
-/

@[expose] public section

namespace ConeMultiplierTarget

open scoped BigOperators Classical

/-- Unified zero-custom-definition standalone theorem: stopped inorder binary-tree multilinear
polynomials with Kolmogorov stopping (§5.1, Lemma 5.1 & Prop. 5.2), planar `AA*` averaging
Schur kernel and `40 log(2 + L)` row integral (§2.2, Lemma 2.1), and Chang--Wilson--Wolff
binary-tree sub-Gaussian good-`λ` inequality with `√(log(2 + H₀))` `L^p` absorption
(§3.2, Lemma 3.2, Eq. (3.4)). -/
theorem cone_multiplier_stopped_tree_planar_schur_and_cww :
    -- Part 1: Stopped Inorder Binary-Tree Multilinear Polynomials & Kolmogorov Stopping (§5.1, Lemma 5.1)
    (∀ (m B : ℕ), 1 ≤ m → 1 ≤ B →
      let N : ℕ := 2 ^ m - 1
      ∃ (h : Fin N → MvPolynomial (Fin N) ℝ) (ord : Fin N ≃ Fin N),
        (∀ (j : Fin N) (d : Fin N →₀ ℕ), d ∈ (h j).support →
          (∀ i : Fin N, d i ≤ 1) ∧ d j = 1 ∧ (∀ i : Fin N, d i ≠ 0 → ord i ≤ ord j)) ∧
        (∀ s : Fin N → ℝ, (∀ i : Fin N, |s i| ≤ 1) →
          (∀ j : Fin N, |MvPolynomial.eval s (h j)| ≤ 1) ∧
          |∑ j : Fin N, MvPolynomial.eval s (h j)| ≤ (B : ℝ)) ∧
        (Finset.univ.filter fun ε : Fin N → Bool =>
          ¬ ∃ k : Fin N, (m : ℝ) / 3 ≤
            |∑ j : Fin N, if j ≤ k then
              MvPolynomial.eval (fun i => if ε i then (1 : ℝ) else -1) (h j) else 0|).card
          * B ^ 2 ≤ m * 2 ^ N) ∧
    -- Part 2: Planar AA* Averaging Schur Kernel & 40 log(2 + L) Row Integral (§2.2, Lemma 2.1)
    (let planarKernel : ℝ → ℝ → ℝ → ℝ := fun L h b =>
        L⁻¹ * ∫ u in (-L)..L, ((1 + |h - u * b|) ^ 3)⁻¹
      let planarMajorant : ℝ → ℝ → ℝ := fun L h =>
        if h ≤ 2 * L then 16 * (1 + h)⁻¹ else 16 * ((1 + h) ^ 3)⁻¹
      (∀ (L h b : ℝ), 1 ≤ L → 0 ≤ h → 0 ≤ b → L * b ≤ h / 2 →
        planarKernel L h b ≤ 16 * ((1 + h) ^ 3)⁻¹) ∧
      (∀ (L h b : ℝ), 1 ≤ L → 0 ≤ h → 0 ≤ b → b ≤ 1 →
        planarKernel L h b ≤ planarMajorant L h) ∧
      (∀ (L M : ℝ), 1 ≤ L → 0 ≤ M →
        (∫ h in (0 : ℝ)..M, planarMajorant L h) ≤ 40 * Real.log (2 + L))) ∧
    -- Part 3: Chang--Wilson--Wolff Binary-Tree Sub-Gaussian Good-λ & √(log(2 + H₀)) L^p Absorption (§3.2, Lemma 3.2, Eq. (3.4))
    ((∀ (n : ℕ) (u : (k : Fin n) → (Fin k → Bool) → ℝ) (α ε : ℝ), 0 < α → 0 < ε →
        let martM : (Fin n → Bool) → ℕ → ℝ := fun ω j =>
          ∑ k : Fin n, if (k : ℕ) < j then
            (if ω k then (1 : ℝ) else -1) * u k (fun i => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩) else 0
        let quadV : (Fin n → Bool) → ℝ := fun ω =>
          ∑ k : Fin n, (u k (fun i => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩)) ^ 2
        ((Finset.univ.filter fun ω : Fin n → Bool =>
          (∃ j : Fin (n + 1), α / 2 ≤ martM ω j) ∧ quadV ω ≤ (ε * α) ^ 2).card : ℝ) ≤
          Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n) ∧
        ((Finset.univ.filter fun ω : Fin n → Bool =>
          (∃ j : Fin (n + 1), α / 2 ≤ |martM ω j|) ∧ quadV ω ≤ (ε * α) ^ 2).card : ℝ) ≤
          2 * Real.exp (-(1 / (8 * ε ^ 2))) * ((2 : ℝ) ^ n)) ∧
      (∀ (p H0 IA IB : ℝ), 1 < p → 1 ≤ H0 → 0 ≤ IA → 0 ≤ IB →
        (∀ ε : ℝ, 0 < ε →
          IA ≤ ε ^ (-p) * IB + (2 * H0 * (2 : ℝ) ^ p * Real.exp (-(1 / (8 * ε ^ 2)))) * IA) →
        IA ^ (1 / p) ≤
          (2 : ℝ) ^ (1 / p) * Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) *
            Real.sqrt (Real.log (2 + H0)) * IB ^ (1 / p))) := by
  have hSchur := ConeMultiplier.planar_schur_kernel_pointwise_and_row_bound
  have hCWW := ConeMultiplier.cww_subgaussian_supermartingale_good_lambda
  have hAbs := ConeMultiplier.cww_lp_absorption_and_haar_decay
  refine ⟨ConeMultiplier.stopped_binary_tree_mvpolynomial_and_kolmogorov,
    ⟨hSchur.1, hSchur.2.2.1, hSchur.2.2.2.1⟩, ?_⟩
  refine ⟨fun n u α ε hα hε => ?_, fun p H0 IA IB hp hH0 hIA hIB hgood => ?_⟩
  · have hq : ∀ ω : Fin n → Bool,
        ConeMultiplier.quadV u ω n =
          ∑ k : Fin n, (u k (fun i => ω ⟨i.1, Nat.lt_trans i.2 k.2⟩)) ^ 2 := fun ω =>
      Finset.sum_congr rfl fun k _ => by simp [k.2]; rfl
    have h1 := hCWW.2.1 n u α ε hα hε
    have h2 := hCWW.2.2 n u α ε hα hε
    simp_rw [hq] at h1 h2
    exact ⟨h1, h2⟩
  · have ⟨hε_pos, hsmall, hinv⟩ := hAbs.2.1 p H0 hp hH0
    set ε : ℝ := (Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + Real.log (2 + H0))))⁻¹
    have hstep := hAbs.1 p H0 IA IB ε hp hH0 hIA hIB hε_pos (hgood ε hε_pos) hsmall
    have h2pos : 0 ≤ (2 : ℝ) ^ (1 / p) := Real.rpow_nonneg (by norm_num) _
    have hIBpos : 0 ≤ IB ^ (1 / p) := Real.rpow_nonneg hIB _
    calc IA ^ (1 / p)
        ≤ (2 : ℝ) ^ (1 / p) * ε⁻¹ * IB ^ (1 / p) := hstep
      _ ≤ (2 : ℝ) ^ (1 / p) *
            (Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) * Real.sqrt (Real.log (2 + H0))) *
            IB ^ (1 / p) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv h2pos) hIBpos
      _ = (2 : ℝ) ^ (1 / p) * Real.sqrt (8 * (Real.log (4 * (2 : ℝ) ^ p) + 1)) *
            Real.sqrt (Real.log (2 + H0)) * IB ^ (1 / p) := by ring

end ConeMultiplierTarget
