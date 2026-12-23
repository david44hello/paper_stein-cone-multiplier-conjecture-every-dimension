/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Expansion of a multilinear polynomial in trigonometric polynomials
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

theorem exists_expansion {N : ℕ} (h : MvPolynomial (Fin N) ℝ) (hh : ∀ d ∈ h.support, ∀ i, d i ≤ 1)
    (S : Finset ℤ) (c : ℤ → ℂ) (q : UnitAddCircle → ℝ)
    (hq : ∀ φ, (q φ : ℂ) = ∑ k ∈ S, c k * fourier k φ) :
    ∃ (K : Finset (Fin N → ℤ)) (C : (Fin N → ℤ) → ℂ),
      (∀ φ : Fin N → UnitAddCircle, ((MvPolynomial.eval (fun i => q (φ i)) h : ℝ) : ℂ) =
        ∑ k ∈ K, C k * ∏ i, (fourier (k i) (φ i) : ℂ)) ∧
      ∀ k ∈ K, ∃ d ∈ h.support, ∀ i, (d i = 0 → k i = 0) ∧ (d i = 1 → k i ∈ S) := by
  classical
  let T : (Fin N →₀ ℕ) → Fin N → Finset ℤ := fun d i => if d i = 0 then {0} else S
  let b : (Fin N →₀ ℕ) → Fin N → ℤ → ℂ := fun d i k => if d i = 0 then 1 else c k
  have hpow : ∀ d ∈ h.support, ∀ φ : Fin N → UnitAddCircle, ∀ i,
      (q (φ i) : ℂ) ^ d i = ∑ k ∈ T d i, b d i k * (fourier k (φ i) : ℂ) := by
    intro d hd φ i
    by_cases h0 : d i = 0
    · simp [T, b, h0]
    · have h1 : d i = 1 := by have := hh d hd i; omega
      simp [T, b, h1, hq]
  refine ⟨h.support.biUnion fun d => Fintype.piFinset (T d),
    fun k => ∑ d ∈ h.support, if k ∈ Fintype.piFinset (T d) then
      (h.coeff d : ℂ) * ∏ i, b d i (k i) else 0, fun φ => ?_, fun k hk => ?_⟩
  · rw [MvPolynomial.eval_eq']
    push_cast
    have h1 : ∀ d ∈ h.support, (h.coeff d : ℂ) * ∏ i, (q (φ i) : ℂ) ^ d i =
        ∑ k ∈ h.support.biUnion fun d => Fintype.piFinset (T d),
          (if k ∈ Fintype.piFinset (T d) then
            (h.coeff d : ℂ) * ∏ i, b d i (k i) else 0) *
              ∏ i, (fourier (k i) (φ i) : ℂ) := by
      intro d hd
      rw [Finset.prod_congr rfl fun i _ => hpow d hd φ i, Finset.prod_univ_sum, Finset.mul_sum]
      have h2 : Fintype.piFinset (T d) ⊆ h.support.biUnion fun d => Fintype.piFinset (T d) :=
        Finset.subset_biUnion_of_mem (fun d => Fintype.piFinset (T d)) hd
      rw [← Finset.sum_subset h2 fun k _ hk => by rw [ite_eq_right hk, zero_mul]]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  · obtain ⟨d, hd, hkd⟩ := Finset.mem_biUnion.1 hk
    refine ⟨d, hd, fun i => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · have := Fintype.mem_piFinset.1 hkd i
      simpa [T, h0] using this
    · have := Fintype.mem_piFinset.1 hkd i
      simpa [T, h1] using this

end ConeMultiplier
