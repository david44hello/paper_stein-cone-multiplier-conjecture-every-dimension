/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.ConeKernel
import all ConeMultiplier.Upper.ConeKernel

/-!
# The derivatives of the symbol of one shell

Every order `J`, with the power `R ^ J`. The compactly supported height and amplitude are those of
`ConeMultiplier/Upper/ConeKernel.lean`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- `coneKernel_compact_profile_symbol_bounds` with any order `J`. -/
private theorem shellDeriv_compact_profile_symbol_bounds
    (n J : ℕ) {χ : Spacetime n → ℝ} {g : ℝ × Spacetime n → ℝ} {φ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : ℝ,
      ∀ j, j ≤ J → ∀ w : Spacetime n,
        ‖iteratedFDeriv ℝ j
          (fun y : Spacetime n => ((χ y * φ (R * g (a, y)) : ℝ) : ℂ)) w‖ ≤
            C * R ^ J := by
  obtain ⟨K, hK, hχbound⟩ := hcχ.exists_bound_iteratedFDeriv hχ J
  obtain ⟨H, hH, hgbound⟩ := hcg.exists_bound_iteratedFDeriv hg J
  obtain ⟨M, hM, hφbound⟩ := hcφ.exists_bound_iteratedFDeriv hφ J
  let π : (ℝ × Spacetime n) →L[ℝ] Spacetime n :=
    ContinuousLinearMap.snd ℝ ℝ (Spacetime n)
  have hπ : ‖π‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro q
    change ‖q.2‖ ≤ 1 * ‖q‖
    rw [one_mul, Prod.norm_def]
    exact le_max_right _ _
  have hχjoint : ContDiff ℝ ∞ (fun q : ℝ × Spacetime n => χ q.2) :=
    hχ.comp contDiff_snd
  have hχjointbound : ∀ j, j ≤ J → ∀ q : ℝ × Spacetime n,
      ‖iteratedFDeriv ℝ j (fun r : ℝ × Spacetime n => χ r.2) q‖ ≤ K := fun j hj q =>
    (coneKernel_norm_iteratedFDeriv_comp_right_le hχ π hπ j q).trans (hχbound j hj (π q))
  have hgjointbound : ∀ j, 1 ≤ j → j ≤ J → ∀ q,
      ‖iteratedFDeriv ℝ j g q‖ ≤ max 1 H := fun j _ hj q =>
    (hgbound j hj q).trans (le_max_right 1 H)
  obtain ⟨C, hC, hbound⟩ :=
    coneKernel_uniform_cutoff_profile_derivatives J
      hχjoint hg hφ hK (le_max_left (1 : ℝ) H) hM
      hχjointbound hgjointbound hφbound
  refine ⟨C, hC, ?_⟩
  intro R hR a j hj w
  have hjoint : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => ((χ q.2 * φ (R * g q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (hχjoint.mul (hφ.comp (contDiff_const.mul hg)))
  exact (coneKernel_norm_iteratedFDeriv_slice_le hjoint a j w).trans (hbound R hR j hj (a, w))

/-- The derivatives up to the order `J` of the symbol of a shell are at most `C R ^ J`. -/
theorem shell_symbol_derivative_bound (n J : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ i ≤ J, ∀ w : Spacetime n,
      ‖iteratedFDeriv ℝ i (coneFamily (shellProfile φ R) a) w‖ ≤ C * R ^ J := by
  obtain ⟨C, hC, hbound⟩ :=
    shellDeriv_compact_profile_symbol_bounds n J
      (coneKernel_contDiff_amplitude n)
      (coneKernel_hasCompactSupport_amplitude n)
      (coneKernel_contDiff_heightExtension n)
      (coneKernel_hasCompactSupport_heightExtension n) hφ hc
  refine ⟨C, hC, fun R hR a ha i hi w => ?_⟩
  have heq : coneFamily (n := n) (shellProfile φ R) a =
      fun w : Spacetime n =>
        ((coneKernel_amplitude w *
          φ (R * coneKernel_heightExtension (a, w)) : ℝ) : ℂ) :=
    funext fun w => coneKernel_shellSymbol_factorization hs (zero_le_one.trans hR) ha w
  rw [heq]
  exact hbound R hR a i hi w

/-- The derivatives of the symbol of a shell vanish outside of the ball of the radius `8`. -/
theorem support_iteratedFDeriv_shell_subset {n : ℕ} {φ : ℝ → ℝ} (hs : ∀ y, y ≤ 0 → φ y = 0)
    {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (i : ℕ) :
    Function.support (iteratedFDeriv ℝ i (coneFamily (n := n) (shellProfile φ R) a)) ⊆
      closedBall (0 : Spacetime n) 8 :=
  (subset_closure.trans (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) i)).trans
    (coneKernel_tsupport_coneFamily_subset
      (coneKernel_shellProfile_zero_of_nonpos hs hR) a)

end ConeMultiplier
