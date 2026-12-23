/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The projection to a temporal slab, on Schwartz functions
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory
open scoped SchwartzMap FourierTransform

/-- For every symbol `ψ` in the frequency `τ` and every Schwartz function `f` there is exactly one Schwartz
function `g` with `𝓕 g = ψ(τ) 𝓕 f`. This is `P_slab f` in Theorem 1.3. -/
theorem slabProjection_existsUnique {n : ℕ} (ψ : 𝓢(ℝ, ℂ)) (f : 𝓢(Spacetime n, ℂ)) :
    ∃! g : 𝓢(Spacetime n, ℂ), ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 f w := by
  have ht : Function.HasTemperateGrowth fun w : Spacetime n => ψ (temporal w) :=
    ψ.hasTemperateGrowth.comp
      (EuclideanSpace.proj (Fin.last n) : Spacetime n →L[ℝ] ℝ).hasTemperateGrowth
  have h1 : ∀ w, (SchwartzMap.smulLeftCLM ℂ (fun w : Spacetime n => ψ (temporal w)) (𝓕 f) :
      𝓢(Spacetime n, ℂ)) w = ψ (temporal w) * (𝓕 f : 𝓢(Spacetime n, ℂ)) w := fun w => by
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun w : Spacetime n => ψ (temporal w)) (𝓕 f)), fun w => ?_,
    fun g hg => ?_⟩
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact h1 w
  · have h2 : 𝓕 g = SchwartzMap.smulLeftCLM ℂ (fun w : Spacetime n => ψ (temporal w)) (𝓕 f) :=
      SchwartzMap.ext fun w => (hg w).trans (h1 w).symm
    rw [← h2, FourierTransform.fourierInv_fourier_eq]

end ConeMultiplier
