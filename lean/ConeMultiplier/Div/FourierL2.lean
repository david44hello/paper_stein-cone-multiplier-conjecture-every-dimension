/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# The Fourier transform of `L²` agrees with the Fourier integral on `L¹ ∩ L²`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem memLp_fourierInv {g : V → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    ∃ h : MemLp (𝓕⁻ g) 2, (𝓕 (h.toLp (𝓕⁻ g)) : Lp ℂ 2 (volume : Measure V)) = h2.toLp g := by
  set G : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (h2.toLp g) with hG
  have hFc : Continuous (𝓕⁻ g) := by
    have h : 𝓕⁻ g = fun z => ∫ w, Real.fourierChar ⟪w, z⟫ • g w :=
      funext fun z => Real.fourierInv_eq g z
    have hc := Real.continuous_fourierChar
    rw [h]
    refine continuous_of_dominated (bound := fun w => ‖g w‖) (fun z => ?_)
      (fun z => Eventually.of_forall fun w => by rw [Circle.norm_smul]) h1.norm
      (Eventually.of_forall fun w => ?_)
    · have h3 : Continuous fun w : V => (Real.fourierChar ⟪w, z⟫ : ℂ) := by fun_prop
      exact h3.aestronglyMeasurable.smul h1.aestronglyMeasurable
    · simp only [Circle.smul_def]
      fun_prop
  -- both functions have the same integrals against Schwartz functions
  have hG' : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x * G x = ∫ w, 𝓕⁻ φ w * g w := by
    intro φ
    have h3 := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp g))
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul] at h3
    rw [← hG] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with w hw
    rw [hw]
  have hF' : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x * 𝓕⁻ g x = ∫ w, 𝓕⁻ φ w * g w := by
    intro φ
    have hswap := integral_integral_swap (μ := (volume : Measure V)) (ν := (volume : Measure V))
      (f := fun x w => φ x * ((Real.fourierChar ⟪w, x⟫ : ℂ) * g w)) (by
        have hp : Integrable (fun q : V × V => φ q.1 * g q.2) (volume.prod volume) :=
          φ.integrable.mul_prod h1
        have hc : Continuous fun q : V × V => (Real.fourierChar ⟪q.2, q.1⟫ : ℂ) := by
          have := Real.continuous_fourierChar
          fun_prop
        refine hp.norm.mono' ?_ (Eventually.of_forall fun q => ?_)
        · have := hc.aestronglyMeasurable (μ := (volume : Measure V).prod volume) |>.mul
            hp.aestronglyMeasurable
          refine this.congr (Eventually.of_forall fun q => ?_)
          simp only [Pi.mul_apply, Function.uncurry]
          ring
        · simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, le_refl])
    calc ∫ x, φ x * 𝓕⁻ g x
        = ∫ x, ∫ w, φ x * ((Real.fourierChar ⟪w, x⟫ : ℂ) * g w) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
          rw [integral_const_mul]
      _ = ∫ w, ∫ x, φ x * ((Real.fourierChar ⟪w, x⟫ : ℂ) * g w) := hswap
      _ = ∫ w, 𝓕⁻ φ w * g w := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
          rw [← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [real_inner_comm w x]
          ring
  have hae : ∀ᵐ x, G x = 𝓕⁻ g x := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp G).locallyIntegrable (by norm_num))
      hFc.locallyIntegrable fun ψ hψ hψc => ?_
    have hc : HasCompactSupport fun x => (ψ x : ℂ) := hψc.comp_left Complex.ofReal_zero
    have hs : ContDiff ℝ ∞ fun x => (ψ x : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
    have h3 := (hG' (hc.toSchwartzMap hs)).trans (hF' (hc.toSchwartzMap hs)).symm
    simpa [Complex.real_smul] using h3
  have hL : MemLp (𝓕⁻ g) 2 := (memLp_congr_ae hae).1 (Lp.memLp G)
  refine ⟨hL, ?_⟩
  have h3 : hL.toLp (𝓕⁻ g) = G :=
    Lp.ext (hL.coeFn_toLp.trans (Eventually.mono hae fun x hx => hx.symm))
  rw [h3, hG]
  exact FourierTransform.fourier_fourierInv_eq (h2.toLp g)

end ConeMultiplier
