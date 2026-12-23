/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Slab.ConvergeDensity

/-!
# A temporal multiplier that is `1` near the slab does not change `f`

If the spectrum of `f ∈ L^p` lies in the slab `c₁ ≤ |τ| ≤ c₂` and `ψ = 1` near the slab, then the
Schwartz functions `g_m` with `𝓕 g_m = ψ(τ) 𝓕 h_m` tend to `f` whenever `h_m → f` and `g_m`
is a Cauchy sequence.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

variable {n : ℕ}

private theorem temperate_temporal (ψ : 𝓢(ℝ, ℂ)) :
    Function.HasTemperateGrowth fun w : Spacetime n => ψ (temporal w) :=
  ψ.hasTemperateGrowth.comp
    (EuclideanSpace.proj (Fin.last n) : Spacetime n →L[ℝ] ℝ).hasTemperateGrowth

private theorem continuous_temporal_aux : Continuous (temporal : Spacetime n → ℝ) := by
  unfold temporal
  fun_prop

/-- `φ ↦ ψ(τ) φ` on Schwartz functions. -/
private noncomputable def mulTemporal (ψ : 𝓢(ℝ, ℂ)) : 𝓢(Spacetime n, ℂ) →L[ℂ] 𝓢(Spacetime n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ fun w : Spacetime n => ψ (temporal w)

private theorem mulTemporal_apply (ψ : 𝓢(ℝ, ℂ)) (φ : 𝓢(Spacetime n, ℂ)) (w : Spacetime n) :
    mulTemporal ψ φ w = ψ (temporal w) * φ w := by
  rw [mulTemporal, SchwartzMap.smulLeftCLM_apply_apply (temperate_temporal ψ), smul_eq_mul]

/-- The pairing `∫ φ f` as a continuous functional of `φ`. -/
private noncomputable def pair {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (φ : 𝓢(Spacetime n, ℂ)) : ℂ :=
  Lp.toTemperedDistribution f φ

private theorem pair_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (φ : 𝓢(Spacetime n, ℂ)) :
    pair f φ = ∫ z, φ z * f z :=
  Lp.toTemperedDistribution_apply f φ

private theorem continuous_pair {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Spacetime n))) : Continuous (pair f) :=
  map_continuous (Lp.toTemperedDistribution f)

private theorem pair_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Spacetime n))) (φ θ : 𝓢(Spacetime n, ℂ)) :
    pair f (φ - θ) = pair f φ - pair f θ :=
  map_sub (Lp.toTemperedDistribution f) φ θ

private theorem continuous_pair_left {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓢(Spacetime n, ℂ)) :
    Continuous fun f : Lp ℂ p (volume : Measure (Spacetime n)) => pair f φ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.comp
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Spacetime n)) p).continuous

private theorem eq_of_pair_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure (Spacetime n))} (h : ∀ φ, pair f φ = pair g φ) : f = g := by
  have h1 := Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (Spacetime n)))
    (p := p)
  refine LinearMap.ker_eq_bot.1 h1 ?_
  ext φ
  exact h φ

private theorem pair_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (g φ : 𝓢(Spacetime n, ℂ)) :
    pair (g.toLp p volume) φ = ∫ z, φ z * g z := by
  rw [pair_eq]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp p volume] with z hz
  rw [hz]

/-- The multiplier moves to the test function. -/
private theorem pair_projection {p : ℝ≥0∞} [Fact (1 ≤ p)] (ψ : 𝓢(ℝ, ℂ)) {g h : 𝓢(Spacetime n, ℂ)}
    (hg : ∀ w, 𝓕 g w = ψ (temporal w) * 𝓕 h w) (θ : 𝓢(Spacetime n, ℂ)) :
    pair (g.toLp p volume) (𝓕 θ) = pair (h.toLp p volume) (𝓕 (mulTemporal ψ θ)) := by
  rw [pair_toLp, pair_toLp, SchwartzMap.integral_fourier_mul_eq, SchwartzMap.integral_fourier_mul_eq]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change θ w * 𝓕 g w = mulTemporal ψ θ w * 𝓕 h w
  rw [hg, mulTemporal_apply]
  ring

/-- `(1 - ψ(τ)) θ` vanishes near the slab. -/
private theorem tsupport_sub_mulTemporal {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : b₁ < c₁) (hb₂ : c₂ < b₂) {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ∀ τ, |τ| ∈ Ioo b₁ b₂ → ψ τ = 1) (θ : 𝓢(Spacetime n, ℂ)) :
    ∀ w ∈ tsupport (θ - mulTemporal ψ θ : 𝓢(Spacetime n, ℂ)), |temporal w| ∉ Icc c₁ c₂ := by
  intro w hw hc
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
  have h1 : ∀ᶠ v : Spacetime n in 𝓝 w, |temporal v| ∈ Ioo b₁ b₂ :=
    continuous_temporal_aux.abs.continuousAt.eventually_mem
      (Ioo_mem_nhds (hb₁.trans_le hc.1) (hc.2.trans_lt hb₂))
  filter_upwards [h1] with v hv
  rw [_root_.sub_apply, mulTemporal_apply, hψ _ hv, one_mul, sub_self, Pi.zero_apply]

private theorem hasCompactSupport_sub_mulTemporal (ψ : 𝓢(ℝ, ℂ)) {θ : 𝓢(Spacetime n, ℂ)}
    (hθ : HasCompactSupport θ) : HasCompactSupport (θ - mulTemporal ψ θ : 𝓢(Spacetime n, ℂ)) := by
  refine hθ.mono fun w hw hz => hw ?_
  rw [_root_.sub_apply, mulTemporal_apply, hz, mul_zero, sub_self]

private theorem fourier_sub_schwartz (φ θ : 𝓢(Spacetime n, ℂ)) : 𝓕 (φ - θ) = 𝓕 φ - 𝓕 θ :=
  map_sub (FourierTransform.fourierCLM ℂ 𝓢(Spacetime n, ℂ)) φ θ

/-- The spectral condition: `ψ(τ)` may be left out. -/
private theorem pair_mulTemporal {p : ℝ≥0∞} [Fact (1 ≤ p)] {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : b₁ < c₁)
    (hb₂ : c₂ < b₂) {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ τ, |τ| ∈ Ioo b₁ b₂ → ψ τ = 1)
    {f : Lp ℂ p (volume : Measure (Spacetime n))} (hf : HasSlabSpectrum c₁ c₂ f)
    (θ : 𝓢(Spacetime n, ℂ)) : pair f (𝓕 (mulTemporal ψ θ)) = pair f (𝓕 θ) := by
  have h1 : pair f (𝓕 (θ - mulTemporal ψ θ)) = 0 := by
    refine eq_zero_of_hasCompactSupport (T := fun θ => pair f (𝓕 (θ - mulTemporal ψ θ))) ?_
      (fun φ hφ => ?_) θ
    · exact (continuous_pair f).comp ((FourierTransform.fourierCLM ℂ 𝓢(Spacetime n, ℂ)).continuous.comp
        (continuous_id.sub (mulTemporal ψ).continuous))
    · change pair f (𝓕 (φ - mulTemporal ψ φ)) = 0
      rw [pair_eq, ← hf _ (hasCompactSupport_sub_mulTemporal ψ hφ)
        (tsupport_sub_mulTemporal hb₁ hb₂ hψ φ)]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [fourier_sub_schwartz, pair_sub, sub_eq_zero] at h1
  exact h1.symm

/-- The projections of the approximations converge to `f`. -/
theorem tendsto_slabProjection {p : ℝ≥0∞} [Fact (1 ≤ p)] {b₁ b₂ c₁ c₂ : ℝ} (hb₁ : b₁ < c₁)
    (hb₂ : c₂ < b₂) {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ τ, |τ| ∈ Ioo b₁ b₂ → ψ τ = 1)
    {f : Lp ℂ p (volume : Measure (Spacetime n))} (hf : HasSlabSpectrum c₁ c₂ f)
    {g h : ℕ → 𝓢(Spacetime n, ℂ)} (hg : ∀ m w, 𝓕 (g m) w = ψ (temporal w) * 𝓕 (h m) w)
    (hh : Tendsto (fun m => (h m).toLp p volume) atTop (𝓝 f))
    (hc : CauchySeq fun m => (g m).toLp p volume) :
    Tendsto (fun m => (g m).toLp p volume) atTop (𝓝 f) := by
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  have hGf : G = f := by
    refine eq_of_pair_eq fun φ => ?_
    have h1 : 𝓕 (𝓕⁻ φ) = φ := FourierTransform.fourier_fourierInv_eq φ
    have h2 := ((continuous_pair_left φ).tendsto G).comp hG
    have h3 := ((continuous_pair_left (𝓕 (mulTemporal ψ (𝓕⁻ φ)))).tendsto f).comp hh
    rw [pair_mulTemporal hb₁ hb₂ hψ hf, h1] at h3
    refine tendsto_nhds_unique h2 (h3.congr fun m => ?_)
    have h4 := pair_projection (p := p) ψ (hg m) (𝓕⁻ φ)
    rw [h1] at h4
    exact h4.symm
  rwa [hGf] at hG

end ConeMultiplier
