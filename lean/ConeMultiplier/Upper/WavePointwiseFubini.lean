/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.WavePointwiseKernel

/-!
# A shell as an integral of half waves
-/

@[expose] public section

namespace ConeMultiplier

namespace WaveRep

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- Composition for a function of two variables. -/
theorem stronglyMeasurable_comp_two {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {G : α → β → ℂ} (h : StronglyMeasurable fun q : α × β => G q.1 q.2)
    {a : γ → α} {b : γ → β} (ha : Measurable a) (hb : Measurable b) :
    StronglyMeasurable fun z => G (a z) (b z) :=
  h.comp_measurable (ha.prodMk hb)

/-- The half wave at time `u` of the slice `f(·, v)`, cut off with `X` in frequency. -/
noncomputable def sliceWave {n : ℕ} (X : Space n → ℂ) (f : Spacetime n → ℂ) (x : Space n)
    (u v : ℝ) : ℂ :=
  ∫ ξ : Space n, phase (inner ℝ ξ x) * (phase (-(u * ‖ξ‖)) * (X ξ * sliceHat f v ξ))

theorem stronglyMeasurable_sliceWave {n : ℕ} {X : Space n → ℂ} (hX : Continuous X)
    (f : 𝓢(Spacetime n, ℂ)) :
    StronglyMeasurable fun q : Space n × (ℝ × ℝ) => sliceWave X f q.1 q.2.1 q.2.2 := by
  have h1 : StronglyMeasurable fun z : (Space n × (ℝ × ℝ)) × Space n =>
      phase (inner ℝ z.2 z.1.1) :=
    (continuous_phase.comp (by fun_prop)).stronglyMeasurable
  have h2 : StronglyMeasurable fun z : (Space n × (ℝ × ℝ)) × Space n =>
      phase (-(z.1.2.1 * ‖z.2‖)) :=
    (continuous_phase.comp (by fun_prop)).stronglyMeasurable
  have h3 : StronglyMeasurable fun z : (Space n × (ℝ × ℝ)) × Space n => X z.2 :=
    (hX.comp (by fun_prop)).stronglyMeasurable
  have h4 : StronglyMeasurable fun z : (Space n × (ℝ × ℝ)) × Space n =>
      sliceHat f z.1.2.2 z.2 :=
    stronglyMeasurable_comp_two (G := sliceHat f) (stronglyMeasurable_sliceHat f)
      (a := fun z : (Space n × (ℝ × ℝ)) × Space n => z.1.2.2) (b := fun z => z.2)
      (by fun_prop) (by fun_prop)
  exact (h1.mul (h2.mul (h3.mul h4))).integral_prod_right'

theorem stronglyMeasurable_sliceWave_fixed {n : ℕ} {X : Space n → ℂ} (hX : Continuous X)
    (f : 𝓢(Spacetime n, ℂ)) (x : Space n) :
    StronglyMeasurable fun z : ℝ × ℝ => sliceWave X f x z.1 z.2 :=
  stronglyMeasurable_comp_two (G := fun (y : Space n) (z : ℝ × ℝ) => sliceWave X f y z.1 z.2)
    (stronglyMeasurable_sliceWave hX f) (a := fun _ : ℝ × ℝ => x) (b := fun z => z)
    measurable_const measurable_id

/-- The integrand in the variables `((ξ, τ), (η, v))`. -/
noncomputable def fourInt {n : ℕ} (X : Space n → ℂ) (A : ℝ × ℝ → ℂ) (f : Spacetime n → ℂ)
    (R a : ℝ) (x : Space n) (t : ℝ) (q : Space n × ℝ) (p : ℝ × ℝ) : ℂ :=
  phase (inner ℝ q.1 x + q.2 * t) * X q.1 *
    ((phase (p.1 * (R * (a * q.2 - ‖q.1‖))) * partialHat A q.2 p.1) *
      (phase (-(p.2 * q.2)) * sliceHat f p.2 q.1))

theorem stronglyMeasurable_fourInt {n : ℕ} {X : Space n → ℂ} (hX : Continuous X)
    {A : ℝ × ℝ → ℂ} (hA : Continuous A) (f : 𝓢(Spacetime n, ℂ)) (R a : ℝ) (x : Space n) (t : ℝ) :
    StronglyMeasurable (Function.uncurry (fourInt X A f R a x t)) := by
  have h1 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) =>
      phase (inner ℝ z.1.1 x + z.1.2 * t) :=
    (continuous_phase.comp (by fun_prop)).stronglyMeasurable
  have h2 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) => X z.1.1 :=
    (hX.comp (by fun_prop)).stronglyMeasurable
  have h3 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) =>
      phase (z.2.1 * (R * (a * z.1.2 - ‖z.1.1‖))) :=
    (continuous_phase.comp (by fun_prop)).stronglyMeasurable
  have h4 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) => partialHat A z.1.2 z.2.1 :=
    (stronglyMeasurable_partialHat hA).comp_measurable
      (by fun_prop : Measurable fun z : (Space n × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.1))
  have h5 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) => phase (-(z.2.2 * z.1.2)) :=
    (continuous_phase.comp (by fun_prop)).stronglyMeasurable
  have h6 : StronglyMeasurable fun z : (Space n × ℝ) × (ℝ × ℝ) => sliceHat f z.2.2 z.1.1 :=
    stronglyMeasurable_comp_two (G := sliceHat f) (stronglyMeasurable_sliceHat f)
      (a := fun z : (Space n × ℝ) × (ℝ × ℝ) => z.2.2) (b := fun z => z.1.1)
      (by fun_prop) (by fun_prop)
  exact (h1.mul h2).mul ((h3.mul h4).mul (h5.mul h6))

theorem integrable_fourInt {n : ℕ} {X : Space n → ℂ} (hX : Continuous X) (hXi : Integrable X)
    {A : ℝ × ℝ → ℂ} (hA : Continuous A) {β₁ β₂ : ℝ → ℝ} (h1 : Integrable β₁) (h2 : Integrable β₂)
    (hB : ∀ τ η, ‖partialHat A τ η‖ ≤ β₁ τ * β₂ η)
    (f : 𝓢(Spacetime n, ℂ)) (R a : ℝ) (x : Space n) (t : ℝ) :
    Integrable (Function.uncurry (fourInt X A f R a x t))
      ((volume : Measure (Space n × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
  obtain ⟨b, hb, hbd⟩ := exists_sliceHat_bound f
  have hg : Integrable (fun z : (Space n × ℝ) × (ℝ × ℝ) =>
      (‖X z.1.1‖ * β₁ z.1.2) * (β₂ z.2.1 * b z.2.2))
      ((volume : Measure (Space n × ℝ)).prod (volume : Measure (ℝ × ℝ))) :=
    (hXi.norm.mul_prod h1).mul_prod (h2.mul_prod hb)
  refine hg.mono' (stronglyMeasurable_fourInt hX hA f R a x t).aestronglyMeasurable
    (.of_forall fun z => ?_)
  simp only [Function.uncurry, fourInt, norm_mul, norm_phase, one_mul]
  have e1 := hB z.1.2 z.2.1
  have e2 := hbd z.2.2 z.1.1
  calc ‖X z.1.1‖ * (‖partialHat A z.1.2 z.2.1‖ * ‖sliceHat f z.2.2 z.1.1‖)
      ≤ ‖X z.1.1‖ * ((β₁ z.1.2 * β₂ z.2.1) * b z.2.2) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul e1 e2 (norm_nonneg _) ((norm_nonneg _).trans e1)
    _ = _ := by ring

theorem fourInt_left {n : ℕ} {X : Space n → ℂ} {A : ℝ × ℝ → ℂ}
    (hinv : ∀ τ y, ∫ η : ℝ, phase (η * y) * partialHat A τ η = A (τ, y))
    (f : 𝓢(Spacetime n, ℂ)) (R a : ℝ) (x : Space n) (t : ℝ) (q : Space n × ℝ) :
    ∫ p : ℝ × ℝ, fourInt X A f R a x t q p = phase (inner ℝ q.1 x + q.2 * t) *
      ((X q.1 * A (q.2, R * (a * q.2 - ‖q.1‖))) * 𝓕 (f : Spacetime n → ℂ) (joinTime q.1 q.2)) := by
  simp only [fourInt]
  rw [integral_const_mul]
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun η : ℝ => phase (η * (R * (a * q.2 - ‖q.1‖))) * partialHat A q.2 η)
    (fun v : ℝ => phase (-(v * q.2)) * sliceHat f v q.1)
  rw [hinv, ← fourier_joinTime] at h
  rw [Measure.volume_eq_prod, h]
  ring

theorem fourInt_right {n : ℕ} {X : Space n → ℂ} {A : ℝ × ℝ → ℂ}
    (f : 𝓢(Spacetime n, ℂ)) (R a : ℝ) (x : Space n) (t : ℝ) (p : ℝ × ℝ) :
    ∫ q : Space n × ℝ, fourInt X A f R a x t q p =
      waveKernel A (t - p.2 + p.1 * R * a) p.1 * sliceWave X f x (p.1 * R) p.2 := by
  have h := integral_prod_mul (μ := (volume : Measure (Space n))) (ν := (volume : Measure ℝ))
    (fun ξ : Space n => phase (inner ℝ ξ x) *
      (phase (-(p.1 * R * ‖ξ‖)) * (X ξ * sliceHat f p.2 ξ)))
    (fun τ : ℝ => phase ((t - p.2 + p.1 * R * a) * τ) * partialHat A τ p.1)
  rw [waveKernel, sliceWave, mul_comm, ← h, Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have key : phase (inner ℝ q.1 x + q.2 * t) * phase (p.1 * (R * (a * q.2 - ‖q.1‖))) *
      phase (-(p.2 * q.2)) = phase (inner ℝ q.1 x) * phase (-(p.1 * R * ‖q.1‖)) *
        phase ((t - p.2 + p.1 * R * a) * q.2) := by
    simp only [← phase_add]
    congr 1
    ring
  simp only [fourInt]
  linear_combination (X q.1 * partialHat A q.2 p.1 * sliceHat f p.2 q.1) * key

/-- The representation of the operator by half waves. -/
theorem wave_representation {n : ℕ} {X : Space n → ℂ} (hX : Continuous X) (hXi : Integrable X)
    {A : ℝ × ℝ → ℂ} (hA : Continuous A) {β₁ β₂ : ℝ → ℝ} (h1 : Integrable β₁) (h2 : Integrable β₂)
    (hB : ∀ τ η, ‖partialHat A τ η‖ ≤ β₁ τ * β₂ η)
    (hinv : ∀ τ y, ∫ η : ℝ, phase (η * y) * partialHat A τ η = A (τ, y))
    {M : Spacetime n → ℂ} (R a : ℝ)
    (hM : ∀ (ξ : Space n) τ, M (joinTime ξ τ) = X ξ * A (τ, R * (a * τ - ‖ξ‖)))
    (f : 𝓢(Spacetime n, ℂ)) (x : Space n) (t : ℝ) :
    symbolOp M f (joinTime x t) = ∫ p : ℝ × ℝ,
      waveKernel A (t - p.2 + p.1 * R * a) p.1 * sliceWave X f x (p.1 * R) p.2 := by
  have h := integral_integral_swap (integrable_fourInt hX hXi hA h1 h2 hB f R a x t)
  simp only [fourInt_left hinv, fourInt_right] at h
  rw [← h, symbolOp, fourierInv_eq_phase, integral_joinTime]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [inner_joinTime, hM]

end WaveRep

end ConeMultiplier
