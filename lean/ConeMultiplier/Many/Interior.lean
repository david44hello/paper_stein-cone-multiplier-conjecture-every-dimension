/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.TemporalMax
public import ConeMultiplier.Many.ProductLP
public import ConeMultiplier.Many.Dominate
public import ConeMultiplier.Upper.ConeKernel
public import ConeMultiplier.Many.InteriorOne
public import ConeMultiplier.Many.InteriorAperture

/-!
# The smooth interior over many octaves

For a smooth profile `Φ` the operators with the symbols `Φ(1 - |ξ|²/(2^j b τ)²)`, `j ∈ J`,
`b ∈ [1, 2]`, have a maximal function of norm `O(√(log(2 + |J|)))`. This is the only place where the
number of octaves enters for `p ≥ 2`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- One aperture in each octave. -/
theorem interior_max_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (1 : ℝ) 2, ∀ (J : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      lpNorm p (fun z => ⨆ j ∈ J, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * b)) f z‖ₑ) volume ≤
        ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hΦ.continuous
  obtain ⟨C, hC, h⟩ := Interior.finite_scales hn hp hΦ hc hs
  exact ⟨C, hC, fun b hb J f => Interior.height_of_rects hΦ hM (by linarith) hb J f
    fun s => h b hb J s f⟩

/-- All apertures of the octaves. -/
theorem interior_max {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) f z‖ₑ) volume ≤
        ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hΨ := Interior.contDiff_derivProfile hΦ
  obtain ⟨C₁, hC₁, h1⟩ := interior_max_one hn hp hΦ hc hs
  obtain ⟨C₂, hC₂, h2⟩ := interior_max_one hn hp hΨ (Interior.hasCompactSupport_derivProfile hc)
    (Interior.derivProfile_of_nonpos hΦ hs)
  refine ⟨C₁ + 2 * C₂, by positivity, fun J A hA f => ?_⟩
  have hr : 0 ≤ rootLog J.card := Real.sqrt_nonneg _
  set U : Spacetime n → ℝ≥0∞ := fun z =>
    ⨆ j ∈ J, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * 1)) f z‖ₑ with hU
  set V : ℝ → Spacetime n → ℝ≥0∞ := fun b z =>
    ⨆ j ∈ J, ‖symbolOp (heightSymbol (Interior.derivProfile Φ) ((2 : ℝ) ^ j * b)) f z‖ₑ with hV
  have hUm : Measurable U := Measurable.biSup _ J.countable_toSet fun j _ =>
    (continuous_symbolOp _ _).measurable.enorm
  have hVm : Measurable fun q : ℝ × Spacetime n => V q.1 q.2 :=
    Measurable.biSup _ J.countable_toSet fun j _ =>
      (Interior.measurable_symbolOp_joint hΨ.continuous.measurable _ f).enorm
  have hWm : Measurable fun z => ∫⁻ b in Icc (1 : ℝ) 2, V b z :=
    Measurable.lintegral_prod_left' (f := fun q : ℝ × Spacetime n => V q.1 q.2) hVm
  have hpt : ∀ z, (⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) f z‖ₑ) ≤
      U z + 2 * ∫⁻ b in Icc (1 : ℝ) 2, V b z := fun z => by
    refine iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
    refine (Interior.enorm_symbolOp_le hΦ hc _ (hA a ha) f z).trans (add_le_add ?_ ?_)
    · exact le_iSup₂ (f := fun j (_ : j ∈ J) =>
        ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * 1)) f z‖ₑ) j hj
    · refine mul_le_mul_right (lintegral_mono fun b => ?_) _
      exact le_iSup₂ (f := fun j (_ : j ∈ J) =>
        ‖symbolOp (heightSymbol (Interior.derivProfile Φ) ((2 : ℝ) ^ j * b)) f z‖ₑ) j hj
  have hW := Interior.lpNorm_mean_le (μ := (volume : Measure (Spacetime n))) hp hVm
    fun b hb => h2 b hb J f
  refine (lpNorm_mono hp0.le hpt).trans ?_
  refine (lpNorm_add_le hp.le hUm.aemeasurable (hWm.const_mul 2).aemeasurable).trans ?_
  rw [lpNorm_const_mul hp0 2 hWm.aemeasurable]
  refine (add_le_add (h1 1 ⟨le_rfl, one_le_two⟩ J f) (mul_le_mul_right hW 2)).trans_eq ?_
  rw [show (C₁ + 2 * C₂) * rootLog J.card = C₁ * rootLog J.card + 2 * (C₂ * rootLog J.card) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, add_mul, mul_assoc]

end ConeMultiplier
