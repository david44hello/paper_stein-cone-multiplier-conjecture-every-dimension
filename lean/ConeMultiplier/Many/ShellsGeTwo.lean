/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Ratio
public import ConeMultiplier.Many.OctaveTwo
public import ConeMultiplier.Many.Interior
public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Many.ShellsGeTwoOne
public import ConeMultiplier.Many.ShellsGeTwoBand

/-!
# The shells over many octaves, `p ≥ 2`

The shells at the aperture `2^j b` live at the ratios `|ξ|/|τ| ~ 2^j`, so the `p`-th powers of the
maximal functions of the octaves can be summed.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### The shells live at one ratio -/

/-- In the support of the shells `|ξ|/(b|τ|)` is in `[1/2, 1]`. -/
private theorem ratio_range {n : ℕ} {b : ℝ} (hb : 0 < b) {w : Spacetime n} (hw : temporal w ≠ 0)
    (h0 : 0 < coneHeight b w) (h1 : coneHeight b w < 1 / 2) :
    1 / 2 * (b * |temporal w|) ≤ spatialNorm w ∧ spatialNorm w ≤ b * |temporal w| := by
  refine ⟨?_, ((Octave.coneHeight_pos_iff hb hw).1 h0).le⟩
  have h2 : 0 < b * |temporal w| := by positivity
  have h3 : (b * temporal w) ^ 2 = (b * |temporal w|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h4 : 1 / 2 < spatialNorm w ^ 2 / (b * |temporal w|) ^ 2 := by
    rw [coneHeight, h3] at h1
    linarith
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : 0 ≤ spatialNorm w := Real.sqrt_nonneg _
  by_contra h6
  nlinarith [not_le.1 h6]

/-- The projections to the ratio `2^j` do not change the shells at the aperture `2^j a`, in the
limit. -/
private theorem tendsto_projection {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {χ₁ : Space n → ℂ}
    (h₁ : IsAnnular 3 χ₁) {B : ℝ} (hB : ∀ ξ, ‖χ₁ ξ‖ ≤ B)
    (h1 : ∀ ξ, 1 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 → χ₁ ξ = 1) (j : ℤ) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun K : ℕ => symbolOp (fun w =>
        heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ j * a) w *
          ∑ k ∈ Finset.Icc (-(K : ℤ)) K, rectSymbol (bandSymbol χ₁ ManyShells.timeBand) j k w) f z)
      atTop (𝓝 (symbolOp (heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ j * a)) f z)) := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hb : 0 < (2 : ℝ) ^ j * a := mul_pos hj (by linarith [ha.1])
  have hm := ManyShells.measurable_heightSymbol (n := n) (ManyShells.measurable_shellSum lam)
    ((2 : ℝ) ^ j * a)
  refine Octave.tendsto_symbolOp (M := 1 * B) (m := fun (K : ℕ) w =>
    heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ j * a) w *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, rectSymbol (bandSymbol χ₁ ManyShells.timeBand) j k w)
    (fun K => hm.mul (Finset.measurable_sum _ fun k _ =>
    (ManyShells.contDiff_rectSymbol h₁ ManyShells.isAnnular_timeBand j k).continuous.measurable))
    (fun K w => ?_) ?_ f z
  · rw [norm_mul]
    exact mul_le_mul (ManyShells.norm_shell_le hlam _ w) (ManyShells.norm_sum_rectSymbol_le hB j _ w)
      (norm_nonneg _) zero_le_one
  · filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    by_cases h0 : heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ j * a) w = 0
    · simp only [h0, zero_mul, tendsto_const_nhds]
    · have h2 := ManyShells.shellSum_support hlam (y := coneHeight ((2 : ℝ) ^ j * a) w)
        fun h => h0 (by rw [heightSymbol, h, Complex.ofReal_zero])
      obtain ⟨h3, h4⟩ := ratio_range hb hw h2.1 h2.2
      have h5 : 0 ≤ (2 : ℝ) ^ j * |temporal w| := by positivity
      have h6 : (2 : ℝ) ^ j * a * |temporal w| = a * ((2 : ℝ) ^ j * |temporal w|) := by ring
      rw [h6] at h3 h4
      have h7 := (ManyShells.hasSum_rectSymbol (χ₁ := χ₁) h1 (j := j) hw
        (by nlinarith [ha.1]) (by nlinarith [ha.2])).comp tendsto_Icc_int
      have h8 := h7.const_mul (heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ j * a) w)
      rw [mul_one] at h8
      exact h8

/-! ### The sum over the octaves -/

/-- The `p`-th power of a supremum over octaves is at most the sum of the `p`-th powers. -/
private theorem iSup_rpow_le_sum {p : ℝ} (hp : 0 < p) (J : Finset ℤ) (A : Finset ℝ)
    (g : ℤ → ℝ → ℝ≥0∞) :
    (⨆ q ∈ J ×ˢ A, g q.1 q.2) ^ p ≤ ∑ j ∈ J, (⨆ a ∈ A, g j a) ^ p := by
  have h : (⨆ q ∈ J ×ˢ A, g q.1 q.2) ≤ (∑ j ∈ J, (⨆ a ∈ A, g j a) ^ p) ^ (1 / p) := by
    refine iSup₂_le fun q hq => ?_
    obtain ⟨hj, ha⟩ := Finset.mem_product.1 hq
    calc g q.1 q.2 ≤ ⨆ a ∈ A, g q.1 a := le_iSup₂ (f := fun a (_ : a ∈ A) => g q.1 a) q.2 ha
      _ = ((⨆ a ∈ A, g q.1 a) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun j => (⨆ a ∈ A, g j a) ^ p) (fun _ _ => zero_le) hj)
          (by positivity)
  refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Bounds for each octave, applied to one function for each octave, can be summed. -/
private theorem sum_octaves {n : ℕ} {p : ℝ} (hp : 0 < p) {Φ : ℝ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (J : Finset ℤ) (A : Finset ℝ) (f : 𝓢(Spacetime n, ℂ)) (F : ℤ → 𝓢(Spacetime n, ℂ))
    (h1 : ∀ j, lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ)
      volume ≤ ENNReal.ofReal C₁ * eLpNorm (F j) (ENNReal.ofReal p) volume)
    (h2 : ∑ j ∈ J, ∫⁻ z, ‖F j z‖ₑ ^ p ≤ ENNReal.ofReal C₂ * ∫⁻ z, ‖f z‖ₑ ^ p) :
    lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ q.1 * q.2)) (F q.1) z‖ₑ)
      volume ≤ ENNReal.ofReal (C₁ * C₂ ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  refine lpNorm_le_of_rpow hp ?_
  have hm : ∀ j, Measurable fun z =>
      (⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ) ^ p := fun j =>
    (measurable_finsetSup A fun a => (continuous_symbolOp _ _).measurable.enorm).pow_const p
  have h3 : ∀ j, ∫⁻ z, (⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ) ^ p ≤
      ENNReal.ofReal C₁ ^ p * ∫⁻ z, ‖F j z‖ₑ ^ p := fun j => by
    rw [← lpNorm_rpow hp, ← eLpNorm_ofReal_rpow hp (F j).continuous.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (h1 j) hp.le
  calc _ ≤ ∫⁻ z, ∑ j ∈ J, (⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ) ^ p :=
        lintegral_mono fun z => iSup_rpow_le_sum hp J A fun j a =>
          ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ
    _ = ∑ j ∈ J, ∫⁻ z, (⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) (F j) z‖ₑ) ^ p :=
        lintegral_finsetSum J fun j _ => hm j
    _ ≤ ∑ j ∈ J, ENNReal.ofReal C₁ ^ p * ∫⁻ z, ‖F j z‖ₑ ^ p := Finset.sum_le_sum fun j _ => h3 j
    _ = ENNReal.ofReal C₁ ^ p * ∑ j ∈ J, ∫⁻ z, ‖F j z‖ₑ ^ p := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal C₁ ^ p * (ENNReal.ofReal C₂ * ∫⁻ z, ‖f z‖ₑ ^ p) := mul_le_mul_right h2 _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, eLpNorm_ofReal_rpow hp f.continuous.aestronglyMeasurable,
          ENNReal.ofReal_mul hC₁, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by positivity), ← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one, mul_assoc]

/-- If the maximal function of one octave is bounded, then the maximal function of the shells of
all octaves is bounded, without any loss. -/
theorem shells_ge_two {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 0 < lam)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) f z -
        symbolOp (heightSymbol (interiorProfile lam) ((2 : ℝ) ^ j * a)) f z‖ₑ) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hone⟩ := ManyShells.shells_one_octave hn (by linarith) hlam h
  obtain ⟨χ₁, h₁, ⟨B, hB⟩, hχ⟩ := ManyShells.exists_spaceBand n
  obtain ⟨C₂, hC₂, hratio⟩ := ratio_projection_sum (n := n) h₁ ManyShells.isAnnular_timeBand hp
  refine ⟨C₁ * C₂ ^ (1 / p), by positivity, fun J A hA f => ?_⟩
  calc _ ≤ lpNorm p (fun z => ⨆ q ∈ J ×ˢ A,
        ‖symbolOp (heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ q.1 * q.2)) f z‖ₑ) volume := by
        refine lpNorm_mono hp0.le fun z => iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
        rw [ManyShells.coneOp_sub_interior hlam (mul_pos (by positivity) (by linarith [(hA a ha).1]))]
        exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) =>
          ‖symbolOp (heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ q.1 * q.2)) f z‖ₑ) (j, a)
          (Finset.mem_product.2 ⟨hj, ha⟩)
    _ ≤ _ := by
        refine lpNorm_iSup_le_of_tendsto hp0 (F := fun (K : ℕ) (q : ℤ × ℝ) z => symbolOp (fun w =>
          heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ q.1 * q.2) w *
            ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
              rectSymbol (bandSymbol χ₁ ManyShells.timeBand) q.1 k w) f z) (J ×ˢ A)
          (fun K q _ => (continuous_symbolOp _ _).measurable)
          (fun q hq z => tendsto_projection hlam h₁ hB hχ q.1 (hA _ (Finset.mem_product.1 hq).2) f z)
          fun K => ?_
        choose F hF hFf using fun j => ManyShells.exists_projection h₁ ManyShells.isAnnular_timeBand j
          (Finset.Icc (-(K : ℤ)) K) f
        have he : ∀ (q : ℤ × ℝ), symbolOp (fun w =>
            heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ q.1 * q.2) w *
              ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
                rectSymbol (bandSymbol χ₁ ManyShells.timeBand) q.1 k w) f =
            symbolOp (heightSymbol (ManyShells.shellSum lam) ((2 : ℝ) ^ q.1 * q.2)) (F q.1) := fun q => by
          rw [symbolOp, symbolOp]
          refine congrArg _ (funext fun w => ?_)
          rw [hFf, mul_assoc]
        simp only [he]
        refine sum_octaves hp0 hC₁ hC₂ J A f F (fun j => hone j A hA (F j)) ?_
        simp only [hF]
        exact hratio J _ f

end ConeMultiplier
