/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.InteriorKernel
public import ConeMultiplier.Many.TemporalMax
public import ConeMultiplier.Many.ProductLP

/-!
# The interior over many octaves: one aperture in each octave, finitely many scales
-/

@[expose] public section

namespace ConeMultiplier.Interior

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

theorem hasTemperateGrowth_rect {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0)
    (b : ℝ) (j k : ℤ) : (rectSymbol (coneFamily (n := n) Φ b) j k).HasTemperateGrowth := by
  have hfam := symbolFamily_coneFamily (n := n) hΦ hs
  exact (hasCompactSupport_rectSymbol (slice_compact hfam b) j k).hasTemperateGrowth
    (contDiff_rectSymbol (slice_smooth hfam b) j k)

/-- The band projection does not change the pieces of the scale `k`. -/
theorem symbolOp_rect_band {Φ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) {χ : ℝ → ℂ}
    (hχ : ∀ y, 1 / 2 ≤ |y| → |y| ≤ 2 → χ y = 1) (j k : ℤ) {f g : 𝓢(Spacetime n, ℂ)}
    (hg : ∀ w, 𝓕 (g : Spacetime n → ℂ) w = χ ((2 : ℝ) ^ (-k) * temporal w) *
      𝓕 (f : Spacetime n → ℂ) w) (z : Spacetime n) :
    symbolOp (rectSymbol (coneFamily Φ b) j k) g z =
      symbolOp (rectSymbol (coneFamily Φ b) j k) f z := by
  rw [symbolOp, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  by_cases hw : rectSymbol (coneFamily Φ b) j k w = 0
  · rw [hw, zero_mul, zero_mul]
  · have h := temporal_of_rectSymbol_ne_zero hb hw
    have h2 : |(2 : ℝ) ^ (-k) * temporal w| = (2 : ℝ) ^ (-k) * |temporal w| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    rw [hg, hχ _ (by rw [h2]; exact h.1) (by rw [h2]; exact h.2), one_mul]

/-- The temporal frequencies of the pieces of the scale `k`. -/
theorem temporal_band {Φ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) {j k : ℤ} {w : Spacetime n}
    (h : rectSymbol (coneFamily Φ b) j k w ≠ 0) :
    (2 : ℝ) ^ (k - ((1 : ℕ) : ℤ)) ≤ |temporal w| ∧ |temporal w| ≤ (2 : ℝ) ^ (k + ((1 : ℕ) : ℤ)) := by
  obtain ⟨h1, h2⟩ := temporal_of_rectSymbol_ne_zero hb h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [zpow_neg, inv_mul_eq_div] at h1 h2
  rw [le_div_iff₀ hk] at h1
  rw [div_le_iff₀ hk] at h2
  rw [zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, Nat.cast_one, zpow_one]
  constructor <;> linarith

/-- The supremum of the squares over the scales, with the maximal functions. -/
theorem square_le {s : Finset ℤ} {J : Finset ℤ} {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞}
    {H : ℤ → J → ℝ≥0∞} {G : ℤ → ℝ≥0∞} (h : ∀ k i, H k i ≤ c * G k) :
    (∑ k ∈ s, (⨆ i, H k i) ^ (2 : ℝ)) ^ (p / 2) ≤ c ^ p * (∑ k ∈ s, G k ^ (2 : ℝ)) ^ (p / 2) := by
  have h1 : ∑ k ∈ s, (⨆ i, H k i) ^ (2 : ℝ) ≤ c ^ (2 : ℝ) * ∑ k ∈ s, G k ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    exact ENNReal.rpow_le_rpow (iSup_le fun i => h k i) zero_le_two
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  congr 2
  ring

/-- One aperture in each octave, finitely many scales. -/
theorem finite_scales (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (1 : ℝ) 2, ∀ (J s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      lpNorm p (fun z => ⨆ j ∈ J,
        ‖∑ k ∈ s, symbolOp (rectSymbol (coneFamily Φ b) j k) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * rootLog J.card) * eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := rect_pointwise n hΦ hc hs
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_band_cut
  obtain ⟨C₂, hC₂, h2⟩ := temporal_max n hp 1
  obtain ⟨C₃, h3⟩ := vector_maximal_mixed n hp one_lt_two
  obtain ⟨C₄, hC₄, h4⟩ := temporal_littlewoodPaley (n := n) hχ hp
  set D : ℝ := (C₃ * C₄) ^ (1 / p) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDp : ENNReal.ofReal D ^ p = C₃ * ENNReal.ofReal C₄ := by
    rw [hD, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal]
  refine ⟨C₂ * C₁ * D, by positivity, fun b hb J s f => ?_⟩
  have hr : 0 ≤ rootLog J.card := Real.sqrt_nonneg _
  choose H hH hHf using fun (k : ℤ) (i : J) =>
    exists_schwartz_op (hasTemperateGrowth_rect (n := n) hΦ hs b i k) f
  choose G hG hGf using fun k : ℤ =>
    exists_schwartz_op (hasTemperateGrowth_band (n := n) hχ.smooth hχc k) f
  have hband : ∀ k ∈ s, ∀ (i : J) w, 𝓕 (H k i : Spacetime n → ℂ) w ≠ 0 →
      (2 : ℝ) ^ (k - ((1 : ℕ) : ℤ)) ≤ |temporal w| ∧
        |temporal w| ≤ (2 : ℝ) ^ (k + ((1 : ℕ) : ℤ)) := fun k _ i w hw =>
    temporal_band hb fun h0 => hw (by rw [hHf, h0, zero_mul])
  have hpt : ∀ z k (i : J), ‖H k i z‖ₑ ≤
      ENNReal.ofReal C₁ * maxSpace (maxTime fun y => ‖G k y‖ₑ) z := fun z k i => by
    rw [hH, ← symbolOp_rect_band hb hχ1 i k (hGf k)]
    exact h1 b hb i k (G k) z
  have hsup : ∀ z, (⨆ j ∈ J, ‖∑ k ∈ s, symbolOp (rectSymbol (coneFamily Φ b) j k) f z‖ₑ) =
      ⨆ i : J, ‖∑ k ∈ s, H k i z‖ₑ := fun z => by
    simp only [hH]
    rw [iSup_subtype']
  refine lpNorm_le_of_rpow hp0 ?_
  simp only [hsup]
  calc ∫⁻ z, (⨆ i : J, ‖∑ k ∈ s, H k i z‖ₑ) ^ p
      ≤ ENNReal.ofReal (C₂ * rootLog J.card) ^ p *
          ∫⁻ z, (∑ k ∈ s, (⨆ i, ‖H k i z‖ₑ) ^ (2 : ℝ)) ^ (p / 2) := by
        have h := h2 J s H hband
        rwa [Fintype.card_coe] at h
    _ ≤ ENNReal.ofReal (C₂ * rootLog J.card) ^ p * (ENNReal.ofReal C₁ ^ p *
          ∫⁻ z, (∑ k ∈ s, maxSpace (maxTime fun y => ‖G k y‖ₑ) z ^ (2 : ℝ)) ^ (p / 2)) := by
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        exact lintegral_mono fun z => square_le hp0 (hpt z)
    _ ≤ ENNReal.ofReal (C₂ * rootLog J.card) ^ p * (ENNReal.ofReal C₁ ^ p *
          (C₃ * (ENNReal.ofReal C₄ * ∫⁻ z, ‖f z‖ₑ ^ p))) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine (h3 ℤ s (fun k y => ‖G k y‖ₑ) fun k => (G k).continuous.measurable.enorm).trans ?_
        refine mul_le_mul_right ?_ _
        simp only [hG]
        exact h4 s f
    _ = (ENNReal.ofReal (C₂ * C₁ * D * rootLog J.card) *
          eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          eLpNorm_ofReal_rpow hp0 f.continuous.aestronglyMeasurable,
          show C₂ * C₁ * D * rootLog J.card = C₂ * rootLog J.card * (C₁ * D) by ring,
          ENNReal.ofReal_mul (p := C₂ * rootLog J.card) (by positivity), ENNReal.ofReal_mul hC₁,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hDp]
        ring

end ConeMultiplier.Interior
