/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.WavePointwiseCoords

/-!
# The amplitude of a shell in the variables `τ` and `y = R (aτ - |ξ|)`
-/

@[expose] public section

namespace ConeMultiplier

namespace WaveRep

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.LocalSmoothing
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- A smooth cutoff, equal to `1` on `[1/4, 2]`, with support in `(1/8, 3)`. -/
noncomputable def heightCut : ContDiffBump (9 / 8 : ℝ) where
  rIn := 7 / 8
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem heightCut_eq_one {y : ℝ} (h1 : 1 / 4 ≤ y) (h2 : y ≤ 2) : heightCut y = 1 := by
  refine heightCut.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [heightCut]
  constructor <;> linarith

theorem heightCut_support {y : ℝ} (h : heightCut y ≠ 0) : 1 / 8 < y ∧ y < 3 := by
  by_contra h1
  refine h (heightCut.zero_of_le_dist ?_)
  rw [Real.dist_eq]
  simp only [heightCut]
  by_contra h2
  rw [not_le, abs_lt] at h2
  exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem apertureCut_eq_one {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) : apertureCut a = 1 := by
  refine apertureCut.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [apertureCut]
  constructor <;> linarith [ha.1, ha.2]

theorem apertureCut_support {a : ℝ} (h : apertureCut a ≠ 0) : 3 / 4 < a ∧ a < 9 / 4 := by
  by_contra h1
  refine h (apertureCut.zero_of_le_dist ?_)
  rw [Real.dist_eq]
  simp only [apertureCut]
  by_contra h2
  rw [not_le, abs_lt] at h2
  exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem timeCut_support {τ : ℝ} (h : timeCut τ ≠ 0) : 1 / 2 < τ ∧ τ < 2 :=
  positiveDyadicPower_support h

/-- The amplitude at the point `((a, δ), (τ, y))`. -/
noncomputable def ampReal (φ : ℝ → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  apertureCut q.1.1 * timeCut q.2.1 * (heightCut (q.2.2 / (q.1.1 * q.2.1)) *
    φ (q.2.2 / (q.1.1 * q.2.1) * (2 - q.1.2 * (q.2.2 / (q.1.1 * q.2.1)))))

/-- The amplitude with values in `ℂ`. -/
noncomputable def amp (φ : ℝ → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ := (ampReal φ q : ℂ)

theorem ampReal_support {φ : ℝ → ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} (h : ampReal φ q ≠ 0) :
    q.2 ∈ Icc (1 / 2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 14 := by
  rw [ampReal, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := h
  have a1 := apertureCut_support h1
  have a2 := timeCut_support h2
  have a3 := heightCut_support h3
  have hp : 0 < q.1.1 * q.2.1 := mul_pos (by linarith) (by linarith)
  have h4 : q.1.1 * q.2.1 ≤ 9 / 4 * 2 :=
    mul_le_mul a1.2.le a2.2.le (by linarith) (by norm_num)
  rw [div_lt_iff₀ hp, lt_div_iff₀ hp] at a3
  exact ⟨⟨a2.1.le, a2.2.le⟩, ⟨by nlinarith [a3.1], by nlinarith [a3.2]⟩⟩

theorem tsupport_amp (φ : ℝ → ℝ) :
    tsupport (amp φ) ⊆ univ ×ˢ (Icc (1 / 2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 14) := by
  refine closure_minimal (fun q hq => ⟨trivial, ?_⟩)
    (isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc))
  refine ampReal_support (φ := φ) fun h => hq ?_
  rw [amp, h, Complex.ofReal_zero]

theorem contDiff_ampReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (ampReal φ) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : 1 / 2 < q.1.1 ∧ 1 / 4 < q.2.1
  · have hne : q.1.1 * q.2.1 ≠ 0 := (mul_pos (by linarith [h.1]) (by linarith [h.2])).ne'
    have hY : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2 / (q.1.1 * q.2.1)) q :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) q).div
        (by fun_prop) hne
    have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => apertureCut q.1.1) q :=
      (apertureCut.contDiff.comp (by fun_prop :
        ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => timeCut q.2.1) q :=
      ((contDiff_positiveDyadicPower 0).comp (by fun_prop :
        ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1)).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        heightCut (q.2.2 / (q.1.1 * q.2.1))) q :=
      heightCut.contDiff.contDiffAt.comp q hY
    have h4 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        φ (q.2.2 / (q.1.1 * q.2.1) * (2 - q.1.2 * (q.2.2 / (q.1.1 * q.2.1))))) q :=
      hφ.contDiffAt.comp q (hY.mul (contDiffAt_const.sub
        ((by fun_prop : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) q).mul hY)))
    exact (h1.mul h2).mul (h3.mul h4)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < 3 / 4 ∨ p.2.1 < 1 / 2} :=
      (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).union
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
    have hq : q ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < 3 / 4 ∨ p.2.1 < 1 / 2} := by
      by_contra h5
      rw [mem_ofPred_eq, not_or, not_lt, not_lt] at h5
      exact h ⟨by linarith [h5.1], by linarith [h5.2]⟩
    filter_upwards [ho.mem_nhds hq] with p hp
    by_contra h6
    rw [← ne_eq, ampReal, mul_ne_zero_iff, mul_ne_zero_iff] at h6
    rcases hp with hp | hp
    · linarith [(apertureCut_support h6.1.1).1]
    · linarith [(timeCut_support h6.1.2).1]

theorem contDiff_amp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (amp φ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_ampReal hφ)

theorem continuous_amp_slice {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    Continuous fun z : ℝ × ℝ => amp φ (p, z) :=
  (contDiff_amp hφ).continuous.comp (by fun_prop)

theorem amp_eq_zero_left (φ : ℝ → ℝ) (p : ℝ × ℝ) {τ : ℝ} (h : τ ∉ Icc (1 / 2 : ℝ) 2) (y : ℝ) :
    amp φ (p, (τ, y)) = 0 := by
  by_contra h1
  refine h (ampReal_support (φ := φ) (q := (p, (τ, y))) fun h2 => h1 ?_).1
  rw [amp, h2, Complex.ofReal_zero]

/-- The symbol of a shell in the new variables. The factor `χ(2πξ)` is `1` on the support. -/
theorem halfFamily_eq_amp {n : ℕ} {φ : ℝ → ℝ} (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2)
    {χ : Space n → ℂ} (h1 : ∀ ξ : Space n, 1 / 8 ≤ ‖ξ‖ → ‖ξ‖ ≤ 8 → χ ((2 * Real.pi) • ξ) = 1)
    {R : ℝ} (hR : 4 ≤ R) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (ξ : Space n) (τ : ℝ) :
    halfFamily (shellProfile φ R) a (joinTime ξ τ) =
      χ ((2 * Real.pi) • ξ) * amp φ ((a, R⁻¹), (τ, R * (a * τ - ‖ξ‖))) := by
  have hR0 : 0 < R := by linarith
  simp only [halfFamily, amp, ampReal, coneHeight, spatialNorm_joinTime, temporal_joinTime,
    shellProfile, apertureCut_eq_one ha]
  by_cases hτ : timeCut τ = 0
  · simp [hτ]
  obtain ⟨t1, t2⟩ := timeCut_support hτ
  have hp : 0 < a * τ := mul_pos (by linarith [ha.1]) (by linarith)
  have hp0 : a * τ ≠ 0 := hp.ne'
  set s := ‖ξ‖ / (a * τ) with hsd
  have hs0 : 0 ≤ s := by positivity
  have hξ : ‖ξ‖ = s * (a * τ) := by rw [hsd, div_mul_cancel₀ _ hp0]
  have e1 : R * (a * τ - ‖ξ‖) / (a * τ) = R * (1 - s) := by
    rw [hξ, show R * (a * τ - s * (a * τ)) = R * (1 - s) * (a * τ) by ring, mul_div_cancel_right₀ _ hp0]
  have e2 : ‖ξ‖ ^ 2 / (a * τ) ^ 2 = s ^ 2 := by rw [hsd, div_pow]
  have e3 : R * (1 - s) * (2 - R⁻¹ * (R * (1 - s))) = R * (1 - s ^ 2) := by field_simp; ring
  rw [e1, e2, e3]
  by_cases hz : φ (R * (1 - s ^ 2)) = 0
  · simp [hz]
  obtain ⟨k1, k2⟩ := hs _ hz
  have hs1 : s < 1 := by
    by_contra h
    have : 1 ≤ s ^ 2 := one_le_pow₀ (not_lt.1 h)
    nlinarith
  have hs2 : 1 / 2 < s := by
    by_contra h
    have h2 : s ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hs0 (not_lt.1 h) 2
    nlinarith
  have hfac : R * (1 - s ^ 2) = R * (1 - s) * (1 + s) := by ring
  have hpos : 0 < R * (1 - s) := mul_pos hR0 (by linarith)
  have hY : heightCut (R * (1 - s)) = 1 := by
    refine heightCut_eq_one ?_ ?_
    · rw [hfac] at k1; nlinarith
    · rw [hfac] at k2; nlinarith
  have ha1 : 1 / 2 ≤ a * τ := by nlinarith [ha.1]
  have ha2 : a * τ ≤ 4 := by nlinarith [ha.1, ha.2]
  have hc : χ ((2 * Real.pi) • ξ) = 1 := by
    refine h1 ξ ?_ ?_
    · rw [hξ]; nlinarith
    · rw [hξ]; nlinarith
  rw [hY, hc]
  push_cast
  ring

end WaveRep

end ConeMultiplier
