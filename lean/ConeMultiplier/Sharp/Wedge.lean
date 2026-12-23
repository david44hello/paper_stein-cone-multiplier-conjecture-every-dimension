/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.RadialKernel
public import ConeMultiplier.Upper.WavePointwiseCoords
public import ConeMultiplier.Sharp.WedgeDiverge
public import ConeMultiplier.Sharp.WedgeInput
public import ConeMultiplier.Sharp.WedgeLower

/-!
# An interval of apertures, `1 < p ≤ 2`: no bound for `λ ≤ (n+1)(1/p - 1/2)`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-- The maximal operator is at least `c |x|^{-d}` on the wedge, `d = (n+1)/2 + λ`. -/
private theorem maxOp_wedge {lam a₀ a₁ c R d : ℝ} (hR : 1 ≤ R) {f : 𝓢(Spacetime n, ℂ)}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → ∀ a ∈ Icc a₀ a₁,
      c * ‖x‖ ^ (-d) ≤ ‖coneOp lam a f (joinTime x (-(a * ‖x‖)))‖)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hx : R ≤ ‖x‖) (h1 : -(a₁ * ‖x‖) ≤ t)
    (h2 : t ≤ -(a₀ * ‖x‖)) :
    ENNReal.ofReal (c * ‖x‖ ^ (-d)) ≤ maxOp lam (Icc a₀ a₁) f (joinTime x t) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have ha : -t / ‖x‖ ∈ Icc a₀ a₁ := by
    constructor
    · rw [le_div_iff₀ hx0]
      linarith
    · rw [div_le_iff₀ hx0]
      linarith
  have h3 := h x hx _ ha
  rw [div_mul_cancel₀ _ hx0.ne', neg_neg] at h3
  refine le_trans ?_ (le_iSup₂ (f := fun a (_ : a ∈ Icc a₀ a₁) => ‖coneOp lam a f (joinTime x t)‖ₑ)
    (-t / ‖x‖) ha)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h3

/-- An input whose maximal function is at least `c |x|^{-d}` on the wedge, `d = (n+1)/2 + λ`. -/
private theorem exists_wedge_input (hn : 1 ≤ n) {lam : ℝ} (hlam0 : 0 ≤ lam) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ < a₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ (f : 𝓢(Spacetime n, ℂ)) (c R : ℝ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) ∧ 0 < c ∧ 1 ≤ R ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), R ≤ ‖x‖ → -(a₁ * ‖x‖) ≤ t → t ≤ -(a₀ * ‖x‖) →
        ENNReal.ofReal (c * ‖x‖ ^ (-(((n : ℝ) + 1) / 2 + lam))) ≤ maxOp lam (Icc a₀ a₁) f (joinTime x t) := by
  have hN : 0 < a₁ * c₂ := mul_pos (ha₀.trans ha) (hc₁.trans hc)
  obtain ⟨ψ, χ, f, hψc, hψ0, hψs, hψ1, hχ, hf⟩ := WedgeAux.exists_input n hc hN
  obtain ⟨c, R, hc0, hR, h⟩ := WedgeAux.exists_lower (a₁ := a₁) hn hlam0 ha₀ hc₁ hψc hψ0 hψs hψ1
  refine ⟨f, c, R, fun w hw => ?_, hc0, hR, maxOp_wedge hR fun x hx a haa => ?_⟩
  · rw [SchwartzMap.fourier_coe, hf] at hw
    have h1 := hψs _ (left_ne_zero_of_mul (Complex.ofReal_ne_zero.1 hw))
    rwa [abs_of_pos (hc₁.trans_le h1.1)]
  have ha' : 0 < a := ha₀.trans_le haa.1
  rw [WedgeAux.coneOp_joinTime hlam0 ha' (ψ := ψ) (χ := χ) f (fun ξ τ => ?_) (fun τ hτ => ?_)]
  · exact h x hx a haa
  · rw [hf, WaveRep.temporal_joinTime, ShellsLt.spatial_joinTime]
  · have h1 := hψs τ hτ
    refine ⟨hc₁.trans_le h1.1, fun ξ hξ => hχ ξ (hξ.le.trans ?_)⟩
    exact mul_le_mul haa.2 h1.2 (hc₁.le.trans h1.1) (ha₀.trans ha).le

/-- The maximal operator over an interval of apertures is not bounded on `L^p`, `1 < p ≤ 2`, for
`0 ≤ λ ≤ (n+1)(1/p - 1/2)`, also for inputs with temporal frequencies in a slab. -/
theorem interval_unbounded_le_two (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ ((n : ℝ) + 1) * (1 / p - 1 / 2)) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      strongNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p) := by
  rintro ⟨C, hC⟩
  obtain ⟨f, c, R, hf, hc0, hR, h⟩ := exists_wedge_input hn hlam0 ha₀ ha hc₁ hc
  have hp0 : 0 < p := by linarith
  have hd : p * (((n : ℝ) + 1) / 2 + lam) ≤ n + 1 := by
    calc p * (((n : ℝ) + 1) / 2 + lam) ≤
        p * (((n : ℝ) + 1) / 2 + ((n : ℝ) + 1) * (1 / p - 1 / 2)) := by gcongr
      _ = n + 1 := by field_simp; ring
  have h1 := hC f hf
  rw [strongNorm, WedgeAux.lintegral_eq_top_of_wedge hn hp0 hc0 hR ha hd h,
    ENNReal.top_rpow_of_pos (by positivity), top_le_iff] at h1
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp (ENNReal.ofReal p)).ne h1

/-- For `0 ≤ λ < (n+1)(1/p - 1/2)` the maximal operator over an interval of apertures is not bounded into weak
`L^p` either, also for inputs with temporal frequencies in a slab. -/
theorem interval_weak_unbounded (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam < ((n : ℝ) + 1) * (1 / p - 1 / 2)) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 f w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      weakNorm p (maxOp lam (Icc a₀ a₁) f) ≤ C * eLpNorm f (ENNReal.ofReal p) := by
  rintro ⟨C, hC⟩
  obtain ⟨f, c, R, hf, hc0, hR, h⟩ := exists_wedge_input hn hlam0 ha₀ ha hc₁ hc
  have hp0 : 0 < p := by linarith
  have hd : p * (((n : ℝ) + 1) / 2 + lam) < n + 1 := by
    calc p * (((n : ℝ) + 1) / 2 + lam) <
        p * (((n : ℝ) + 1) / 2 + ((n : ℝ) + 1) * (1 / p - 1 / 2)) := by gcongr
      _ = n + 1 := by field_simp; ring
  have h1 := hC f hf
  rw [WedgeAux.weakNorm_eq_top_of_wedge hn hp0 hc0 hR ha (by positivity) hd h, top_le_iff] at h1
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp (ENNReal.ofReal p)).ne h1

end ConeMultiplier
