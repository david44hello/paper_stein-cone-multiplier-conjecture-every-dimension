/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Finite
public import ConeMultiplier.Many.OctaveTwo

/-!
# Inputs with temporal frequencies in a slab, `p ≥ 2`: all octaves of apertures at once
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.LocalSmoothing OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-! ### The interior: finitely many scales of the temporal frequency -/

/-- Only finitely many scales `k` meet the slab. -/
private theorem exists_slab_scales {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) :
    ∃ S : Finset ℤ, ∀ (Φ : ℝ → ℝ), ∀ b ∈ Icc (1 : ℝ) 2, ∀ (j k : ℤ) (w : Spacetime n),
      |temporal w| ∈ Icc c₁ c₂ → k ∉ S → rectSymbol (coneFamily Φ b) j k w = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max c₂ c₁⁻¹) (one_lt_two (α := ℝ))
  have h1 : c₂ < (2 : ℝ) ^ (N : ℤ) := by
    rw [zpow_natCast]
    exact (le_max_left _ _).trans_lt hN
  have h2 : (2 : ℝ) ^ (-(N : ℤ)) < c₁ := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_of_inv_lt₀ hc₁ ((le_max_right _ _).trans_lt hN)
  refine ⟨Finset.Icc (-(N : ℤ) - 1) (N + 1), fun Φ b hb j k w hw hk => ?_⟩
  by_contra h
  obtain ⟨h3, h4⟩ := Interior.temporal_band hb h
  have h5 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 ((h3.trans hw.2).trans_lt h1)
  have h6 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (h2.trans_le (hw.1.trans h4))
  push_cast at h5 h6
  exact hk (Finset.mem_Icc.2 ⟨by linarith, by linarith⟩)

/-- On the slab the interior operator is a finite sum of the operators of the rectangles. -/
private theorem interior_eq_sum {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {M : ℝ} (hM : ∀ y, |Φ y| ≤ M)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {S : Finset ℤ} {b : ℝ} (hb : b ∈ Icc (1 : ℝ) 2) (j : ℤ)
    (hS : ∀ (k : ℤ) (w : Spacetime n),
      |temporal w| ∈ Icc c₁ c₂ → k ∉ S → rectSymbol (coneFamily Φ b) j k w = 0)
    {g : 𝓢(Spacetime n, ℂ)} (hg : ∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) (z : Spacetime n) :
    symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * b)) g z =
      ∑ k ∈ S, symbolOp (rectSymbol (coneFamily Φ b) j k) g z := by
  rw [← Octave.symbolOp_sum S
    (fun k _ => Interior.measurable_rectSymbol hΦ.continuous.measurable hb j k)
    (fun k _ => ⟨M, fun w => by simpa using Interior.norm_sum_rectSymbol_le hM hb j {k} w⟩) g z,
    symbolOp, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  by_cases hw : 𝓕 (g : Spacetime n → ℂ) w = 0
  · rw [hw, mul_zero, mul_zero]
  · have h1 := hg w (by rwa [SchwartzMap.fourier_coe])
    have h2 : temporal w ≠ 0 := abs_pos.1 (hc₁.trans_le h1.1)
    rw [(Interior.hasSum_rectSymbol Φ hb j h2).unique
      (hasSum_sum_of_ne_finset_zero fun k hk => hS k w h1 hk)]

/-- The iterated maximal function is bounded on `L^p`. -/
private theorem lpNorm_maxSpace_maxTime (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : 𝓢(Spacetime n, ℂ),
      lpNorm p (maxSpace (maxTime fun y => ‖g y‖ₑ)) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C, h⟩ := vector_maximal_mixed n hp hp
  refine ⟨(C : ℝ) ^ (1 / p), by positivity, fun g => lpNorm_le_of_rpow hp0 ?_⟩
  have h1 := h Unit {()} (fun _ y => ‖g y‖ₑ) fun _ => g.continuous.measurable.enorm
  simp only [Finset.sum_singleton, div_self hp0.ne', ENNReal.rpow_one] at h1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eLpNorm_ofReal_rpow hp0 g.continuous.aestronglyMeasurable,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal]
  exact h1

/-- The interior on the slab, all octaves at once. -/
private theorem slab_interior (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : ∀ y, y ≤ 0 → Φ y = 0) {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) g z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hΦ.continuous
  obtain ⟨S, hS⟩ := exists_slab_scales (n := n) hc₁ c₂
  obtain ⟨C₁, hC₁, h1⟩ := Interior.rect_pointwise n hΦ hc hs
  obtain ⟨C₂, hC₂, h2⟩ := lpNorm_maxSpace_maxTime hn hp
  refine ⟨S.card * C₁ * C₂, by positivity, fun J A hA g hg => ?_⟩
  have hpt : ∀ z, (⨆ j ∈ J, ⨆ a ∈ A, ‖symbolOp (heightSymbol Φ ((2 : ℝ) ^ j * a)) g z‖ₑ) ≤
      ENNReal.ofReal (S.card * C₁) * maxSpace (maxTime fun y => ‖g y‖ₑ) z := fun z => by
    refine iSup₂_le fun j _ => iSup₂_le fun a ha => ?_
    rw [interior_eq_sum hΦ hM hc₁ (hA a ha) j (hS Φ a (hA a ha) j) hg z]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul S _ _ fun k _ =>
      h1 a (hA a ha) j k g z).trans_eq ?_)
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  refine (lpNorm_mono hp0.le hpt).trans ?_
  rw [Octave.lpNorm_const_mul hp0 ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := S.card * C₁) (q := C₂) (by positivity), mul_assoc]
  exact mul_le_mul_right (h2 g) _

/-! ### The two parts together -/

private theorem measurable_sup₂ (J : Finset ℤ) (A : Finset ℝ) {u : ℤ → ℝ → Spacetime n → ℂ}
    (hu : ∀ j a, Measurable (u j a)) : Measurable fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z‖ₑ :=
  Measurable.biSup (J : Set ℤ) J.countable_toSet fun j _ =>
    Measurable.biSup (A : Set ℝ) A.countable_toSet fun a _ => (hu j a).enorm

private theorem le_sup₂ {J : Finset ℤ} {A : Finset ℝ} (F : ℤ → ℝ → ℝ≥0∞) {j : ℤ} (hj : j ∈ J)
    {a : ℝ} (ha : a ∈ A) : F j a ≤ ⨆ j ∈ J, ⨆ a ∈ A, F j a :=
  (le_iSup₂ (f := fun a (_ : a ∈ A) => F j a) a ha).trans
    (le_iSup₂ (f := fun j (_ : j ∈ J) => ⨆ a ∈ A, F j a) j hj)

/-- The maximal function is bounded by the ones of the shells and of the interior. -/
private theorem split_interior {p : ℝ} (hp : 1 ≤ p) (J : Finset ℤ) (A : Finset ℝ)
    {u v : ℤ → ℝ → Spacetime n → ℂ} (hu : ∀ j a, Measurable (u j a)) (hv : ∀ j a, Measurable (v j a)) :
    lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z‖ₑ) volume ≤
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖u j a z - v j a z‖ₑ) volume +
        lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖v j a z‖ₑ) volume := by
  refine (lpNorm_mono (by linarith) fun z => ?_).trans (lpNorm_add_le hp
    (measurable_sup₂ J A fun j a => (hu j a).sub (hv j a)).aemeasurable
    (measurable_sup₂ J A hv).aemeasurable)
  refine iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
  calc ‖u j a z‖ₑ = ‖(u j a z - v j a z) + v j a z‖ₑ := by rw [sub_add_cancel]
    _ ≤ _ := (enorm_add_le _ _).trans (add_le_add
        (le_sup₂ (fun j a => ‖u j a z - v j a z‖ₑ) hj ha) (le_sup₂ (fun j a => ‖v j a z‖ₑ) hj ha))

/-- One octave of apertures, `p ≥ 2`. -/
private theorem octave_ge_two (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lamMax n p < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ f : 𝓢(Spacetime n, ℂ), lpNorm p (fun z => ⨆ a ∈ A, ‖coneOp lam a f z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases hp.eq_or_lt with rfl | h3
  · obtain ⟨C, hC, h⟩ := octave_bound_two (n := n) hlam0
    exact ⟨C, hC, fun A hA f => by rw [ENNReal.ofReal_ofNat]; exact h A hA f⟩
  · exact octave_bound hls hn h3 hlam

theorem slab_finite_ge_two (hls : EuclideanLocalSmoothing) (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) {lam : ℝ}
    (hlam : lamMax n p < lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ g : 𝓢(Spacetime n, ℂ), (∀ w, 𝓕 g w ≠ 0 → |temporal w| ∈ Icc c₁ c₂) →
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A, ‖coneOp lam ((2 : ℝ) ^ j * a) g z‖ₑ) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hlam0 : 0 < lam := by
    rw [lamMax, ite_eq_left hp] at hlam
    exact (le_max_left _ _).trans_lt hlam
  obtain ⟨hc, -⟩ := ManyShells.exists_interior_bound lam
  obtain ⟨C₁, hC₁, h₁⟩ := slab_interior (n := n) (by omega) (by linarith : 1 < p)
    (Octave.contDiff_interiorProfile lam) hc
    (fun y hy => by_contra fun h => by linarith [(Octave.interiorProfile_support h).1]) hc₁ c₂
  obtain ⟨C₂, hC₂, h₂⟩ := shells_ge_two (by omega : 1 ≤ n) hp hlam0
    (octave_ge_two hls hn hp hlam0 hlam)
  refine ⟨C₂ + C₁, by positivity, fun J A hA g hg => ?_⟩
  refine (split_interior (by linarith) J A (v := fun j a => symbolOp (heightSymbol
    (interiorProfile lam) ((2 : ℝ) ^ j * a)) g) (fun j a => (continuous_fourierInv_any _).measurable)
    fun j a => (continuous_symbolOp _ _).measurable).trans ?_
  refine (add_le_add (h₂ J A hA g) (h₁ J A hA g hg)).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hC₂ hC₁]

end ConeMultiplier
