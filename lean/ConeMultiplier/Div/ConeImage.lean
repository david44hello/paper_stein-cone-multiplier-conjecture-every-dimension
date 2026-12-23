/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.FourierL2
public import ConeMultiplier.Div.Modulate

/-!
# The cone multiplier of `L²` and limits of Schwartz functions
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

theorem continuous_coneOp {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    Continuous (coneOp lam a f) := by
  have h : coneOp lam a f =
      fun z => ∫ w, Real.fourierChar ⟪w, z⟫ • ((coneSymbol lam a w : ℂ) * 𝓕 f w) :=
    funext fun z => coneOp_apply lam a f z
  have hi := integrable_symbol_mul hlam a (𝓕 f).integrable
  rw [h]
  refine continuous_of_dominated (bound := fun w => ‖(coneSymbol lam a w : ℂ) * 𝓕 f w‖)
    (fun z => (integrable_char_smul hi z).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun w => by rw [Circle.norm_smul]) hi.norm
    (Eventually.of_forall fun w => ?_)
  have := Real.continuous_fourierChar
  simp only [Circle.smul_def]
  fun_prop

theorem norm_coneOp_le {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) : ‖coneOp lam a f z‖ ≤ ∫ w, ‖𝓕 f w‖ := by
  have h := coneOp_near hlam a f 0 (δ := 1) (fun w _ => by
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
    exact coneSymbol_le_one hlam a w) z
  simpa using h

/-- The image of a real function is real. -/
theorem conj_coneOp (lam a : ℝ) {f : 𝓢(Spacetime n, ℂ)} {f' : Spacetime n → ℝ}
    (hf : ∀ z, f z = (f' z : ℂ)) (z : Spacetime n) :
    (starRingEnd ℂ) (coneOp lam a f z) = coneOp lam a f z := by
  have hF : ∀ w, (starRingEnd ℂ) (𝓕 f w) = 𝓕 f (-w) := by
    intro w
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, hf, Complex.conj_ofReal, inner_neg_right,
      neg_neg]
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
  rw [coneOp_apply, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, hF, neg_neg,
    coneSymbol_neg, inner_neg_left]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

/-- For a Schwartz function the inverse Fourier integral is the cone multiplier of `L²`. -/
theorem isConeImage_coneOp {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (f : 𝓢(Spacetime n, ℂ)) :
    IsConeImage lam a f (coneOp lam a f) := by
  have h2 : MemLp (fun w => (coneSymbol lam a w : ℂ) * 𝓕 f w) 2 := by
    have hm : AEStronglyMeasurable (fun w => (coneSymbol lam a w : ℂ) * 𝓕 f w) volume :=
      (integrable_symbol_mul hlam a (𝓕 f).integrable).aestronglyMeasurable
    refine MemLp.of_le ((𝓕 f).memLp 2 volume) hm (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (coneSymbol_le_one hlam a w)
  obtain ⟨h, hh⟩ := memLp_fourierInv (integrable_symbol_mul hlam a (𝓕 f).integrable) h2
  refine ⟨f.memLp 2, h, ?_⟩
  have h3 : (𝓕 ((f.memLp 2).toLp f) : Lp ℂ 2 (volume : Measure (Spacetime n))) = (𝓕 f).toLp 2 :=
    SchwartzMap.toLp_fourier_eq f
  rw [h3]
  change (𝓕 (h.toLp (𝓕⁻ fun w => (coneSymbol lam a w : ℂ) * 𝓕 f w)) :
    Lp ℂ 2 (volume : Measure (Spacetime n))) =ᵐ[volume] _
  rw [hh]
  filter_upwards [h2.coeFn_toLp, (𝓕 f).coeFn_toLp 2] with w h4 h5
  rw [h4, h5]

/-- If Schwartz functions `P_M` converge to `f` in `L²` and their images converge pointwise to `u`,
then `u` is the image of `f`. -/
theorem isConeImage_of_tendsto {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) (P : ℕ → 𝓢(Spacetime n, ℂ))
    {f u : Spacetime n → ℂ} (hf : MemLp f 2)
    (h1 : Tendsto (fun M => eLpNorm (⇑(P M) - f) 2) atTop (𝓝 0))
    (h2 : ∀ z, Tendsto (fun M => coneOp lam a (P M) z) atTop (𝓝 (u z))) :
    IsConeImage lam a f u := by
  have hP : ∀ M, MemLp (P M) 2 := fun M => (P M).memLp 2
  choose hP' hU hUF using fun M => isConeImage_coneOp hlam a (P M)
  set p : ℕ → Lp ℂ 2 (volume : Measure (Spacetime n)) := fun M => (hP M).toLp (P M) with hp
  set U : ℕ → Lp ℂ 2 (volume : Measure (Spacetime n)) := fun M => (hU M).toLp _ with hUdef
  have hpf : Tendsto p atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hP _ hf).2 h1
  have hle : ∀ M M', ‖U M - U M'‖ ≤ ‖p M - p M'‖ := by
    intro M M'
    rw [← Lp.norm_fourier_eq (U M - U M'), ← Lp.norm_fourier_eq (p M - p M')]
    refine Lp.norm_le_norm_of_ae_le ?_
    have e1 : (𝓕 (U M - U M') : Lp ℂ 2 (volume : Measure (Spacetime n))) = 𝓕 (U M) - 𝓕 (U M') :=
      map_sub (Lp.fourierTransformₗᵢ (Spacetime n) ℂ) (U M) (U M')
    have e2 : (𝓕 (p M - p M') : Lp ℂ 2 (volume : Measure (Spacetime n))) = 𝓕 (p M) - 𝓕 (p M') :=
      map_sub (Lp.fourierTransformₗᵢ (Spacetime n) ℂ) (p M) (p M')
    rw [e1, e2]
    filter_upwards [Lp.coeFn_sub (𝓕 (U M)) (𝓕 (U M')), Lp.coeFn_sub (𝓕 (p M)) (𝓕 (p M')), hUF M,
      hUF M'] with w h3 h4 h5 h6
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h5, h6, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (coneSymbol_nonneg lam a w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (coneSymbol_le_one hlam a w)
  have hcau : CauchySeq U := by
    have h3 := hpf.cauchySeq
    rw [Metric.cauchySeq_iff] at h3 ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := h3 ε hε
    exact ⟨M₀, fun M hM M' hM' => by
      rw [dist_eq_norm]
      exact (hle M M').trans_lt (by rw [← dist_eq_norm]; exact hM₀ M hM M' hM')⟩
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcau
  -- almost everywhere convergence along one subsequence
  have hsub : ∀ {q : ℕ → Lp ℂ 2 (volume : Measure (Spacetime n))}
      {l : Lp ℂ 2 (volume : Measure (Spacetime n))}, Tendsto q atTop (𝓝 l) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w, Tendsto (fun M => q (φ M) w) atTop (𝓝 (l w)) :=
    fun h => (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hVu : V =ᵐ[volume] u := by
    obtain ⟨φ, hφ, h3⟩ := hsub hV
    have h4 : ∀ᵐ w, ∀ M, U M w = coneOp lam a (P M) w :=
      ae_all_iff.2 fun M => (hU M).coeFn_toLp
    filter_upwards [h3, h4] with w h5 h6
    simp only [h6] at h5
    exact tendsto_nhds_unique h5 ((h2 w).comp hφ.tendsto_atTop)
  have hcF : Continuous fun g : Lp ℂ 2 (volume : Measure (Spacetime n)) =>
      (𝓕 g : Lp ℂ 2 (volume : Measure (Spacetime n))) :=
    (Lp.fourierTransformₗᵢ (Spacetime n) ℂ).continuous
  have hFV : (𝓕 V : Lp ℂ 2 (volume : Measure (Spacetime n))) =ᵐ[volume]
      fun w => (coneSymbol lam a w : ℂ) *
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure (Spacetime n))) w := by
    obtain ⟨φ, hφ, h3⟩ := hsub ((hcF.tendsto V).comp hV)
    obtain ⟨χ, hχ, h4⟩ := hsub (((hcF.tendsto _).comp hpf).comp hφ.tendsto_atTop)
    filter_upwards [h3, h4, ae_all_iff.2 hUF] with w h5 h6 h7
    have h8 := h5.comp hχ.tendsto_atTop
    refine tendsto_nhds_unique h8 ?_
    refine (h6.const_mul (coneSymbol lam a w : ℂ)).congr fun M => ?_
    exact (h7 (φ (χ M))).symm
  have hu : MemLp u 2 := (memLp_congr_ae hVu).1 (Lp.memLp V)
  refine ⟨hf, hu, ?_⟩
  have h3 : hu.toLp u = V := by
    refine Lp.ext (hu.coeFn_toLp.trans hVu.symm)
  rw [h3]
  exact hFV

end ConeMultiplier
