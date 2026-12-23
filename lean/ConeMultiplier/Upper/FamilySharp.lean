/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family
public import OAI.Analysis.Fourier.SquareFunction.VectorConvolution
public import OAI.Analysis.Fourier.BochnerRiesz.Cutoff

/-!
# From one scale to all scales, `p > 2`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {d : ℕ}

theorem fourierInv_dilate (m : Space d → ℂ) (k : ℤ) :
    𝓕⁻ (dilateSymbol m k) = dilatedKernel (𝓕⁻ m) ((2 : ℝ) ^ k) := by
  funext z
  set r : ℝ := (2 : ℝ) ^ (-k) with hr
  have hr0 : 0 < r := by positivity
  have h2 : (2 : ℝ) ^ k = r⁻¹ := by rw [hr, zpow_neg, inv_inv]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d))
    (fun v => Real.fourierChar (inner ℝ v (r⁻¹ • z)) • m v) r (hR := hr0.le)
  rw [dilatedKernel, h2, Real.fourierInv_eq, Real.fourierInv_eq]
  have hl : ∀ v : Space d, Real.fourierChar (inner ℝ (r • v) (r⁻¹ • z)) • m (r • v) =
      Real.fourierChar (inner ℝ v z) • dilateSymbol m k v := by
    intro v
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    rfl
  simp only [hl, Space, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h, inv_pow, Complex.real_smul]
  rfl

theorem slice_smooth {N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (b : ℝ) :
    ContDiff ℝ ∞ (m b) :=
  hm.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem slice_compact {N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (b : ℝ) :
    HasCompactSupport (m b) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) ((2 : ℝ) ^ (N : ℤ))) ?_
  intro w hw
  by_contra h
  exact hw (by simpa using (hm.annulus b w h).2)

theorem slice_schwartz {N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (b : ℝ) :
    ∃ g : 𝓢(Space d, ℂ), (g : Space d → ℂ) = 𝓕⁻ (m b) := by
  refine ⟨𝓕⁻ ((slice_compact hm b).toSchwartzMap (slice_smooth hm b)), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

theorem dilate_family {N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (k : ℤ)
    (b : ℝ) : Continuous (dilateSymbol (m b) k) ∧ HasCompactSupport (dilateSymbol (m b) k) := by
  have hr : (2 : ℝ) ^ (-k) ≠ 0 := by positivity
  exact ⟨(slice_smooth hm b).continuous.comp (continuous_const_smul _),
    (slice_compact hm b).comp_smul hr⟩

theorem symbolOp_eq_convolve {N : ℕ} {m : ℝ → Space d → ℂ} (hm : SymbolFamily N m) (k : ℤ)
    (b : ℝ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    symbolOp (dilateSymbol (m b) k) f x = convolveKernel (𝓕⁻ (dilateSymbol (m b) k)) f x := by
  have h := dilate_family hm k b
  have h1 : Integrable (dilateSymbol (m b) k) volume := h.1.integrable_of_hasCompactSupport h.2
  have h2 := (inverseFourier_smul_eq_convolve h1 f.integrable x).2
  rw [← h2, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) x
  rw [smul_eq_mul, mul_comm]

theorem familyKernel_eq (m : ℝ → Space d → ℂ) (A : Finset ℝ) (k : ℤ) :
    familyKernel m A k = dilatedKernel (fun z (a : A) => 𝓕⁻ (m a) z) ((2 : ℝ) ^ k) := by
  funext z a
  rw [familyKernel, fourierInv_dilate]
  rfl

theorem enorm_pi {A : Finset ℝ} (v : ℝ → ℂ) :
    ‖fun a : A => v a‖ₑ = ⨆ a ∈ A, ‖v a‖ₑ := by
  rw [enorm_eq_nnnorm, Pi.nnnorm_def, ENNReal.coe_finset_sup, Finset.sup_univ_eq_iSup, iSup_subtype]
  rfl

theorem convolve_apply {A : Finset ℝ} {K : Space d → A → ℂ} {f : Space d → ℂ}
    {x : Space d} (hi : Integrable fun y => f y • K (x - y)) (a : A) :
    convolveKernel K f x a = convolveKernel (fun z => K z a) f x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : A => ℂ) a).integral_comp_comm hi).symm

theorem eLpNorm_eq_lpNorm {A : Finset ℝ} {p : ℝ} (hp : 0 < p) {F : Space d → A → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm F (ENNReal.ofReal p) volume = lpNorm p (fun z => ‖F z‖ₑ) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hF,
    ENNReal.toReal_ofReal hp.le, lpNorm]

/-- Let `m_b` be a family of symbols in the annulus `2^{-N} ≤ |w| ≤ 2^N`, whose kernels satisfy a
polynomial bound with the constant `C ≤ 2^L`. If the maximal function at one scale is bounded on
`L^p` by `B_p`, and the one for sums over the scales on `L²` by `B₂`, then the maximal function for
sums over the scales is bounded on `L^p` by a constant times `1 + B₂ + L B_p`. -/
theorem family_sharp {d : ℕ} [NeZero d] {p : ℝ} (hp : 2 < p) (N : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (m : ℝ → Space d → ℂ), SymbolFamily N m →
      ∀ (A : Finset ℝ) (C : ℝ) (L : ℕ), 0 ≤ C → 1 ≤ L → C ≤ 2 ^ L →
      (∀ a ∈ A, ∀ z, ‖𝓕⁻ (m a) z‖ ≤ C * (‖z‖ + 1) ^ (-((d : ℝ) + 2))) →
      (∀ a ∈ A, ∀ z, ‖fderiv ℝ (𝓕⁻ (m a)) z‖ ≤ C * (‖z‖ + 1) ^ (-((d : ℝ) + 2))) →
      ∀ B₂ Bp : ℝ≥0∞, B₂ ≠ ⊤ →
      (∀ (s : Finset ℤ) (g : ℤ → Space d → ℂ), (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
        (∀ k, MemLp (g k) 2) →
          eLpNorm (fun x => ∑ k ∈ s, convolveKernel (familyKernel m A k) (g k) x) 2 volume ≤
            B₂ * eLpNorm (sqSum s g) 2 volume) →
      (∀ f : 𝓢(Space d, ℂ), lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (m a) f z‖ₑ) volume ≤
        Bp * eLpNorm f (ENNReal.ofReal p) volume) →
      ∀ (s : Finset ℤ) (f : 𝓢(Space d, ℂ)),
        lpNorm p (fun z => ⨆ a ∈ A, ‖∑ k ∈ s, symbolOp (dilateSymbol (m a) k) f z‖ₑ) volume ≤
          D * (1 + B₂ + L * Bp) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hq : (d : ℝ) + 1 < d + 2 := by linarith
  obtain ⟨D₀, hD₀, hsharp⟩ := sum_sharp d hp hq
  have h2N : 0 < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  have h2N' : 0 < (2 : ℝ) ^ (N : ℤ) := by positivity
  have hle : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (N : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpi := Real.pi_pos
  obtain ⟨χ, hχ, hc, -, h1, hband⟩ := exists_annular_cutoff (n := d)
    (a := Real.pi * 2 ^ (-(N : ℤ))) (b := 2 * Real.pi * 2 ^ (-(N : ℤ)))
    (c := 2 * Real.pi * 2 ^ (N : ℤ)) (d := 4 * Real.pi * 2 ^ (N : ℤ)) (by positivity)
    (by nlinarith) (by gcongr) (by nlinarith)
  have hband' : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-((N + 4 : ℕ) : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((N + 4 : ℕ) : ℤ) := by
    intro ξ hξ
    obtain ⟨ha, hb⟩ := hband ξ hξ
    have h3 := Real.pi_gt_three
    have h4 := Real.pi_le_four
    constructor
    · refine le_trans ?_ ha.le
      have : (2 : ℝ) ^ (-((N + 4 : ℕ) : ℤ)) = 2 ^ (-(N : ℤ)) * (1 / 16) := by
        rw [show (-((N + 4 : ℕ) : ℤ)) = -(N : ℤ) + (-4) by push_cast; ring,
          zpow_add₀ two_ne_zero]
        norm_num
      rw [this]
      nlinarith
    · refine hb.le.trans ?_
      have : (2 : ℝ) ^ ((N + 4 : ℕ) : ℤ) = 2 ^ (N : ℤ) * 16 := by
        rw [show ((N + 4 : ℕ) : ℤ) = (N : ℤ) + 4 by push_cast; ring, zpow_add₀ two_ne_zero]
        norm_num
      rw [this]
      nlinarith
  obtain ⟨A₀, hA₀, hLP⟩ := littlewoodPaley_annular_projection_ge_two hχ hc hband' hp.le
  refine ⟨D₀ * ENNReal.ofReal A₀, ENNReal.mul_ne_top hD₀ ENNReal.ofReal_ne_top, ?_⟩
  intro m hm A C L hC hL hCL hK hK' B₂ Bp hB₂ htwo hone s f
  set F : ℤ → 𝓢(Space d, ℂ) := fun k => annularProject χ ((2 : ℝ) ^ (-k)) f with hF
  set K₀ : Space d → A → ℂ := fun z a => 𝓕⁻ (m a) z with hK₀
  have hKk : ∀ k, familyKernel m A k = dilatedKernel K₀ ((2 : ℝ) ^ k) := familyKernel_eq m A
  have hdiff1 : ∀ a : A, Differentiable ℝ (𝓕⁻ (m a)) := by
    intro a
    obtain ⟨g, hg⟩ := slice_schwartz hm a
    rw [← hg]
    exact g.differentiable
  have hdiff : Differentiable ℝ K₀ := differentiable_pi.2 hdiff1
  have hdec : ∀ u, ‖K₀ u‖ ≤ C * (‖u‖ + 1) ^ (-((d : ℝ) + 2)) := fun u =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))).2
      fun a => hK a a.2 u
  have hdec' : ∀ u, ‖fderiv ℝ K₀ u‖ ≤ C * (‖u‖ + 1) ^ (-((d : ℝ) + 2)) := by
    intro u
    have h0 : 0 ≤ C * (‖u‖ + 1) ^ (-((d : ℝ) + 2)) :=
      mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
    refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))).2 fun a => ?_
    have h1 : fderiv ℝ K₀ u v a = fderiv ℝ (𝓕⁻ (m a)) u v := by
      have h2 := (hasFDerivAt_pi'.1 (hdiff u).hasFDerivAt a).fderiv
      change ((ContinuousLinearMap.proj a).comp (fderiv ℝ K₀ u)) v = _
      rw [← h2]
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hK' a a.2 u) (norm_nonneg _))
  have h2k : ∀ k : ℤ, 0 < (2 : ℝ) ^ k := fun k => by positivity
  have hKd : ∀ k, Differentiable ℝ (familyKernel m A k) := fun k => by
    rw [hKk]; exact differentiable_dilatedKernel hdiff _
  have hKb : ∀ k u, ‖familyKernel m A k u‖ ≤
      C * ((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-((d : ℝ) + 2)) := fun k u => by
    rw [hKk]; exact dilatedKernel_decay (h2k k) hdec u
  have hKB : ∀ k, BddAbove (range fun u => ‖familyKernel m A k u‖) := by
    intro k
    refine ⟨C * ((2 : ℝ) ^ k) ^ d, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact bounded_of_polynomial_decay (h2k k).le (by positivity) hC (hKb k) u
  have hint : ∀ (k : ℤ) (g : 𝓢(Space d, ℂ)) (x : Space d),
      Integrable fun y => g y • familyKernel m A k (x - y) := fun k g x =>
    integrable_convolveKernel_integrand g.integrable (hKd k).continuous (hKB k) x
  have hconv : ∀ (k : ℤ) (g : 𝓢(Space d, ℂ)) (x : Space d), convolveKernel (familyKernel m A k) g x =
      fun a : A => symbolOp (dilateSymbol (m a) k) g x := by
    intro k g x
    funext a
    rw [convolve_apply (hint k g x) a, symbolOp_eq_convolve hm]
    rfl
  -- the projection does not change the pieces
  have habsorb : ∀ (k : ℤ) (a : ℝ) (x : Space d), symbolOp (dilateSymbol (m a) k) (F k) x =
      symbolOp (dilateSymbol (m a) k) f x := by
    intro k a x
    rw [symbolOp, symbolOp]
    refine congrFun (congrArg _ (funext fun w => ?_)) x
    by_cases hz : dilateSymbol (m a) k w = 0
    · rw [hz, zero_mul, zero_mul]
    · have hw := hm.annulus a _ hz
      have h3 : 𝓕 (F k : Space d → ℂ) w = χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • w)) *
          𝓕 (f : Space d → ℂ) w := by
        have := fourier_annularProject hχ hc (h2k (-k)) f w
        rwa [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe] at this
      have h4 : ‖(2 : ℝ) ^ (-k) • ((2 * Real.pi) • w)‖ = 2 * Real.pi * ‖(2 : ℝ) ^ (-k) • w‖ := by
        rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h3, h1 _ (by rw [h4]; exact mul_le_mul_of_nonneg_left hw.1 (by positivity))
        (by rw [h4]; exact mul_le_mul_of_nonneg_left hw.2 (by positivity)), one_mul]
  -- one scale
  have hzero : ∀ (g : 𝓢(Space d, ℂ)), eLpNorm (convolveKernel K₀ g) (ENNReal.ofReal p) volume ≤
      Bp * eLpNorm g (ENNReal.ofReal p) volume := by
    intro g
    have hk0 : familyKernel m A 0 = K₀ := by
      rw [hKk, zpow_zero]
      funext u
      rw [dilatedKernel, one_pow, one_smul, Complex.ofReal_one, one_smul]
    have hd0 : ∀ a : ℝ, dilateSymbol (m a) 0 = m a := by
      intro a
      funext w
      rw [dilateSymbol, neg_zero, zpow_zero, one_smul]
    have hcont : Continuous (convolveKernel K₀ g) := by
      rw [← hk0]
      exact continuous_convolveKernel g.integrable (hKd 0).continuous (hKB 0)
    rw [eLpNorm_eq_lpNorm hp0 hcont.aestronglyMeasurable]
    refine le_trans (le_of_eq ?_) (hone g)
    congr 1
    funext z
    rw [← hk0, hconv 0 g z, enorm_pi fun a => symbolOp (dilateSymbol (m a) 0) g z]
    simp only [hd0]
  have hscale : ∀ k ∈ s, eLpNorm (convolveKernel (familyKernel m A k) (F k)) (ENNReal.ofReal p)
      volume ≤ Bp * eLpNorm (F k) (ENNReal.ofReal p) volume := by
    intro k _
    have ha := h2k k
    set g : 𝓢(Space d, ℂ) := schwartzDilate ((2 : ℝ) ^ k)⁻¹ (inv_ne_zero ha.ne') (F k) with hg
    have he : convolveKernel (familyKernel m A k) (F k) =
        fun x => convolveKernel K₀ g ((2 : ℝ) ^ k • x) := by
      funext x
      rw [hKk]
      exact convolve_dilatedKernel K₀ (F k) ha x
    rw [he, eLpNorm_dilate_any _ _ ha]
    calc _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal) *
          (Bp * eLpNorm g (ENNReal.ofReal p) volume) := mul_le_mul_right (hzero g) _
      _ = _ := by
        rw [hg, eLpNorm_schwartzDilate _ _ (inv_pos.2 ha)]
        calc _ = (ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal) *
              ENNReal.ofReal (((((2 : ℝ) ^ k)⁻¹) ^ d)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)) *
              (Bp * eLpNorm (F k) (ENNReal.ofReal p) volume) := by ac_rfl
          _ = _ := by rw [dilation_norm_factor_cancel _ ha, one_mul]
  have hsub : ∀ s' ⊆ s, ∀ g : ℤ → Space d → ℂ, (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
      (∀ k, MemLp (g k) 2) →
        eLpNorm (fun x => ∑ k ∈ s', convolveKernel (familyKernel m A k) (g k) x) 2 volume ≤
          B₂ * eLpNorm (sqSum s g) 2 volume := by
    intro s' hs' g hg1 hg2 hg3
    refine (htwo s' g hg1 hg2 hg3).trans (mul_le_mul_right (eLpNorm_mono_ae
      (measurable_sqSum s' hg1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)) _)
    rw [Real.norm_of_nonneg (sqSum_nonneg _ _ _), Real.norm_of_nonneg (sqSum_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => by positivity)
  have hmain := hsharp (A → ℂ) s (familyKernel m A) (fun k => F k) C L hC hL hCL hKd hKb
    (fun k u => by rw [hKk]; exact dilatedKernel_derivative_decay (h2k k) hdiff hdec' u)
    (fun k => (F k).continuous.measurable) (fun k => (F k).integrable)
    (fun k => (F k).memLp 2 volume) (fun k => ?_) B₂ Bp hB₂ hsub hscale
  · have hsum : Continuous fun x => ∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) x :=
      continuous_finsetSum _ fun k _ =>
        continuous_convolveKernel (F k).integrable (hKd k).continuous (hKB k)
    rw [eLpNorm_eq_lpNorm hp0 hsum.aestronglyMeasurable] at hmain
    have hl : (fun z => ⨆ a ∈ A, ‖∑ k ∈ s, symbolOp (dilateSymbol (m a) k) f z‖ₑ) =
        fun z => ‖∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) z‖ₑ := by
      funext z
      have : (∑ k ∈ s, convolveKernel (familyKernel m A k) (F k) z) =
          fun a : A => (fun a : ℝ => ∑ k ∈ s, symbolOp (dilateSymbol (m a) k) f z) a := by
        funext a
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hconv k (F k) z]
        exact habsorb k a z
      rw [this]
      exact (enorm_pi fun a : ℝ => ∑ k ∈ s, symbolOp (dilateSymbol (m a) k) f z).symm
    have hsq : (sqSum s fun k => F k) = fun x => vectorNorm (fun i : s =>
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x) := by
      funext x
      rw [sqSum, vectorNorm_eq_sqrt, ← Finset.sum_coe_sort s fun k => ‖F k x‖ ^ 2]
    rw [hl]
    refine hmain.trans ?_
    rw [hsq]
    refine (mul_le_mul_right (hLP s f) _).trans (le_of_eq ?_)
    ring
  · obtain ⟨M, hM⟩ := (F k).decay 0 0
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using hM.2 x

end ConeMultiplier
