/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.InteriorSymbol
public import ConeMultiplier.Many.Dominate
public import ConeMultiplier.Upper.ConeKernel

/-!
# The interior over many octaves: the kernels of the rectangles
-/

@[expose] public section

namespace ConeMultiplier.Interior

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

variable {n : ℕ}

/-! ### The dilation of a rectangle -/

theorem rectPoint_castSucc (j k : ℤ) (w : Spacetime n) (i : Fin n) :
    rectPoint j k w i.castSucc = (2 : ℝ) ^ (-(j + k)) * w i.castSucc := by
  simp [rectPoint, spatial]

theorem rectPoint_last (j k : ℤ) (w : Spacetime n) :
    rectPoint j k w (Fin.last n) = (2 : ℝ) ^ (-k) * w (Fin.last n) := by
  simp [rectPoint, temporal]

theorem contDiff_rectPoint (j k : ℤ) : ContDiff ℝ ∞ (rectPoint (n := n) j k) := by
  rw [contDiff_euclidean]
  intro i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [rectPoint_last]
    fun_prop
  · simp only [rectPoint_castSucc]
    fun_prop

theorem rectPoint_neg_rectPoint (j k : ℤ) (w : Spacetime n) :
    rectPoint (-j) (-k) (rectPoint j k w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · rw [rectPoint_last, rectPoint_last, ← mul_assoc, ← zpow_add₀ two_ne_zero]
    simp
  · rw [rectPoint_castSucc, rectPoint_castSucc, ← mul_assoc, ← zpow_add₀ two_ne_zero,
      show -(-j + -k) + -(j + k) = 0 by ring, zpow_zero, one_mul]

theorem contDiff_rectSymbol {m : Spacetime n → ℂ} (hm : ContDiff ℝ ∞ m) (j k : ℤ) :
    ContDiff ℝ ∞ (rectSymbol m j k) := hm.comp (contDiff_rectPoint j k)

theorem hasCompactSupport_rectSymbol {m : Spacetime n → ℂ} (hc : HasCompactSupport m) (j k : ℤ) :
    HasCompactSupport (rectSymbol m j k) := by
  refine HasCompactSupport.intro (hc.isCompact.image (contDiff_rectPoint (-j) (-k)).continuous) ?_
  intro w hw
  by_contra h
  exact hw ⟨rectPoint j k w, subset_tsupport _ h, rectPoint_neg_rectPoint j k w⟩

/-- The dilation of a rectangle can be moved to the other side of the scalar product. -/
theorem inner_rectPoint (j k : ℤ) (w z : Spacetime n) :
    inner ℝ (rectPoint j k w) z = inner ℝ w (rectPoint j k z) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [rectPoint_castSucc, rectPoint_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  · simp only [RCLike.inner_apply, conj_trivial]
    ring

/-- The change of variables. -/
theorem integral_rectPoint {g : Spacetime n → ℂ} (hg : Integrable g) (j k : ℤ)
    (hg' : Integrable fun w => g (rectPoint j k w)) :
    ∫ w, g (rectPoint j k w) = (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k : ℝ) * ∫ w, g w := by
  have hi := WaveRep.integrable_joinTime hg
  have hi' := WaveRep.integrable_joinTime hg'
  have hj : ∀ q : Space n × ℝ, rectPoint j k (joinTime q.1 q.2) =
      joinTime ((2 : ℝ) ^ (-(j + k)) • q.1) ((2 : ℝ) ^ (-k) * q.2) := fun q => by
    rw [rectPoint, spatial_joinTime, WaveRep.temporal_joinTime]
  simp only [hj] at hi'
  rw [WaveRep.integral_joinTime, WaveRep.integral_joinTime g]
  simp only [hj]
  have h1 := integral_prod _ hi'
  have h2 := integral_prod _ hi
  have h1' : ∫ q : Space n × ℝ, g (joinTime ((2 : ℝ) ^ (-(j + k)) • q.1) ((2 : ℝ) ^ (-k) * q.2)) =
      ∫ x : Space n, ∫ t : ℝ, g (joinTime ((2 : ℝ) ^ (-(j + k)) • x) ((2 : ℝ) ^ (-k) * t)) := h1
  have h2' : ∫ q : Space n × ℝ, g (joinTime q.1 q.2) =
      ∫ x : Space n, ∫ t : ℝ, g (joinTime x t) := h2
  rw [h1', h2']
  have h3 : ∀ x : Space n, ∫ t : ℝ, g (joinTime x ((2 : ℝ) ^ (-k) * t)) =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * ∫ t : ℝ, g (joinTime x t) := fun x => by
    rw [Measure.integral_comp_mul_left (fun t => g (joinTime x t)), zpow_neg, inv_inv,
      abs_of_pos (by positivity), Complex.real_smul]
  simp only [h3]
  rw [integral_const_mul]
  have h4 := Measure.integral_comp_smul volume
    (fun x : Space n => ∫ t : ℝ, g (joinTime x t)) ((2 : ℝ) ^ (-(j + k)))
  rw [finrank_euclideanSpace, Fintype.card_fin, zpow_neg, inv_pow, inv_inv,
    abs_of_pos (by positivity), Complex.real_smul] at h4
  rw [zpow_neg, h4]
  push_cast
  ring

/-- The kernel of the symbol of a rectangle. -/
theorem fourierInv_rectSymbol {m : Spacetime n → ℂ} (hm : Continuous m) (hc : HasCompactSupport m)
    (j k : ℤ) : 𝓕⁻ (rectSymbol m j k) = rectKernel (𝓕⁻ m) j k := by
  funext z
  have hT := (contDiff_rectPoint (n := n) j k).continuous
  have hph : Continuous fun u : Spacetime n =>
      WaveRep.phase (inner ℝ u (rectPoint (-j) (-k) z)) :=
    WaveRep.continuous_phase.comp (by fun_prop)
  set g : Spacetime n → ℂ := fun u =>
    WaveRep.phase (inner ℝ u (rectPoint (-j) (-k) z)) * m u with hg
  have hgc : Continuous g := hph.mul hm
  have hgs : HasCompactSupport g := hc.mul_left
  have hi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hi' : Integrable fun w => g (rectPoint j k w) :=
    (hgc.comp hT).integrable_of_hasCompactSupport (hasCompactSupport_rectSymbol hgs j k)
  have h1 : 𝓕⁻ (rectSymbol m j k) z = ∫ w, g (rectPoint j k w) := by
    rw [WaveRep.fourierInv_eq_phase]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hg, rectSymbol, ← inner_rectPoint, rectPoint_neg_rectPoint]
  have h2 : rectPoint (-j) (-k) z = joinTime ((2 : ℝ) ^ (j + k) • spatial z)
      ((2 : ℝ) ^ k * temporal z) := by
    rw [rectPoint, neg_neg, show -(-j + -k) = j + k by ring]
  rw [h1, integral_rectPoint hi j k hi', rectKernel, ← h2, WaveRep.fourierInv_eq_phase m]

/-- The operator of a rectangle as a convolution. -/
theorem symbolOp_rectSymbol {m : Spacetime n → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (j k : ℤ) (g : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    symbolOp (rectSymbol m j k) g z = convolveKernel (rectKernel (𝓕⁻ m) j k) g z := by
  have h1 : Integrable (rectSymbol m j k) volume :=
    (contDiff_rectSymbol hm j k).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_rectSymbol hc j k)
  have h2 := (inverseFourier_smul_eq_convolve h1 g.integrable z).2
  rw [← fourierInv_rectSymbol hm.continuous hc, ← h2, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  rw [smul_eq_mul, mul_comm]

theorem enorm_convolveKernel_le {d : ℕ} (K g : Space d → ℂ) (z : Space d) :
    ‖convolveKernel K g z‖ₑ ≤ ∫⁻ y, ‖K (z - y)‖ₑ * ‖g y‖ₑ := by
  rw [convolveKernel]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [enorm_smul, mul_comm]

/-- The pieces in all rectangles `(j, k)` with the same `k` are dominated by one function. -/
theorem rect_pointwise (n : ℕ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hs : ∀ y, y ≤ 0 → Φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (1 : ℝ) 2, ∀ (j k : ℤ) (g : 𝓢(Spacetime n, ℂ)) (z : Spacetime n),
      ‖symbolOp (rectSymbol (coneFamily Φ b) j k) g z‖ₑ ≤
        ENNReal.ofReal C * maxSpace (maxTime fun y => ‖g y‖ₑ) z := by
  obtain ⟨C₁, e, hC₁, h1⟩ := coneFamily_kernel_bound n hΦ hc hs
  obtain ⟨C₂, hC₂, h2⟩ := rectKernel_dominate n
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun b hb j k g z => ?_⟩
  have hfam := symbolFamily_coneFamily (n := n) hΦ hs
  have h3 : shellProfile Φ 1 = Φ := funext fun y => by rw [shellProfile, one_mul]
  rw [symbolOp_rectSymbol (slice_smooth hfam b) (slice_compact hfam b)]
  refine (enorm_convolveKernel_le _ _ z).trans (h2 _ C₁ hC₁
    (continuous_fourierInv_any _).measurable (fun u => ?_) j k g g.continuous.measurable z)
  have h4 := (h1 1 le_rfl b hb u).1
  rw [h3, one_pow, mul_one, add_comm ‖u‖] at h4
  refine h4.trans_eq ?_
  congr 2
  push_cast
  ring

/-! ### Operators with smooth symbols on Schwartz functions -/

/-- The operator with a smooth symbol of temperate growth maps Schwartz functions to Schwartz
functions. -/
theorem exists_schwartz_op {d : ℕ} {m : Space d → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(Space d, ℂ)) : ∃ g : 𝓢(Space d, ℂ), (g : Space d → ℂ) = symbolOp m f ∧
      ∀ w, 𝓕 (g : Space d → ℂ) w = m w * 𝓕 (f : Space d → ℂ) w := by
  set u : 𝓢(Space d, ℂ) := SchwartzMap.smulLeftCLM ℂ m (𝓕 f) with hu
  have hu' : (u : Space d → ℂ) = fun w => m w * 𝓕 (f : Space d → ℂ) w := by
    funext w
    rw [hu, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, SchwartzMap.fourier_coe]
  refine ⟨𝓕⁻ u, ?_, fun w => ?_⟩
  · rw [SchwartzMap.fourierInv_coe, hu', symbolOp]
  · rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, hu']

/-- A cutoff in the temporal frequency that is `1` on the pieces of the interior. -/
theorem exists_band_cut : ∃ χ : ℝ → ℂ, IsAnnular 2 χ ∧ HasCompactSupport χ ∧
    ∀ y, 1 / 2 ≤ |y| → |y| ≤ 2 → χ y = 1 := by
  set u : ℝ → ℝ := fun y => radialPartitionCutoff (1 / 2 * y) - radialPartitionCutoff (4 * y) with hu
  have habs : ∀ {c y : ℝ}, 0 < c → |c * y| = c * |y| := fun hc => by rw [abs_mul, abs_of_pos hc]
  have hsm : ContDiff ℝ ∞ u :=
    (radialPartitionCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).sub
      (radialPartitionCutoff.contDiff.comp (contDiff_const.mul contDiff_id))
  have hsupp : ∀ y, u y ≠ 0 → 1 / 4 ≤ |y| ∧ |y| ≤ 4 := fun y hy => by
    constructor
    · by_contra h
      have h1 := not_le.1 h
      refine hy ?_
      rw [hu]
      simp only
      rw [Octave.cutoff_eq_one (by rw [habs (by norm_num)]; linarith),
        Octave.cutoff_eq_one (by rw [habs (by norm_num)]; linarith), sub_self]
    · by_contra h
      have h1 := not_le.1 h
      refine hy ?_
      rw [hu]
      simp only
      rw [Octave.cutoff_eq_zero (by rw [habs (by norm_num)]; linarith),
        Octave.cutoff_eq_zero (by rw [habs (by norm_num)]; linarith), sub_self]
  have hcs : HasCompactSupport fun y => ((u y : ℝ) : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun y hy => ?_
    by_contra h
    refine hy ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (hsupp y fun h0 => h (by rw [h0, Complex.ofReal_zero])).2
  refine ⟨fun y => ((u y : ℝ) : ℂ), ⟨Complex.ofRealCLM.contDiff.comp hsm, fun y => ?_, fun y hy => ?_⟩,
    hcs, fun y h1 h2 => ?_⟩
  · simp only [hu, mul_neg, ContDiffBump.neg]
  · have h := hsupp y fun h0 => hy (by rw [h0, Complex.ofReal_zero])
    rw [Real.norm_eq_abs]
    refine ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  · simp only [hu]
    rw [Octave.cutoff_eq_one (by rw [habs (by norm_num)]; linarith),
      Octave.cutoff_eq_zero (by rw [habs (by norm_num)]; linarith), sub_zero, Complex.ofReal_one]

/-- The symbol `χ(2^{-k} τ)` has temperate growth. -/
theorem hasTemperateGrowth_band {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℤ) : (fun w : Spacetime n => χ ((2 : ℝ) ^ (-k) * temporal w)).HasTemperateGrowth := by
  have h1 : (fun w : Spacetime n => χ ((2 : ℝ) ^ (-k) * temporal w)) = χ ∘
      (((2 : ℝ) ^ (-k)) • (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Spacetime n →L[ℝ] ℝ)) := by
    funext w
    simp [temporal]
  rw [h1]
  exact (hc.hasTemperateGrowth hχ).comp (ContinuousLinearMap.hasTemperateGrowth _)

end ConeMultiplier.Interior
