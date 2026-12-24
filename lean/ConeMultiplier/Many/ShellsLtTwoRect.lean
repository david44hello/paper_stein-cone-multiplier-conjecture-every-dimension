/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectDefs
public import ConeMultiplier.Upper.Octave
public import ConeMultiplier.Upper.OctaveParts
public import ConeMultiplier.Upper.WavePointwise

/-!
# Symbols and kernels of rectangles

The change of variables between `rectSymbol` and `rectKernel`, the pieces of a Schwartz function in
the rectangles, and the cutoffs that are `1` on the support of a shell.
-/

@[expose] public section

namespace ConeMultiplier.ShellsLt

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ### The map `rectPoint` -/

theorem spatial_joinTime {n : ℕ} (x : Space n) (t : ℝ) : spatial (joinTime x t) = x := by
  ext i
  simp [spatial]

theorem joinTime_spatial {n : ℕ} (w : Spacetime n) : joinTime (spatial w) (temporal w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [temporal]
  · simp [spatial]

theorem norm_spatial {n : ℕ} (w : Spacetime n) : ‖spatial w‖ = spatialNorm w := by
  rw [← WaveRep.spatialNorm_joinTime (spatial w) (temporal w), joinTime_spatial]

theorem rectPoint_joinTime {n : ℕ} (j k : ℤ) (x : Space n) (t : ℝ) :
    rectPoint j k (joinTime x t) = joinTime ((2 : ℝ) ^ (-(j + k)) • x) ((2 : ℝ) ^ (-k) * t) := by
  rw [rectPoint, spatial_joinTime, WaveRep.temporal_joinTime]

theorem spatial_rectPoint {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    spatial (rectPoint j k w) = (2 : ℝ) ^ (-(j + k)) • spatial w := by
  rw [rectPoint, spatial_joinTime]

theorem temporal_rectPoint {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    temporal (rectPoint j k w) = (2 : ℝ) ^ (-k) * temporal w := by
  rw [rectPoint, WaveRep.temporal_joinTime]

theorem rectPoint_inv {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    rectPoint (-j) (-k) (rectPoint j k w) = w := by
  rw [rectPoint, spatial_rectPoint, temporal_rectPoint, smul_smul, ← mul_assoc,
    ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
    show -(-j + -k) + -(j + k) = 0 by ring, show - -k + -k = 0 by ring, zpow_zero, one_smul,
    one_mul, joinTime_spatial]

theorem rectPoint_eq_smul {n : ℕ} (j k : ℤ) (w : Spacetime n) :
    rectPoint j k w = (2 : ℝ) ^ (-k) • rectPoint j 0 w := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [rectPoint]
  · simp only [rectPoint, joinTime_castSucc, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2
    ring

theorem contDiff_spatial {n : ℕ} : ContDiff ℝ ∞ (spatial (n := n)) := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_euclidean.1 contDiff_id i.castSucc

theorem contDiff_temporal {n : ℕ} : ContDiff ℝ ∞ (temporal (n := n)) :=
  contDiff_euclidean.1 contDiff_id (Fin.last n)

theorem contDiff_rectPoint {n : ℕ} (j k : ℤ) : ContDiff ℝ ∞ (rectPoint (n := n) j k) := by
  rw [contDiff_euclidean]
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [rectPoint, joinTime_last]
    exact contDiff_const.mul contDiff_temporal
  · simp only [rectPoint, joinTime_castSucc]
    exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id i.castSucc)

/-- `rectPoint` as a homeomorphism. -/
noncomputable def rectHomeo (n : ℕ) (j k : ℤ) : Spacetime n ≃ₜ Spacetime n where
  toFun := rectPoint j k
  invFun := rectPoint (-j) (-k)
  left_inv := rectPoint_inv j k
  right_inv w := by
    have h := rectPoint_inv (-j) (-k) w
    rwa [neg_neg, neg_neg] at h
  continuous_toFun := (contDiff_rectPoint j k).continuous
  continuous_invFun := (contDiff_rectPoint (-j) (-k)).continuous

theorem compact_rectSymbol {n : ℕ} {m : Spacetime n → ℂ} (hc : HasCompactSupport m) (j k : ℤ) :
    HasCompactSupport (rectSymbol m j k) :=
  hc.comp_homeomorph (rectHomeo n j k)

theorem smooth_rectSymbol {n : ℕ} {m : Spacetime n → ℂ} (hm : ContDiff ℝ ∞ m) (j k : ℤ) :
    ContDiff ℝ ∞ (rectSymbol m j k) :=
  hm.comp (contDiff_rectPoint j k)

theorem rectSymbol_eq_dilate {n : ℕ} (m : Spacetime n → ℂ) (j k : ℤ) (w : Spacetime n) :
    rectSymbol m j k w = dilateSymbol m k (rectPoint j 0 w) := by
  rw [rectSymbol, dilateSymbol, rectPoint_eq_smul]

/-! ### The kernel of a rectangle -/

theorem inner_rectPoint {n : ℕ} (j k : ℤ) (w z : Spacetime n) :
    inner ℝ (rectPoint j k w) (rectPoint (-j) (-k) z) = inner ℝ w z := by
  conv_rhs => rw [← joinTime_spatial w, ← joinTime_spatial z, WaveRep.inner_joinTime]
  rw [rectPoint, rectPoint, WaveRep.inner_joinTime, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← zpow_add₀ two_ne_zero, show -(j + k) + -(-j + -k) = 0 by ring, zpow_zero, one_mul,
    mul_mul_mul_comm, ← zpow_add₀ two_ne_zero, show -k + - -k = 0 by ring, zpow_zero, one_mul]

theorem integral_rectPoint {n : ℕ} (j k : ℤ) {G : Spacetime n → ℂ} (hG : Integrable G)
    (hG' : Integrable fun w => G (rectPoint j k w)) :
    ∫ w, G (rectPoint j k w) = (((2 : ℝ) ^ (j + k)) ^ n * (2 : ℝ) ^ k : ℝ) * ∫ w, G w := by
  rw [WaveRep.integral_joinTime, WaveRep.integral_joinTime, Measure.volume_eq_prod,
    integral_prod _ (WaveRep.integrable_joinTime hG'), integral_prod _ (WaveRep.integrable_joinTime hG)]
  simp only [rectPoint_joinTime]
  have h1 : ∀ x : Space n, ∫ t : ℝ, G (joinTime ((2 : ℝ) ^ (-(j + k)) • x) ((2 : ℝ) ^ (-k) * t)) =
      ((2 : ℝ) ^ k : ℝ) • ∫ t : ℝ, G (joinTime ((2 : ℝ) ^ (-(j + k)) • x) t) := by
    intro x
    rw [Measure.integral_comp_mul_left (fun t => G (joinTime ((2 : ℝ) ^ (-(j + k)) • x) t)),
      zpow_neg, inv_inv, abs_of_pos (by positivity)]
  simp only [h1]
  rw [integral_smul, Measure.integral_comp_smul volume
    (fun x : Space n => ∫ t : ℝ, G (joinTime x t)), smul_smul, zpow_neg, inv_pow, inv_inv,
    abs_of_pos (by positivity), finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul]
  congr 2
  ring

theorem fourierInv_rectSymbol {n : ℕ} {m : Spacetime n → ℂ} (hm : Continuous m)
    (hc : HasCompactSupport m) (j k : ℤ) :
    𝓕⁻ (rectSymbol m j k) = rectKernel (𝓕⁻ m) j k := by
  funext z
  have hph : ∀ y : Spacetime n, Continuous fun w : Spacetime n => WaveRep.phase (inner ℝ w y) :=
    fun y => WaveRep.continuous_phase.comp (by fun_prop)
  set G : Spacetime n → ℂ := fun w => WaveRep.phase (inner ℝ w (rectPoint (-j) (-k) z)) * m w with hG
  have h1 : ∀ w, G (rectPoint j k w) = WaveRep.phase (inner ℝ w z) * rectSymbol m j k w := fun w => by
    rw [hG]
    simp only [inner_rectPoint, rectSymbol]
  have hGc : Continuous G := (hph _).mul hm
  have hGs : HasCompactSupport G := hc.mul_left
  have h2 : ∫ w, G (rectPoint j k w) = _ := integral_rectPoint j k
    (hGc.integrable_of_hasCompactSupport hGs)
    ((hGc.comp (contDiff_rectPoint j k).continuous).integrable_of_hasCompactSupport
      (hGs.comp_homeomorph (rectHomeo n j k)))
  simp only [h1] at h2
  rw [WaveRep.fourierInv_eq_phase, h2, rectKernel, WaveRep.fourierInv_eq_phase, hG, rectPoint,
    show -(-j + -k) = j + k by ring, neg_neg]

/-- The operator of a rectangle is the convolution with the dilated kernel. -/
theorem symbolOp_rect_eq_convolve {n : ℕ} {m : Spacetime n → ℂ} (hm : Continuous m)
    (hc : HasCompactSupport m) (j k : ℤ) (g : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    symbolOp (rectSymbol m j k) g z = convolveKernel (rectKernel (𝓕⁻ m) j k) g z := by
  have h1 : Integrable (rectSymbol m j k) volume :=
    (hm.comp (contDiff_rectPoint j k).continuous).integrable_of_hasCompactSupport
      (compact_rectSymbol hc j k)
  have h2 := (inverseFourier_smul_eq_convolve h1 g.integrable z).2
  rw [← fourierInv_rectSymbol hm hc, ← h2, symbolOp]
  refine congrFun (congrArg _ (funext fun w => ?_)) z
  rw [smul_eq_mul, mul_comm]

/-! ### Pieces of a Schwartz function -/

/-- The operator with a smooth symbol of compact support maps Schwartz functions to Schwartz
functions. -/
theorem exists_piece {d : ℕ} {m : Space d → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (f : 𝓢(Space d, ℂ)) : ∃ g : 𝓢(Space d, ℂ), (∀ z, g z = symbolOp m f z) ∧
      ∀ w, 𝓕 (g : Space d → ℂ) w = m w * 𝓕 (f : Space d → ℂ) w := by
  have h1 : ContDiff ℝ ∞ fun w => m w * 𝓕 (f : Space d → ℂ) w := by
    rw [← SchwartzMap.fourier_coe]
    exact hm.mul (𝓕 f).smooth'
  have h2 : HasCompactSupport fun w => m w * 𝓕 (f : Space d → ℂ) w := hc.mul_right
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun z => ?_, fun w => ?_⟩
  · rw [SchwartzMap.fourierInv_coe]
    rfl
  · rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    rfl

/-- The piece of a Schwartz function that belongs to a smooth symbol with compact support. -/
noncomputable def piece {d : ℕ} {m : Space d → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) := (exists_piece hm hc f).choose

theorem piece_apply {d : ℕ} {m : Space d → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (f : 𝓢(Space d, ℂ)) (z : Space d) : piece hm hc f z = symbolOp m f z :=
  (exists_piece hm hc f).choose_spec.1 z

theorem fourier_piece {d : ℕ} {m : Space d → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (f : 𝓢(Space d, ℂ)) (w : Space d) :
    𝓕 (piece hm hc f : Space d → ℂ) w = m w * 𝓕 (f : Space d → ℂ) w :=
  (exists_piece hm hc f).choose_spec.2 w

/-! ### Cutoffs -/

/-- A smooth even cutoff in the annulus `1/8 ≤ |v| ≤ 8`, equal to `1` for `1/4 ≤ |v| ≤ 4`. -/
theorem exists_annular (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ χ : V → ℂ, IsAnnular 3 χ ∧ ∀ v, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → χ v = 1 := by
  let b₁ : ContDiffBump (0 : V) := ⟨4, 8, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : V) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨fun v => ((b₁ v - b₂ v : ℝ) : ℂ), ⟨?_, fun v => ?_, fun v hv => ?_⟩, fun v h1 h2 => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (b₁.contDiff.sub b₂.contDiff)
  · simp only [ContDiffBump.neg]
  · constructor
    · by_contra h
      rw [not_le] at h
      norm_num at h
      refine hv ?_
      rw [b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by change ‖v‖ ≤ 4; linarith)),
        b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by change ‖v‖ ≤ 1 / 8; linarith))]
      simp
    · by_contra h
      rw [not_le] at h
      norm_num at h
      refine hv ?_
      rw [b₁.zero_of_le_dist (by rw [dist_zero_right]; change 8 ≤ ‖v‖; linarith),
        b₂.zero_of_le_dist (by rw [dist_zero_right]; change 1 / 4 ≤ ‖v‖; linarith)]
      simp
  · simp only
    rw [b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2),
      b₂.zero_of_le_dist (by rw [dist_zero_right]; exact h1)]
    simp

theorem smooth_band {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular N χ₁)
    (h₂ : IsAnnular N χ₂) : ContDiff ℝ ∞ (bandSymbol χ₁ χ₂) :=
  (h₁.smooth.comp contDiff_spatial).mul (h₂.smooth.comp contDiff_temporal)

theorem compact_band {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular N χ₁)
    (h₂ : IsAnnular N χ₂) : HasCompactSupport (bandSymbol χ₁ χ₂) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : Spacetime n) (2 * (2 : ℝ) ^ (N : ℤ))) fun w hw => ?_
  by_contra h
  refine hw (mem_closedBall_zero_iff.2 ?_)
  have h3 := (h₁.annulus _ (left_ne_zero_of_mul h)).2
  have h4 := (h₂.annulus _ (right_ne_zero_of_mul h)).2
  have h5 : ‖w‖ ^ 2 = ‖spatial w‖ ^ 2 + temporal w ^ 2 := by
    rw [← WaveRep.norm_sq_joinTime, joinTime_spatial]
  have h0 : (0 : ℝ) < 2 ^ (N : ℤ) := by positivity
  rw [Real.norm_eq_abs] at h4
  have h6 : temporal w ^ 2 ≤ ((2 : ℝ) ^ (N : ℤ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine WaveRep.le_of_sq_le_sq' ?_ (by positivity)
  nlinarith

/-! ### The support of a shell -/

theorem timeCut_support {t : ℝ} (ht : timeCut t + timeCut (-t) ≠ 0) : 1 / 2 ≤ |t| ∧ |t| ≤ 2 := by
  rw [Octave.timeCut_add_neg] at ht
  have h := positiveDyadicPower_support (δ := 0) ht
  exact ⟨h.1.le, h.2.le⟩

theorem shell_support {n : ℕ} {φ : ℝ → ℝ} (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {R : ℝ}
    (hR : 4 ≤ R) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) {w : Spacetime n}
    (hw : coneFamily (shellProfile φ R) a w ≠ 0) :
    (1 / 4 ≤ ‖spatial w‖ ∧ ‖spatial w‖ ≤ 4) ∧ 1 / 2 ≤ |temporal w| ∧ |temporal w| ≤ 2 := by
  rw [coneFamily, Complex.ofReal_ne_zero] at hw
  have h1 := timeCut_support (right_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have h2 := hs _ (right_ne_zero_of_mul hw)
  have hR0 : 0 < R := by linarith
  set y := coneHeight a w with hy
  have h3 : 0 < y := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hR0.le (not_lt.1 h)
    linarith [h2.1]
  have h4 : y < 1 / 2 := by
    by_contra h
    have : R * (1 / 2) ≤ R * y := mul_le_mul_of_nonneg_left (not_lt.1 h) hR0.le
    linarith [h2.2]
  have ht : 0 < |temporal w| := by linarith [h1.1]
  have hq : 0 < (a * temporal w) ^ 2 := by
    have : a * temporal w ≠ 0 := mul_ne_zero (by linarith [ha.1]) (abs_pos.1 ht)
    positivity
  have h5 : ‖spatial w‖ ^ 2 = (1 - y) * (a * temporal w) ^ 2 := by
    rw [hy, coneHeight, norm_spatial, sub_sub_cancel, div_mul_cancel₀ _ hq.ne']
  have h6 : (a * temporal w) ^ 2 = a ^ 2 * |temporal w| ^ 2 := by rw [mul_pow, sq_abs]
  have ha2 : 1 ≤ a ^ 2 ∧ a ^ 2 ≤ 4 := by constructor <;> nlinarith [ha.1, ha.2]
  have ht2 : 1 / 4 ≤ |temporal w| ^ 2 ∧ |temporal w| ^ 2 ≤ 4 := by
    constructor <;> nlinarith [h1.1, h1.2]
  have h7 : 1 / 4 ≤ (a * temporal w) ^ 2 ∧ (a * temporal w) ^ 2 ≤ 16 := by
    rw [h6]
    constructor <;> nlinarith [ha2.1, ha2.2, ht2.1, ht2.2]
  refine ⟨⟨WaveRep.le_of_sq_le_sq' ?_ (norm_nonneg _), WaveRep.le_of_sq_le_sq' ?_ (by norm_num)⟩, h1⟩
  · rw [h5]; nlinarith [h7.1]
  · rw [h5]; nlinarith [h7.2]

end ConeMultiplier.ShellsLt
