/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Defs
public import ConeMultiplier.Many.VectorMax
public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.WavePointwiseCoords

/-!
# The maximal functions in `x` and in `t`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## A countable supremum -/

section Countable

variable {X T : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The average over the ball with center number `k` of the dense sequence and rational radius, if
this ball contains `x`. -/
private noncomputable def rationalAverage [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (μ : Measure X) (f : X → ℝ≥0∞) (kr : ℕ × ℚ) (x : X) : ℝ≥0∞ :=
  (Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ)).indicator
    (fun _ => ballAverage μ f (TopologicalSpace.denseSeq X kr.1, (kr.2 : ℝ))) x

omit [MeasurableSpace X] in
/-- Near the ball `B(c, R) ∋ x` lies a rational ball between `B(c, R - 3δ)` and `B(c, R)` that
contains `x`. -/
private theorem exists_rational_ball [TopologicalSpace.SeparableSpace X] [Nonempty X] {x c : X}
    {R δ : ℝ} (hδ : 0 < δ) (hx : dist x c + 3 * δ ≤ R) :
    ∃ kr : ℕ × ℚ, x ∈ Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ) ∧
      Metric.ball c (R - 3 * δ) ⊆ Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ) ∧
      Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ) ⊆ Metric.ball c R := by
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt c hδ
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show R - 2 * δ < R - δ by linarith)
  refine ⟨(k, r), ?_, ?_, ?_⟩
  · have h := dist_triangle x c (TopologicalSpace.denseSeq X k)
    rw [Metric.mem_ball]
    linarith
  · refine Metric.ball_subset_ball' ?_
    linarith
  · refine Metric.ball_subset_ball' ?_
    rw [dist_comm]
    linarith

/-- The integral over an open ball is the supremum over smaller concentric balls. -/
private theorem setLIntegral_ball_eq_iSup [OpensMeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞)
    (c : X) (R : ℝ) {u : ℕ → ℝ} (hu : Antitone u) (hu0 : ∀ m, 0 < u m)
    (hlim : Tendsto u atTop (𝓝 0)) :
    ∫⁻ y in Metric.ball c R, f y ∂μ = ⨆ m, ∫⁻ y in Metric.ball c (R - 3 * u m), f y ∂μ := by
  have hun : Metric.ball c R = ⋃ m, Metric.ball c (R - 3 * u m) := by
    ext y
    simp only [mem_iUnion, Metric.mem_ball]
    constructor
    · intro hy
      obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds
        (show (0 : ℝ) < (R - dist y c) / 3 by linarith))).exists
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      linarith [hu0 m]
  have hmono : Monotone fun m => Metric.ball c (R - 3 * u m) := fun a b hab =>
    Metric.ball_subset_ball (by linarith [hu hab])
  rw [hun, setLIntegral_iUnion_of_directed _ hmono.directed_le]

/-- The maximal function is a supremum over countably many balls. -/
private theorem ballMaximal_eq_iSup_rational [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] (μ : Measure X) (f : X → ℝ≥0∞) (x : X) :
    ballMaximal μ f x = ⨆ kr : ℕ × ℚ, rationalAverage μ f kr x := by
  refine le_antisymm (iSup₂_le ?_) (iSup_le fun kr => ?_)
  · rintro ⟨c, R⟩ hx
    simp only [Metric.mem_ball] at hx
    have hd : 0 < (R - dist x c) / 3 := by linarith
    set u : ℕ → ℝ := fun m => (R - dist x c) / 3 * (1 / ((m : ℝ) + 1)) with hu
    have hu0 : ∀ m, 0 < u m := fun m => by positivity
    have hlim : Tendsto u atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((R - dist x c) / 3)
      rwa [mul_zero] at h
    have hanti : Antitone u := fun a b hab =>
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1)) hd.le
    have hule : ∀ m, dist x c + 3 * u m ≤ R := fun m => by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h2 : u m ≤ (R - dist x c) / 3 * 1 := mul_le_mul_of_nonneg_left h1 hd.le
      linarith
    simp only [ballAverage]
    rw [setLIntegral_ball_eq_iSup μ f c R hanti hu0 hlim, ENNReal.iSup_div]
    refine iSup_le fun m => ?_
    obtain ⟨kr, hxk, hsub1, hsub2⟩ := exists_rational_ball (hu0 m) (hule m)
    refine le_iSup_of_le kr ?_
    rw [rationalAverage, indicator_of_mem hxk, ballAverage]
    exact ENNReal.div_le_div (lintegral_mono_set hsub1) (measure_mono hsub2)
  · by_cases hx : x ∈ Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ)
    · rw [rationalAverage, indicator_of_mem hx]
      exact le_iSup₂_of_le (f := fun (z : X × ℝ) (_ : x ∈ Metric.ball z.1 z.2) =>
        ballAverage μ f z) (TopologicalSpace.denseSeq X kr.1, (kr.2 : ℝ)) hx le_rfl
    · rw [rationalAverage, indicator_of_notMem hx]
      exact zero_le

/-- The maximal function in one variable is measurable in both. -/
private theorem measurable_ballMaximal_param [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace T] (μ : Measure X) [SFinite μ]
    {G : X → T → ℝ≥0∞} (hG : Measurable fun q : T × X => G q.2 q.1) :
    Measurable fun q : X × T => ballMaximal μ (fun y => G y q.2) q.1 := by
  simp only [ballMaximal_eq_iSup_rational]
  refine Measurable.iSup fun kr => ?_
  have h1 : Measurable fun t : T => ballAverage μ (fun y => G y t)
      (TopologicalSpace.denseSeq X kr.1, (kr.2 : ℝ)) :=
    (Measurable.lintegral_prod_right' (ν := μ.restrict _) hG).div_const _
  have h2 : MeasurableSet {q : X × T |
      q.1 ∈ Metric.ball (TopologicalSpace.denseSeq X kr.1) (kr.2 : ℝ)} :=
    measurable_fst Metric.isOpen_ball.measurableSet
  exact (h1.comp measurable_snd).indicator h2

end Countable

/-! ## Coordinates -/

private theorem spatial_joinTime {n : ℕ} (x : Space n) (t : ℝ) : spatial (joinTime x t) = x := by
  ext i
  simp [spatial]

private theorem temporal_joinTime' {n : ℕ} (x : Space n) (t : ℝ) : temporal (joinTime x t) = t :=
  joinTime_last x t

private theorem measurable_spatial {n : ℕ} : Measurable (spatial : Spacetime n → Space n) := by
  have h : Continuous (spatial : Spacetime n → Space n) := by
    unfold spatial
    fun_prop
  exact h.measurable

private theorem measurable_temporal {n : ℕ} : Measurable (temporal : Spacetime n → ℝ) := by
  have h : Continuous (temporal : Spacetime n → ℝ) := by
    unfold temporal
    fun_prop
  exact h.measurable

private theorem measurable_joinTime_comp {n : ℕ} {Y : Type*} [MeasurableSpace Y] {g : Y → Space n}
    {u : Y → ℝ} (hg : Measurable g) (hu : Measurable u) :
    Measurable fun y => joinTime (g y) (u y) :=
  measurePreserving_joinTime.measurable.comp (hg.prodMk hu)

private theorem maxSpace_joinTime {n : ℕ} (F : Spacetime n → ℝ≥0∞) (x : Space n) (t : ℝ) :
    maxSpace F (joinTime x t) = ballMaximal volume (fun y : Space n => F (joinTime y t)) x := by
  rw [maxSpace, spatial_joinTime, temporal_joinTime']

private theorem maxTime_joinTime {n : ℕ} (F : Spacetime n → ℝ≥0∞) (x : Space n) (t : ℝ) :
    maxTime F (joinTime x t) = ballMaximal volume (fun s : ℝ => F (joinTime x s)) t := by
  rw [maxTime, spatial_joinTime, temporal_joinTime']

/-- The integral over `ℝ^{n+1}`, first in `x`, then in `t`. -/
private theorem lintegral_joinTime_swap {n : ℕ} {F : Spacetime n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ t : ℝ, ∫⁻ x : Space n, F (joinTime x t) := by
  rw [lintegral_joinTime hF]
  exact lintegral_lintegral_swap (f := fun (x : Space n) (t : ℝ) => F (joinTime x t))
    (hF.comp measurePreserving_joinTime.measurable).aemeasurable

/-! ## Isometries -/

/-- The maximal function commutes with an isometry that preserves the measure. -/
private theorem ballMaximal_comp_isometry {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (e : X ≃ᵢ Y) (he : MeasurePreserving e μ ν) {f : Y → ℝ≥0∞} (hf : Measurable f)
    (x : X) : ballMaximal ν f (e x) = ballMaximal μ (fun y => f (e y)) x := by
  have havg : ∀ (c : X) (r : ℝ),
      ballAverage ν f (e c, r) = ballAverage μ (fun y => f (e y)) (c, r) := by
    intro c r
    have hpre : e ⁻¹' Metric.ball (e c) r = Metric.ball c r := by
      rw [e.preimage_ball, e.symm_apply_apply]
    simp only [ballAverage]
    rw [← he.setLIntegral_comp_preimage Metric.isOpen_ball.measurableSet hf,
      ← he.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet, hpre]
  rw [ballMaximal, ballMaximal]
  refine ((e.toEquiv.prodCongr (Equiv.refl ℝ)).iSup_congr ?_).symm
  rintro ⟨c, r⟩
  refine iSup_congr_Prop ?_ fun _ => havg c r
  change dist (e x) (e c) < r ↔ dist x c < r
  rw [e.dist_eq]

/-- The line as the space of dimension one. -/
private noncomputable def lineIso : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem measurePreserving_lineIso : MeasurePreserving lineIso :=
  LinearIsometryEquiv.measurePreserving lineIso

private theorem lintegral_line (g : Space 1 → ℝ≥0∞) : ∫⁻ x, g x = ∫⁻ t : ℝ, g (lineIso t) :=
  (measurePreserving_lineIso.lintegral_comp_emb
    lineIso.toHomeomorph.measurableEmbedding g).symm

/-! ## The theorems -/

theorem measurable_maxSpace {n : ℕ} {F : Spacetime n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (maxSpace F) := by
  have hG : Measurable fun q : ℝ × Space n => F (joinTime q.2 q.1) :=
    hF.comp (measurable_joinTime_comp measurable_snd measurable_fst)
  have h := measurable_ballMaximal_param (X := Space n) (T := ℝ) volume
    (G := fun x t => F (joinTime x t)) hG
  have hz : Measurable fun z : Spacetime n => (spatial z, temporal z) :=
    measurable_spatial.prodMk measurable_temporal
  have he : maxSpace F = (fun q : Space n × ℝ =>
      ballMaximal volume (fun y => F (joinTime y q.2)) q.1) ∘ fun z => (spatial z, temporal z) := by
    funext z
    rw [Function.comp_apply, maxSpace]
  rw [he]
  exact Measurable.comp h hz

theorem measurable_maxTime {n : ℕ} {F : Spacetime n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (maxTime F) := by
  have hG : Measurable fun q : Space n × ℝ => F (joinTime q.1 q.2) :=
    hF.comp (measurable_joinTime_comp measurable_fst measurable_snd)
  have h := measurable_ballMaximal_param (X := ℝ) (T := Space n) volume
    (G := fun t x => F (joinTime x t)) hG
  have hz : Measurable fun z : Spacetime n => (temporal z, spatial z) :=
    measurable_temporal.prodMk measurable_spatial
  have he : maxTime F = (fun q : ℝ × Space n =>
      ballMaximal volume (fun s => F (joinTime q.2 s)) q.1) ∘ fun z => (temporal z, spatial z) := by
    funext z
    rw [Function.comp_apply, maxTime]
  rw [he]
  exact Measurable.comp h hz

/-- The vector valued inequality on the line. -/
theorem vector_maximal_real {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (f : ι → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (p / q) ≤
        C * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (p / q) := by
  obtain ⟨C, hC⟩ := vector_maximal 1 hp hq
  refine ⟨C, fun ι s f hf => ?_⟩
  have hg : ∀ i, Measurable fun x : Space 1 => f i (lineIso.symm x) := fun i =>
    (hf i).comp lineIso.symm.continuous.measurable
  have h := hC ι s (fun i x => f i (lineIso.symm x)) hg
  rw [lintegral_line, lintegral_line] at h
  have hmax : ∀ (i : ι) (t : ℝ), ballMaximal volume (fun x : Space 1 => f i (lineIso.symm x))
      (lineIso t) = ballMaximal volume (f i) t := fun i t => by
    have h1 := ballMaximal_comp_isometry lineIso.toIsometryEquiv measurePreserving_lineIso (hg i) t
    simpa using h1
  simpa only [hmax, LinearIsometryEquiv.symm_apply_apply] using h

/-- The vector valued inequality for the maximal function in `t`, followed by the one in `x`. -/
theorem vector_maximal_mixed (n : ℕ) [NeZero n] {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (F : ι → Spacetime n → ℝ≥0∞), (∀ i, Measurable (F i)) →
      ∫⁻ z, (∑ i ∈ s, maxSpace (maxTime (F i)) z ^ q) ^ (p / q) ≤
        C * ∫⁻ z, (∑ i ∈ s, F i z ^ q) ^ (p / q) := by
  obtain ⟨C₁, hC₁⟩ := vector_maximal n hp hq
  obtain ⟨C₂, hC₂⟩ := vector_maximal_real hp hq
  refine ⟨C₁ * C₂, fun ι s F hF => ?_⟩
  have hmeas : ∀ G : ι → Spacetime n → ℝ≥0∞, (∀ i, Measurable (G i)) →
      Measurable fun z => (∑ i ∈ s, G i z ^ q) ^ (p / q) := fun G hG =>
    (Finset.measurable_sum s fun i _ => (hG i).pow_const q).pow_const _
  have hT : ∀ i, Measurable (maxTime (F i)) := fun i => measurable_maxTime (hF i)
  have hslice : ∀ t : ℝ, Measurable fun x : Space n => joinTime x t := fun t =>
    measurable_joinTime_comp measurable_id measurable_const
  have hslice' : ∀ x : Space n, Measurable fun t : ℝ => joinTime x t := fun x =>
    measurable_joinTime_comp measurable_const measurable_id
  have hspace : ∫⁻ z, (∑ i ∈ s, maxSpace (maxTime (F i)) z ^ q) ^ (p / q) ≤
      C₁ * ∫⁻ z, (∑ i ∈ s, maxTime (F i) z ^ q) ^ (p / q) := by
    rw [lintegral_joinTime_swap (hmeas _ fun i => measurable_maxSpace (hT i)),
      lintegral_joinTime_swap (hmeas _ hT), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun t => ?_
    simp only [maxSpace_joinTime]
    exact hC₁ ι s (fun i x => maxTime (F i) (joinTime x t)) fun i => (hT i).comp (hslice t)
  have htime : ∫⁻ z, (∑ i ∈ s, maxTime (F i) z ^ q) ^ (p / q) ≤
      C₂ * ∫⁻ z, (∑ i ∈ s, F i z ^ q) ^ (p / q) := by
    rw [lintegral_joinTime (hmeas _ hT), lintegral_joinTime (hmeas _ hF),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x => ?_
    simp only [maxTime_joinTime]
    exact hC₂ ι s (fun i t => F i (joinTime x t)) fun i => (hF i).comp (hslice' x)
  refine hspace.trans ((mul_le_mul_right htime _).trans_eq ?_)
  rw [ENNReal.coe_mul, mul_assoc]

end ConeMultiplier
