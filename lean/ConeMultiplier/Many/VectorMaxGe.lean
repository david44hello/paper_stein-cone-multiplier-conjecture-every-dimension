/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OAI.Analysis.Fourier.SquareFunction.EuclideanMaximal
public import OAI.Analysis.Fourier.SquareFunction.Dyadic.Differentiation
public import OAI.Analysis.Fourier.SquareFunction.Dyadic.Local
public import ConeMultiplier.Defs
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# The vector valued maximal inequality for `p ≥ q`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal

/-- The covering step allows the measure on the left to differ from the
measure used to integrate the input. The application uses a weighted measure
on the left and volume on the right. -/
private theorem maximal_weight_cover_bounded
    {n : ℕ} {I : Type*}
    (ν : Measure (Space n)) (F : Space n → ℝ≥0∞)
    (s : Set I) (c : I → Space n) (r : I → ℝ)
    (R : ℝ) (hr0 : ∀ i ∈ s, 0 < r i) (hrR : ∀ i ∈ s, r i ≤ R)
    {K : ℝ≥0∞}
    (hlocal : ∀ i ∈ s,
      ν (Metric.ball (c i) (5 * r i)) ≤
        K * ∫⁻ x in Metric.ball (c i) (r i), F x) :
    ν (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ K * ∫⁻ x, F x := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      s c r R hrR 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen
    (fun i hi => Metric.isOpen_ball)
    (fun i hi => ⟨c i, Metric.mem_ball_self (hr0 i (hus hi))⟩)
  let : Countable u := huc.to_subtype
  have hsub : (⋃ i ∈ s, Metric.ball (c i) (r i)) ⊆
      ⋃ i : u, Metric.ball (c i) (5 * r i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
  calc
    _ ≤ ν (⋃ i : u, Metric.ball (c i) (5 * r i)) := measure_mono hsub
    _ ≤ ∑' i : u, ν (Metric.ball (c i) (5 * r i)) := measure_iUnion_le _
    _ ≤ ∑' i : u, K * ∫⁻ x in Metric.ball (c i) (r i), F x := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact hlocal i (hus i.property)
    _ = K * (∑' i : u, ∫⁻ x in Metric.ball (c i) (r i), F x) :=
      ENNReal.tsum_mul_left
    _ = K * ∫⁻ x in ⋃ i : u, Metric.ball (c i) (r i), F x := by
      rw [lintegral_iUnion
        (fun i => Metric.isOpen_ball.measurableSet) (hdisj.subtype _ _) F]
    _ ≤ _ := by
      gcongr
      exact Measure.restrict_le_self

/-- Continuity from below removes the radius bound in the weighted covering
step. -/
private theorem maximal_weight_cover_unbounded
    {n : ℕ} {I : Type*}
    (ν : Measure (Space n)) (F : Space n → ℝ≥0∞)
    (s : Set I) (c : I → Space n) (r : I → ℝ)
    (hr0 : ∀ i ∈ s, 0 < r i)
    {K : ℝ≥0∞}
    (hlocal : ∀ i ∈ s,
      ν (Metric.ball (c i) (5 * r i)) ≤
        K * ∫⁻ x in Metric.ball (c i) (r i), F x) :
    ν (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ K * ∫⁻ x, F x := by
  let U : ℕ → Set (Space n) :=
    fun N => ⋃ i ∈ {i ∈ s | r i ≤ (N : ℝ)}, Metric.ball (c i) (r i)
  have hmono : Monotone U := by
    intro N M hNM
    apply iUnion₂_mono'
    intro i hi
    exact ⟨i, ⟨hi.1, hi.2.trans (by exact_mod_cast hNM)⟩, Subset.rfl⟩
  have hU : (⋃ i ∈ s, Metric.ball (c i) (r i)) = ⋃ N, U N := by
    ext x
    simp only [U, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (r i)
      exact ⟨N, i, ⟨hi, hN⟩, hxi⟩
    · rintro ⟨N, i, ⟨hi, hN⟩, hxi⟩
      exact ⟨i, hi, hxi⟩
  rw [hU, hmono.measure_iUnion]
  apply iSup_le
  intro N
  exact maximal_weight_cover_bounded ν F
    {i ∈ s | r i ≤ (N : ℝ)} c r N
    (fun i hi => hr0 i hi.1)
    (fun i hi => hi.2)
    (fun i hi => hlocal i hi.1)

/-- To bound a weighted maximal superlevel set, it suffices to control each
enlarged ball whose original average exceeds the threshold. -/
private theorem maximal_weight_superlevel_of_ball_control
    {n : ℕ}
    (ν : Measure (Space n)) (f F : Space n → ℝ≥0∞)
    {K t : ℝ≥0∞}
    (hlocal : ∀ z : Space n × ℝ, 0 < z.2 →
      t < ballAverage volume f z →
      ν (Metric.ball z.1 (5 * z.2)) ≤
        K * ∫⁻ x in Metric.ball z.1 z.2, F x) :
    ν {x | t < ballMaximal volume f x} ≤ K * ∫⁻ x, F x := by
  rw [ballMaximal_superlevel]
  exact maximal_weight_cover_unbounded ν F
    {z : Space n × ℝ | 0 < z.2 ∧ t < ballAverage volume f z}
    Prod.fst Prod.snd
    (fun z hz => hz.1)
    (fun z hz => hlocal z hz.1 hz.2)

/-- Weighted weak type follows by testing the maximal function of the weight
on each enlarged ball selected by the covering argument. -/
private theorem maximal_weight_weak
    (n : ℕ) {f w : Space n → ℝ≥0∞}
    (hf : Measurable f) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (httop : t ≠ ⊤) :
    (volume.withDensity w) {x | t < ballMaximal volume f x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        ∫⁻ x, f x * ballMaximal volume w x := by
  apply maximal_weight_superlevel_of_ball_control
  intro z hr havg
  have hB := euclidean_ball_finite_pos z.1 hr
  have hE := euclidean_ball_finite_pos z.1
    (show 0 < 5 * z.2 by linarith)
  have ht_cancel : t⁻¹ * t = 1 := by
    simpa only [one_div] using
      (ENNReal.div_mul_cancel ht0 httop :
        (1 : ℝ≥0∞) / t * t = 1)
  have hmass :
      volume (Metric.ball z.1 z.2) ≤
        t⁻¹ * ∫⁻ x in Metric.ball z.1 z.2, f x := by
    calc
      volume (Metric.ball z.1 z.2)
          = t⁻¹ * (t * volume (Metric.ball z.1 z.2)) := by
            rw [← mul_assoc, ht_cancel, one_mul]
      _ ≤ t⁻¹ *
          (ballAverage volume f z * volume (Metric.ball z.1 z.2)) := by
        gcongr
      _ = t⁻¹ * ∫⁻ x in Metric.ball z.1 z.2, f x := by
        dsimp only [ballAverage]
        rw [ENNReal.div_mul_cancel hB.1 hB.2]
  let a : ℝ≥0∞ := ballAverage volume w (z.1, 5 * z.2)
  have ha : ∀ x ∈ Metric.ball z.1 z.2, a ≤ ballMaximal volume w x := by
    intro x hx
    apply le_iSup_of_le (z.1, 5 * z.2)
    apply le_iSup_of_le
      (Metric.ball_subset_ball (by linarith : z.2 ≤ 5 * z.2) hx)
    exact le_rfl
  calc
    (volume.withDensity w) (Metric.ball z.1 (5 * z.2))
        = ∫⁻ x in Metric.ball z.1 (5 * z.2), w x :=
      withDensity_apply w Metric.isOpen_ball.measurableSet
    _ = a * volume (Metric.ball z.1 (5 * z.2)) := by
      dsimp only [a, ballAverage]
      rw [ENNReal.div_mul_cancel hE.1 hE.2]
    _ = ENNReal.ofReal ((5 : ℝ) ^ n) *
        (volume (Metric.ball z.1 z.2) * a) := by
      rw [euclidean_ball_five]
      ac_rfl
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ n) *
        ((t⁻¹ * ∫⁻ x in Metric.ball z.1 z.2, f x) * a) := by
      gcongr
    _ = ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        (∫⁻ x in Metric.ball z.1 z.2, f x * a) := by
      rw [lintegral_mul_const a hf]
      ac_rfl
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        ∫⁻ x in Metric.ball z.1 z.2, f x * ballMaximal volume w x := by
      gcongr 1
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      gcongr
      exact ha x hx

/-- Splitting off the part bounded by `t` gives the weighted tail estimate. -/
private theorem maximal_weight_truncated_weak
    (n : ℕ) {f w : Space n → ℝ≥0∞}
    (hf : Measurable f) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (httop : t ≠ ⊤) :
    (volume.withDensity w) {x | t + t < ballMaximal volume f x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        ∫⁻ x in {x | t < f x}, f x * ballMaximal volume w x := by
  classical
  let s : Set (Space n) := {x | t < f x}
  let f₁ : Space n → ℝ≥0∞ := s.indicator f
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  have hf₁ : Measurable f₁ := hf.indicator hs
  have hsplit : f ≤ fun x => f₁ x + t := by
    intro x
    by_cases hx : x ∈ s
    · change f x ≤ s.indicator f x + t
      rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_right (show 0 ≤ t from zero_le)
    · change f x ≤ s.indicator f x + t
      rw [Set.indicator_of_notMem hx, zero_add]
      exact le_of_not_gt hx
  have hM (x : Space n) :
      ballMaximal volume f x ≤ ballMaximal volume f₁ x + t := by
    calc
      ballMaximal volume f x
          ≤ ballMaximal volume (fun y => f₁ y + t) x :=
        ballMaximal_mono volume hsplit x
      _ ≤ ballMaximal volume f₁ x +
          ballMaximal volume (fun _ : Space n => t) x :=
        ballMaximal_add_le volume hf₁ measurable_const x
      _ ≤ ballMaximal volume f₁ x + t :=
        add_le_add le_rfl
          (ballMaximal_const_le volume t
            (fun y r hr => euclidean_ball_finite_pos y hr) x)
  have hsub :
      {x | t + t < ballMaximal volume f x} ⊆
        {x | t < ballMaximal volume f₁ x} := by
    intro x hx
    by_contra hn
    have hsmall : ballMaximal volume f₁ x ≤ t := le_of_not_gt hn
    exact (not_lt_of_ge ((hM x).trans (add_le_add hsmall le_rfl))) hx
  have hint :
      (∫⁻ x, f₁ x * ballMaximal volume w x) =
        ∫⁻ x in s, f x * ballMaximal volume w x := by
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s <;> simp [f₁, hx]
  calc
    (volume.withDensity w) {x | t + t < ballMaximal volume f x}
        ≤ (volume.withDensity w) {x | t < ballMaximal volume f₁ x} :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        ∫⁻ x, f₁ x * ballMaximal volume w x :=
      maximal_weight_weak n hf₁ ht0 httop
    _ = ENNReal.ofReal ((5 : ℝ) ^ n) * t⁻¹ *
        ∫⁻ x in {x | t < f x}, f x * ballMaximal volume w x := by
      rw [hint]

/-- Tonelli's tail identity with an arbitrary measurable, possibly infinite,
weight. Keeping the weight inside the volume integral avoids an `SFinite`
assumption on its associated density measure. -/
private theorem maximal_weighted_real_tail
    (n : ℕ) {f : Space n → ℝ} {g : Space n → ℝ≥0∞}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (hg : Measurable g)
    {a : ℝ} (ha : -1 < a) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) * g x) *
        ENNReal.ofReal t ^ a) =
      ENNReal.ofReal (1 / (a + 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ (a + 2) * g x := by
  let F : Space n × ℝ → ℝ≥0∞ :=
    {z | z.2 < f z.1}.indicator
      (fun z => (ENNReal.ofReal (f z.1) * g z.1) * ENNReal.ofReal z.2 ^ a)
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.mul
      (hg.comp measurable_fst)).mul
      (measurable_snd.ennreal_ofReal.pow_const a)).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x, t)) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) * g x) *
        ENNReal.ofReal t ^ a := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => (ENNReal.ofReal (f x) * g x) * ENNReal.ofReal t ^ a) x) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf)]
    exact lintegral_mul_const (ENNReal.ofReal t ^ a)
      (show Measurable (fun x : Space n => ENNReal.ofReal (f x) * g x) from
        hf.ennreal_ofReal.mul hg)
  have hbase (x : Space n) :
      (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
        (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ a) t) =
      ENNReal.ofReal (1 / (a + 1)) *
        ENNReal.ofReal (f x) ^ (a + 2) := by
    rw [lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_power_Ioo (hfn x) ha]
    have ha1 : 0 < a + 1 := by linarith
    rw [ENNReal.ofReal_div_of_pos ha1,
      ← ENNReal.ofReal_rpow_of_nonneg (hfn x) ha1.le,
      ENNReal.ofReal_div_of_pos ha1, ENNReal.ofReal_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have he : ENNReal.ofReal (f x) ^ (a + 2) =
        ENNReal.ofReal (f x) ^ (a + 1) * ENNReal.ofReal (f x) := by
      simpa only [show a + 1 + 1 = a + 2 by ring, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (f x))
          (a + 1) 1 ha1.le zero_le_one)
    rw [he, one_mul]
    ac_rfl
  have hright (x : Space n) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (a + 1)) *
        (ENNReal.ofReal (f x) ^ (a + 2) * g x) := by
    have heq : (fun t : ℝ => F (x, t)) =
        fun t => (Iio (f x)).indicator
          (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ a) t * g x := by
      funext t
      by_cases ht : t < f x <;>
        simp [F, ht, mul_assoc, mul_comm]
    rw [heq]
    calc
      (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
          (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ a) t * g x)
          = (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
              (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ a) t) *
                g x := by
            exact lintegral_mul_const (g x)
              (show Measurable (fun t : ℝ => (Iio (f x)).indicator
                  (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ a) t) from
                (measurable_const.mul
                  (measurable_id.ennreal_ofReal.pow_const a)).indicator
                  measurableSet_Iio)
      _ = _ := by rw [hbase x, mul_assoc]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) := by
      simp_rw [hleft]
    _ = ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ), F (x, t) :=
      (lintegral_lintegral_swap
        (μ := (volume : Measure (Space n)))
        (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _
        ((hf.ennreal_ofReal.pow_const _).mul hg)

/-- The inverse threshold combines with the layer-cake power kernel. -/
private theorem maximal_weight_power_kernel
    {q t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t ^ (q - 1) =
      ENNReal.ofReal t ^ (q - 2) := by
  have h0 : ENNReal.ofReal t ≠ 0 :=
    (ENNReal.ofReal_pos.mpr ht).ne'
  have htop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hadd :
      ENNReal.ofReal t ^ ((-1 : ℝ) + (q - 1)) =
        ENNReal.ofReal t ^ (-1 : ℝ) *
          ENNReal.ofReal t ^ (q - 1) := by
    apply ENNReal.rpow_add <;> aesop
  simpa only [show (-1 : ℝ) + (q - 1) = q - 2 by ring,
    ENNReal.rpow_neg_one] using hadd.symm

/-- The weighted tail-to-moment calculation for real-valued input and output.
Neither weight needs to be finite, and the density measure need not be
`SFinite`. -/
private theorem maximal_weighted_real_moment_of_tail
    (n : ℕ) {q D : ℝ} (hq : 1 < q) (hD : 0 ≤ D)
    {f u : Space n → ℝ} {w g : Space n → ℝ≥0∞}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    (hw : Measurable w) (hg : Measurable g)
    (hweak : ∀ t : ℝ, 0 < t →
      (volume.withDensity w) {x | t < u x} ≤
        ENNReal.ofReal D * (ENNReal.ofReal t)⁻¹ *
          ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) * g x) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ q * w x) ≤
      ENNReal.ofReal (D * q / (q - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ q * g x := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let T : ℝ → ℝ≥0∞ :=
    fun t => ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) * g x
  have hkernel (t : ℝ) (ht : 0 < t) :
      (ENNReal.ofReal D * (ENNReal.ofReal t)⁻¹ * T t) *
          ENNReal.ofReal q * ENNReal.ofReal t ^ (q - 1) =
        ENNReal.ofReal (D * q) *
          (T t * ENNReal.ofReal t ^ (q - 2)) := by
    rw [ENNReal.ofReal_mul hD, ← maximal_weight_power_kernel (q := q) ht]
    ac_rfl
  have hmajor :
      (∫⁻ t in Ioi (0 : ℝ),
        (volume.withDensity w) {x | t < u x} *
          ENNReal.ofReal q * ENNReal.ofReal t ^ (q - 1)) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (D * q) *
          (T t * ENNReal.ofReal t ^ (q - 2)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      (volume.withDensity w) {x | t < u x} *
          ENNReal.ofReal q * ENNReal.ofReal t ^ (q - 1)
          ≤ (ENNReal.ofReal D * (ENNReal.ofReal t)⁻¹ * T t) *
              ENNReal.ofReal q * ENNReal.ofReal t ^ (q - 1) := by
        gcongr 1
        gcongr 1
        exact hweak t ht
      _ = _ := hkernel t ht
  have htail :
      (∫⁻ t in Ioi (0 : ℝ), T t * ENNReal.ofReal t ^ (q - 2)) =
        ENNReal.ofReal (1 / (q - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ q * g x := by
    simpa only [T, show q - 2 + 1 = q - 1 by ring,
      show q - 2 + 2 = q by ring] using
      (maximal_weighted_real_tail n (a := q - 2) hf hfn hg (by linarith))
  have hcoef :
      ENNReal.ofReal (D * q) * ENNReal.ofReal (1 / (q - 1)) =
        ENNReal.ofReal (D * q / (q - 1)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hD hq0.le)]
    congr 1
    ring
  calc
    (∫⁻ x, ENNReal.ofReal (u x) ^ q * w x)
        = ∫⁻ x, ENNReal.ofReal (u x) ^ q ∂volume.withDensity w := by
      symm
      simpa only [Pi.mul_apply, mul_comm] using
        (lintegral_withDensity_eq_lintegral_mul
          (volume : Measure (Space n)) hw
          (hu.ennreal_ofReal.pow_const q))
    _ = ∫⁻ t in Ioi (0 : ℝ),
        (volume.withDensity w) {x | t < u x} *
          ENNReal.ofReal q * ENNReal.ofReal t ^ (q - 1) :=
      lintegral_power_layercake (volume.withDensity w) hu hun hq0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (D * q) *
        (T t * ENNReal.ofReal t ^ (q - 2)) := hmajor
    _ = ENNReal.ofReal (D * q) *
        (∫⁻ t in Ioi (0 : ℝ), T t * ENNReal.ofReal t ^ (q - 2)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (D * q / (q - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ q * g x := by
      rw [htail, ← mul_assoc, hcoef]

/-- From tails to moments, for functions with values in `[0, ∞]`. -/
private theorem maximal_weighted_ennreal_moment_of_truncated_tail
    (n : ℕ) {q : ℝ} (hq : 1 < q) (D : ℝ) (_ : 0 ≤ D) :
    ∃ C : ℝ≥0, ∀ f u w g : Space n → ℝ≥0∞,
      Measurable f → Measurable u → Measurable w → Measurable g →
      (∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
        (volume.withDensity w) {x | t + t < u x} ≤
          ENNReal.ofReal D * t⁻¹ *
            ∫⁻ x in {x | t < f x}, f x * g x) →
      (∫⁻ x, u x ^ q * w x) ≤ C * ∫⁻ x, f x ^ q * g x := by
  set K : ℝ≥0∞ := ENNReal.ofReal (q * (1 / 2) ^ (1 - q) / (q - 1)) *
    (ENNReal.ofReal 2 * ENNReal.ofReal D) with hK
  have hKtop : K ≠ ⊤ := by rw [hK]; finiteness
  refine ⟨K.toNNReal, fun f u w g hf hu hw hg hweak => ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  have hmain := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (μ := volume.withDensity g) (ν := volume.withDensity w) (f := f) (u := u)
    (A := ENNReal.ofReal 2 * ENNReal.ofReal D) (c := 1 / 2)
    hf.aemeasurable hu.aemeasurable hq (by norm_num) (fun t ht => by
      have ht2 : 0 < 1 / 2 * t := by positivity
      have h := hweak (ENNReal.ofReal (1 / 2 * t)) (ENNReal.ofReal_pos.2 ht2).ne'
        ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_add ht2.le ht2.le, show 1 / 2 * t + 1 / 2 * t = t by ring] at h
      have hcancel : ENNReal.ofReal t * (ENNReal.ofReal (1 / 2 * t))⁻¹ = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_inv_of_pos ht2, ← ENNReal.ofReal_mul ht.le]
        congr 1
        field_simp
      have hset : (∫⁻ x in {x | ENNReal.ofReal (1 / 2 * t) < f x}, f x
          ∂volume.withDensity g) =
          ∫⁻ x in {x | ENNReal.ofReal (1 / 2 * t) < f x}, f x * g x := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hg hf
          (measurableSet_lt measurable_const hf)]
        simp only [Pi.mul_apply, mul_comm]
      rw [hset]
      calc
        _ ≤ ENNReal.ofReal t * (ENNReal.ofReal D * (ENNReal.ofReal (1 / 2 * t))⁻¹ *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 2 * t) < f x}, f x * g x) :=
          mul_le_mul' le_rfl h
        _ = (ENNReal.ofReal t * (ENNReal.ofReal (1 / 2 * t))⁻¹) * ENNReal.ofReal D *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 2 * t) < f x}, f x * g x := by ac_rfl
        _ = _ := by rw [hcancel])
  rw [lintegral_withDensity_eq_lintegral_mul volume hw (hu.pow_const q),
    lintegral_withDensity_eq_lintegral_mul volume hg (hf.pow_const q)] at hmain
  simpa only [Pi.mul_apply, mul_comm (w _), mul_comm (g _)] using hmain

/-- The analytic step: integrate the weighted truncated weak
estimate against the power kernel. -/
private theorem maximal_weighted_moment_of_truncated_weak
    (n : ℕ) {q : ℝ} (hq : 1 < q) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ≥0, ∀ f w : Space n → ℝ≥0∞, Measurable f → Measurable w →
      (∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
        (volume.withDensity w) {x | t + t < ballMaximal volume f x} ≤
          ENNReal.ofReal D * t⁻¹ *
            ∫⁻ x in {x | t < f x}, f x * ballMaximal volume w x) →
      (∫⁻ x, ballMaximal volume f x ^ q * w x) ≤
        C * ∫⁻ x, f x ^ q * ballMaximal volume w x := by
  obtain ⟨C, hC⟩ :=
    maximal_weighted_ennreal_moment_of_truncated_tail n hq D hD
  refine ⟨C, ?_⟩
  intro f w hf hw hweak
  exact hC f (ballMaximal volume f) w (ballMaximal volume w)
    hf (measurable_ballMaximal volume f)
    hw (measurable_ballMaximal volume w) hweak

/-- The maximal function with a weight. -/
theorem ballMaximal_weighted (n : ℕ) [NeZero n] {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ f w : Space n → ℝ≥0∞, Measurable f → Measurable w →
      ∫⁻ x, ballMaximal volume f x ^ q * w x ≤ C * ∫⁻ x, f x ^ q * ballMaximal volume w x := by
  obtain ⟨C, hC⟩ := maximal_weighted_moment_of_truncated_weak
    n hq ((5 : ℝ) ^ n) (by positivity)
  refine ⟨C, ?_⟩
  intro f w hf hw
  apply hC f w hf hw
  intro t ht0 httop
  exact maximal_weight_truncated_weak n (w := w) hf ht0 httop

private theorem measurable_finite_sum_ennreal
    {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (F : ι → X → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) :
    Measurable (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (measurable_const : Measurable (fun _ : X => (0 : ℝ≥0∞)))
  | @insert i s hi ih =>
      convert (hF i).add ih using 1
      ext x
      simp only [Finset.sum_insert hi, Pi.add_apply]

private theorem lintegral_finite_sum_mul
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} (s : Finset ι) (F : ι → X → ℝ≥0∞)
    (g : X → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (hg : Measurable g) :
    (∫⁻ x, (∑ i ∈ s, F i x) * g x ∂μ) =
      ∑ i ∈ s, ∫⁻ x, F i x * g x ∂μ := by
  simp_rw [Finset.sum_mul]
  apply lintegral_finsetSum
  intro i hi
  exact (hF i).mul hg

/-- Testing the weighted control against the constant weight handles exponent one. -/
private theorem integral_le_of_maximal_weight_control
    (n : ℕ) {A : ℝ≥0} {G H : Space n → ℝ≥0∞}
    (hcontrol : ∀ w : Space n → ℝ≥0∞, Measurable w →
      (∫⁻ x, G x * w x) ≤ A * ∫⁻ x, H x * ballMaximal volume w x) :
    (∫⁻ x, G x) ≤ A * ∫⁻ x, H x := by
  have hconst (x : Space n) :
      ballMaximal volume (fun _ : Space n => (1 : ℝ≥0∞)) x ≤ 1 :=
    ballMaximal_const_le volume 1
      (fun y r hr => euclidean_ball_finite_pos y hr) x
  have h1 := hcontrol (fun _ => 1) measurable_const
  simp only [mul_one] at h1
  have hmono :
      (∫⁻ x, H x * ballMaximal volume (fun _ : Space n => (1 : ℝ≥0∞)) x) ≤
        ∫⁻ x, H x := by
    apply lintegral_mono
    intro x
    calc
      H x * ballMaximal volume (fun _ : Space n => (1 : ℝ≥0∞)) x
          ≤ H x * 1 := by
            gcongr 1
            exact hconst x
      _ = H x := mul_one _
  exact h1.trans (by gcongr 1)

/-- The maximal function is bounded on `L^q`: the weighted inequality with weight one. -/
private theorem maximal_moment_le (n : ℕ) [NeZero n] {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ w : Space n → ℝ≥0∞, Measurable w →
      (∫⁻ x, ballMaximal volume w x ^ q) ≤ C * ∫⁻ x, w x ^ q := by
  obtain ⟨C, hC⟩ := ballMaximal_weighted n hq
  refine ⟨C, fun w hw => ?_⟩
  have h := hC w (fun _ => 1) hw measurable_const
  simp only [mul_one] at h
  refine h.trans (mul_le_mul' le_rfl (lintegral_mono fun x => ?_))
  calc
    w x ^ q * ballMaximal volume (fun _ : Space n => (1 : ℝ≥0∞)) x ≤ w x ^ q * 1 :=
      mul_le_mul' le_rfl (ballMaximal_const_le volume 1
        (fun y r hr => euclidean_ball_finite_pos y hr) x)
    _ = w x ^ q := mul_one _

/-- Absorbing a finite quantity which appears on both sides of Hölder's inequality. -/
private theorem absorb_of_holder {r r' : ℝ} (hr : r.HolderConjugate r') {I J K : ℝ≥0∞}
    (hI : I ≠ ⊤) (h : I ≤ K * J ^ (1 / r) * I ^ (1 / r')) : I ≤ K ^ r * J := by
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hr0 : 0 < r := hr.pos
  have hsplit : I = I ^ (1 / r) * I ^ (1 / r') := by
    rw [← ENNReal.rpow_add _ _ h0 hI, one_div, one_div, hr.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hne0 : I ^ (1 / r') ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hI]
  have hnetop : I ^ (1 / r') ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hr.symm.nonneg) hI
  have h1 : I ^ (1 / r) ≤ K * J ^ (1 / r) := by
    refine (ENNReal.mul_le_mul_iff_left hne0 hnetop).1 ?_
    exact hsplit.symm.le.trans h
  have h2 := ENNReal.rpow_le_rpow h1 hr0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h2

/-- The estimate for a cut-off `g` of `G` with a finite moment. -/
private theorem extrapolation_of_finite (n : ℕ) {r r' : ℝ} (hr : r.HolderConjugate r')
    {A C₀ : ℝ≥0}
    (hmax : ∀ w : Space n → ℝ≥0∞, Measurable w →
      (∫⁻ x, ballMaximal volume w x ^ r') ≤ C₀ * ∫⁻ x, w x ^ r')
    {G H g : Space n → ℝ≥0∞} (hH : Measurable H) (hg : Measurable g)
    (hgG : ∀ x, g x ≤ G x) (hfin : (∫⁻ x, g x ^ r) ≠ ⊤)
    (hcontrol : ∀ w : Space n → ℝ≥0∞, Measurable w →
      (∫⁻ x, G x * w x) ≤ A * ∫⁻ x, H x * ballMaximal volume w x) :
    (∫⁻ x, g x ^ r) ≤ ((A : ℝ≥0∞) * (C₀ : ℝ≥0∞) ^ (1 / r')) ^ r * ∫⁻ x, H x ^ r := by
  refine absorb_of_holder hr hfin ?_
  have hr1 : 0 < r - 1 := sub_pos.2 hr.lt
  have hw : Measurable fun x => g x ^ (r - 1) := hg.pow_const _
  have hpow (x : Space n) : (g x ^ (r - 1)) ^ r' = g x ^ r := by
    rw [← ENNReal.rpow_mul, hr.sub_one_mul_conj]
  have hmul (x : Space n) : g x ^ r = g x * g x ^ (r - 1) := by
    conv_rhs => rw [← ENNReal.rpow_one (g x), ← ENNReal.rpow_mul, one_mul]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr1.le]
    congr 1
    ring
  have hM := hmax _ hw
  simp only [hpow] at hM
  calc
    (∫⁻ x, g x ^ r) ≤ ∫⁻ x, G x * g x ^ (r - 1) :=
      lintegral_mono fun x => (hmul x).le.trans (mul_le_mul' (hgG x) le_rfl)
    _ ≤ A * ∫⁻ x, H x * ballMaximal volume (fun x => g x ^ (r - 1)) x := hcontrol _ hw
    _ ≤ A * ((∫⁻ x, H x ^ r) ^ (1 / r) *
        (∫⁻ x, ballMaximal volume (fun x => g x ^ (r - 1)) x ^ r') ^ (1 / r')) :=
      mul_le_mul' le_rfl (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hr hH.aemeasurable
        (measurable_ballMaximal volume _).aemeasurable)
    _ ≤ A * ((∫⁻ x, H x ^ r) ^ (1 / r) *
        ((C₀ : ℝ≥0∞) * ∫⁻ x, g x ^ r) ^ (1 / r')) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow hM (one_div_nonneg.2 hr.symm.nonneg)))
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr.symm.nonneg)]
      ac_rfl

/-- The function `G` cut off at height `N` and outside of the ball of radius `N`. -/
private noncomputable def cutOff {n : ℕ} (G : Space n → ℝ≥0∞) (N : ℕ) : Space n → ℝ≥0∞ :=
  (Metric.ball (0 : Space n) N).indicator fun x => min (G x) N

private theorem measurable_cutOff {n : ℕ} {G : Space n → ℝ≥0∞} (hG : Measurable G) (N : ℕ) :
    Measurable (cutOff G N) :=
  (hG.min measurable_const).indicator Metric.isOpen_ball.measurableSet

private theorem cutOff_le {n : ℕ} (G : Space n → ℝ≥0∞) (N : ℕ) (x : Space n) :
    cutOff G N x ≤ G x := by
  refine (Set.indicator_le_self' (fun _ _ => zero_le) x).trans (min_le_left _ _)

private theorem cutOff_moment_ne_top {n : ℕ} (G : Space n → ℝ≥0∞) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, cutOff G N x ^ r) ≠ ⊤ := by
  have hle (x : Space n) : cutOff G N x ^ r ≤
      (Metric.ball (0 : Space n) N).indicator (fun _ => (N : ℝ≥0∞) ^ r) x := by
    by_cases hx : x ∈ Metric.ball (0 : Space n) N
    · simp only [cutOff, Set.indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (min_le_right _ _) hr.le
    · simp only [cutOff, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr, le_refl]
  refine ((lintegral_mono hle).trans_lt ?_).ne
  rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le (ENNReal.natCast_ne_top N)) measure_ball_lt_top

private theorem tendsto_cutOff {n : ℕ} (G : Space n → ℝ≥0∞) (x : Space n) :
    Tendsto (fun N => cutOff G N x) atTop (𝓝 (G x)) := by
  have hmin : Tendsto (fun N : ℕ => min (G x) (N : ℝ≥0∞)) atTop (𝓝 (G x)) := by
    simpa only [min_top_right] using
      (tendsto_const_nhds (x := G x)).min ENNReal.tendsto_nat_nhds_top
  refine hmin.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hx : x ∈ Metric.ball (0 : Space n) N :=
    mem_ball_zero_iff.2 (hN₀.trans_le (by exact_mod_cast hN))
  simp only [cutOff, Set.indicator_of_mem hx]

/-- The strict-exponent extrapolation step, independent of the finite family. -/
private theorem maximal_weight_extrapolation_gt
    (n : ℕ) [NeZero n] {r : ℝ} (hr : 1 < r) (A : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ G H : Space n → ℝ≥0∞,
      Measurable G → Measurable H →
      (∀ w : Space n → ℝ≥0∞, Measurable w →
        (∫⁻ x, G x * w x) ≤ A * ∫⁻ x, H x * ballMaximal volume w x) →
      (∫⁻ x, G x ^ r) ≤ C * ∫⁻ x, H x ^ r := by
  have hconj : r.HolderConjugate (Real.conjExponent r) := Real.HolderConjugate.conjExponent hr
  have hr0 : 0 < r := hconj.pos
  obtain ⟨C₀, hC₀⟩ := maximal_moment_le n hconj.symm.lt
  set K : ℝ≥0∞ := ((A : ℝ≥0∞) * (C₀ : ℝ≥0∞) ^ (1 / Real.conjExponent r)) ^ r with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hconj.symm.nonneg) ENNReal.coe_ne_top))
  refine ⟨K.toNNReal, fun G H hG hH hcontrol => ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  have hcut (N : ℕ) : (∫⁻ x, cutOff G N x ^ r) ≤ K * ∫⁻ x, H x ^ r :=
    extrapolation_of_finite n hconj hC₀ hH (measurable_cutOff hG N) (cutOff_le G N)
      (cutOff_moment_ne_top G N hr0) hcontrol
  have hlim (x : Space n) :
      liminf (fun N => cutOff G N x ^ r) atTop = G x ^ r :=
    ((ENNReal.continuous_rpow_const.tendsto (G x)).comp (tendsto_cutOff G x)).liminf_eq
  calc
    (∫⁻ x, G x ^ r) = ∫⁻ x, liminf (fun N => cutOff G N x ^ r) atTop := by
      simp only [hlim]
    _ ≤ liminf (fun N => ∫⁻ x, cutOff G N x ^ r) atTop :=
      lintegral_liminf_le fun N => (measurable_cutOff hG N).pow_const r
    _ ≤ K * ∫⁻ x, H x ^ r :=
      (liminf_le_liminf (Eventually.of_forall hcut)).trans (by simp)

private theorem maximal_weight_extrapolation_ge
    (n : ℕ) [NeZero n] {r : ℝ} (hr : 1 ≤ r) (A : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ G H : Space n → ℝ≥0∞,
      Measurable G → Measurable H →
      (∀ w : Space n → ℝ≥0∞, Measurable w →
        (∫⁻ x, G x * w x) ≤ A * ∫⁻ x, H x * ballMaximal volume w x) →
      (∫⁻ x, G x ^ r) ≤ C * ∫⁻ x, H x ^ r := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · subst r
    refine ⟨A, ?_⟩
    intro G H _hG _hH hcontrol
    simpa only [ENNReal.rpow_one] using
      (integral_le_of_maximal_weight_control n hcontrol)
  · exact maximal_weight_extrapolation_gt n hlt A

/-- The inequality of Fefferman and Stein for `p ≥ q`. -/
theorem vector_maximal_ge (n : ℕ) [NeZero n] {p q : ℝ} (hq : 1 < q) (hpq : q ≤ p) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (p / q) ≤
        C * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (p / q) := by
  classical
  obtain ⟨A, hA⟩ := ballMaximal_weighted n hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hr : 1 ≤ p / q := by
    apply (le_div_iff₀ hq0).2
    simpa only [one_mul] using hpq
  obtain ⟨C, hC⟩ := maximal_weight_extrapolation_ge n hr A
  refine ⟨C, ?_⟩
  intro ι s f hf
  have hF (i : ι) : Measurable (fun x => f i x ^ q) := by
    have hfi := hf i
    fun_prop
  have hM (i : ι) :
      Measurable (fun x => ballMaximal volume (f i) x ^ q) := by
    have hMi := measurable_ballMaximal volume (f i)
    fun_prop
  refine hC
    (fun x => ∑ i ∈ s, ballMaximal volume (f i) x ^ q)
    (fun x => ∑ i ∈ s, f i x ^ q)
    (measurable_finite_sum_ennreal s _ hM)
    (measurable_finite_sum_ennreal s _ hF) ?_
  intro w hw
  calc
    (∫⁻ x, (∑ i ∈ s, ballMaximal volume (f i) x ^ q) * w x)
        = ∑ i ∈ s, ∫⁻ x, ballMaximal volume (f i) x ^ q * w x :=
      lintegral_finite_sum_mul volume s _ w hM hw
    _ ≤ ∑ i ∈ s, (A : ℝ≥0∞) *
        (∫⁻ x, f i x ^ q * ballMaximal volume w x) := by
      exact Finset.sum_le_sum (fun i _hi => hA (f i) w (hf i) hw)
    _ = (A : ℝ≥0∞) *
        (∑ i ∈ s, ∫⁻ x, f i x ^ q * ballMaximal volume w x) := by
      rw [Finset.mul_sum]
    _ = (A : ℝ≥0∞) *
        (∫⁻ x, (∑ i ∈ s, f i x ^ q) * ballMaximal volume w x) := by
      rw [lintegral_finite_sum_mul volume s (fun i x => f i x ^ q)
        (ballMaximal volume w) hF (measurable_ballMaximal volume w)]

end ConeMultiplier
