/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OAI.Analysis.Fourier.SquareFunction.EuclideanMaximal
public import OAI.Analysis.Fourier.SquareFunction.Dyadic.Differentiation
public import OAI.Analysis.Fourier.SquareFunction.Dyadic.Local
public import ConeMultiplier.Defs
public import ConeMultiplier.Many.VectorMaxWeakCover

/-!
# The vector valued maximal function is of weak type `(1, 1)`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal

/-- Each coordinate is bounded by the finite vector magnitude. -/
private lemma vectorWeak_component_le
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    {i : ι} (hi : i ∈ s) (x : Space n) :
    f i x ≤ (∑ j ∈ s, f j x ^ q) ^ (1 / q) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqq : q * (1 / q) = 1 := by
    field_simp [hq0]
  calc
    f i x = (f i x ^ q) ^ (1 / q) := by
      rw [← ENNReal.rpow_mul, hqq, ENNReal.rpow_one]
    _ ≤ (∑ j ∈ s, f j x ^ q) ^ (1 / q) := by
      apply ENNReal.rpow_le_rpow
      · exact Finset.single_le_sum
          (fun j _ => (show (0 : ℝ≥0∞) ≤ f j x ^ q from bot_le)) hi
      · exact one_div_nonneg.mpr (le_of_lt hq)

/-- Changing the input on a null set does not change any ball average,
and hence does not change the maximal function, even pointwise. -/
private lemma vectorWeak_ballMaximal_congr_ae
    {n : ℕ} {f g : Space n → ℝ≥0∞}
    (hfg : f =ᵐ[volume] g) :
    ballMaximal volume f = ballMaximal volume g := by
  have havg : ∀ z : Space n × ℝ,
      ballAverage volume f z = ballAverage volume g z := by
    intro z
    unfold ballAverage
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae hfg)
  funext x
  simp only [ballMaximal, havg]

/-- The scalar strong-moment estimate extends from real-valued inputs to
ENNReal-valued inputs that are finite almost everywhere. -/
private lemma vectorWeak_strong_moment_of_ae_ne_top
    {n : ℕ} {f : Space n → ℝ≥0∞}
    (hf : Measurable f) (hftop : ∀ᵐ x ∂volume, f x ≠ ⊤)
    {q : ℝ} (hq : 1 < q) :
    (∫⁻ x, ballMaximal volume f x ^ q) ≤
      (2 : ℝ≥0∞) ^ q *
        ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
          ∫⁻ x, f x ^ q := by
  have hreal : Measurable (fun x => (f x).toReal) :=
    hf.ennreal_toReal
  have hrec :
      (fun x => ENNReal.ofReal ((f x).toReal)) =ᵐ[volume] f := by
    filter_upwards [hftop] with x hx
    exact ENNReal.ofReal_toReal hx
  have hpow :
      (∫⁻ x, ENNReal.ofReal ((f x).toReal) ^ q) =
        ∫⁻ x, f x ^ q := by
    apply lintegral_congr_ae
    filter_upwards [hrec] with x hx
    rw [hx]
  have hmoment := ballMaximal_strong_moment
    (μ := (volume : Measure (Space n)))
    (f := fun x => (f x).toReal)
    hreal
    (fun _ => ENNReal.toReal_nonneg)
    (p := q) (D := (5 : ℝ) ^ n)
    hq
    (pow_nonneg (by norm_num) n)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r _ => le_of_eq (euclidean_ball_five x r))
  rw [vectorWeak_ballMaximal_congr_ae hrec, hpow] at hmoment
  exact hmoment

/-- Finite vector mass implies that each participating coordinate is finite
almost everywhere. -/
private lemma vectorWeak_component_ae_ne_top
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ j ∈ s, f j x ^ q) ^ (1 / q)) ≠ ⊤)
    {i : ι} (hi : i ∈ s) :
    ∀ᵐ x ∂volume, f i x ≠ ⊤ := by
  have hfi : (∫⁻ x, f i x) ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt
      (lintegral_mono fun x => vectorWeak_component_le hq s f hi x)
      (lt_top_iff_ne_top.mpr hfin)
  filter_upwards [ae_lt_top (hf i) hfi] with x hx
  exact ne_of_lt hx

/-- Summing the scalar strong-moment estimates gives a bound independent of
the number of participating coordinates. -/
private lemma vectorWeak_sum_strong_moment
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ j ∈ s, f j x ^ q) ^ (1 / q)) ≠ ⊤) :
    (∑ i ∈ s, ∫⁻ x, ballMaximal volume (f i) x ^ q) ≤
      (2 : ℝ≥0∞) ^ q *
        ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
          (∑ i ∈ s, ∫⁻ x, f i x ^ q) := by
  calc
    (∑ i ∈ s, ∫⁻ x, ballMaximal volume (f i) x ^ q) ≤
        ∑ i ∈ s,
          (2 : ℝ≥0∞) ^ q *
            ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
              (∫⁻ x, f i x ^ q) := by
      apply Finset.sum_le_sum
      intro i hi
      exact vectorWeak_strong_moment_of_ae_ne_top (hf i)
        (vectorWeak_component_ae_ne_top
          (lt_trans zero_lt_one hq) s f hf hfin hi) hq
    _ = _ := by
      rw [Finset.mul_sum]

/-- Raising the vector magnitude to its defining power cancels the root,
including at zero and infinity. -/
private lemma vectorWeak_magnitude_rpow
    {n : ℕ} {ι : Type} {q : ℝ} (hq0 : q ≠ 0)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞) (x : Space n) :
    ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q =
      ∑ i ∈ s, f i x ^ q := by
  have hqq : (1 / q) * q = 1 := by
    field_simp [hq0]
  rw [← ENNReal.rpow_mul, hqq, ENNReal.rpow_one]

/-- Finite vector magnitudes of measurable coordinates are measurable. -/
private lemma vectorWeak_measurable_magnitude
    {n : ℕ} {ι : Type} {q : ℝ}
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => (∑ i ∈ s, f i x ^ q) ^ (1 / q)) := by
  fun_prop

/-- The strong vector estimate at exponent `q`, expressed using the vector
magnitudes rather than sums of coordinate moments. -/
private lemma vectorWeak_vector_strong_moment
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤) :
    (∫⁻ x, ((∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)) ^ q) ≤
      (2 : ℝ≥0∞) ^ q *
        ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
          ∫⁻ x, ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  have hin :
      (∫⁻ x, ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q) =
        ∑ i ∈ s, ∫⁻ x, f i x ^ q := by
    simp_rw [vectorWeak_magnitude_rpow hq0 s f]
    exact lintegral_finsetSum s (fun i _ => by fun_prop)
  have hout :
      (∫⁻ x, ((∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)) ^ q) =
        ∑ i ∈ s, ∫⁻ x, ballMaximal volume (f i) x ^ q := by
    simp_rw [vectorWeak_magnitude_rpow hq0 s
      (fun i => ballMaximal volume (f i))]
    apply lintegral_finsetSum
    intro i hi
    have hMi : Measurable (ballMaximal volume (f i)) :=
      measurable_ballMaximal volume (f i)
    fun_prop
  rw [hin, hout]
  exact vectorWeak_sum_strong_moment hq s f hf hfin

/-- Multiplicative Chebyshev inequality, avoiding division and its endpoint
cases in `ENNReal`. -/
private lemma vectorWeak_superlevel_power_le
    {n : ℕ} {u : Space n → ℝ≥0∞}
    (hu : Measurable u) {q : ℝ} (hq : 0 < q) (α : ℝ≥0∞) :
    α ^ q * volume {x | α < u x} ≤ ∫⁻ x, u x ^ q := by
  have hE : MeasurableSet {x : Space n | α < u x} :=
    measurableSet_lt measurable_const hu
  calc
    α ^ q * volume {x | α < u x} =
        ∫⁻ x in {x | α < u x}, α ^ q := by
      simp
    _ ≤ ∫⁻ x in {x | α < u x}, u x ^ q := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      exact ENNReal.rpow_le_rpow (le_of_lt hx) (le_of_lt hq)
    _ ≤ ∫⁻ x, u x ^ q :=
      setLIntegral_le_lintegral {x | α < u x} (fun x => u x ^ q)

/-- The superlevel estimate supplied by the strong vector theorem. This is
the analytic estimate to apply to both parts having controlled `q`th moment. -/
private lemma vectorWeak_vector_power_superlevel
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤)
    (α : ℝ≥0∞) :
    α ^ q *
        volume {x | α <
          (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} ≤
      (2 : ℝ≥0∞) ^ q *
        ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
          ∫⁻ x, ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q := by
  have hT :
      Measurable (fun x =>
        (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)) :=
    vectorWeak_measurable_magnitude s
      (fun i => ballMaximal volume (f i))
      (fun i => measurable_ballMaximal volume (f i))
  exact
    (vectorWeak_superlevel_power_le hT (lt_trans zero_lt_one hq) α).trans
      (vectorWeak_vector_strong_moment hq s f hf hfin)

/-- Restricting every coordinate to a set restricts the vector magnitude to
the same set. Positivity of `q` handles points outside the set. -/
private lemma vectorWeak_magnitude_indicator
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (E : Set (Space n)) (x : Space n) :
    (∑ i ∈ s, E.indicator (f i) x ^ q) ^ (1 / q) =
      E.indicator (fun y => (∑ i ∈ s, f i y ^ q) ^ (1 / q)) x := by
  classical
  by_cases hx : x ∈ E
  · simp only [Set.indicator_of_mem hx]
  · have hsum : (∑ i ∈ s, E.indicator (f i) x ^ q) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Set.indicator_of_notMem hx]
      exact ENNReal.zero_rpow_of_pos hq
    rw [hsum, Set.indicator_of_notMem hx]
    exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)

/-- The mass of a restricted vector is exactly the corresponding restricted
integral of its magnitude. -/
private lemma vectorWeak_integral_indicator
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (E : Set (Space n)) (hE : MeasurableSet E) :
    (∫⁻ x, (∑ i ∈ s, E.indicator (f i) x ^ q) ^ (1 / q)) =
      ∫⁻ x in E, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  simp_rw [vectorWeak_magnitude_indicator hq s f E]
  exact lintegral_indicator hE _

/-- Restricting the coordinates preserves finiteness of vector mass. -/
private lemma vectorWeak_indicator_mass_ne_top
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (E : Set (Space n)) (hE : MeasurableSet E)
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤) :
    (∫⁻ x, (∑ i ∈ s, E.indicator (f i) x ^ q) ^ (1 / q)) ≠ ⊤ := by
  apply ne_of_lt
  rw [vectorWeak_integral_indicator hq s f E hE]
  exact lt_of_le_of_lt
    (setLIntegral_le_lintegral E
      (fun x => (∑ i ∈ s, f i x ^ q) ^ (1 / q)))
    (lt_top_iff_ne_top.mpr hfin)

/-- A nonnegative input of integral zero has maximal function identically zero.
No measurability hypothesis is needed for this implication. -/
private lemma vectorWeak_ballMaximal_zero
    {n : ℕ} (f : Space n → ℝ≥0∞)
    (hf : (∫⁻ x, f x) = 0) (x : Space n) :
    ballMaximal volume f x = 0 := by
  apply le_antisymm ?_ bot_le
  unfold ballMaximal
  refine iSup_le fun z => iSup_le fun _ => ?_
  have hz : (∫⁻ y in Metric.ball z.1 z.2, f y) = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      (∫⁻ y in Metric.ball z.1 z.2, f y) ≤ ∫⁻ y, f y :=
        setLIntegral_le_lintegral (Metric.ball z.1 z.2) f
      _ = 0 := hf
  simp [ballAverage, hz]

/-- The zero-mass case of the vector maximal estimate is pointwise trivial
after applying coordinate domination. -/
private lemma vectorWeak_vector_zero
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hzero : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) = 0)
    (x : Space n) :
    (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q) = 0 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hfzero : ∀ i ∈ s, (∫⁻ y, f i y) = 0 := by
    intro i hi
    apply le_antisymm ?_ bot_le
    calc
      (∫⁻ y, f i y) ≤ ∫⁻ y, (∑ j ∈ s, f j y ^ q) ^ (1 / q) :=
        lintegral_mono fun y => vectorWeak_component_le hqpos s f hi y
      _ = 0 := hzero
  have hsum : (∑ i ∈ s, ballMaximal volume (f i) x ^ q) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [vectorWeak_ballMaximal_zero (f i) (hfzero i hi) x]
    exact ENNReal.zero_rpow_of_pos hqpos
  rw [hsum]
  exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqpos)

/-- Coordinatewise domination implies domination of vector magnitudes. -/
private lemma vectorWeak_magnitude_mono
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f g : ι → Space n → ℝ≥0∞)
    (hfg : ∀ i ∈ s, ∀ x, f i x ≤ g i x)
    (x : Space n) :
    (∑ i ∈ s, f i x ^ q) ^ (1 / q) ≤
      (∑ i ∈ s, g i x ^ q) ^ (1 / q) := by
  apply ENNReal.rpow_le_rpow
  · apply Finset.sum_le_sum
    intro i hi
    exact ENNReal.rpow_le_rpow (hfg i hi x) hq.le
  · exact one_div_nonneg.mpr hq.le

/-- A common nonnegative factor pulls out of the vector magnitude,
including when the factor or some coordinates are infinite. -/
private lemma vectorWeak_magnitude_mul
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (K : ℝ≥0∞) (x : Space n) :
    (∑ i ∈ s, (K * f i x) ^ q) ^ (1 / q) =
      K * (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqq : q * (1 / q) = 1 := by
    field_simp [hq0]
  calc
    (∑ i ∈ s, (K * f i x) ^ q) ^ (1 / q) =
        (K ^ q * (∑ i ∈ s, f i x ^ q)) ^ (1 / q) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact ENNReal.mul_rpow_of_nonneg K (f i x) hq.le
    _ = K * (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
        ← ENNReal.rpow_mul, hqq, ENNReal.rpow_one]

/-- Scalar maximal subadditivity and finite-dimensional Minkowski imply
subadditivity of the vector maximal operator. -/
private lemma vectorWeak_maximal_add_le
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f g : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (x : Space n) :
    (∑ i ∈ s, ballMaximal volume (fun y => f i y + g i y) x ^ q) ^ (1 / q) ≤
      (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q) +
        (∑ i ∈ s, ballMaximal volume (g i) x ^ q) ^ (1 / q) := by
  calc
    (∑ i ∈ s, ballMaximal volume (fun y => f i y + g i y) x ^ q) ^ (1 / q) ≤
        (∑ i ∈ s,
          (ballMaximal volume (f i) x + ballMaximal volume (g i) x) ^ q) ^
            (1 / q) := by
      apply vectorWeak_magnitude_mono (lt_trans zero_lt_one hq) s
        (fun i => ballMaximal volume (fun y => f i y + g i y))
        (fun i y => ballMaximal volume (f i) y + ballMaximal volume (g i) y)
      intro i hi y
      exact ballMaximal_add_le volume (hf i) (hg i) y
    _ ≤ _ :=
      ENNReal.Lp_add_le s
        (fun i => ballMaximal volume (f i) x)
        (fun i => ballMaximal volume (g i) x) hq.le

/-- Splitting the input over a measurable set and its complement splits
the vector maximal operator up to its triangle inequality. -/
private lemma vectorWeak_vector_split_le
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (E : Set (Space n)) (hE : MeasurableSet E) (x : Space n) :
    (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q) ≤
      (∑ i ∈ s, ballMaximal volume (Eᶜ.indicator (f i)) x ^ q) ^ (1 / q) +
        (∑ i ∈ s, ballMaximal volume (E.indicator (f i)) x ^ q) ^ (1 / q) := by
  classical
  have hsplit : ∀ i,
      (fun y => Eᶜ.indicator (f i) y + E.indicator (f i) y) = f i := by
    intro i
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  have h := vectorWeak_maximal_add_le hq s
    (fun i => Eᶜ.indicator (f i))
    (fun i => E.indicator (f i))
    (fun i => (hf i).indicator hE.compl)
    (fun i => (hf i).indicator hE) x
  simpa only [hsplit] using h

/-- A pointwise additive bound gives the corresponding two-term
superlevel estimate without measurability assumptions. -/
private lemma vectorWeak_superlevel_add_le
    {n : ℕ} {u v w : Space n → ℝ≥0∞}
    (h : ∀ x, u x ≤ v x + w x) (a b : ℝ≥0∞) :
    volume {x | a + b < u x} ≤
      volume {x | a < v x} + volume {x | b < w x} := by
  calc
    volume {x | a + b < u x} ≤
        volume ({x | a < v x} ∪ {x | b < w x}) := by
      apply measure_mono
      intro x hx
      change a < v x ∨ b < w x
      by_cases hv : a < v x
      · exact Or.inl hv
      by_cases hw : b < w x
      · exact Or.inr hw
      · exact False.elim
          ((not_lt_of_ge
            ((h x).trans (add_le_add (le_of_not_gt hv) (le_of_not_gt hw)))) hx)
    _ ≤ _ := measure_union_le _ _

/-- Multiplication by a fixed ENNReal preserves inequalities. -/
private lemma vectorWeak_mul_mono_left
    {a b : ℝ≥0∞} (hab : a ≤ b) (c : ℝ≥0∞) :
    c * a ≤ c * b := by
  calc
    c * a = a * c := mul_comm _ _
    _ ≤ b * c := by
      apply mul_le_mul_left
      exact hab
    _ = c * b := mul_comm _ _

/-- A capped nonnegative value has its `q`th power bounded by the cap to
the power `q - 1` times the value. -/
private lemma vectorWeak_rpow_le_cap_mul
    {q : ℝ} (hq : 1 ≤ q) {u a : ℝ≥0∞} (hu : u ≤ a) :
    u ^ q ≤ a ^ (q - 1) * u := by
  have hqm : 0 ≤ q - 1 := sub_nonneg.mpr hq
  calc
    u ^ q = u ^ ((q - 1) + 1) := by
      rw [sub_add_cancel]
    _ = u ^ (q - 1) * u := by
      have hadd :
          u ^ ((q - 1) + 1) = u ^ (q - 1) * u ^ (1 : ℝ) := by
        apply ENNReal.rpow_add_of_nonneg <;> positivity
      simpa only [ENNReal.rpow_one] using hadd
    _ ≤ a ^ (q - 1) * u := by
      apply mul_le_mul_left
      exact ENNReal.rpow_le_rpow hu hqm

/-- An almost-everywhere bound on the vector magnitude turns its `q`th
moment into a multiple of its first moment. -/
private lemma vectorWeak_bounded_magnitude_moment
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (a : ℝ≥0∞)
    (hcap : ∀ᵐ x ∂volume, (∑ i ∈ s, f i x ^ q) ^ (1 / q) ≤ a) :
    (∫⁻ x, ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q) ≤
      a ^ (q - 1) * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hF := vectorWeak_measurable_magnitude (q := q) s f hf
  calc
    (∫⁻ x, ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ q) ≤
        ∫⁻ x, a ^ (q - 1) * (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
      apply lintegral_mono_ae
      filter_upwards [hcap] with x hx
      exact vectorWeak_rpow_le_cap_mul hq hx
    _ = a ^ (q - 1) *
        ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
      exact lintegral_const_mul _ hF

/-- The good part of a stopping decomposition has controlled `q`th moment.
Only the almost-everywhere magnitude bound outside the stopping set is used. -/
private lemma vectorWeak_good_moment
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (E : Set (Space n)) (hE : MeasurableSet E)
    (a : ℝ≥0∞)
    (hcap : ∀ᵐ x ∂volume,
      x ∉ E → (∑ i ∈ s, f i x ^ q) ^ (1 / q) ≤ a) :
    (∫⁻ x, ((∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q)) ^ q) ≤
      a ^ (q - 1) * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hg : ∀ i, Measurable (Eᶜ.indicator (f i)) :=
    fun i => (hf i).indicator hE.compl
  have hgoodcap :
      ∀ᵐ x ∂volume,
        (∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q) ≤ a := by
    filter_upwards [hcap] with x hx
    rw [vectorWeak_magnitude_indicator hqpos s f Eᶜ x]
    by_cases hxE : x ∈ E
    · have hxEc : x ∉ Eᶜ := by
        simpa using hxE
      rw [Set.indicator_of_notMem hxEc]
      exact bot_le
    · have hxEc : x ∈ Eᶜ := hxE
      rw [Set.indicator_of_mem hxEc]
      exact hx hxE
  have hmass :
      (∫⁻ x, (∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q)) ≤
        ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
    rw [vectorWeak_integral_indicator hqpos s f Eᶜ hE.compl]
    exact setLIntegral_le_lintegral Eᶜ
      (fun x => (∑ i ∈ s, f i x ^ q) ^ (1 / q))
  calc
    (∫⁻ x, ((∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q)) ^ q) ≤
        a ^ (q - 1) *
          ∫⁻ x, (∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q) :=
      vectorWeak_bounded_magnitude_moment hq.le s
        (fun i => Eᶜ.indicator (f i)) hg a hgoodcap
    _ ≤ a ^ (q - 1) *
        ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) :=
      vectorWeak_mul_mono_left hmass (a ^ (q - 1))

/-- The good part satisfies the required power-superlevel estimate at any
threshold. This combines its moment bound with the strong vector estimate. -/
private lemma vectorWeak_good_power_superlevel
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 1 < q)
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤)
    (E : Set (Space n)) (hE : MeasurableSet E)
    (a : ℝ≥0∞)
    (hcap : ∀ᵐ x ∂volume,
      x ∉ E → (∑ i ∈ s, f i x ^ q) ^ (1 / q) ≤ a)
    (β : ℝ≥0∞) :
    β ^ q *
        volume {x | β <
          (∑ i ∈ s, ballMaximal volume (Eᶜ.indicator (f i)) x ^ q) ^ (1 / q)} ≤
      ((2 : ℝ≥0∞) ^ q *
        ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1))) *
          (a ^ (q - 1) * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hg : ∀ i, Measurable (Eᶜ.indicator (f i)) :=
    fun i => (hf i).indicator hE.compl
  have hgfin :
      (∫⁻ x, (∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q)) ≠ ⊤ :=
    vectorWeak_indicator_mass_ne_top hqpos s f Eᶜ hE.compl hfin
  calc
    β ^ q *
        volume {x | β <
          (∑ i ∈ s, ballMaximal volume (Eᶜ.indicator (f i)) x ^ q) ^ (1 / q)} ≤
        ((2 : ℝ≥0∞) ^ q *
          ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1))) *
            ∫⁻ x, ((∑ i ∈ s, Eᶜ.indicator (f i) x ^ q) ^ (1 / q)) ^ q :=
      vectorWeak_vector_power_superlevel hq s
        (fun i => Eᶜ.indicator (f i)) hg hgfin β
    _ ≤ _ :=
      vectorWeak_mul_mono_left
        (vectorWeak_good_moment hq s f hf E hE a hcap)
        ((2 : ℝ≥0∞) ^ q *
          ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)))

/-- A set contained in a radius-`R` ball and far from `x` fits inside
the fivefold enlargement of any ball through `x` that meets the set. -/
private lemma vectorWeak_five_ball_contains
    {n : ℕ} {Q : Set (Space n)} {p x c : Space n} {R r : ℝ}
    (hQ : ∀ z ∈ Q, dist z p ≤ R)
    (hfar : 10 * R ≤ dist x p)
    (hx : x ∈ Metric.ball c r)
    (hmeet : (Q ∩ Metric.ball c r).Nonempty) :
    Q ⊆ Metric.ball c (5 * r) := by
  rcases hmeet with ⟨y, hyQ, hyB⟩
  have hxc : dist x c < r := Metric.mem_ball.mp hx
  have hyc : dist y c < r := Metric.mem_ball.mp hyB
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hxc
  have hyp : dist y p ≤ R := hQ y hyQ
  have hxp : dist x p ≤ dist x c + (dist c y + dist y p) :=
    (dist_triangle x c p).trans
      (add_le_add le_rfl (dist_triangle c y p))
  rw [dist_comm c y] at hxp
  have hRr : R < r := by
    linarith
  intro z hz
  apply Metric.mem_ball.mpr
  have hzp : dist z p ≤ R := hQ z hz
  have hzc : dist z c ≤ dist z p + (dist p y + dist y c) :=
    (dist_triangle z p c).trans
      (add_le_add le_rfl (dist_triangle p y c))
  rw [dist_comm p y] at hzc
  linarith

/-- Multiplying an average over a positive-radius Euclidean ball by its
volume recovers the integral, including when that integral is infinite. -/
private lemma vectorWeak_ballAverage_mul_volume
    {n : ℕ} (f : Space n → ℝ≥0∞) (c : Space n)
    {r : ℝ} (hr : 0 < r) :
    ballAverage volume f (c, r) * volume (Metric.ball c r) =
      ∫⁻ y in Metric.ball c r, f y := by
  obtain ⟨hball0, hballtop⟩ := euclidean_ball_finite_pos c hr
  change
    ((∫⁻ y in Metric.ball c r, f y) / volume (Metric.ball c r)) *
        volume (Metric.ball c r) =
      ∫⁻ y in Metric.ball c r, f y
  rw [div_eq_mul_inv, mul_assoc,
    ENNReal.inv_mul_cancel hball0 hballtop, mul_one]

/-- The analytic part of the enlarged-cube comparison. Once the integral of
the bad input over every ball through `x` is controlled by the replacement
input over the fivefold ball, Haar scaling supplies the maximal bound. -/
private lemma vectorWeak_ballMaximal_le_of_five_integrals
    {n : ℕ} (b h : Space n → ℝ≥0∞) (x : Space n)
    (hbh : ∀ (c : Space n) (r : ℝ), x ∈ Metric.ball c r →
      (∫⁻ y in Metric.ball c r, b y) ≤
        ∫⁻ y in Metric.ball c (5 * r), h y) :
    ballMaximal volume b x ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) * ballMaximal volume h x := by
  change
    (⨆ z : Space n × ℝ, ⨆ (_ : x ∈ Metric.ball z.1 z.2),
      ballAverage volume b z) ≤
        ENNReal.ofReal ((5 : ℝ) ^ n) * ballMaximal volume h x
  refine iSup_le fun z => iSup_le fun hx => ?_
  have hr : 0 < z.2 :=
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
  have hr5 : 0 < 5 * z.2 := by
    linarith
  have hx5 : x ∈ Metric.ball z.1 (5 * z.2) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hx
    linarith
  obtain ⟨hball0, hballtop⟩ := euclidean_ball_finite_pos z.1 hr
  have hA :
      ballAverage volume h (z.1, 5 * z.2) ≤ ballMaximal volume h x := by
    exact le_iSup_of_le (z.1, 5 * z.2) (le_iSup_of_le hx5 le_rfl)
  calc
    ballAverage volume b z =
        (∫⁻ y in Metric.ball z.1 z.2, b y) *
          (volume (Metric.ball z.1 z.2))⁻¹ := by
      simp only [ballAverage, div_eq_mul_inv]
    _ ≤ (∫⁻ y in Metric.ball z.1 (5 * z.2), h y) *
          (volume (Metric.ball z.1 z.2))⁻¹ := by
      apply mul_le_mul_left
      exact hbh z.1 z.2 hx
    _ =
        (ballAverage volume h (z.1, 5 * z.2) *
          (ENNReal.ofReal ((5 : ℝ) ^ n) *
            volume (Metric.ball z.1 z.2))) *
          (volume (Metric.ball z.1 z.2))⁻¹ := by
      rw [← euclidean_ball_five z.1 z.2,
        vectorWeak_ballAverage_mul_volume h z.1 hr5]
    _ = ENNReal.ofReal ((5 : ℝ) ^ n) *
          ballAverage volume h (z.1, 5 * z.2) := by
      calc
        (ballAverage volume h (z.1, 5 * z.2) *
            (ENNReal.ofReal ((5 : ℝ) ^ n) *
              volume (Metric.ball z.1 z.2))) *
            (volume (Metric.ball z.1 z.2))⁻¹ =
            (ENNReal.ofReal ((5 : ℝ) ^ n) *
              ballAverage volume h (z.1, 5 * z.2)) *
                (volume (Metric.ball z.1 z.2) *
                  (volume (Metric.ball z.1 z.2))⁻¹) := by
          ac_rfl
        _ = _ := by
          rw [ENNReal.mul_inv_cancel hball0 hballtop, mul_one]
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ n) * ballMaximal volume h x :=
      vectorWeak_mul_mono_left hA _

/-- Coordinatewise fivefold-ball integral comparisons give the vector
comparison with the same geometric factor. -/
private lemma vectorWeak_vector_le_of_five_integrals
    {n : ℕ} {ι : Type} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (b h : ι → Space n → ℝ≥0∞) (x : Space n)
    (hbh : ∀ i ∈ s, ∀ (c : Space n) (r : ℝ),
      x ∈ Metric.ball c r →
        (∫⁻ y in Metric.ball c r, b i y) ≤
          ∫⁻ y in Metric.ball c (5 * r), h i y) :
    (∑ i ∈ s, ballMaximal volume (b i) x ^ q) ^ (1 / q) ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) *
        (∑ i ∈ s, ballMaximal volume (h i) x ^ q) ^ (1 / q) := by
  calc
    (∑ i ∈ s, ballMaximal volume (b i) x ^ q) ^ (1 / q) ≤
        (∑ i ∈ s,
          (ENNReal.ofReal ((5 : ℝ) ^ n) *
            ballMaximal volume (h i) x) ^ q) ^ (1 / q) := by
      apply ENNReal.rpow_le_rpow
      · apply Finset.sum_le_sum
        intro i hi
        exact ENNReal.rpow_le_rpow
          (vectorWeak_ballMaximal_le_of_five_integrals
            (b i) (h i) x (hbh i hi)) hq.le
      · exact one_div_nonneg.mpr hq.le
    _ = _ :=
      vectorWeak_magnitude_mul hq s
        (fun i => ballMaximal volume (h i))
        (ENNReal.ofReal ((5 : ℝ) ^ n)) x

/-- A comparison away from an exceptional set gives a superlevel bound.
The multiplicative threshold formulation also covers zero and infinity
without cancellation hypotheses. -/
private lemma vectorWeak_superlevel_off_set_le
    {n : ℕ} {u v : Space n → ℝ≥0∞}
    (E : Set (Space n)) (K : ℝ≥0∞)
    (hcomp : ∀ x, x ∉ E → u x ≤ K * v x)
    (β : ℝ≥0∞) :
    volume {x | K * β < u x} ≤
      volume E + volume {x | β < v x} := by
  calc
    volume {x | K * β < u x} ≤
        volume (E ∪ {x | β < v x}) := by
      apply measure_mono
      intro x hx
      change x ∈ E ∨ β < v x
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · apply Or.inr
        by_contra hv
        have hvle : v x ≤ β := le_of_not_gt hv
        have hule : u x ≤ K * β :=
          (hcomp x hxE).trans (vectorWeak_mul_mono_left hvle K)
        exact (not_lt_of_ge hule) hx
    _ ≤ _ := measure_union_le _ _

/-- The three-term superlevel estimate at the end of the stopping argument:
one good term, the enlarged stopping set, and one replacement term. -/
private lemma vectorWeak_superlevel_split_off_set_le
    {n : ℕ} {u g b h : Space n → ℝ≥0∞}
    (hsplit : ∀ x, u x ≤ g x + b x)
    (E : Set (Space n)) (K : ℝ≥0∞)
    (hcomp : ∀ x, x ∉ E → b x ≤ K * h x)
    (a β : ℝ≥0∞) :
    volume {x | a + K * β < u x} ≤
      volume {x | a < g x} + volume E + volume {x | β < h x} := by
  calc
    volume {x | a + K * β < u x} ≤
        volume {x | a < g x} + volume {x | K * β < b x} :=
      vectorWeak_superlevel_add_le hsplit a (K * β)
    _ ≤ volume {x | a < g x} +
        (volume E + volume {x | β < h x}) :=
      add_le_add le_rfl
        (vectorWeak_superlevel_off_set_le E K hcomp β)
    _ = _ := by
      simp only [add_assoc]

/-- The replacement input: the mass of `f` over `5 B_j`, spread over `B_j`. -/
private noncomputable def vectorWeakReplace {n : ℕ} {κ : Type} (p : κ → Space n) (r : κ → ℝ)
    (f : Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  ∑' j, (Metric.closedBall (p j) (r j)).indicator
    (fun _ => (∫⁻ y in Metric.closedBall (p j) (5 * r j), f y) /
      volume (Metric.closedBall (p j) (r j))) x

private lemma vectorWeak_measurable_replace {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (f : Space n → ℝ≥0∞) :
    Measurable (vectorWeakReplace p r f) := by
  unfold vectorWeakReplace
  exact Measurable.tsum fun j =>
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet

/-- The replacement input on one of the disjoint balls. -/
private lemma vectorWeak_replace_of_mem {n : ℕ} {κ : Type}
    (p : κ → Space n) (r : κ → ℝ)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    (f : Space n → ℝ≥0∞) {j : κ} {x : Space n} (hx : x ∈ Metric.closedBall (p j) (r j)) :
    vectorWeakReplace p r f x = (∫⁻ y in Metric.closedBall (p j) (5 * r j), f y) /
      volume (Metric.closedBall (p j) (r j)) := by
  unfold vectorWeakReplace
  rw [tsum_eq_single j]
  · rw [Set.indicator_of_mem hx]
  · intro k hk
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (hd hk.symm) hx) _

/-- The replacement input vanishes off the disjoint balls. -/
private lemma vectorWeak_replace_of_notMem {n : ℕ} {κ : Type}
    (p : κ → Space n) (r : κ → ℝ) (f : Space n → ℝ≥0∞) {x : Space n}
    (hx : ∀ j, x ∉ Metric.closedBall (p j) (r j)) :
    vectorWeakReplace p r f x = 0 := by
  unfold vectorWeakReplace
  simp only [Set.indicator_of_notMem (hx _), tsum_zero]

private lemma vectorWeak_closedBall_ne_zero {n : ℕ} (c : Space n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall c r) ≠ 0 :=
  (Metric.measure_closedBall_pos volume c hr).ne'

/-- The integral of the replacement input over a measurable set. -/
private lemma vectorWeak_setLIntegral_replace {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (f : Space n → ℝ≥0∞) (E : Set (Space n)) :
    (∫⁻ x in E, vectorWeakReplace p r f x) =
      ∑' j, (∫⁻ y in Metric.closedBall (p j) (5 * r j), f y) /
        volume (Metric.closedBall (p j) (r j)) *
          volume (Metric.closedBall (p j) (r j) ∩ E) := by
  unfold vectorWeakReplace
  rw [lintegral_tsum fun j =>
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]

/-- The integral of the replacement input. -/
private lemma vectorWeak_lintegral_replace {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j) (f : Space n → ℝ≥0∞) :
    (∫⁻ x, vectorWeakReplace p r f x) =
      ∑' j, ∫⁻ y in Metric.closedBall (p j) (5 * r j), f y := by
  rw [← setLIntegral_univ, vectorWeak_setLIntegral_replace]
  refine tsum_congr fun j => ?_
  rw [Set.inter_univ]
  exact ENNReal.div_mul_cancel (vectorWeak_closedBall_ne_zero _ (hr j))
    measure_closedBall_lt_top.ne

/-- The masses over the fivefold balls sum up to a multiple of the whole mass. -/
private lemma vectorWeak_sum_five_masses {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    (F : Space n → ℝ≥0∞) (α : ℝ≥0∞)
    (hlow : ∀ j, α * volume (Metric.closedBall (p j) (r j)) ≤
      ∫⁻ y in Metric.closedBall (p j) (r j), F y)
    (hupp : ∀ j, (∫⁻ y in Metric.closedBall (p j) (5 * r j), F y) ≤
      α * volume (Metric.closedBall (p j) (5 * r j))) :
    (∑' j, ∫⁻ y in Metric.closedBall (p j) (5 * r j), F y) ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) * ∫⁻ x, F x := by
  calc
    _ ≤ ∑' j, ENNReal.ofReal ((5 : ℝ) ^ n) * ∫⁻ y in Metric.closedBall (p j) (r j), F y := by
      refine ENNReal.tsum_le_tsum fun j => (hupp j).trans ?_
      rw [vectorWeak_volume_closedBall_mul (p j) (by norm_num) (hr j).le, mul_left_comm]
      exact vectorWeak_mul_mono_left (hlow j) _
    _ = ENNReal.ofReal ((5 : ℝ) ^ n) *
        ∫⁻ y in ⋃ j, Metric.closedBall (p j) (r j), F y := by
      rw [ENNReal.tsum_mul_left,
        lintegral_iUnion (fun j => Metric.isClosed_closedBall.measurableSet) hd]
    _ ≤ _ := vectorWeak_mul_mono_left (setLIntegral_le_lintegral _ _) _

/-- The enlarged balls have a small measure. -/
private lemma vectorWeak_enlarged_measure {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    (F : Space n → ℝ≥0∞) (α : ℝ≥0∞)
    (hlow : ∀ j, α * volume (Metric.closedBall (p j) (r j)) ≤
      ∫⁻ y in Metric.closedBall (p j) (r j), F y) :
    α * volume (⋃ j, Metric.closedBall (p j) (50 * r j)) ≤
      ENNReal.ofReal ((50 : ℝ) ^ n) * ∫⁻ x, F x := by
  calc
    _ ≤ α * ∑' j, volume (Metric.closedBall (p j) (50 * r j)) :=
      vectorWeak_mul_mono_left (measure_iUnion_le _) _
    _ = ∑' j, ENNReal.ofReal ((50 : ℝ) ^ n) *
        (α * volume (Metric.closedBall (p j) (r j))) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [vectorWeak_volume_closedBall_mul (p j) (by norm_num) (hr j).le, mul_left_comm]
    _ ≤ ∑' j, ENNReal.ofReal ((50 : ℝ) ^ n) *
        ∫⁻ y in Metric.closedBall (p j) (r j), F y :=
      ENNReal.tsum_le_tsum fun j => vectorWeak_mul_mono_left (hlow j) _
    _ = ENNReal.ofReal ((50 : ℝ) ^ n) *
        ∫⁻ y in ⋃ j, Metric.closedBall (p j) (r j), F y := by
      rw [ENNReal.tsum_mul_left,
        lintegral_iUnion (fun j => Metric.isClosed_closedBall.measurableSet) hd]
    _ ≤ _ := vectorWeak_mul_mono_left (setLIntegral_le_lintegral _ _) _

/-- Far from the stopping balls the bad input is controlled by the replacement input
over the fivefold ball. -/
private lemma vectorWeak_bad_integral_le {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j) (f : Space n → ℝ≥0∞) {x : Space n}
    (hx : x ∉ ⋃ j, Metric.closedBall (p j) (50 * r j)) (c : Space n) (ρ : ℝ)
    (hxc : x ∈ Metric.ball c ρ) :
    (∫⁻ y in Metric.ball c ρ,
      (⋃ j, Metric.closedBall (p j) (5 * r j)).indicator f y) ≤
        ∫⁻ y in Metric.ball c (5 * ρ), vectorWeakReplace p r f y := by
  have hU : MeasurableSet (⋃ j, Metric.closedBall (p j) (5 * r j)) :=
    MeasurableSet.iUnion fun j => Metric.isClosed_closedBall.measurableSet
  rw [setLIntegral_indicator hU, Set.iUnion_inter, vectorWeak_setLIntegral_replace]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  by_cases hmeet : (Metric.closedBall (p j) (5 * r j) ∩ Metric.ball c ρ).Nonempty
  · have hfar : 10 * (5 * r j) ≤ dist x (p j) := by
      by_contra hlt
      refine hx (mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr ?_⟩)
      linarith [not_le.mp hlt]
    have hsub : Metric.closedBall (p j) (5 * r j) ⊆ Metric.ball c (5 * ρ) :=
      vectorWeak_five_ball_contains (fun z hz => Metric.mem_closedBall.mp hz) hfar hxc hmeet
    have hsub' : Metric.closedBall (p j) (r j) ⊆ Metric.ball c (5 * ρ) :=
      (Metric.closedBall_subset_closedBall (by linarith [hr j])).trans hsub
    rw [Set.inter_eq_left.mpr hsub', ENNReal.div_mul_cancel
      (vectorWeak_closedBall_ne_zero _ (hr j)) measure_closedBall_lt_top.ne]
    exact lintegral_mono_set Set.inter_subset_left
  · rw [Set.not_nonempty_iff_eq_empty.mp hmeet, setLIntegral_empty]
    exact bot_le

/-- Minkowski: the magnitude of the replacement vector is at most the replacement of the
magnitude. -/
private lemma vectorWeak_replace_magnitude_le {n : ℕ} {κ : Type}
    (p : κ → Space n) (r : κ → ℝ)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    {ι : Type} {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (x : Space n) :
    (∑ i ∈ s, vectorWeakReplace p r (f i) x ^ q) ^ (1 / q) ≤
      vectorWeakReplace p r (fun y => (∑ i ∈ s, f i y ^ q) ^ (1 / q)) x := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  by_cases hx : ∃ j, x ∈ Metric.closedBall (p j) (r j)
  · obtain ⟨j, hj⟩ := hx
    simp only [vectorWeak_replace_of_mem p r hd _ hj, ENNReal.div_eq_inv_mul]
    have h := vectorWeak_magnitude_mul hqpos s
      (fun i (_ : Space n) => ∫⁻ y in Metric.closedBall (p j) (5 * r j), f i y)
      (volume (Metric.closedBall (p j) (r j)))⁻¹ x
    rw [h]
    exact vectorWeak_mul_mono_left (vectorWeak_lintegral_minkowski _ hq s f hf) _
  · push Not at hx
    simp only [vectorWeak_replace_of_notMem p r _ hx, ENNReal.zero_rpow_of_pos hqpos,
      Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqpos), le_refl]

/-- The replacement of `F` is at most `5^n α`. -/
private lemma vectorWeak_replace_le {n : ℕ} {κ : Type}
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    (F : Space n → ℝ≥0∞) (α : ℝ≥0∞)
    (hupp : ∀ j, (∫⁻ y in Metric.closedBall (p j) (5 * r j), F y) ≤
      α * volume (Metric.closedBall (p j) (5 * r j))) (x : Space n) :
    vectorWeakReplace p r F x ≤ ENNReal.ofReal ((5 : ℝ) ^ n) * α := by
  by_cases hx : ∃ j, x ∈ Metric.closedBall (p j) (r j)
  · obtain ⟨j, hj⟩ := hx
    rw [vectorWeak_replace_of_mem p r hd F hj]
    refine ENNReal.div_le_of_le_mul ((hupp j).trans (le_of_eq ?_))
    rw [vectorWeak_volume_closedBall_mul (p j) (by norm_num) (hr j).le]
    ring
  · push Not at hx
    rw [vectorWeak_replace_of_notMem p r F hx]
    exact bot_le

/-- Cancelling the power of the height in a superlevel estimate. -/
private lemma vectorWeak_cancel_power {q : ℝ} {α m C I : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤)
    (h : α ^ q * m ≤ C * (α ^ (q - 1) * I)) : m ≤ C * α⁻¹ * I := by
  have h0 : α ^ q ≠ 0 := fun h' => by
    rcases ENNReal.rpow_eq_zero_iff.mp h' with h' | h'
    · exact hα0 h'.1
    · exact hαtop h'.1
  have ht : α ^ q ≠ ⊤ := fun h' => by
    rcases ENNReal.rpow_eq_top_iff.mp h' with h' | h'
    · exact hα0 h'.1
    · exact hαtop h'.1
  refine (ENNReal.mul_le_mul_iff_right h0 ht).mp (h.trans (le_of_eq ?_))
  rw [ENNReal.rpow_sub _ _ hα0 hαtop, ENNReal.rpow_one, div_eq_mul_inv]
  ring

/-- The superlevel estimate for the replacement vector. -/
private lemma vectorWeak_replace_superlevel {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    {ι : Type} {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤)
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤)
    (hlow : ∀ j, α * volume (Metric.closedBall (p j) (r j)) ≤
      ∫⁻ y in Metric.closedBall (p j) (r j), (∑ i ∈ s, f i y ^ q) ^ (1 / q))
    (hupp : ∀ j, (∫⁻ y in Metric.closedBall (p j) (5 * r j),
      (∑ i ∈ s, f i y ^ q) ^ (1 / q)) ≤ α * volume (Metric.closedBall (p j) (5 * r j))) :
    volume {x | α <
        (∑ i ∈ s, ballMaximal volume (vectorWeakReplace p r (f i)) x ^ q) ^ (1 / q)} ≤
      ((2 : ℝ≥0∞) ^ q * ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
        (ENNReal.ofReal ((5 : ℝ) ^ n) ^ (q - 1) * ENNReal.ofReal ((5 : ℝ) ^ n))) * α⁻¹ *
          ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hg : ∀ i, Measurable (vectorWeakReplace p r (f i)) :=
    fun i => vectorWeak_measurable_replace p r (f i)
  have hmass : (∫⁻ x, (∑ i ∈ s, vectorWeakReplace p r (f i) x ^ q) ^ (1 / q)) ≤
      ENNReal.ofReal ((5 : ℝ) ^ n) * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
    refine (lintegral_mono (vectorWeak_replace_magnitude_le p r hd hq s f hf)).trans ?_
    rw [vectorWeak_lintegral_replace p r hr]
    exact vectorWeak_sum_five_masses p r hr hd _ α hlow hupp
  have hgfin : (∫⁻ x, (∑ i ∈ s, vectorWeakReplace p r (f i) x ^ q) ^ (1 / q)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmass
  have hcap : ∀ᵐ x ∂(volume : Measure (Space n)),
      (∑ i ∈ s, vectorWeakReplace p r (f i) x ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ((5 : ℝ) ^ n) * α :=
    Filter.Eventually.of_forall fun x =>
      (vectorWeak_replace_magnitude_le p r hd hq s f hf x).trans
        (vectorWeak_replace_le p r hr hd _ α hupp x)
  refine vectorWeak_cancel_power (q := q) hα0 hαtop ?_
  refine (vectorWeak_vector_power_superlevel hq s _ hg hgfin α).trans ?_
  rw [mul_assoc (_ * _) (_ * _) (_ * _)]
  refine vectorWeak_mul_mono_left ?_ _
  refine (vectorWeak_bounded_magnitude_moment hq.le s _ hg _ hcap).trans ?_
  refine (vectorWeak_mul_mono_left hmass _).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q - 1)]
  ring

/-- The constant of the stopping argument. -/
private noncomputable def vectorWeakConst (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ q * ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) +
    ENNReal.ofReal ((50 : ℝ) ^ n) +
      (2 : ℝ≥0∞) ^ q * ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) *
        (ENNReal.ofReal ((5 : ℝ) ^ n) ^ (q - 1) * ENNReal.ofReal ((5 : ℝ) ^ n))

private lemma vectorWeakConst_ne_top (n : ℕ) {q : ℝ} (hq : 1 < q) :
    vectorWeakConst n q ≠ ⊤ := by
  have h1 : (2 : ℝ≥0∞) ^ q * ENNReal.ofReal ((5 : ℝ) ^ n * q / (q - 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
      ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal ((5 : ℝ) ^ n) ^ (q - 1) * ENNReal.ofReal ((5 : ℝ) ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top h1 h2⟩

/-- The three terms of the stopping argument, for a given family of stopping balls. -/
private lemma vectorWeak_of_stopping {n : ℕ} {κ : Type} [Countable κ]
    (p : κ → Space n) (r : κ → ℝ) (hr : ∀ j, 0 < r j)
    (hd : Pairwise (Function.onFun Disjoint fun j => Metric.closedBall (p j) (r j)))
    {ι : Type} {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤)
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤)
    (hlow : ∀ j, α * volume (Metric.closedBall (p j) (r j)) ≤
      ∫⁻ y in Metric.closedBall (p j) (r j), (∑ i ∈ s, f i y ^ q) ^ (1 / q))
    (hupp : ∀ j, (∫⁻ y in Metric.closedBall (p j) (5 * r j),
      (∑ i ∈ s, f i y ^ q) ^ (1 / q)) ≤ α * volume (Metric.closedBall (p j) (5 * r j)))
    (hcap : ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ (⋃ j, Metric.closedBall (p j) (5 * r j)) →
        (∑ i ∈ s, f i x ^ q) ^ (1 / q) ≤ α) :
    volume {x | α + ENNReal.ofReal ((5 : ℝ) ^ n) * α <
        (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} ≤
      vectorWeakConst n q * α⁻¹ * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hE : MeasurableSet (⋃ j, Metric.closedBall (p j) (5 * r j)) :=
    MeasurableSet.iUnion fun j => Metric.isClosed_closedBall.measurableSet
  have hthree := vectorWeak_superlevel_split_off_set_le
    (vectorWeak_vector_split_le hq s f hf _ hE)
    (⋃ j, Metric.closedBall (p j) (50 * r j)) (ENNReal.ofReal ((5 : ℝ) ^ n))
    (fun x hx => vectorWeak_vector_le_of_five_integrals (lt_trans zero_lt_one hq) s
      (fun i => (⋃ j, Metric.closedBall (p j) (5 * r j)).indicator (f i))
      (fun i => vectorWeakReplace p r (f i)) x
      (fun i _ c ρ hxc => vectorWeak_bad_integral_le p r hr (f i) hx c ρ hxc)) α α
  have hgood := vectorWeak_cancel_power hα0 hαtop
    (vectorWeak_good_power_superlevel hq s f hf hfin _ hE α hcap α)
  have henl : volume (⋃ j, Metric.closedBall (p j) (50 * r j)) ≤
      ENNReal.ofReal ((50 : ℝ) ^ n) * α⁻¹ * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
    refine vectorWeak_cancel_power (q := 1) hα0 hαtop ?_
    rw [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul]
    exact vectorWeak_enlarged_measure p r hr hd _ α hlow
  have hbad := vectorWeak_replace_superlevel p r hr hd hq s f hf hfin hα0 hαtop hlow hupp
  refine hthree.trans ((add_le_add (add_le_add hgood henl) hbad).trans (le_of_eq ?_))
  rw [vectorWeakConst]
  ring

/-- The estimate at the height `(1 + 5^n) α`, with the stopping balls of the magnitude. -/
private lemma vectorWeak_scaled {n : ℕ} [NeZero n]
    {ι : Type} {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤)
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    volume {x | α + ENNReal.ofReal ((5 : ℝ) ^ n) * α <
        (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} ≤
      vectorWeakConst n q * α⁻¹ * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  obtain ⟨u, r, hu, hr, hd, hlow, hupp, hcap⟩ :=
    vectorWeak_stopping_balls (vectorWeak_measurable_magnitude (q := q) s f hf) hfin hα0
  have : Countable u := hu.to_subtype
  refine vectorWeak_of_stopping (κ := u) (fun c => (c : Space n)) (fun c => r c)
    (fun c => hr c c.2) ?_ hq s f hf hfin hα0 hαtop (fun c => hlow c c.2)
    (fun c => hupp c c.2) ?_
  · intro c d hcd
    exact hd c.2 d.2 (fun h => hcd (Subtype.ext h))
  · filter_upwards [hcap] with x hx hxu
    refine hx fun hmem => hxu ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hmem
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩

/-- The remaining analytic estimate: only finite, nonzero input mass needs
the stopping-cube argument. The constant must be independent of the family. -/
private theorem vectorWeak_finite_nonzero
    (n : ℕ) [NeZero n] {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (f : ι → Space n → ℝ≥0∞),
      (∀ i, Measurable (f i)) →
      (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ 0 →
      (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) ≠ ⊤ →
      ∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        volume {x | α < (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} ≤
          C * α⁻¹ * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  have hK0 : (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) ≠ 0 := by positivity
  have hKtop : (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hCtop : vectorWeakConst n q * (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) ≠ ⊤ :=
    ENNReal.mul_ne_top (vectorWeakConst_ne_top n hq) hKtop
  refine ⟨(vectorWeakConst n q * (1 + ENNReal.ofReal ((5 : ℝ) ^ n))).toNNReal, ?_⟩
  intro ι s f hf _ hfin α hα0 hαtop
  rw [ENNReal.coe_toNNReal hCtop]
  have h := vectorWeak_scaled hq s f hf hfin
    (α := α / (1 + ENNReal.ofReal ((5 : ℝ) ^ n)))
    (ENNReal.div_ne_zero.mpr ⟨hα0, hKtop⟩) (ENNReal.div_ne_top hαtop hK0)
  have hheight : α / (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) +
      ENNReal.ofReal ((5 : ℝ) ^ n) * (α / (1 + ENNReal.ofReal ((5 : ℝ) ^ n))) = α := by
    calc
      _ = (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) *
          (α / (1 + ENNReal.ofReal ((5 : ℝ) ^ n))) := by ring
      _ = α := ENNReal.mul_div_cancel hK0 hKtop
  have hinv : (α / (1 + ENNReal.ofReal ((5 : ℝ) ^ n)))⁻¹ =
      (1 + ENNReal.ofReal ((5 : ℝ) ^ n)) * α⁻¹ := by
    rw [ENNReal.inv_div (Or.inl hKtop) (Or.inl hK0), div_eq_mul_inv]
  rw [hheight, hinv] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- The weak type `(1, 1)` of Fefferman and Stein. -/
theorem vector_maximal_weak (n : ℕ) [NeZero n] {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        volume {x | α < (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} ≤
          C * α⁻¹ * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q) := by
  obtain ⟨C, hC⟩ := vectorWeak_finite_nonzero n hq
  refine ⟨C + 1, ?_⟩
  intro ι s f hf α hα0 hαtop
  by_cases hI0 : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) = 0
  · have hset :
        {x : Space n |
          α < (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)} = ∅ := by
      ext x
      change (α < (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (1 / q)) ↔ False
      rw [vectorWeak_vector_zero hq s f hI0 x]
      simp
    rw [hset, measure_empty]
    exact bot_le
  by_cases hItop : (∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (1 / q)) = ⊤
  · have hαinv : α⁻¹ ≠ 0 := by
      intro h
      apply hαtop
      simpa using congrArg (fun t : ℝ≥0∞ => t⁻¹) h
    have hfactor :
        ((C + 1 : ℝ≥0) : ℝ≥0∞) * α⁻¹ ≠ 0 := by
      apply mul_ne_zero
      · positivity
      · exact hαinv
    rw [hItop, ENNReal.mul_top hfactor]
    exact le_top
  have hCC : (C : ℝ≥0∞) ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast
      (show C ≤ C + 1 from le_add_of_nonneg_right bot_le)
  apply (hC ι s f hf hI0 hItop α hα0 hαtop).trans
  apply mul_le_mul_left
  apply mul_le_mul_left
  exact hCC

end ConeMultiplier
