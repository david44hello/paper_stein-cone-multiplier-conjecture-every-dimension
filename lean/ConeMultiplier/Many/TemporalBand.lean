/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.DyadicMax
public import ConeMultiplier.Many.MixedMax
public import ConeMultiplier.Many.BandPiece

/-!
# Dyadic differences of functions with temporal frequencies `~ 2^k`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The pieces `h_k` live at the temporal frequencies `|τ| ~ 2^k`. -/
def IsBand {ι : Type} (N : ℕ) (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)) : Prop :=
  ∀ k ∈ s, ∀ i τ, 𝓕 (h k i : ℝ → ℂ) τ ≠ 0 →
    (2 : ℝ) ^ (k - (N : ℤ)) ≤ |τ| ∧ |τ| ≤ (2 : ℝ) ^ (k + (N : ℤ))

private noncomputable def bandEnvelope {ι : Type}
    (h : ℤ → ι → 𝓢(ℝ, ℂ)) (k : ℤ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i, ‖h k i t‖ₑ

private lemma measurable_bandEnvelope {ι : Type} [Fintype ι]
    (h : ℤ → ι → 𝓢(ℝ, ℂ)) (k : ℤ) :
    Measurable (bandEnvelope h k) := by
  unfold bandEnvelope
  exact Measurable.iSup fun i => (h k i).continuous.enorm.measurable

/-- The square of the maximal-function envelope appearing in the pointwise estimate. -/
private noncomputable def bandMaximalSquare {ι : Type}
    (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)) (r : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ s, ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r)

private lemma measurable_bandMaximalSquare {ι : Type}
    (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)) (r : ℝ) :
    Measurable (bandMaximalSquare s h r) := by
  classical
  unfold bandMaximalSquare
  refine Finset.measurable_sum s fun k _ => ?_
  have hm :=
    measurable_ballMaximal volume (fun u => bandEnvelope h k u ^ r)
  fun_prop

private lemma band_exists_exponent {p : ℝ} (hp : 1 < p) :
    ∃ r : ℝ, 1 < r ∧ r < p ∧ r < 2 := by
  obtain ⟨r, hr, hr'⟩ :=
    exists_between (lt_min hp (by norm_num : (1 : ℝ) < 2))
  exact ⟨r, hr, lt_of_lt_of_le hr' (min_le_left _ _),
    lt_of_lt_of_le hr' (min_le_right _ _)⟩

/-- Fefferman--Stein, with the two exponents normalized for the band argument. -/
private lemma band_maximal_moment {p r : ℝ}
    (hr : 1 < r) (hrp : r < p) (hr2 : r < 2) :
    ∃ B : ℝ≥0, ∀ (ι : Type) [Fintype ι]
      (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)),
      ∫⁻ t, bandMaximalSquare s h r t ^ (p / 2) ≤
        B * ∫⁻ t, (∑ k ∈ s, bandEnvelope h k t ^ (2 : ℝ)) ^ (p / 2) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hpr : 1 < p / r :=
    (lt_div_iff₀ hr0).2 (by simpa only [one_mul] using hrp)
  have hqr : 1 < 2 / r :=
    (lt_div_iff₀ hr0).2 (by simpa only [one_mul] using hr2)
  obtain ⟨B, hB⟩ :=
    vector_maximal_real (p := p / r) (q := 2 / r) hpr hqr
  refine ⟨B, ?_⟩
  intro ι _ s h
  have hm : ∀ k : ℤ, Measurable (fun u => bandEnvelope h k u ^ r) := by
    intro k
    have hk := measurable_bandEnvelope h k
    fun_prop
  have hbound := hB ℤ s (fun k u => bandEnvelope h k u ^ r) hm
  have hpq : (p / r) / (2 / r) = p / 2 := by
    field_simp [hr0.ne']
  have hrq : r * (2 / r) = (2 : ℝ) := by
    field_simp [hr0.ne']
  simpa only [bandMaximalSquare, hpq, ← ENNReal.rpow_mul, hrq] using hbound

/-- Dyadic averages commute with finite sums of integrable real functions. -/
private lemma band_dyadicMean_finset_sum {α : Type*}
    (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a)) (m : ℤ) (t : ℝ) :
    dyadicMean m (fun u => ∑ a ∈ s, f a u) t =
      ∑ a ∈ s, dyadicMean m (f a) t := by
  classical
  unfold dyadicMean
  rw [integral_finsetSum s (fun a ha => (hf a ha).integrableOn),
    Finset.mul_sum]

/-- Consequently, dyadic differences commute with the same finite sums. -/
private lemma band_dyadicDifference_finset_sum {α : Type*}
    (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a)) (m : ℤ) (t : ℝ) :
    dyadicMean (m + 1) (fun u => ∑ a ∈ s, f a u) t -
        dyadicMean m (fun u => ∑ a ∈ s, f a u) t =
      ∑ a ∈ s, (dyadicMean (m + 1) (f a) t - dyadicMean m (f a) t) := by
  rw [band_dyadicMean_finset_sum s f hf (m + 1) t,
    band_dyadicMean_finset_sum s f hf m t, Finset.sum_sub_distrib]

/-- Weighted Cauchy--Schwarz in the form needed for the scale kernel. -/
private lemma band_weighted_sum_sq_le
    (s : Finset ℤ) (w v : ℤ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) :
    (∑ k ∈ s, w k * v k) ^ 2 ≤
      (∑ k ∈ s, w k) * ∑ k ∈ s, w k * v k ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun k hk => mul_nonneg (hw k hk) (sq_nonneg (v k))) ?_
  intro k _
  exact le_of_eq (by ring)

/-- A uniform row-sum bound supplies the constant in weighted Cauchy--Schwarz. -/
private lemma band_weighted_sum_sq_le_of_sum_le
    (s : Finset ℤ) (w v : ℤ → ℝ) {L : ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hL : ∑ k ∈ s, w k ≤ L) :
    (∑ k ∈ s, w k * v k) ^ 2 ≤
      L * ∑ k ∈ s, w k * v k ^ 2 := by
  calc
    (∑ k ∈ s, w k * v k) ^ 2 ≤
        (∑ k ∈ s, w k) * ∑ k ∈ s, w k * v k ^ 2 :=
      band_weighted_sum_sq_le s w v hw
    _ ≤ L * ∑ k ∈ s, w k * v k ^ 2 :=
      mul_le_mul_of_nonneg_right hL
        (Finset.sum_nonneg fun k hk =>
          mul_nonneg (hw k hk) (sq_nonneg (v k)))

/-- A column-summable nonnegative kernel acts boundedly on finite energy sums.
No finiteness assumption on the entries of `v` is needed. -/
private lemma band_tsum_weighted_finset_le
    (s : Finset ℤ) (w : ℤ → ℤ → ℝ≥0∞) (v : ℤ → ℝ≥0∞)
    {L : ℝ≥0∞} (hw : ∀ k, (∑' m : ℤ, w m k) ≤ L) :
    (∑' m : ℤ, ∑ k ∈ s, w m k * v k) ≤ L * ∑ k ∈ s, v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert k s hk ih =>
      calc
        (∑' m : ℤ, ∑ j ∈ insert k s, w m j * v j) =
            (∑' m : ℤ, w m k) * v k +
              ∑' m : ℤ, ∑ j ∈ s, w m j * v j := by
          simp only [Finset.sum_insert hk, ENNReal.tsum_add,
            ENNReal.tsum_mul_right]
        _ ≤ L * v k + L * ∑ j ∈ s, v j :=
          add_le_add
            (mul_le_mul_of_nonneg_right (hw k) (by positivity)) ih
        _ = L * ∑ j ∈ insert k s, v j := by
          rw [Finset.sum_insert hk, mul_add]

/-- The common energy of two families, with the supremum inside the scale sum. -/
private noncomputable def bandJointDyadicEnergy {ι : Type}
    (g₁ g₂ : ι → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ, ⨆ i, max
    (‖dyadicMean (m + 1) (g₁ i) t - dyadicMean m (g₁ i) t‖ₑ ^ 2)
    (‖dyadicMean (m + 1) (g₂ i) t - dyadicMean m (g₂ i) t‖ₑ ^ 2)

/-- The energy dominates the scale sum for each member of the first family. -/
private lemma bandJointDyadicEnergy_first {ι : Type}
    (g₁ g₂ : ι → ℝ → ℝ) (t : ℝ) (i : ι) :
    (∑' m : ℤ,
      ‖dyadicMean (m + 1) (g₁ i) t - dyadicMean m (g₁ i) t‖ₑ ^ 2) ≤
        bandJointDyadicEnergy g₁ g₂ t := by
  unfold bandJointDyadicEnergy
  exact ENNReal.tsum_le_tsum fun m =>
    le_iSup_of_le i (le_max_left _ _)

/-- The energy dominates the scale sum for each member of the second family. -/
private lemma bandJointDyadicEnergy_second {ι : Type}
    (g₁ g₂ : ι → ℝ → ℝ) (t : ℝ) (i : ι) :
    (∑' m : ℤ,
      ‖dyadicMean (m + 1) (g₂ i) t - dyadicMean m (g₂ i) t‖ₑ ^ 2) ≤
        bandJointDyadicEnergy g₁ g₂ t := by
  unfold bandJointDyadicEnergy
  exact ENNReal.tsum_le_tsum fun m =>
    le_iSup_of_le i (le_max_right _ _)

/-- A common bound on the energies controls every nonnegative moment of the maximum. -/
private lemma band_dyadicSquare_moment_le_of_energy {ι : Type}
    {p : ℝ} (hp : 0 ≤ p) (g : ι → ℝ → ℝ) (t : ℝ) (E : ℝ≥0∞)
    (hE : ∀ i,
      (∑' m : ℤ,
        ‖dyadicMean (m + 1) (g i) t - dyadicMean m (g i) t‖ₑ ^ 2) ≤ E) :
    (⨆ i, dyadicSquare (g i) t) ^ p ≤ E ^ (p / 2) := by
  have hsquare : (⨆ i, dyadicSquare (g i) t) ≤ E ^ (1 / 2 : ℝ) := by
    refine iSup_le fun i => ?_
    simpa only [dyadicSquare] using
      (ENNReal.rpow_le_rpow (hE i) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  calc
    (⨆ i, dyadicSquare (g i) t) ^ p ≤ (E ^ (1 / 2 : ℝ)) ^ p :=
      ENNReal.rpow_le_rpow hsquare hp
    _ = E ^ (p / 2) := by
      rw [← ENNReal.rpow_mul]
      congr 1
      ring

/-- Pair the two existing real dyadic means into a complex number. -/
private noncomputable def bandComplexDyadicMean
    (m : ℤ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ⟨dyadicMean m (fun u => (g u).re) t,
    dyadicMean m (fun u => (g u).im) t⟩

/-- The paired complex averages commute with finite integrable sums. -/
private lemma bandComplexDyadicMean_finset_sum
    (s : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hf : ∀ k ∈ s, Integrable (f k)) (m : ℤ) (t : ℝ) :
    bandComplexDyadicMean m (fun u => ∑ k ∈ s, f k u) t =
      ∑ k ∈ s, bandComplexDyadicMean m (f k) t := by
  have hRe (z : ℤ → ℂ) :
      (∑ k ∈ s, z k).re = ∑ k ∈ s, (z k).re :=
    map_sum Complex.reCLM z s
  have hIm (z : ℤ → ℂ) :
      (∑ k ∈ s, z k).im = ∑ k ∈ s, (z k).im :=
    map_sum Complex.imCLM z s
  apply Complex.ext
  · change dyadicMean m (fun u => (∑ k ∈ s, f k u).re) t =
        (∑ k ∈ s, bandComplexDyadicMean m (f k) t).re
    rw [show (fun u => (∑ k ∈ s, f k u).re) =
        (fun u => ∑ k ∈ s, (f k u).re) by
          funext u
          exact hRe (fun k => f k u),
      hRe]
    exact band_dyadicMean_finset_sum s (fun k u => (f k u).re)
      (fun k hk => Complex.reCLM.integrable_comp (hf k hk)) m t
  · change dyadicMean m (fun u => (∑ k ∈ s, f k u).im) t =
        (∑ k ∈ s, bandComplexDyadicMean m (f k) t).im
    rw [show (fun u => (∑ k ∈ s, f k u).im) =
        (fun u => ∑ k ∈ s, (f k u).im) by
          funext u
          exact hIm (fun k => f k u),
      hIm]
    exact band_dyadicMean_finset_sum s (fun k u => (f k u).im)
      (fun k hk => Complex.imCLM.integrable_comp (hf k hk)) m t

/-- Complex dyadic differences inherit the finite-sum identity. -/
private lemma bandComplexDyadicDifference_finset_sum
    (s : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hf : ∀ k ∈ s, Integrable (f k)) (m : ℤ) (t : ℝ) :
    bandComplexDyadicMean (m + 1) (fun u => ∑ k ∈ s, f k u) t -
        bandComplexDyadicMean m (fun u => ∑ k ∈ s, f k u) t =
      ∑ k ∈ s,
        (bandComplexDyadicMean (m + 1) (f k) t -
          bandComplexDyadicMean m (f k) t) := by
  rw [bandComplexDyadicMean_finset_sum s f hf (m + 1) t,
    bandComplexDyadicMean_finset_sum s f hf m t,
    Finset.sum_sub_distrib]

/-- Coercion of a finite nonnegative sum into the reals. -/
private lemma band_nnreal_sum_coe_real {α : Type*}
    (s : Finset α) (f : α → ℝ≥0) :
    ((∑ a ∈ s, f a : ℝ≥0) : ℝ) = ∑ a ∈ s, (f a : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, NNReal.coe_add, ih]

/-- Coercion of a finite nonnegative sum into the extended nonnegative reals. -/
private lemma band_nnreal_sum_coe_ennreal {α : Type*}
    (s : Finset α) (f : α → ℝ≥0) :
    ((∑ a ∈ s, f a : ℝ≥0) : ℝ≥0∞) = ∑ a ∈ s, (f a : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, ENNReal.coe_add, ih]

/-- Weighted Cauchy--Schwarz for a finite complex sum.
The quotients stay in `ℝ≥0`, so their coercions are always finite. -/
private lemma band_enorm_finset_sum_sq_le
    (s : Finset ℤ) (w : ℤ → ℝ≥0) (z : ℤ → ℂ) {L : ℝ≥0}
    (hw : ∀ k ∈ s, 0 < w k) (hL : ∑ k ∈ s, w k ≤ L) :
    ‖∑ k ∈ s, z k‖ₑ ^ 2 ≤
      (L : ℝ≥0∞) * ∑ k ∈ s, ((‖z k‖₊ ^ 2 / w k : ℝ≥0) : ℝ≥0∞) := by
  have hwR (k : ℤ) (hk : k ∈ s) : 0 < (w k : ℝ) := by
    exact_mod_cast hw k hk
  have hLR : ∑ k ∈ s, (w k : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hCS :=
    band_weighted_sum_sq_le_of_sum_le s
      (fun k => (w k : ℝ)) (fun k => ‖z k‖ / (w k : ℝ))
      (fun k hk => (hwR k hk).le) hLR
  have heq₁ :
      (∑ k ∈ s, (w k : ℝ) * (‖z k‖ / (w k : ℝ))) =
        ∑ k ∈ s, ‖z k‖ := by
    apply Finset.sum_congr rfl
    intro k hk
    field_simp [(hwR k hk).ne']
  have heq₂ :
      (∑ k ∈ s, (w k : ℝ) * (‖z k‖ / (w k : ℝ)) ^ 2) =
        ∑ k ∈ s, ‖z k‖ ^ 2 / (w k : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    field_simp [(hwR k hk).ne']
  rw [heq₁, heq₂] at hCS
  have hnorm : ‖∑ k ∈ s, z k‖ ≤ ∑ k ∈ s, ‖z k‖ :=
    norm_sum_le s z
  have hsquare : ‖∑ k ∈ s, z k‖ ^ 2 ≤ (∑ k ∈ s, ‖z k‖) ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self (norm_nonneg (∑ k ∈ s, z k)) hnorm
  have hreal :
      ‖∑ k ∈ s, z k‖ ^ 2 ≤
        (L : ℝ) * ∑ k ∈ s, ‖z k‖ ^ 2 / (w k : ℝ) :=
    hsquare.trans hCS
  have hsumR :
      ((∑ k ∈ s, ‖z k‖₊ ^ 2 / w k : ℝ≥0) : ℝ) =
        ∑ k ∈ s, ‖z k‖ ^ 2 / (w k : ℝ) := by
    rw [band_nnreal_sum_coe_real]
    apply Finset.sum_congr rfl
    intro k _
    simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnnorm]
  have hNN :
      ‖∑ k ∈ s, z k‖₊ ^ 2 ≤
        L * ∑ k ∈ s, ‖z k‖₊ ^ 2 / w k := by
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, hsumR] using hreal
  have hE :
      ((‖∑ k ∈ s, z k‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤
        ((L * ∑ k ∈ s, ‖z k‖₊ ^ 2 / w k : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr hNN
  have hsumE :
      ((∑ k ∈ s, ‖z k‖₊ ^ 2 / w k : ℝ≥0) : ℝ≥0∞) =
        ∑ k ∈ s, ((‖z k‖₊ ^ 2 / w k : ℝ≥0) : ℝ≥0∞) :=
    band_nnreal_sum_coe_ennreal s (fun k => ‖z k‖₊ ^ 2 / w k)
  change (↑‖∑ k ∈ s, z k‖₊ : ℝ≥0∞) ^ 2 ≤ _
  simpa only [ENNReal.coe_mul, hsumE, ENNReal.coe_pow] using hE

/-- Divide a one-piece squared bound by its positive finite weight.
The maximal-function value `V` is allowed to be infinite. -/
private lemma band_weighted_quotient_le
    {a w : ℝ≥0} {C V : ℝ≥0∞} (hw : w ≠ 0)
    (h : (a : ℝ≥0∞) ^ 2 ≤ C * (w : ℝ≥0∞) ^ 2 * V) :
    ((a ^ 2 / w : ℝ≥0) : ℝ≥0∞) ≤ C * (w : ℝ≥0∞) * V := by
  have hw0 : (w : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hw
  have hcancel : (w : ℝ≥0∞) * (w : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hw0 ENNReal.coe_ne_top
  have hmul :
      ((a ^ 2 / w : ℝ≥0) : ℝ≥0∞) * (w : ℝ≥0∞) =
        (a : ℝ≥0∞) ^ 2 := by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hw, ENNReal.coe_pow]
  calc
    ((a ^ 2 / w : ℝ≥0) : ℝ≥0∞) =
        (((a ^ 2 / w : ℝ≥0) : ℝ≥0∞) * (w : ℝ≥0∞)) *
          (w : ℝ≥0∞)⁻¹ := by
      rw [mul_assoc, hcancel, mul_one]
    _ = (a : ℝ≥0∞) ^ 2 * (w : ℝ≥0∞)⁻¹ := by
      rw [hmul]
    _ ≤ (C * (w : ℝ≥0∞) ^ 2 * V) * (w : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (C * (w : ℝ≥0∞) * V) *
        ((w : ℝ≥0∞) * (w : ℝ≥0∞)⁻¹) := by
      simp only [pow_two]
      ac_rfl
    _ = C * (w : ℝ≥0∞) * V := by
      rw [hcancel, mul_one]

/-- One complex estimate controls both coordinate estimates. -/
private lemma band_complex_coordinate_sq_le (z : ℂ) :
    max (‖z.re‖ₑ ^ 2) (‖z.im‖ₑ ^ 2) ≤ ‖z‖ₑ ^ 2 := by
  have hre : ‖z.re‖ₑ ≤ ‖z‖ₑ := by
    change (↑‖z.re‖₊ : ℝ≥0∞) ≤ ↑‖z‖₊
    apply ENNReal.coe_le_coe.mpr
    change ‖z.re‖ ≤ ‖z‖
    simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him : ‖z.im‖ₑ ≤ ‖z‖ₑ := by
    change (↑‖z.im‖₊ : ℝ≥0∞) ≤ ↑‖z‖₊
    apply ENNReal.coe_le_coe.mpr
    change ‖z.im‖ ≤ ‖z‖
    simpa only [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  refine max_le ?_ ?_
  · simpa only [pow_two] using mul_le_mul' hre hre
  · simpa only [pow_two] using mul_le_mul' him him

private theorem summable_weight {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun j : ℤ => x ^ j.natAbs := by
  have h1 : Summable fun n : ℕ => x ^ n := summable_geometric_of_lt_one hx0 hx1
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h1.congr fun n => ?_
    rw [Int.natAbs_natCast]
  · refine h1.congr fun n => ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]

private theorem hasSum_weight (q : ℝ≥0) (hq1 : (q : ℝ) < 1) :
    ∃ L : ℝ≥0, (∀ m : ℤ, HasSum (fun k : ℤ => q ^ (m - k).natAbs) L) ∧
      ∀ k : ℤ, HasSum (fun m : ℤ => q ^ (m - k).natAbs) L := by
  have hsum : Summable fun j : ℤ => q ^ j.natAbs := by
    refine NNReal.summable_coe.1 ((summable_weight q.coe_nonneg hq1).congr fun j => ?_)
    exact (NNReal.coe_pow q j.natAbs).symm
  obtain ⟨L, hL⟩ := hsum
  refine ⟨L, fun m => ?_, fun k => ?_⟩
  · have h : (fun k : ℤ => q ^ (m - k).natAbs) = (fun j : ℤ => q ^ j.natAbs) ∘ Equiv.subLeft m := rfl
    rw [h]
    exact (Equiv.subLeft m).hasSum_iff.2 hL
  · have h : (fun m : ℤ => q ^ (m - k).natAbs) = (fun j : ℤ => q ^ j.natAbs) ∘ Equiv.subRight k := rfl
    rw [h]
    exact (Equiv.subRight k).hasSum_iff.2 hL

/-- The weight is `q ^ |m - k|` with `q = 2^{1/r} / 2`. -/
private theorem exists_weight {r : ℝ} (hr : 1 < r) :
    ∃ q L : ℝ≥0, (q : ℝ) = (2 : ℝ) ^ (1 / r) / 2 ∧ (0 : ℝ) < q ∧ (1 : ℝ) / 2 ≤ q ∧
      (∀ m : ℤ, HasSum (fun k : ℤ => q ^ (m - k).natAbs) L) ∧
      ∀ k : ℤ, HasSum (fun m : ℤ => q ^ (m - k).natAbs) L := by
  have hr0 : 0 < r := by linarith
  have h1 : (1 : ℝ) ≤ 2 ^ (1 / r) := Real.one_le_rpow one_le_two (by positivity)
  have h2 : (2 : ℝ) ^ (1 / r) < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one hr0).2 hr)
    rwa [Real.rpow_one] at this
  have h3 : (0 : ℝ) ≤ 2 ^ (1 / r) / 2 := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ) = 2 ^ (1 / r) / 2 := ⟨_, Real.coe_toNNReal _ h3⟩
  obtain ⟨L, hrow, hcol⟩ := hasSum_weight q (by rw [hq]; linarith)
  exact ⟨q, L, hq, by rw [hq]; linarith, by rw [hq]; linarith, hrow, hcol⟩

/-- The mean as one complex integral over an interval of length `2^{-j}` that contains `t`. -/
private theorem complexMean_eq (g : 𝓢(ℝ, ℂ)) (j : ℤ) (t : ℝ) : ∃ α : ℝ, α ≤ t ∧ t ≤ α + (2 : ℝ) ^ (-j) ∧
    bandComplexDyadicMean j g t = ((2 : ℝ) ^ j : ℝ) * ∫ u in α..(α + (2 : ℝ) ^ (-j)), g u := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have he : ((⌊(2 : ℝ) ^ j * t⌋ : ℝ) + 1) / (2 : ℝ) ^ j = ⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j + 2 ^ (-j) := by
    rw [zpow_neg]
    field_simp
  have hle : (⌊(2 : ℝ) ^ j * t⌋ : ℝ) / (2 : ℝ) ^ j ≤ ⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j + 2 ^ (-j) := by
    have : (0 : ℝ) < 2 ^ (-j) := by positivity
    linarith
  refine ⟨⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h2, mul_comm t]
    exact Int.floor_le _
  · rw [← he, le_div_iff₀ h2, mul_comm t]
    exact (Int.lt_floor_add_one _).le
  · have hi : Integrable (g : ℝ → ℂ) := g.integrable
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc]
    have e1 := Complex.reCLM.integral_comp_comm
      (hi.integrableOn (s := Ico (⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j) (⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j + 2 ^ (-j))))
    have e2 := Complex.imCLM.integral_comp_comm
      (hi.integrableOn (s := Ico (⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j) (⌊(2 : ℝ) ^ j * t⌋ / (2 : ℝ) ^ j + 2 ^ (-j))))
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    unfold bandComplexDyadicMean dyadicMean
    rw [he, e1, e2]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
    · rw [Complex.im_ofReal_mul]

/--
One Schwartz function.
The positive weights encode off-diagonal decay; their row and column bounds
are the two Schur bounds used by the finite-sum and energy arguments.
-/
private theorem band_one_piece_dyadic_bound {r : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (N : ℕ) :
    ∃ C L : ℝ≥0, ∃ w : ℤ → ℤ → ℝ≥0,
      (∀ m k, 0 < w m k) ∧
      (∀ (m : ℤ) (s : Finset ℤ), ∑ k ∈ s, w m k ≤ L) ∧
      (∀ k, (∑' m : ℤ, (w m k : ℝ≥0∞)) ≤ (L : ℝ≥0∞)) ∧
      ∀ (k m : ℤ) (g : 𝓢(ℝ, ℂ)),
        (∀ τ, 𝓕 (g : ℝ → ℂ) τ ≠ 0 →
          (2 : ℝ) ^ (k - (N : ℤ)) ≤ |τ| ∧
            |τ| ≤ (2 : ℝ) ^ (k + (N : ℤ))) →
        ∀ t : ℝ,
          ‖bandComplexDyadicMean (m + 1) g t -
              bandComplexDyadicMean m g t‖ₑ ^ 2 ≤
            (C : ℝ≥0∞) * (w m k : ℝ≥0∞) ^ 2 *
              ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t ^ (2 / r) := by
  obtain ⟨C, hC⟩ := band_derivatives hr N
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 1 / r := by positivity
  have hr1' : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt hr0 hr2
  have hr1'' : 1 / r < 1 := (div_lt_one hr0).2 hr
  obtain ⟨q, L, hqR, hq0, hqhalf, hrow, hcol⟩ := exists_weight hr
  refine ⟨36 * C ^ 2, L, fun m k => q ^ (m - k).natAbs, fun m k => ?_, fun m s => ?_, fun k => ?_, ?_⟩
  · exact pow_pos (by exact_mod_cast hq0) _
  · exact ((hrow m).summable.sum_le_tsum s fun _ _ => by positivity).trans_eq (hrow m).tsum_eq
  · rw [← ENNReal.coe_tsum (hcol k).summable, (hcol k).tsum_eq]
  intro k m g hg t
  obtain ⟨g', G, hg', hG, hbd⟩ := hC k g hg
  set Mg := ballMaximal volume (fun u => ‖g u‖ₑ ^ r) t with hMg
  -- the maximal function is finite because `g` is bounded
  have hMt : Mg ≠ ⊤ := by
    obtain ⟨B, hB⟩ := g.decay 0 0
    have h1 : (fun u => ‖g u‖ₑ ^ r) ≤ fun _ => ENNReal.ofReal B ^ r := fun u => by
      refine ENNReal.rpow_le_rpow ?_ hr0.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using hB.2 u)
    refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.ofReal_ne_top (r := B)))
      ((ballMaximal_mono volume h1 t).trans (ballMaximal_const_le volume _ (fun u R hR =>
        ⟨(Metric.measure_ball_pos volume u hR).ne', measure_ball_lt_top.ne⟩) t))
  set b : ℝ := C * Mg.toReal ^ (1 / r) with hb
  have hb0 : 0 ≤ b := by positivity
  have hreal : ∀ (z : ℂ) (x : ℝ), 0 ≤ x → ‖z‖ₑ ≤ C * (ENNReal.ofReal x * Mg) ^ (1 / r) →
      ‖z‖ ≤ x ^ (1 / r) * b := fun z x hx h => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr1.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt))) h
    rw [toReal_enorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hx, ENNReal.coe_toReal, Real.mul_rpow hx ENNReal.toReal_nonneg] at h1
    rw [hb]
    linarith
  have hmean := fun j : ℤ => complexMean_eq g j t
  have hint : ∀ x y : ℝ, IntervalIntegrable (g : ℝ → ℂ) volume x y := fun x y =>
    g.continuous.intervalIntegrable x y
  -- short intervals: the function is nearly constant
  have hshort : ∀ j : ℤ, k ≤ j → ‖bandComplexDyadicMean j g t - g t‖ ≤ (2 : ℝ) ^ (k - j) * b := by
    intro j hj
    obtain ⟨α, h1, h2, h3⟩ := hmean j
    have hj0 : (0 : ℝ) < 2 ^ (-j) := by positivity
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have hlen : (2 : ℝ) ^ (-j) ≤ 2 ^ (-k) := zpow_le_zpow_right₀ one_le_two (by omega)
    have hdiff : ∀ u ∈ Icc α (α + (2 : ℝ) ^ (-j)), ‖g u - g t‖ ≤ (2 : ℝ) ^ k * b * 2 ^ (-j) := by
      intro u hu
      have h4 := (convex_Icc α (α + (2 : ℝ) ^ (-j))).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := (g : ℝ → ℂ)) (f' := fun x => (((2 : ℝ) ^ k : ℝ) : ℂ) * g' x) (C := (2 : ℝ) ^ k * b)
        (fun x _ => (hg' x).hasDerivWithinAt) (fun x hx => ?_) (x := t) (y := u) ⟨h1, h2⟩ hu
      · refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hu.1, hu.2]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
        refine mul_le_mul_of_nonneg_left ?_ hk0.le
        have h5 : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
        have h6 := hreal (g' x) _ (by positivity) (hbd (2 ^ (-k)) x t h5.ge (by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2])).1
        rwa [h5, Real.one_rpow, one_mul] at h6
    have h7 : bandComplexDyadicMean j g t - g t =
        ((2 : ℝ) ^ j : ℝ) * ∫ u in α..(α + (2 : ℝ) ^ (-j)), (g u - g t) := by
      rw [intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const, h3,
        intervalIntegral.integral_const, add_sub_cancel_left, mul_sub, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, Complex.ofReal_one,
        one_mul]
    rw [h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h8 := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := α + (2 : ℝ) ^ (-j))
      (f := fun u => g u - g t) (C := (2 : ℝ) ^ k * b * 2 ^ (-j)) fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        exact hdiff u ⟨hu.1.le, hu.2⟩
    rw [add_sub_cancel_left, abs_of_pos hj0] at h8
    calc (2 : ℝ) ^ j * ‖∫ u in α..(α + (2 : ℝ) ^ (-j)), (g u - g t)‖
        ≤ 2 ^ j * ((2 : ℝ) ^ k * b * 2 ^ (-j) * 2 ^ (-j)) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by
          rw [zpow_neg, zpow_sub₀ two_ne_zero]
          field_simp
  -- long intervals: the antiderivative at the two ends
  have hlong : ∀ j : ℤ, j ≤ k → ‖bandComplexDyadicMean j g t‖ ≤ 2 * (q : ℝ) ^ (k - j).natAbs * b := by
    intro j hj
    obtain ⟨α, h1, h2, h3⟩ := hmean j
    have hj0 : (0 : ℝ) < 2 ^ (-j) := by positivity
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have hkc : (((2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have h4 : ∫ u in α..(α + (2 : ℝ) ^ (-j)), (((2 : ℝ) ^ k : ℝ) : ℂ) * g u =
        G (α + (2 : ℝ) ^ (-j)) - G α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x) ((hint _ _).const_mul _)
    have hcL : 1 ≤ (2 : ℝ) ^ k * 2 ^ (-j) := by
      rw [← zpow_add₀ two_ne_zero]
      exact one_le_zpow₀ one_le_two (by omega)
    have h5 : ∀ a ∈ Icc α (α + (2 : ℝ) ^ (-j)), ‖G a‖ ≤ ((2 : ℝ) ^ k * 2 ^ (-j)) ^ (1 / r) * b := fun a ha =>
      hreal (G a) _ (by positivity) (hbd (2 ^ (-j)) a t hcL (by
        rw [abs_le]
        constructor <;> linarith [ha.1, ha.2])).2
    have h6 : bandComplexDyadicMean j g t =
        (((2 : ℝ) ^ j * ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (G (α + (2 : ℝ) ^ (-j)) - G α) := by
      rw [h3, ← h4, intervalIntegral.integral_const_mul, ← mul_assoc]
      congr 1
      push_cast
      push_cast at hkc
      field_simp
    rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h7 : ‖G (α + (2 : ℝ) ^ (-j)) - G α‖ ≤ 2 * (((2 : ℝ) ^ k * 2 ^ (-j)) ^ (1 / r) * b) := by
      refine (norm_sub_le _ _).trans ?_
      have := h5 (α + (2 : ℝ) ^ (-j)) ⟨by linarith, le_rfl⟩
      have := h5 α ⟨le_rfl, by linarith⟩
      linarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k - j = n := ⟨(k - j).toNat, by omega⟩
    have e1 : (2 : ℝ) ^ k * 2 ^ (-j) = 2 ^ n := by
      rw [← zpow_add₀ two_ne_zero, ← sub_eq_add_neg, hn, zpow_natCast]
    have e2 : (2 : ℝ) ^ j * ((2 : ℝ) ^ k)⁻¹ = (1 / 2) ^ n := by
      rw [← zpow_neg, ← zpow_add₀ two_ne_zero, show j + -k = -(n : ℤ) by omega, zpow_neg, zpow_natCast,
        one_div, inv_pow]
    have e3 : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (1 / r) = (q : ℝ) ^ n := by
      have e4 : ((2 : ℝ) ^ n) ^ (1 / r) = ((2 : ℝ) ^ (1 / r)) ^ n := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
      rw [e4, ← mul_pow, hqR]
      congr 1
      ring
    rw [e1] at h7
    rw [e2, hn, Int.natAbs_natCast]
    calc (1 / 2 : ℝ) ^ n * ‖G (α + (2 : ℝ) ^ (-j)) - G α‖
        ≤ (1 / 2) ^ n * (2 * (((2 : ℝ) ^ n) ^ (1 / r) * b)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 2 * ((1 / 2) ^ n * ((2 : ℝ) ^ n) ^ (1 / r)) * b := by ring
      _ = _ := by rw [e3]
  -- both cases
  have hmain : ‖bandComplexDyadicMean (m + 1) g t - bandComplexDyadicMean m g t‖ ≤
      6 * (q : ℝ) ^ (m - k).natAbs * b := by
    have hw0 : 0 ≤ (q : ℝ) ^ (m - k).natAbs * b := by positivity
    rcases le_or_gt k m with h | h
    · have h1 := hshort m h
      have h2 := hshort (m + 1) (by omega)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, m - k = n := ⟨(m - k).toNat, by omega⟩
      have e1 : (2 : ℝ) ^ (k - m) ≤ (q : ℝ) ^ n := by
        rw [show k - m = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) n
      have e2 : (2 : ℝ) ^ (k - (m + 1)) ≤ (q : ℝ) ^ n :=
        (zpow_le_zpow_right₀ one_le_two (by omega)).trans e1
      rw [hn, Int.natAbs_natCast] at hw0 ⊢
      calc _ = ‖(bandComplexDyadicMean (m + 1) g t - g t) - (bandComplexDyadicMean m g t - g t)‖ := by
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (k - (m + 1)) * b + (2 : ℝ) ^ (k - m) * b := (norm_sub_le _ _).trans (add_le_add h2 h1)
        _ ≤ (q : ℝ) ^ n * b + (q : ℝ) ^ n * b := by gcongr
        _ ≤ _ := by linarith
    · have h1 := hlong m h.le
      have h2 := hlong (m + 1) (by omega)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k - m = n + 1 := ⟨(k - m - 1).toNat, by omega⟩
      rw [show (k - m).natAbs = n + 1 by omega] at h1
      rw [show (k - (m + 1)).natAbs = n by omega] at h2
      rw [show (m - k).natAbs = n + 1 by omega] at hw0 ⊢
      have e1 : (q : ℝ) ^ n ≤ 2 * (q : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        nlinarith [pow_pos hq0 n]
      calc _ ≤ 2 * (q : ℝ) ^ n * b + 2 * (q : ℝ) ^ (n + 1) * b := (norm_sub_le _ _).trans (add_le_add h2 h1)
        _ ≤ 2 * (2 * (q : ℝ) ^ (n + 1)) * b + 2 * (q : ℝ) ^ (n + 1) * b := by gcongr
        _ = _ := by ring
  have hMr : Mg ^ (2 / r) = ENNReal.ofReal ((Mg.toReal ^ (1 / r)) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr1.le,
      ENNReal.ofReal_toReal hMt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  calc ‖bandComplexDyadicMean (m + 1) g t - bandComplexDyadicMean m g t‖ₑ ^ 2
      ≤ ENNReal.ofReal (6 * (q : ℝ) ^ (m - k).natAbs * b) ^ 2 := by
        rw [← ofReal_norm]
        gcongr
    _ = _ := by
        rw [hMr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hb]
        push_cast
        ring

/--
The complex-valued analytic estimate. Real and imaginary projections are
handled separately below, so the remaining analytic proof need only estimate
one complex dyadic difference.
-/
private theorem band_complex_dyadic_scale_bound {r : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (N : ℕ) :
    ∃ D L : ℝ≥0, ∃ w : ℤ → ℤ → ℝ≥0∞,
      (∀ k, (∑' m : ℤ, w m k) ≤ (L : ℝ≥0∞)) ∧
      ∀ (ι : Type) [Fintype ι]
        (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
        ∀ (t : ℝ) (m : ℤ),
          (⨆ i,
            ‖bandComplexDyadicMean (m + 1) (fun u => ∑ k ∈ s, h k i u) t -
              bandComplexDyadicMean m (fun u => ∑ k ∈ s, h k i u) t‖ₑ ^ 2) ≤
            (D : ℝ≥0∞) *
              ∑ k ∈ s, w m k *
                ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r) := by
  obtain ⟨C, L, w, hpos, hrow, hcol, hsingle⟩ :=
    band_one_piece_dyadic_bound hr hr2 N
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have h2r : 0 ≤ (2 : ℝ) / r := by positivity
  refine ⟨C * L, L, (fun m k => (w m k : ℝ≥0∞)), hcol, ?_⟩
  intro ι _ s h hh t m
  refine iSup_le fun i => ?_
  let z : ℤ → ℂ := fun k =>
    bandComplexDyadicMean (m + 1) (h k i) t -
      bandComplexDyadicMean m (h k i) t
  let V : ℤ → ℝ≥0∞ := fun k =>
    ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r)
  have hlinear :
      bandComplexDyadicMean (m + 1) (fun u => ∑ k ∈ s, h k i u) t -
          bandComplexDyadicMean m (fun u => ∑ k ∈ s, h k i u) t =
        ∑ k ∈ s, z k :=
    bandComplexDyadicDifference_finset_sum s
      (fun k u => h k i u) (fun k _ => (h k i).integrable) m t
  rw [hlinear]
  change ‖∑ k ∈ s, z k‖ₑ ^ 2 ≤
    ((C * L : ℝ≥0) : ℝ≥0∞) * ∑ k ∈ s, (w m k : ℝ≥0∞) * V k
  have hsmall (k : ℤ) (hk : k ∈ s) :
      ‖z k‖ₑ ^ 2 ≤ (C : ℝ≥0∞) * (w m k : ℝ≥0∞) ^ 2 * V k := by
    have hmono :
        (fun u : ℝ => ‖h k i u‖ₑ ^ r) ≤
          (fun u : ℝ => bandEnvelope h k u ^ r) := by
      intro u
      exact ENNReal.rpow_le_rpow
        (show ‖h k i u‖ₑ ≤ bandEnvelope h k u from
          le_iSup (fun j => ‖h k j u‖ₑ) i)
        hr0.le
    have hmax := ballMaximal_mono volume hmono t
    exact (hsingle k m (h k i) (hh k hk i) t).trans
      (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hmax h2r) (by positivity))
  calc
    ‖∑ k ∈ s, z k‖ₑ ^ 2 ≤
        (L : ℝ≥0∞) *
          ∑ k ∈ s, ((‖z k‖₊ ^ 2 / w m k : ℝ≥0) : ℝ≥0∞) :=
      band_enorm_finset_sum_sq_le s (w m) z
        (fun k _ => hpos m k) (hrow m s)
    _ ≤ (L : ℝ≥0∞) *
        ∑ k ∈ s, (C : ℝ≥0∞) * (w m k : ℝ≥0∞) * V k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k hk
      exact band_weighted_quotient_le (ne_of_gt (hpos m k)) (hsmall k hk)
    _ = ((C * L : ℝ≥0) : ℝ≥0∞) *
        ∑ k ∈ s, (w m k : ℝ≥0∞) * V k := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ENNReal.coe_mul]
      ac_rfl

/--
The single-scale analytic estimate. The kernel packages the off-diagonal
decay after finite weighted Cauchy--Schwarz. Its column bound is kept separate
from the constant in the pointwise inequality.
-/
private theorem band_dyadic_scale_bound {r : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (N : ℕ) :
    ∃ D L : ℝ≥0, ∃ w : ℤ → ℤ → ℝ≥0∞,
      (∀ k, (∑' m : ℤ, w m k) ≤ (L : ℝ≥0∞)) ∧
      ∀ (ι : Type) [Fintype ι]
        (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
        ∀ (t : ℝ) (m : ℤ),
          (⨆ i, max
            (‖dyadicMean (m + 1) (fun u => (∑ k ∈ s, h k i u).re) t -
                dyadicMean m (fun u => (∑ k ∈ s, h k i u).re) t‖ₑ ^ 2)
            (‖dyadicMean (m + 1) (fun u => (∑ k ∈ s, h k i u).im) t -
                dyadicMean m (fun u => (∑ k ∈ s, h k i u).im) t‖ₑ ^ 2)) ≤
            (D : ℝ≥0∞) *
              ∑ k ∈ s, w m k *
                ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r) := by
  obtain ⟨D, L, w, hw, hscale⟩ := band_complex_dyadic_scale_bound hr hr2 N
  refine ⟨D, L, w, hw, ?_⟩
  intro ι _ s h hh t m
  calc
    _ ≤ ⨆ i,
        ‖bandComplexDyadicMean (m + 1) (fun u => ∑ k ∈ s, h k i u) t -
          bandComplexDyadicMean m (fun u => ∑ k ∈ s, h k i u) t‖ₑ ^ 2 := by
      refine iSup_le fun i => ?_
      apply le_iSup_of_le i
      simpa only [bandComplexDyadicMean, Complex.sub_re, Complex.sub_im] using
        band_complex_coordinate_sq_le
          (bandComplexDyadicMean (m + 1) (fun u => ∑ k ∈ s, h k i u) t -
            bandComplexDyadicMean m (fun u => ∑ k ∈ s, h k i u) t)
    _ ≤ _ := hscale ι s h hh t m

/--
The remaining analytic estimate is independent of the moment exponent.
It suffices to bound the sum over scales of the maximal squared differences;
taking square roots, suprema, and moments is handled separately below.
-/
private theorem band_dyadic_energy_bound {r : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ (ι : Type) [Fintype ι]
      (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
      ∀ t : ℝ,
        bandJointDyadicEnergy
            (fun i u => (∑ k ∈ s, h k i u).re)
            (fun i u => (∑ k ∈ s, h k i u).im) t ≤
          D * bandMaximalSquare s h r t := by
  obtain ⟨D, L, w, hw, hscale⟩ := band_dyadic_scale_bound hr hr2 N
  refine ⟨D * L, ?_⟩
  intro ι _ s h hh t
  calc
    _ ≤ ∑' m : ℤ, (D : ℝ≥0∞) *
        ∑ k ∈ s, w m k *
          ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r) := by
      unfold bandJointDyadicEnergy
      exact ENNReal.tsum_le_tsum fun m => hscale ι s h hh t m
    _ = (D : ℝ≥0∞) *
        ∑' m : ℤ, ∑ k ∈ s, w m k *
          ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r) :=
      ENNReal.tsum_mul_left
    _ ≤ (D : ℝ≥0∞) * ((L : ℝ≥0∞) * bandMaximalSquare s h r t) := by
      unfold bandMaximalSquare
      exact mul_le_mul_of_nonneg_left
        (band_tsum_weighted_finset_le s w
          (fun k => ballMaximal volume (fun u => bandEnvelope h k u ^ r) t ^ (2 / r))
          hw)
        (by positivity)
    _ = ((D * L : ℝ≥0) : ℝ≥0∞) * bandMaximalSquare s h r t := by
      rw [ENNReal.coe_mul, mul_assoc]

/--
The pointwise moment estimate follows from the exponent-independent
dyadic-difference energy bound.
-/
private theorem dyadicSquare_band_pointwise_moment {p r : ℝ}
    (hp : 0 < p) (hr : 1 < r) (hr2 : r < 2) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ (ι : Type) [Fintype ι]
      (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
      ∀ t : ℝ,
        (⨆ i, dyadicSquare (fun u => (∑ k ∈ s, h k i u).re) t) ^ p ≤
            A * bandMaximalSquare s h r t ^ (p / 2) ∧
          (⨆ i, dyadicSquare (fun u => (∑ k ∈ s, h k i u).im) t) ^ p ≤
            A * bandMaximalSquare s h r t ^ (p / 2) := by
  obtain ⟨D, hD⟩ := band_dyadic_energy_bound hr hr2 N
  have hp2 : 0 ≤ p / 2 := by positivity
  refine ⟨D ^ (p / 2), ?_⟩
  intro ι _ s h hh t
  let gRe : ι → ℝ → ℝ := fun i u => (∑ k ∈ s, h k i u).re
  let gIm : ι → ℝ → ℝ := fun i u => (∑ k ∈ s, h k i u).im
  have henergy :
      bandJointDyadicEnergy gRe gIm t ≤
        (D : ℝ≥0∞) * bandMaximalSquare s h r t :=
    hD ι s h hh t
  have hpower :
      bandJointDyadicEnergy gRe gIm t ^ (p / 2) ≤
        ((D ^ (p / 2) : ℝ≥0) : ℝ≥0∞) *
          bandMaximalSquare s h r t ^ (p / 2) := by
    calc
      bandJointDyadicEnergy gRe gIm t ^ (p / 2) ≤
          ((D : ℝ≥0∞) * bandMaximalSquare s h r t) ^ (p / 2) :=
        ENNReal.rpow_le_rpow henergy hp2
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp2,
          ENNReal.coe_rpow_of_nonneg D hp2]
  constructor
  · exact
      (band_dyadicSquare_moment_le_of_energy hp.le gRe t
        (bandJointDyadicEnergy gRe gIm t)
        (fun i => bandJointDyadicEnergy_first gRe gIm t i)).trans hpower
  · exact
      (band_dyadicSquare_moment_le_of_energy hp.le gIm t
        (bandJointDyadicEnergy gRe gIm t)
        (fun i => bandJointDyadicEnergy_second gRe gIm t i)).trans hpower

private lemma band_integrate_domination
    {F G : ℝ → ℝ≥0∞} {A B : ℝ≥0} {J : ℝ≥0∞}
    (hG : Measurable G)
    (hFG : ∀ t, F t ≤ (A : ℝ≥0∞) * G t)
    (hB : ∫⁻ t, G t ≤ (B : ℝ≥0∞) * J) :
    ∫⁻ t, F t ≤ ((A * B : ℝ≥0) : ℝ≥0∞) * J := by
  calc
    ∫⁻ t, F t ≤ ∫⁻ t, (A : ℝ≥0∞) * G t :=
      lintegral_mono hFG
    _ = (A : ℝ≥0∞) * ∫⁻ t, G t :=
      lintegral_const_mul _ hG
    _ ≤ (A : ℝ≥0∞) * ((B : ℝ≥0∞) * J) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = ((A * B : ℝ≥0) : ℝ≥0∞) * J := by
      rw [ENNReal.coe_mul, mul_assoc]

/-- The dyadic square functions of sums of such pieces are dominated by the square function of the
maxima of the pieces. -/
theorem dyadicSquare_band {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (s : Finset ℤ) (h : ℤ → ι → 𝓢(ℝ, ℂ)), IsBand N s h →
      ∫⁻ t, (⨆ i, dyadicSquare (fun u => (∑ k ∈ s, h k i u).re) t) ^ p ≤
          ENNReal.ofReal C * ∫⁻ t, (∑ k ∈ s, (⨆ i, ‖h k i t‖ₑ) ^ (2 : ℝ)) ^ (p / 2) ∧
        ∫⁻ t, (⨆ i, dyadicSquare (fun u => (∑ k ∈ s, h k i u).im) t) ^ p ≤
          ENNReal.ofReal C * ∫⁻ t, (∑ k ∈ s, (⨆ i, ‖h k i t‖ₑ) ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨r, hr, hrp, hr2⟩ := band_exists_exponent hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨A, hA⟩ :=
    dyadicSquare_band_pointwise_moment (p := p) (r := r) hp0 hr hr2 N
  obtain ⟨B, hB⟩ :=
    band_maximal_moment (p := p) (r := r) hr hrp hr2
  refine ⟨((A * B : ℝ≥0) : ℝ), by positivity, ?_⟩
  intro ι _ s h hh
  have hG : Measurable (fun t => bandMaximalSquare s h r t ^ (p / 2)) := by
    have hm := measurable_bandMaximalSquare s h r
    fun_prop
  have hdom := hA ι s h hh
  have hmom := hB ι s h
  constructor
  · have hreal :=
      band_integrate_domination hG (fun t => (hdom t).1) hmom
    simpa only [ENNReal.ofReal_coe_nnreal, bandEnvelope] using hreal
  · have himag :=
      band_integrate_domination hG (fun t => (hdom t).2) hmom
    simpa only [ENNReal.ofReal_coe_nnreal, bandEnvelope] using himag

end ConeMultiplier
