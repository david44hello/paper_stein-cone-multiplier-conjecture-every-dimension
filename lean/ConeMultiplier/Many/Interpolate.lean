/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Defs

/-!
# Interpolation of Marcinkiewicz for functions with values in a normed space
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private lemma interpolation_exponent_identities {r p θ : ℝ}
    (hr : 0 < r) (hrp : r < p) (hp : p < 2)
    (h : 1 / p = (1 - θ) / r + θ / 2) :
    r * (2 - p) / (p * (2 - r)) = 1 - θ ∧
      2 * (p - r) / (p * (2 - r)) = θ := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hpne : p ≠ 0 := ne_of_gt (lt_trans hr hrp)
  have hden : p * (2 - r) ≠ 0 :=
    mul_ne_zero hpne (sub_ne_zero.mpr (ne_of_gt (lt_trans hrp hp)))
  have hrelation : 2 * r = 2 * p * (1 - θ) + p * r * θ := by
    field_simp [hrne, hpne] at h
    nlinarith only [h]
  constructor
  · apply (div_eq_iff hden).2
    nlinarith only [hrelation]
  · apply (div_eq_iff hden).2
    nlinarith only [hrelation]

section Truncation

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure X}

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma indicator_admissible {g : X → E} (hg : Measurable g)
    (hi : Integrable g μ) (hb : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B)
    {s : Set X} (hs : MeasurableSet s) :
    Measurable (s.indicator g) ∧
      Integrable (s.indicator g) μ ∧
        (∃ B : ℝ, ∀ x, ‖s.indicator g x‖ ≤ B) := by
  classical
  refine ⟨hg.indicator hs, hi.indicator hs, ?_⟩
  obtain ⟨B, hB⟩ := hb
  refine ⟨max B 0, ?_⟩
  intro x
  by_cases hx : x ∈ s
  · simpa [hx] using (le_trans (hB x) (le_max_left B 0))
  · simp [hx]

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma indicator_add_compl (s : Set X) (g : X → E) :
    (fun x => s.indicator g x + sᶜ.indicator g x) = g := by
  classical
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

omit [SecondCountableTopology E] in
private lemma measurable_norm_superlevel {g : X → E} (hg : Measurable g)
    (a : ℝ) :
    MeasurableSet {x | a < ‖g x‖} := by
  exact measurableSet_lt measurable_const hg.norm

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma lintegral_indicator_enorm_rpow {g : X → E} {q : ℝ}
    (hq : 0 < q) {s : Set X} (hs : MeasurableSet s) :
    (∫⁻ x, ‖s.indicator g x‖ₑ ^ q ∂μ) =
      ∫⁻ x in s, ‖g x‖ₑ ^ q ∂μ := by
  classical
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;>
    simp [hx, ENNReal.zero_rpow_of_pos hq]

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma subadditive_indicator_split
    (T : (X → E) → X → ℝ≥0∞)
    (hsub : ∀ g h : X → E, Measurable g → Measurable h →
      ∀ᵐ x ∂μ, T (fun y => g y + h y) x ≤ T g x + T h x)
    {g : X → E} (hg : Measurable g)
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, T g x ≤ T (s.indicator g) x + T (sᶜ.indicator g) x := by
  have hsplit :=
    hsub (s.indicator g) (sᶜ.indicator g)
      (hg.indicator hs) (hg.indicator hs.compl)
  simpa only [indicator_add_compl] using hsplit

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma subadditive_distribution_split
    (T : (X → E) → X → ℝ≥0∞)
    (hsub : ∀ g h : X → E, Measurable g → Measurable h →
      ∀ᵐ x ∂μ, T (fun y => g y + h y) x ≤ T g x + T h x)
    {g : X → E} (hg : Measurable g)
    {s : Set X} (hs : MeasurableSet s) (a : ℝ≥0∞) :
    μ {x | a + a < T g x} ≤
      μ {x | a < T (s.indicator g) x} +
        μ {x | a < T (sᶜ.indicator g) x} := by
  classical
  calc
    μ {x | a + a < T g x} ≤
        μ ({x | a < T (s.indicator g) x} ∪
          {x | a < T (sᶜ.indicator g) x}) := by
      apply measure_mono_ae
      filter_upwards [subadditive_indicator_split T hsub hg hs] with x hx
      intro hxt
      change a < T (s.indicator g) x ∨ a < T (sᶜ.indicator g) x
      by_contra hnone
      have h₀ : T (s.indicator g) x ≤ a :=
        le_of_not_gt (fun hlt => hnone (Or.inl hlt))
      have h₁ : T (sᶜ.indicator g) x ≤ a :=
        le_of_not_gt (fun hlt => hnone (Or.inr hlt))
      exact (not_lt_of_ge (hx.trans (add_le_add h₀ h₁))) hxt
    _ ≤ μ {x | a < T (s.indicator g) x} +
        μ {x | a < T (sᶜ.indicator g) x} :=
      measure_union_le _ _

end Truncation

section Distribution

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Chebyshev's inequality without division, first for a measurable function. -/
private lemma measurable_distribution_rpow_mul_le {f : X → ℝ≥0∞}
    (hf : Measurable f) (a : ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    a ^ q * μ {x | a < f x} ≤ ∫⁻ x, f x ^ q ∂μ := by
  classical
  have hs : MeasurableSet {x | a < f x} :=
    measurableSet_lt measurable_const hf
  calc
    a ^ q * μ {x | a < f x} =
        ∫⁻ x, ({x | a < f x}).indicator (fun _ => a ^ q) x ∂μ := by
      rw [lintegral_indicator hs]
      simp [lintegral_const]
    _ ≤ ∫⁻ x, f x ^ q ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : a < f x
      · simpa [hx] using
          (ENNReal.rpow_le_rpow (le_of_lt hx) (le_of_lt hq))
      · simp [hx]

/-- Chebyshev's inequality in a form that also permits infinite values. -/
private lemma aemeasurable_distribution_rpow_mul_le {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (a : ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    a ^ q * μ {x | a < f x} ≤ ∫⁻ x, f x ^ q ∂μ := by
  have hset : μ {x | a < f x} = μ {x | a < hf.mk f x} := by
    apply measure_congr
    filter_upwards [hf.ae_eq_mk] with x hx
    simp [hx]
  calc
    a ^ q * μ {x | a < f x} =
        a ^ q * μ {x | a < hf.mk f x} := by rw [hset]
    _ ≤ ∫⁻ x, hf.mk f x ^ q ∂μ :=
      measurable_distribution_rpow_mul_le hf.measurable_mk a hq
    _ = ∫⁻ x, f x ^ q ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf.ae_eq_mk] with x hx
      rw [hx]

end Distribution

/-- Removing a positive finite threshold power requires no finiteness
assumption on either side of the multiplied inequality. -/
private lemma distribution_le_inverse_rpow_mul {t q : ℝ}
    (ht : 0 < t) {m b : ℝ≥0∞}
    (h : (ENNReal.ofReal t) ^ q * m ≤ b) :
    m ≤ ENNReal.ofReal (t ^ (-q)) * b := by
  have hcancel :
      ENNReal.ofReal (t ^ (-q)) * (ENNReal.ofReal t) ^ q = 1 := by
    calc
      ENNReal.ofReal (t ^ (-q)) * (ENNReal.ofReal t) ^ q =
          ENNReal.ofReal (t ^ (-q) * t ^ q) := by
        rw [ENNReal.ofReal_rpow_of_pos ht,
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (-q))]
      _ = 1 := by
        rw [← Real.rpow_add ht]
        simp
  calc
    m = (ENNReal.ofReal (t ^ (-q)) * (ENNReal.ofReal t) ^ q) * m := by
      rw [hcancel, one_mul]
    _ = ENNReal.ofReal (t ^ (-q)) * ((ENNReal.ofReal t) ^ q * m) :=
      mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (t ^ (-q)) * b := by
      gcongr

section PowerIntegrals

open intervalIntegral

/-- The inner integral associated with the high-amplitude truncation. -/
private lemma interpolation_lintegral_power_Ioo {b q : ℝ}
    (hb : 0 ≤ b) (hq : -1 < q) :
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioo 0 b) :=
    (intervalIntegrable_rpow' hq (a := 0) (b := b)).1.mono_set
      Ioo_subset_Ioc_self
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
        ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t : ℝ in Ioo 0 b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
        integral_rpow (Or.inl hq)]
      simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]

/-- The inner integral associated with the low-amplitude truncation. -/
private lemma interpolation_lintegral_power_Ioi {b q : ℝ}
    (hb : 0 < b) (hq : q < -1) :
    (∫⁻ t : ℝ in Ioi b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (-(q + 1))) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioi b) :=
    integrableOn_Ioi_rpow_of_lt hq hb
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hb.trans ht).le _
  calc
    (∫⁻ t : ℝ in Ioi b, ENNReal.ofReal t ^ q) =
        ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ENNReal.ofReal_rpow_of_pos (hb.trans ht)
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = ENNReal.ofReal (b ^ (q + 1) / (-(q + 1))) := by
      rw [integral_Ioi_rpow_of_lt hq hb]
      simp only [div_neg, neg_div]

private lemma interpolation_lintegral_high {a r p : ℝ}
    (ha : 0 ≤ a) (hrp : r < p) :
    (∫⁻ t : ℝ in Ioo 0 a, ENNReal.ofReal t ^ (p - 1 - r)) =
      ENNReal.ofReal (a ^ (p - r) / (p - r)) := by
  simpa only [show p - 1 - r + 1 = p - r by ring] using
    (interpolation_lintegral_power_Ioo (b := a) (q := p - 1 - r)
      ha (by linarith))

private lemma interpolation_lintegral_low {a p : ℝ}
    (ha : 0 < a) (hp : p < 2) :
    (∫⁻ t : ℝ in Ioi a, ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (a ^ (p - 2) / (2 - p)) := by
  simpa only [show p - 3 + 1 = p - 2 by ring,
    show -(p - 2) = 2 - p by ring] using
    (interpolation_lintegral_power_Ioi (b := a) (q := p - 3)
      ha (by linarith))

/-- A single endpoint does not affect a nonnegative Lebesgue integral. -/
private lemma interpolation_lintegral_Ici_eq_Ioi (a : ℝ)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ in Ici a, f t) = ∫⁻ t : ℝ in Ioi a, f t := by
  classical
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    simp [ae_iff]
  rw [← lintegral_indicator measurableSet_Ici,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [hne] with t ht
  by_cases h : a < t
  · simp [h, h.le]
  · have hle : ¬ a ≤ t := by
      intro hat
      exact h (lt_of_le_of_ne hat (Ne.symm ht))
    simp [h, hle]

end PowerIntegrals

/-- The real coefficient produced by the high-amplitude inner integral. -/
private lemma interpolation_high_power_identity {u γ r p : ℝ}
    (hu : 0 ≤ u) (hγ : 0 < γ) (hr : 0 < r) (hrp : r < p) :
    u ^ r * ((u / γ) ^ (p - r) / (p - r)) =
      (γ ^ (r - p) / (p - r)) * u ^ p := by
  by_cases hu0 : u = 0
  · simp [hu0, Real.zero_rpow (ne_of_gt hr),
      Real.zero_rpow (ne_of_gt (lt_trans hr hrp))]
  have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hproduct :
      (u / γ) ^ (p - r) * γ ^ (p - r) = u ^ (p - r) := by
    rw [← Real.mul_rpow (div_nonneg hu hγ.le) hγ.le,
      div_mul_cancel₀ _ (ne_of_gt hγ)]
  have hcancel : γ ^ (r - p) * γ ^ (p - r) = 1 := by
    rw [← Real.rpow_add hγ, show r - p + (p - r) = 0 by ring,
      Real.rpow_zero]
  apply mul_right_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hγ (p - r)))
  calc
    u ^ r * ((u / γ) ^ (p - r) / (p - r)) * γ ^ (p - r) =
        (u ^ r * ((u / γ) ^ (p - r) * γ ^ (p - r))) / (p - r) := by
      ring
    _ = (u ^ r * u ^ (p - r)) / (p - r) := by rw [hproduct]
    _ = u ^ p / (p - r) := by
      rw [← Real.rpow_add hupos, show r + (p - r) = p by ring]
    _ = (γ ^ (r - p) / (p - r) * u ^ p) * γ ^ (p - r) := by
      calc
        u ^ p / (p - r) =
            (γ ^ (r - p) * γ ^ (p - r)) * u ^ p / (p - r) := by
          rw [hcancel, one_mul]
        _ = _ := by ring

/-- The same coefficient identity in the codomain of the nonnegative integral. -/
private lemma interpolation_high_coefficient {u γ r p : ℝ}
    (hu : 0 ≤ u) (hγ : 0 < γ) (hr : 0 < r) (hrp : r < p) :
    ENNReal.ofReal u ^ r *
        ENNReal.ofReal ((u / γ) ^ (p - r) / (p - r)) =
      ENNReal.ofReal (γ ^ (r - p) / (p - r)) *
        ENNReal.ofReal u ^ p := by
  rw [ENNReal.ofReal_rpow_of_nonneg hu hr.le,
    ENNReal.ofReal_rpow_of_nonneg hu (lt_trans hr hrp).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hu r),
    ← ENNReal.ofReal_mul
      (div_nonneg (Real.rpow_nonneg hγ.le (r - p)) (sub_pos.mpr hrp).le),
    interpolation_high_power_identity hu hγ hr hrp]

/-- The real coefficient produced by the low-amplitude inner integral. -/
private lemma interpolation_low_power_identity {u γ p : ℝ}
    (hu : 0 < u) (hγ : 0 < γ) :
    u ^ (2 : ℝ) * ((u / γ) ^ (p - 2) / (2 - p)) =
      (γ ^ (2 - p) / (2 - p)) * u ^ p := by
  have hproduct :
      (u / γ) ^ (p - 2) * γ ^ (p - 2) = u ^ (p - 2) := by
    rw [← Real.mul_rpow (div_nonneg hu.le hγ.le) hγ.le,
      div_mul_cancel₀ _ (ne_of_gt hγ)]
  have hcancel : γ ^ (2 - p) * γ ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hγ, show 2 - p + (p - 2) = 0 by ring,
      Real.rpow_zero]
  apply mul_right_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hγ (p - 2)))
  calc
    u ^ (2 : ℝ) * ((u / γ) ^ (p - 2) / (2 - p)) * γ ^ (p - 2) =
        (u ^ (2 : ℝ) * ((u / γ) ^ (p - 2) * γ ^ (p - 2))) / (2 - p) := by
      ring
    _ = (u ^ (2 : ℝ) * u ^ (p - 2)) / (2 - p) := by rw [hproduct]
    _ = u ^ p / (2 - p) := by
      rw [← Real.rpow_add hu, show (2 : ℝ) + (p - 2) = p by ring]
    _ = (γ ^ (2 - p) / (2 - p) * u ^ p) * γ ^ (p - 2) := by
      calc
        u ^ p / (2 - p) =
            (γ ^ (2 - p) * γ ^ (p - 2)) * u ^ p / (2 - p) := by
          rw [hcancel, one_mul]
        _ = _ := by ring

/-- The low-amplitude coefficient identity for nonnegative integrals. -/
private lemma interpolation_low_coefficient {u γ p : ℝ}
    (hu : 0 < u) (hγ : 0 < γ) (hppos : 0 < p) (hp : p < 2) :
    ENNReal.ofReal u ^ (2 : ℝ) *
        ENNReal.ofReal ((u / γ) ^ (p - 2) / (2 - p)) =
      ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) *
        ENNReal.ofReal u ^ p := by
  rw [ENNReal.ofReal_rpow_of_nonneg hu.le (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_rpow_of_nonneg hu.le hppos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le (2 : ℝ)),
    ← ENNReal.ofReal_mul
      (div_nonneg (Real.rpow_nonneg hγ.le (2 - p)) (sub_pos.mpr hp).le),
    interpolation_low_power_identity hu hγ]

/-- Tonelli evaluates the weighted high-amplitude truncated moment. -/
private lemma interpolation_lintegral_high_moment
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    {γ r p : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hrp : r < p) :
    (∫⁻ t : ℝ in Ioi 0,
      (∫⁻ x in {x | γ * t < f x}, ENNReal.ofReal (f x) ^ r ∂μ) *
        ENNReal.ofReal t ^ (p - 1 - r)) =
      ENNReal.ofReal (γ ^ (r - p) / (p - r)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  classical
  let K : X × ℝ → ℝ≥0∞ :=
    {z | γ * z.2 < f z.1}.indicator
      (fun z => ENNReal.ofReal (f z.1) ^ r *
        ENNReal.ofReal z.2 ^ (p - 1 - r))
  have hK : Measurable K :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const r).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 1 - r))).indicator
        (measurableSet_lt (measurable_const.mul measurable_snd)
          (hf.comp measurable_fst))
  have hleft (t : ℝ) :
      (∫⁻ x, K (x, t) ∂μ) =
        (∫⁻ x in {x | γ * t < f x}, ENNReal.ofReal (f x) ^ r ∂μ) *
          ENNReal.ofReal t ^ (p - 1 - r) := by
    change
      (∫⁻ x, {x | γ * t < f x}.indicator
        (fun x => ENNReal.ofReal (f x) ^ r *
          ENNReal.ofReal t ^ (p - 1 - r)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const r)]
  have hright (x : X) :
      (∫⁻ t : ℝ in Ioi 0, K (x, t)) =
        ENNReal.ofReal (γ ^ (r - p) / (p - r)) *
          ENNReal.ofReal (f x) ^ p := by
    have hset : {t : ℝ | γ * t < f x} = Iio (f x / γ) := by
      ext t
      simp only [mem_ofPred_eq, mem_Iio, lt_div_iff₀ hγ, mul_comm]
    change
      (∫⁻ t : ℝ in Ioi 0, {t : ℝ | γ * t < f x}.indicator
        (fun t => ENNReal.ofReal (f x) ^ r *
          ENNReal.ofReal t ^ (p - 1 - r)) t) = _
    rw [hset, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x / γ)), Ioi_inter_Iio]
    calc
      (∫⁻ t : ℝ in Ioo 0 (f x / γ),
          ENNReal.ofReal (f x) ^ r * ENNReal.ofReal t ^ (p - 1 - r)) =
          ENNReal.ofReal (f x) ^ r *
            (∫⁻ t : ℝ in Ioo 0 (f x / γ),
              ENNReal.ofReal t ^ (p - 1 - r)) :=
        lintegral_const_mul (ENNReal.ofReal (f x) ^ r)
          (show Measurable (fun t : ℝ => ENNReal.ofReal t ^ (p - 1 - r)) from
            measurable_id.ennreal_ofReal.pow_const (p - 1 - r))
      _ = _ := by
        rw [interpolation_lintegral_high (div_nonneg (hfn x) hγ.le) hrp]
        exact interpolation_high_coefficient (hfn x) hγ hr hrp
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x, K (x, t) ∂μ := by
      simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t : ℝ in Ioi 0, K (x, t)) ∂μ :=
      (lintegral_lintegral_swap
        (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => K (x, t)) hK.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

/-- Tonelli evaluates the weighted low-amplitude truncated moment. -/
private lemma interpolation_lintegral_low_moment
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    {γ p : ℝ} (hγ : 0 < γ) (hppos : 0 < p) (hp : p < 2) :
    (∫⁻ t : ℝ in Ioi 0,
      (∫⁻ x in {x | f x ≤ γ * t},
        ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
          ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  classical
  let K : X × ℝ → ℝ≥0∞ :=
    {z | f z.1 ≤ γ * z.2}.indicator
      (fun z => ENNReal.ofReal (f z.1) ^ (2 : ℝ) *
        ENNReal.ofReal z.2 ^ (p - 3))
  have hK : Measurable K :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const (2 : ℝ)).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 3))).indicator
        (measurableSet_le (hf.comp measurable_fst)
          (measurable_const.mul measurable_snd))
  have hleft (t : ℝ) :
      (∫⁻ x, K (x, t) ∂μ) =
        (∫⁻ x in {x | f x ≤ γ * t},
          ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
            ENNReal.ofReal t ^ (p - 3) := by
    change
      (∫⁻ x, {x | f x ≤ γ * t}.indicator
        (fun x => ENNReal.ofReal (f x) ^ (2 : ℝ) *
          ENNReal.ofReal t ^ (p - 3)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const (2 : ℝ))]
  have hright (x : X) :
      (∫⁻ t : ℝ in Ioi 0, K (x, t)) =
        ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) *
          ENNReal.ofReal (f x) ^ p := by
    by_cases hx : f x = 0
    · simp [K, Set.indicator, hx, ENNReal.zero_rpow_of_pos hppos]
    have hxpos : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx)
    have hapos : 0 < f x / γ := div_pos hxpos hγ
    have hset : {t : ℝ | f x ≤ γ * t} = Ici (f x / γ) := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hγ, mul_comm]
    have hinter : Ici (f x / γ) ∩ Ioi (0 : ℝ) = Ici (f x / γ) := by
      apply inter_eq_left.mpr
      intro t ht
      exact lt_of_lt_of_le hapos ht
    change
      (∫⁻ t : ℝ in Ioi 0, {t : ℝ | f x ≤ γ * t}.indicator
        (fun t => ENNReal.ofReal (f x) ^ (2 : ℝ) *
          ENNReal.ofReal t ^ (p - 3)) t) = _
    rw [hset, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hinter,
      interpolation_lintegral_Ici_eq_Ioi]
    calc
      (∫⁻ t : ℝ in Ioi (f x / γ),
          ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) =
          ENNReal.ofReal (f x) ^ (2 : ℝ) *
            (∫⁻ t : ℝ in Ioi (f x / γ), ENNReal.ofReal t ^ (p - 3)) :=
        lintegral_const_mul (ENNReal.ofReal (f x) ^ (2 : ℝ))
          (show Measurable (fun t : ℝ => ENNReal.ofReal t ^ (p - 3)) from
            measurable_id.ennreal_ofReal.pow_const (p - 3))
      _ = _ := by
        rw [interpolation_lintegral_low hapos hp]
        exact interpolation_low_coefficient hxpos hγ hppos hp
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x, K (x, t) ∂μ := by
      simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t : ℝ in Ioi 0, K (x, t)) ∂μ :=
      (lintegral_lintegral_swap
        (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => K (x, t)) hK.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

/-- The high-amplitude truncated moment is measurable in the threshold. -/
private lemma interpolation_measurable_high_moment
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (γ q : ℝ) :
    Measurable (fun t : ℝ =>
      ∫⁻ x in {x | γ * t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) := by
  classical
  let K : ℝ × X → ℝ≥0∞ :=
    {z | γ * z.1 < f z.2}.indicator
      (fun z => ENNReal.ofReal (f z.2) ^ q)
  have hK : Measurable K :=
    ((hf.comp measurable_snd).ennreal_ofReal.pow_const q).indicator
      (measurableSet_lt (measurable_const.mul measurable_fst)
        (hf.comp measurable_snd))
  have hm : Measurable (fun t : ℝ => ∫⁻ x, K (t, x) ∂μ) :=
    hK.lintegral_prod_right'
  have heq :
      (fun t : ℝ => ∫⁻ x, K (t, x) ∂μ) =
        (fun t : ℝ =>
          ∫⁻ x in {x | γ * t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) := by
    funext t
    change
      (∫⁻ x, {x | γ * t < f x}.indicator
        (fun x => ENNReal.ofReal (f x) ^ q) x ∂μ) = _
    exact lintegral_indicator (measurableSet_lt measurable_const hf) _
  rw [heq] at hm
  exact hm

/-- The low-amplitude truncated moment is measurable in the threshold. -/
private lemma interpolation_measurable_low_moment
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (γ q : ℝ) :
    Measurable (fun t : ℝ =>
      ∫⁻ x in {x | f x ≤ γ * t}, ENNReal.ofReal (f x) ^ q ∂μ) := by
  classical
  let K : ℝ × X → ℝ≥0∞ :=
    {z | f z.2 ≤ γ * z.1}.indicator
      (fun z => ENNReal.ofReal (f z.2) ^ q)
  have hK : Measurable K :=
    ((hf.comp measurable_snd).ennreal_ofReal.pow_const q).indicator
      (measurableSet_le (hf.comp measurable_snd)
        (measurable_const.mul measurable_fst))
  have hm : Measurable (fun t : ℝ => ∫⁻ x, K (t, x) ∂μ) :=
    hK.lintegral_prod_right'
  have heq :
      (fun t : ℝ => ∫⁻ x, K (t, x) ∂μ) =
        (fun t : ℝ =>
          ∫⁻ x in {x | f x ≤ γ * t}, ENNReal.ofReal (f x) ^ q ∂μ) := by
    funext t
    change
      (∫⁻ x, {x | f x ≤ γ * t}.indicator
        (fun x => ENNReal.ofReal (f x) ^ q) x ∂μ) = _
    exact lintegral_indicator (measurableSet_le hf measurable_const) _
  rw [heq] at hm
  exact hm

/-- The positive-power layer-cake weight has infinite integral on the half-line. -/
private lemma interpolation_lintegral_weight_top {p : ℝ} (hppos : 0 < p) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t ^ (p - 1)) = ⊤ := by
  classical
  let B : ℝ≥0∞ := ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t ^ (p - 1)
  change B = ⊤
  by_contra hB
  let b : ℝ := (p * (B.toReal + 1)) ^ (1 / p)
  have hv : 0 < p * (B.toReal + 1) := mul_pos hppos (by positivity)
  have hb : 0 < b := Real.rpow_pos_of_pos hv _
  have hrecip : (1 / p) * p = 1 := by
    field_simp [ne_of_gt hppos]
  have hbpow : b ^ p / p = B.toReal + 1 := by
    dsimp only [b]
    rw [← Real.rpow_mul hv.le, hrecip, Real.rpow_one]
    field_simp [ne_of_gt hppos]
  have hle : ENNReal.ofReal (B.toReal + 1) ≤ B := by
    rw [← hbpow]
    calc
      ENNReal.ofReal (b ^ p / p) =
          ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ (p - 1) := by
        simpa only [sub_add_cancel] using
          (interpolation_lintegral_power_Ioo
            (b := b) (q := p - 1) hb.le (by linarith)).symm
      _ ≤ B := by
        dsimp only [B]
        rw [← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Ioo 0 b
        · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
          simp [ht, ht0]
        · simp [ht]
  have hreal := ENNReal.toReal_mono hB hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- The doubled layer-cake formula for a single extended nonnegative value. -/
private lemma interpolation_layercake_doubled_scalar
    {p : ℝ} (hppos : 0 < p) (a : ℝ≥0∞) :
    a ^ p =
      ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ t : ℝ in Ioi 0,
          {t : ℝ | ENNReal.ofReal t + ENNReal.ofReal t < a}.indicator
            (fun t => ENNReal.ofReal t ^ (p - 1)) t := by
  classical
  by_cases ha : a = ⊤
  · subst a
    have hset :
        {t : ℝ | ENNReal.ofReal t + ENNReal.ofReal t < (⊤ : ℝ≥0∞)} =
          univ := by
      ext t
      simp
    rw [hset]
    simp only [Set.indicator_univ]
    rw [interpolation_lintegral_weight_top hppos]
    have hcoef : ENNReal.ofReal ((2 : ℝ) ^ p * p) ≠ 0 := by
      positivity
    simp [ENNReal.top_rpow_of_pos hppos, hcoef]
  let u : ℝ := a.toReal
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have ha' : ENNReal.ofReal u = a := ENNReal.ofReal_toReal ha
  have hinner :
      (∫⁻ t : ℝ in Ioi 0,
        {t : ℝ | ENNReal.ofReal t + ENNReal.ofReal t < a}.indicator
          (fun t => ENNReal.ofReal t ^ (p - 1)) t) =
        ENNReal.ofReal ((u / 2) ^ p / p) := by
    calc
      _ = ∫⁻ t : ℝ in Ioi 0,
          (Iio (u / 2)).indicator
            (fun t => ENNReal.ofReal t ^ (p - 1)) t := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hthreshold :
            ENNReal.ofReal t + ENNReal.ofReal t < a ↔ t < u / 2 := by
          rw [← ha', ← ENNReal.ofReal_add ht.le ht.le]
          have hreal :
              (ENNReal.ofReal (t + t)).toReal < (ENNReal.ofReal u).toReal ↔
                ENNReal.ofReal (t + t) < ENNReal.ofReal u :=
            ENNReal.toReal_lt_toReal (by simp) (by simp)
          rw [ENNReal.toReal_ofReal (add_nonneg ht.le ht.le),
            ENNReal.toReal_ofReal hu] at hreal
          rw [← hreal]
          constructor <;> intro h <;> linarith
        simp only [Set.indicator, mem_ofPred_eq, mem_Iio, hthreshold]
      _ = ∫⁻ t : ℝ in Ioo 0 (u / 2), ENNReal.ofReal t ^ (p - 1) := by
        rw [lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          inter_comm (Iio (u / 2)), Ioi_inter_Iio]
      _ = ENNReal.ofReal ((u / 2) ^ p / p) := by
        simpa only [sub_add_cancel] using
          (interpolation_lintegral_power_Ioo
            (b := u / 2) (q := p - 1)
            (div_nonneg hu (by norm_num)) (by linarith))
  have hcoefnonneg : 0 ≤ (2 : ℝ) ^ p * p :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hppos.le
  rw [hinner, ← ha', ENNReal.ofReal_rpow_of_nonneg hu hppos.le,
    ← ENNReal.ofReal_mul hcoefnonneg]
  congr 1
  rw [Real.div_rpow hu (by norm_num : (0 : ℝ) ≤ 2)]
  have htwo : (2 : ℝ) ^ p ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  field_simp [ne_of_gt hppos, htwo]

/-- Layer cake with the doubled threshold used in the subadditivity estimate.
This formulation includes functions that take the value `⊤`. -/
private lemma interpolation_layercake_doubled
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {F : X → ℝ≥0∞} (hF : AEMeasurable F μ) {p : ℝ} (hppos : 0 < p) :
    (∫⁻ x, F x ^ p ∂μ) =
      ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ t : ℝ in Ioi 0,
          μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x} *
            ENNReal.ofReal t ^ (p - 1) := by
  classical
  let f : X → ℝ≥0∞ := hF.mk F
  have hf : Measurable f := hF.measurable_mk
  let K : X × ℝ → ℝ≥0∞ :=
    {z | ENNReal.ofReal z.2 + ENNReal.ofReal z.2 < f z.1}.indicator
      (fun z => ENNReal.ofReal z.2 ^ (p - 1))
  have hK : Measurable K :=
    (measurable_snd.ennreal_ofReal.pow_const (p - 1)).indicator
      (measurableSet_lt
        (measurable_snd.ennreal_ofReal.add measurable_snd.ennreal_ofReal)
        (hf.comp measurable_fst))
  have hscalar (x : X) :
      f x ^ p =
        ENNReal.ofReal ((2 : ℝ) ^ p * p) *
          ∫⁻ t : ℝ in Ioi 0, K (x, t) :=
    interpolation_layercake_doubled_scalar hppos (f x)
  have hright (t : ℝ) :
      (∫⁻ x, K (x, t) ∂μ) =
        μ {x | ENNReal.ofReal t + ENNReal.ofReal t < f x} *
          ENNReal.ofReal t ^ (p - 1) := by
    change
      (∫⁻ x,
        {x | ENNReal.ofReal t + ENNReal.ofReal t < f x}.indicator
          (fun _ => ENNReal.ofReal t ^ (p - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf)]
    simp [lintegral_const, mul_comm]
  have hmeas :
      Measurable (fun x => ∫⁻ t : ℝ in Ioi 0, K (x, t)) :=
    hK.lintegral_prod_right'
  have hmeasure (t : ℝ) :
      μ {x | ENNReal.ofReal t + ENNReal.ofReal t < f x} =
        μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x} := by
    apply measure_congr
    filter_upwards [hF.ae_eq_mk] with x hx
    change
      (ENNReal.ofReal t + ENNReal.ofReal t < hF.mk F x) =
        (ENNReal.ofReal t + ENNReal.ofReal t < F x)
    rw [← hx]
  calc
    (∫⁻ x, F x ^ p ∂μ) = ∫⁻ x, f x ^ p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hF.ae_eq_mk] with x hx
      exact congrArg (fun z : ℝ≥0∞ => z ^ p) hx
    _ = ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        (∫⁻ t : ℝ in Ioi 0, K (x, t)) ∂μ := by
      simp_rw [hscalar]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ x, (∫⁻ t : ℝ in Ioi 0, K (x, t)) ∂μ :=
      lintegral_const_mul _ hmeas
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ t : ℝ in Ioi 0, ∫⁻ x, K (x, t) ∂μ := by
      rw [lintegral_lintegral_swap
        (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => K (x, t)) hK.aemeasurable]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ∫⁻ t : ℝ in Ioi 0,
          μ {x | ENNReal.ofReal t + ENNReal.ofReal t < f x} *
            ENNReal.ofReal t ^ (p - 1) := by
      simp_rw [hright]
    _ = _ := by
      simp_rw [hmeasure]

/-- The explicit constant supplied by the distribution-function argument. -/
private noncomputable def interpolationConstant (r p : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * (p / (p - r) + p / (2 - p)) ^ (1 / p))

/-- A product-of-powers choice of scale balances the two endpoint contributions. -/
private lemma interpolation_scale_balances {r p a b : ℝ}
    (hr : 0 < r) (hrp : r < p) (hp : p < 2)
    (ha : 0 < a) (hb : 0 < b) :
    let γ := a ^ (r / (2 - r)) * b ^ (-2 / (2 - r))
    let W := a ^ (r * (2 - p) / (p * (2 - r))) *
      b ^ (2 * (p - r) / (p * (2 - r)))
    a ^ r * γ ^ (r - p) = W ^ p ∧
      b ^ (2 : ℝ) * γ ^ (2 - p) = W ^ p := by
  have hpne : p ≠ 0 := ne_of_gt (lt_trans hr hrp)
  have h2rne : 2 - r ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hrp hp))
  let α : ℝ := r * (2 - p) / (p * (2 - r))
  let β : ℝ := 2 * (p - r) / (p * (2 - r))
  let γ : ℝ := a ^ (r / (2 - r)) * b ^ (-2 / (2 - r))
  let W : ℝ := a ^ α * b ^ β
  change a ^ r * γ ^ (r - p) = W ^ p ∧
    b ^ (2 : ℝ) * γ ^ (2 - p) = W ^ p
  have hγpow (s : ℝ) :
      γ ^ s = a ^ (r / (2 - r) * s) * b ^ (-2 / (2 - r) * s) := by
    dsimp only [γ]
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  have hWpow : W ^ p = a ^ (α * p) * b ^ (β * p) := by
    dsimp only [W]
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  have hα₀ : r + r / (2 - r) * (r - p) = α * p := by
    dsimp only [α]
    field_simp [hpne, h2rne]
    ring
  have hβ₀ : -2 / (2 - r) * (r - p) = β * p := by
    dsimp only [β]
    field_simp [hpne, h2rne]
    ring
  have hα₁ : r / (2 - r) * (2 - p) = α * p := by
    dsimp only [α]
    field_simp [hpne, h2rne]
  have hβ₁ : 2 + -2 / (2 - r) * (2 - p) = β * p := by
    dsimp only [β]
    field_simp [hpne, h2rne]
    ring
  constructor
  · rw [hγpow, ← mul_assoc, ← Real.rpow_add ha, hα₀, hβ₀, hWpow]
  · rw [hγpow, hWpow]
    calc
      b ^ (2 : ℝ) *
          (a ^ (r / (2 - r) * (2 - p)) *
            b ^ (-2 / (2 - r) * (2 - p))) =
          a ^ (r / (2 - r) * (2 - p)) *
            (b ^ (2 : ℝ) * b ^ (-2 / (2 - r) * (2 - p))) := by ring
      _ = a ^ (r / (2 - r) * (2 - p)) *
          b ^ (2 + -2 / (2 - r) * (2 - p)) := by
        rw [Real.rpow_add hb]
      _ = a ^ (α * p) * b ^ (β * p) := by
        rw [hα₁, hβ₁]

/-- The numerical optimization, including the explicit interpolation constant. -/
private lemma interpolation_optimized_real_coefficient {r p a b : ℝ}
    (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2)
    (ha : 0 < a) (hb : 0 < b) :
    let γ := a ^ (r / (2 - r)) * b ^ (-2 / (2 - r))
    (2 : ℝ) ^ p *
        (p / (p - r) * a ^ r * γ ^ (r - p) +
          p / (2 - p) * b ^ (2 : ℝ) * γ ^ (2 - p)) =
      (2 * (p / (p - r) + p / (2 - p)) ^ (1 / p) *
        a ^ (r * (2 - p) / (p * (2 - r))) *
        b ^ (2 * (p - r) / (p * (2 - r)))) ^ p := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hppos : 0 < p := lt_trans hrpos hrp
  have hpne : p ≠ 0 := ne_of_gt hppos
  let α : ℝ := r * (2 - p) / (p * (2 - r))
  let β : ℝ := 2 * (p - r) / (p * (2 - r))
  let γ : ℝ := a ^ (r / (2 - r)) * b ^ (-2 / (2 - r))
  let W : ℝ := a ^ α * b ^ β
  let D : ℝ := p / (p - r) + p / (2 - p)
  let C : ℝ := 2 * D ^ (1 / p)
  change (2 : ℝ) ^ p *
      (p / (p - r) * a ^ r * γ ^ (r - p) +
        p / (2 - p) * b ^ (2 : ℝ) * γ ^ (2 - p)) =
    (C * a ^ α * b ^ β) ^ p
  obtain ⟨h₀, h₁⟩ :
      a ^ r * γ ^ (r - p) = W ^ p ∧
        b ^ (2 : ℝ) * γ ^ (2 - p) = W ^ p :=
    interpolation_scale_balances hrpos hrp hp ha hb
  have hD : 0 < D :=
    add_pos (div_pos hppos (sub_pos.mpr hrp))
      (div_pos hppos (sub_pos.mpr hp))
  have hC : 0 < C :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hD _)
  have hW : 0 < W :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hrecip : (1 / p) * p = 1 := by
    field_simp [hpne]
  have hCpow : C ^ p = (2 : ℝ) ^ p * D := by
    dsimp only [C]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD.le _),
      ← Real.rpow_mul hD.le, hrecip, Real.rpow_one]
  calc
    (2 : ℝ) ^ p *
        (p / (p - r) * a ^ r * γ ^ (r - p) +
          p / (2 - p) * b ^ (2 : ℝ) * γ ^ (2 - p)) =
        (2 : ℝ) ^ p * (D * W ^ p) := by
      dsimp only [D]
      rw [mul_assoc (p / (p - r)) (a ^ r) (γ ^ (r - p)),
        mul_assoc (p / (2 - p)) (b ^ (2 : ℝ)) (γ ^ (2 - p)),
        h₀, h₁]
      ring
    _ = C ^ p * W ^ p := by
      rw [hCpow]
      ring
    _ = (C * W) ^ p := (Real.mul_rpow hC.le hW.le).symm
    _ = (C * a ^ α * b ^ β) ^ p := by
      congr 1
      dsimp only [W]
      ring

/-- The layer-cake and Tonelli estimate before choosing the truncation scale. -/
private theorem interpolation_integral_bound_at_scale {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2) :
    ∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E]
      (μ : Measure X) [SigmaFinite μ]
      (F : X → ℝ≥0∞) (g : X → E),
      AEMeasurable F μ → Measurable (fun x => ‖g x‖) →
      ∀ (A₀ A₁ : ℝ≥0), 0 < A₀ → 0 < A₁ →
      (∀ γ t : ℝ, 0 < γ → 0 < t →
        μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x} ≤
          ENNReal.ofReal (t ^ (-r)) *
            ((A₀ : ℝ≥0∞) ^ r *
              ∫⁻ x in {x | γ * t < ‖g x‖}, ‖g x‖ₑ ^ r ∂μ) +
          ENNReal.ofReal (t ^ (-(2 : ℝ))) *
            ((A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              ∫⁻ x in {x | ‖g x‖ ≤ γ * t}, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)) →
      ∀ γ : ℝ, 0 < γ →
        ∫⁻ x, F x ^ p ∂μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ p *
            (p / (p - r) * (A₀ : ℝ) ^ r * γ ^ (r - p) +
              p / (2 - p) * (A₁ : ℝ) ^ (2 : ℝ) * γ ^ (2 - p))) *
                ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  intro X E _ _ μ _ F g hF hg A₀ A₁ hA₀ hA₁ hdist γ hγ
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hppos : 0 < p := lt_trans hrpos hrp
  have hhigh :=
    interpolation_lintegral_high_moment μ hg
      (fun x => norm_nonneg (g x)) hγ hrpos hrp
  have hlow :=
    interpolation_lintegral_low_moment μ hg
      (fun x => norm_nonneg (g x)) hγ hppos hp
  have hnorm (x : X) : ENNReal.ofReal ‖g x‖ = ‖g x‖ₑ := by
    simp
  simp_rw [← hnorm] at hdist ⊢
  let H : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ x in {x | γ * t < ‖g x‖}, ENNReal.ofReal ‖g x‖ ^ r ∂μ
  let L : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ x in {x | ‖g x‖ ≤ γ * t}, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ) ∂μ
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ p ∂μ
  let D : ℝ → ℝ≥0∞ := fun t =>
    μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x}
  have hH : Measurable H :=
    interpolation_measurable_high_moment μ hg γ r
  have hL : Measurable L :=
    interpolation_measurable_low_moment μ hg γ (2 : ℝ)
  have hHweight : Measurable (fun t : ℝ =>
      H t * ENNReal.ofReal t ^ (p - 1 - r)) :=
    hH.mul (measurable_id.ennreal_ofReal.pow_const (p - 1 - r))
  have hLweight : Measurable (fun t : ℝ =>
      L t * ENNReal.ofReal t ^ (p - 3)) :=
    hL.mul (measurable_id.ennreal_ofReal.pow_const (p - 3))
  have hhigh' :
      (∫⁻ t : ℝ in Ioi 0, H t * ENNReal.ofReal t ^ (p - 1 - r)) =
        ENNReal.ofReal (γ ^ (r - p) / (p - r)) * M :=
    hhigh
  have hlow' :
      (∫⁻ t : ℝ in Ioi 0, L t * ENNReal.ofReal t ^ (p - 3)) =
        ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) * M :=
    hlow
  have hweighted :
      (∫⁻ t : ℝ in Ioi 0, D t * ENNReal.ofReal t ^ (p - 1)) ≤
        (A₀ : ℝ≥0∞) ^ r *
            (ENNReal.ofReal (γ ^ (r - p) / (p - r)) * M) +
          (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
            (ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) * M) := by
    calc
      _ ≤ ∫⁻ t : ℝ in Ioi 0,
          (A₀ : ℝ≥0∞) ^ r *
              (H t * ENNReal.ofReal t ^ (p - 1 - r)) +
            (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              (L t * ENNReal.ofReal t ^ (p - 3)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := ht
        have hpow (q : ℝ) :
            ENNReal.ofReal (t ^ (-q)) * ENNReal.ofReal t ^ (p - 1) =
              ENNReal.ofReal t ^ (p - 1 - q) := by
          simp only [ENNReal.ofReal_rpow_of_pos htpos]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le (-q)),
            ← Real.rpow_add htpos,
            show -q + (p - 1) = p - 1 - q by ring]
        have hpow₂ :
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                ENNReal.ofReal t ^ (p - 1) =
              ENNReal.ofReal t ^ (p - 3) := by
          simpa only [show p - 1 - (2 : ℝ) = p - 3 by ring] using hpow 2
        calc
          D t * ENNReal.ofReal t ^ (p - 1) ≤
              (ENNReal.ofReal (t ^ (-r)) *
                  ((A₀ : ℝ≥0∞) ^ r * H t) +
                ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                  ((A₁ : ℝ≥0∞) ^ (2 : ℝ) * L t)) *
                ENNReal.ofReal t ^ (p - 1) := by
            have h := hdist γ t hγ htpos
            gcongr
          _ =
              (A₀ : ℝ≥0∞) ^ r *
                  (H t *
                    (ENNReal.ofReal (t ^ (-r)) *
                      ENNReal.ofReal t ^ (p - 1))) +
                (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
                  (L t *
                    (ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                      ENNReal.ofReal t ^ (p - 1))) := by
            ring
          _ = _ := by
            rw [hpow r, hpow₂]
      _ =
          (A₀ : ℝ≥0∞) ^ r *
              (∫⁻ t : ℝ in Ioi 0, H t * ENNReal.ofReal t ^ (p - 1 - r)) +
            (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              (∫⁻ t : ℝ in Ioi 0, L t * ENNReal.ofReal t ^ (p - 3)) := by
        rw [lintegral_add_left (hHweight.const_mul ((A₀ : ℝ≥0∞) ^ r)),
          lintegral_const_mul _ hHweight,
          lintegral_const_mul _ hLweight]
      _ = _ := by
        rw [hhigh', hlow']
  have ha : 0 < (A₀ : ℝ) := by exact_mod_cast hA₀
  have hb : 0 < (A₁ : ℝ) := by exact_mod_cast hA₁
  have hcoe₀ :
      (A₀ : ℝ≥0∞) ^ r = ENNReal.ofReal ((A₀ : ℝ) ^ r) := by
    calc
      (A₀ : ℝ≥0∞) ^ r = ENNReal.ofReal (A₀ : ℝ) ^ r := by simp
      _ = _ := ENNReal.ofReal_rpow_of_pos ha
  have hcoe₁ :
      (A₁ : ℝ≥0∞) ^ (2 : ℝ) =
        ENNReal.ofReal ((A₁ : ℝ) ^ (2 : ℝ)) := by
    calc
      (A₁ : ℝ≥0∞) ^ (2 : ℝ) =
          ENNReal.ofReal (A₁ : ℝ) ^ (2 : ℝ) := by simp
      _ = _ := ENNReal.ofReal_rpow_of_pos hb
  have hR₀ : 0 ≤ (A₀ : ℝ) ^ r := Real.rpow_nonneg ha.le r
  have hR₁ : 0 ≤ (A₁ : ℝ) ^ (2 : ℝ) := Real.rpow_nonneg hb.le 2
  have hc₀ : 0 ≤ γ ^ (r - p) / (p - r) :=
    div_nonneg (Real.rpow_nonneg hγ.le _) (sub_pos.mpr hrp).le
  have hc₁ : 0 ≤ γ ^ (2 - p) / (2 - p) :=
    div_nonneg (Real.rpow_nonneg hγ.le _) (sub_pos.mpr hp).le
  have hKnonneg : 0 ≤ (2 : ℝ) ^ p * p :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hppos.le
  have hcoefficient :
      ENNReal.ofReal ((2 : ℝ) ^ p * p) *
          ((A₀ : ℝ≥0∞) ^ r *
              ENNReal.ofReal (γ ^ (r - p) / (p - r)) +
            (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              ENNReal.ofReal (γ ^ (2 - p) / (2 - p))) =
        ENNReal.ofReal ((2 : ℝ) ^ p *
          (p / (p - r) * (A₀ : ℝ) ^ r * γ ^ (r - p) +
            p / (2 - p) * (A₁ : ℝ) ^ (2 : ℝ) * γ ^ (2 - p))) := by
    rw [hcoe₀, hcoe₁,
      ← ENNReal.ofReal_mul hR₀,
      ← ENNReal.ofReal_mul hR₁,
      ← ENNReal.ofReal_add (mul_nonneg hR₀ hc₀) (mul_nonneg hR₁ hc₁),
      ← ENNReal.ofReal_mul hKnonneg]
    congr 1
    ring
  calc
    (∫⁻ x, F x ^ p ∂μ) =
        ENNReal.ofReal ((2 : ℝ) ^ p * p) *
          ∫⁻ t : ℝ in Ioi 0, D t * ENNReal.ofReal t ^ (p - 1) :=
      interpolation_layercake_doubled μ hF hppos
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ((A₀ : ℝ≥0∞) ^ r *
            (ENNReal.ofReal (γ ^ (r - p) / (p - r)) * M) +
          (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
            (ENNReal.ofReal (γ ^ (2 - p) / (2 - p)) * M)) := by
      gcongr
    _ =
        (ENNReal.ofReal ((2 : ℝ) ^ p * p) *
          ((A₀ : ℝ≥0∞) ^ r *
              ENNReal.ofReal (γ ^ (r - p) / (p - r)) +
            (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              ENNReal.ofReal (γ ^ (2 - p) / (2 - p)))) * M := by
      ring
    _ = _ := by
      rw [hcoefficient]

/-- The scalar interpolation step after the positive threshold powers
have been removed from Chebyshev's inequalities. -/
private theorem interpolate_from_direct_distribution_bound {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2) :
    ∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E]
      (μ : Measure X) [SigmaFinite μ]
      (F : X → ℝ≥0∞) (g : X → E),
      AEMeasurable F μ → Measurable (fun x => ‖g x‖) →
      ∀ (A₀ A₁ : ℝ≥0), 0 < A₀ → 0 < A₁ →
      (∀ γ t : ℝ, 0 < γ → 0 < t →
        μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x} ≤
          ENNReal.ofReal (t ^ (-r)) *
            ((A₀ : ℝ≥0∞) ^ r *
              ∫⁻ x in {x | γ * t < ‖g x‖}, ‖g x‖ₑ ^ r ∂μ) +
          ENNReal.ofReal (t ^ (-(2 : ℝ))) *
            ((A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              ∫⁻ x in {x | ‖g x‖ ≤ γ * t}, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)) →
      ∫⁻ x, F x ^ p ∂μ ≤
        ((interpolationConstant r p : ℝ≥0∞) *
          (A₀ : ℝ≥0∞) ^ (r * (2 - p) / (p * (2 - r))) *
          (A₁ : ℝ≥0∞) ^ (2 * (p - r) / (p * (2 - r)))) ^ p *
            ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  intro X E _ _ μ _ F g hF hg A₀ A₁ hA₀ hA₁ hdist
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hppos : 0 < p := lt_trans hrpos hrp
  have ha : 0 < (A₀ : ℝ) := by exact_mod_cast hA₀
  have hb : 0 < (A₁ : ℝ) := by exact_mod_cast hA₁
  let α : ℝ := r * (2 - p) / (p * (2 - r))
  let β : ℝ := 2 * (p - r) / (p * (2 - r))
  let D : ℝ := p / (p - r) + p / (2 - p)
  let γ : ℝ := (A₀ : ℝ) ^ (r / (2 - r)) *
    (A₁ : ℝ) ^ (-2 / (2 - r))
  have hγ : 0 < γ :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hD : 0 < D :=
    add_pos (div_pos hppos (sub_pos.mpr hrp))
      (div_pos hppos (sub_pos.mpr hp))
  have hCpos : 0 < 2 * D ^ (1 / p) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hD _)
  have hrealpos :
      0 < 2 * D ^ (1 / p) * (A₀ : ℝ) ^ α * (A₁ : ℝ) ^ β :=
    mul_pos (mul_pos hCpos (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos hb _)
  have hopt :
      (2 : ℝ) ^ p *
          (p / (p - r) * (A₀ : ℝ) ^ r * γ ^ (r - p) +
            p / (2 - p) * (A₁ : ℝ) ^ (2 : ℝ) * γ ^ (2 - p)) =
        (2 * D ^ (1 / p) * (A₀ : ℝ) ^ α * (A₁ : ℝ) ^ β) ^ p :=
    interpolation_optimized_real_coefficient hr hrp hp ha hb
  have hcoe₀ : ENNReal.ofReal (A₀ : ℝ) = (A₀ : ℝ≥0∞) := by simp
  have hcoe₁ : ENNReal.ofReal (A₁ : ℝ) = (A₁ : ℝ≥0∞) := by simp
  have hcoef :
      ((interpolationConstant r p : ℝ≥0∞) *
          (A₀ : ℝ≥0∞) ^ α * (A₁ : ℝ≥0∞) ^ β) ^ p =
        ENNReal.ofReal
          ((2 * D ^ (1 / p) * (A₀ : ℝ) ^ α * (A₁ : ℝ) ^ β) ^ p) := by
    change
      (ENNReal.ofReal (2 * D ^ (1 / p)) *
          (A₀ : ℝ≥0∞) ^ α * (A₁ : ℝ≥0∞) ^ β) ^ p = _
    rw [← hcoe₀, ← hcoe₁,
      ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb,
      ← ENNReal.ofReal_mul hCpos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hCpos.le (Real.rpow_nonneg ha.le α)),
      ENNReal.ofReal_rpow_of_pos hrealpos]
  calc
    ∫⁻ x, F x ^ p ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ p *
          (p / (p - r) * (A₀ : ℝ) ^ r * γ ^ (r - p) +
            p / (2 - p) * (A₁ : ℝ) ^ (2 : ℝ) * γ ^ (2 - p))) *
              ∫⁻ x, ‖g x‖ₑ ^ p ∂μ :=
      interpolation_integral_bound_at_scale hr hrp hp
        X E μ F g hF hg A₀ A₁ hA₀ hA₁ hdist γ hγ
    _ = ((interpolationConstant r p : ℝ≥0∞) *
          (A₀ : ℝ≥0∞) ^ α * (A₁ : ℝ≥0∞) ^ β) ^ p *
            ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
      rw [hopt, ← hcoef]

/-- The remaining scalar distribution-function argument.

The witnesses `m₀` and `m₁` are the distribution functions of the two truncations.
Keeping Chebyshev's inequalities in multiplied form avoids division by an
extended nonnegative real until the positive threshold has been fixed. -/
private theorem interpolate_from_distribution_bounds {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2) :
    ∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E]
      (μ : Measure X) [SigmaFinite μ]
      (F : X → ℝ≥0∞) (g : X → E),
      AEMeasurable F μ → Measurable (fun x => ‖g x‖) →
      ∀ (A₀ A₁ : ℝ≥0), 0 < A₀ → 0 < A₁ →
      (∀ γ t : ℝ, 0 < γ → 0 < t →
        ∃ m₀ m₁ : ℝ≥0∞,
          μ {x | ENNReal.ofReal t + ENNReal.ofReal t < F x} ≤ m₀ + m₁ ∧
          (ENNReal.ofReal t) ^ r * m₀ ≤
            (A₀ : ℝ≥0∞) ^ r *
              ∫⁻ x in {x | γ * t < ‖g x‖}, ‖g x‖ₑ ^ r ∂μ ∧
          (ENNReal.ofReal t) ^ (2 : ℝ) * m₁ ≤
            (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
              ∫⁻ x in {x | ‖g x‖ ≤ γ * t}, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) →
      ∫⁻ x, F x ^ p ∂μ ≤
        ((interpolationConstant r p : ℝ≥0∞) *
          (A₀ : ℝ≥0∞) ^ (r * (2 - p) / (p * (2 - r))) *
          (A₁ : ℝ≥0∞) ^ (2 * (p - r) / (p * (2 - r)))) ^ p *
            ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  intro X E _ _ μ _ F g hF hg A₀ A₁ hA₀ hA₁ hdist
  refine interpolate_from_direct_distribution_bound hr hrp hp
    X E μ F g hF hg A₀ A₁ hA₀ hA₁ ?_
  intro γ t hγ ht
  obtain ⟨m₀, m₁, hsplit, h₀, h₁⟩ := hdist γ t hγ ht
  exact hsplit.trans (add_le_add
    (distribution_le_inverse_rpow_mul ht h₀)
    (distribution_le_inverse_rpow_mul ht h₁))

/-- The analytic part of the argument, with the interpolation parameter eliminated. -/
private theorem interpolate_two_explicit_bound {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2) :
    ∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E] (μ : Measure X) [SigmaFinite μ]
      (T : (X → E) → X → ℝ≥0∞) (A₀ A₁ : ℝ≥0), 0 < A₀ → 0 < A₁ →
      (∀ g h : X → E, Measurable g → Measurable h → ∀ᵐ x ∂μ, T (fun y => g y + h y) x ≤ T g x + T h x) →
      (∀ g : X → E, Measurable g → AEMeasurable (T g) μ) →
      (∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ r ∂μ ≤ (A₀ : ℝ≥0∞) ^ r * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) →
      (∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ (2 : ℝ) ∂μ ≤ (A₁ : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) →
      ∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ p ∂μ ≤
          ((interpolationConstant r p : ℝ≥0∞) *
            (A₀ : ℝ≥0∞) ^ (r * (2 - p) / (p * (2 - r))) *
            (A₁ : ℝ≥0∞) ^ (2 * (p - r) / (p * (2 - r)))) ^ p *
              ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  intro X E _ _ _ _ _ μ _ T A₀ A₁ hA₀ hA₁ hsub hT h₀ h₁ g hg hi hb
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine interpolate_from_distribution_bounds hr hrp hp
    X E μ (T g) g (hT g hg) hg.norm A₀ A₁ hA₀ hA₁ ?_
  intro γ t hγ ht
  let s : Set X := {x | γ * t < ‖g x‖}
  have hs : MeasurableSet s := measurable_norm_superlevel hg (γ * t)
  have hscompl : sᶜ = {x | ‖g x‖ ≤ γ * t} := by
    ext x
    simp [s, not_lt]
  obtain ⟨hg₀, hi₀, hb₀⟩ := indicator_admissible hg hi hb hs
  obtain ⟨hg₁, hi₁, hb₁⟩ := indicator_admissible hg hi hb hs.compl
  refine ⟨μ {x | ENNReal.ofReal t < T (s.indicator g) x},
    μ {x | ENNReal.ofReal t < T (sᶜ.indicator g) x}, ?_, ?_, ?_⟩
  · exact subadditive_distribution_split T hsub hg hs (ENNReal.ofReal t)
  · calc
      (ENNReal.ofReal t) ^ r *
          μ {x | ENNReal.ofReal t < T (s.indicator g) x} ≤
          ∫⁻ x, T (s.indicator g) x ^ r ∂μ :=
        aemeasurable_distribution_rpow_mul_le
          (hT (s.indicator g) hg₀) (ENNReal.ofReal t) hrpos
      _ ≤ (A₀ : ℝ≥0∞) ^ r *
          ∫⁻ x, ‖s.indicator g x‖ₑ ^ r ∂μ :=
        h₀ (s.indicator g) hg₀ hi₀ hb₀
      _ = (A₀ : ℝ≥0∞) ^ r *
          ∫⁻ x in s, ‖g x‖ₑ ^ r ∂μ := by
        rw [lintegral_indicator_enorm_rpow hrpos hs]
  · calc
      (ENNReal.ofReal t) ^ (2 : ℝ) *
          μ {x | ENNReal.ofReal t < T (sᶜ.indicator g) x} ≤
          ∫⁻ x, T (sᶜ.indicator g) x ^ (2 : ℝ) ∂μ :=
        aemeasurable_distribution_rpow_mul_le
          (hT (sᶜ.indicator g) hg₁) (ENNReal.ofReal t) (by norm_num)
      _ ≤ (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x, ‖sᶜ.indicator g x‖ₑ ^ (2 : ℝ) ∂μ :=
        h₁ (sᶜ.indicator g) hg₁ hi₁ hb₁
      _ = (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x in sᶜ, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_indicator_enorm_rpow (by norm_num : (0 : ℝ) < 2) hs.compl]
      _ = (A₁ : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x in {x | ‖g x‖ ≤ γ * t}, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [hscompl]

/-- A subadditive operator on bounded integrable functions with values in `E` that is bounded on
`L^r` by `A₀` and on `L²` by `A₁` is bounded on `L^p`, `1/p = (1 - θ)/r + θ/2`, by a constant times
`A₀^{1-θ} A₁^θ`. -/
theorem interpolate_two {r p θ : ℝ} (hr : 1 ≤ r) (hrp : r < p) (hp : p < 2) (_hθ : θ ∈ Ioo (0 : ℝ) 1)
    (h : 1 / p = (1 - θ) / r + θ / 2) :
    ∃ C : ℝ≥0, ∀ (X E : Type) [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E] (μ : Measure X) [SigmaFinite μ]
      (T : (X → E) → X → ℝ≥0∞) (A₀ A₁ : ℝ≥0), 0 < A₀ → 0 < A₁ →
      (∀ g h : X → E, Measurable g → Measurable h → ∀ᵐ x ∂μ, T (fun y => g y + h y) x ≤ T g x + T h x) →
      (∀ g : X → E, Measurable g → AEMeasurable (T g) μ) →
      (∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ r ∂μ ≤ (A₀ : ℝ≥0∞) ^ r * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) →
      (∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ (2 : ℝ) ∂μ ≤ (A₁ : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) →
      ∀ g : X → E, Measurable g → Integrable g μ → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∫⁻ x, T g x ^ p ∂μ ≤
          (C * (A₀ : ℝ≥0∞) ^ (1 - θ) * (A₁ : ℝ≥0∞) ^ θ) ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨hleft, hright⟩ :=
    interpolation_exponent_identities hrpos hrp hp h
  refine ⟨interpolationConstant r p, ?_⟩
  simpa only [hleft, hright] using
    (interpolate_two_explicit_bound hr hrp hp)

end ConeMultiplier
