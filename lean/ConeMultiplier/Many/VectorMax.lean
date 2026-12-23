/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.VectorMaxGe
public import ConeMultiplier.Many.VectorMaxWeak
public import OAI.Analysis.Fourier.SquareFunction.EuclideanMaximal
public import OAI.Analysis.Fourier.SquareFunction.Dyadic.Differentiation
public import ConeMultiplier.Defs
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# The vector valued maximal inequality of Fefferman and Stein
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal

private noncomputable def vmNorm {ι X : Type*} (q : ℝ) (s : Finset ι)
    (f : ι → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (∑ i ∈ s, f i x ^ q) ^ (1 / q)

private theorem measurable_vmNorm {ι X : Type*} [MeasurableSpace X]
    (q : ℝ) (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (vmNorm q s f) := by
  classical
  have hs : Measurable (fun x : X => ∑ i ∈ s, f i x ^ q) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (measurable_const : Measurable (fun _ : X => (0 : ℝ≥0∞)))
    | @insert i s hi ih =>
        convert ((hf i).pow_const q).add ih using 1
        ext x
        simp only [Finset.sum_insert hi, Pi.add_apply]
  exact hs.pow_const (1 / q)

private theorem vmNorm_rpow {ι X : Type*} (p q : ℝ) (s : Finset ι)
    (f : ι → X → ℝ≥0∞) (x : X) :
    vmNorm q s f x ^ p = (∑ i ∈ s, f i x ^ q) ^ (p / q) := by
  change ((∑ i ∈ s, f i x ^ q) ^ (1 / q)) ^ p = _
  rw [← ENNReal.rpow_mul]
  congr 1
  ring

private theorem vmNorm_mono {ι X : Type*} {q : ℝ}
    (hq : 0 < q) (s : Finset ι)
    {f g : ι → X → ℝ≥0∞} (hfg : ∀ i x, f i x ≤ g i x) (x : X) :
    vmNorm q s f x ≤ vmNorm q s g x := by
  unfold vmNorm
  exact ENNReal.rpow_le_rpow
    (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hfg i x) hq.le)
    (one_div_pos.mpr hq).le

private theorem vmNorm_add_le {ι X : Type*} {q : ℝ}
    (hq : 1 ≤ q) (s : Finset ι)
    (f g : ι → X → ℝ≥0∞) (x : X) :
    vmNorm q s (fun i y => f i y + g i y) x ≤
      vmNorm q s f x + vmNorm q s g x := by
  simpa only [vmNorm] using
    ENNReal.Lp_add_le s (fun i => f i x) (fun i => g i x) hq

private theorem vmNorm_indicator {ι X : Type*} {q : ℝ}
    (hq : 0 < q) (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (E : Set X) (x : X) :
    vmNorm q s (fun i => E.indicator (f i)) x =
      E.indicator (vmNorm q s f) x := by
  classical
  by_cases hx : x ∈ E
  · simp [vmNorm, hx]
  · simp [vmNorm, hx, ENNReal.zero_rpow_of_pos hq, hq]

private theorem lintegral_vmNorm_indicator_rpow
    {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (E : Set X) (hE : MeasurableSet E) :
    (∫⁻ x, vmNorm q s (fun i => E.indicator (f i)) x ^ p ∂μ) =
      ∫⁻ x in E, vmNorm q s f x ^ p ∂μ := by
  classical
  rw [← lintegral_indicator hE]
  apply lintegral_congr
  intro x
  rw [vmNorm_indicator hq]
  by_cases hx : x ∈ E <;>
    simp [hx, ENNReal.zero_rpow_of_pos hp]

private theorem measurable_vmMaximal (n : ℕ) (q : ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → Space n → ℝ≥0∞) :
    Measurable (vmNorm q s (fun i => ballMaximal volume (f i))) := by
  exact measurable_vmNorm q s (fun i => ballMaximal volume (f i))
    (fun i => measurable_ballMaximal volume (f i))

private theorem ballMaximal_split_indicator_le (n : ℕ)
    (f : Space n → ℝ≥0∞) (hf : Measurable f)
    (E : Set (Space n)) (hE : MeasurableSet E) (x : Space n) :
    ballMaximal volume f x ≤
      ballMaximal volume (E.indicator f) x +
        ballMaximal volume ((Eᶜ).indicator f) x := by
  classical
  have hsplit :
      f = fun y => E.indicator f y + (Eᶜ).indicator f y := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  calc
    ballMaximal volume f x =
        ballMaximal volume
          (fun y => E.indicator f y + (Eᶜ).indicator f y) x :=
      congrArg (fun g : Space n → ℝ≥0∞ => ballMaximal volume g x) hsplit
    _ ≤ _ :=
      ballMaximal_add_le volume
        (hf.indicator hE) (hf.indicator hE.compl) x

private theorem vmMaximal_split_indicator_le (n : ℕ)
    {q : ℝ} (hq : 1 ≤ q) {ι : Type*}
    (s : Finset ι) (f : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (E : Set (Space n)) (hE : MeasurableSet E) (x : Space n) :
    vmNorm q s (fun i => ballMaximal volume (f i)) x ≤
      vmNorm q s (fun i => ballMaximal volume (E.indicator (f i))) x +
        vmNorm q s
          (fun i => ballMaximal volume ((Eᶜ).indicator (f i))) x := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  calc
    vmNorm q s (fun i => ballMaximal volume (f i)) x ≤
        vmNorm q s
          (fun i y =>
            ballMaximal volume (E.indicator (f i)) y +
              ballMaximal volume ((Eᶜ).indicator (f i)) y) x :=
      vmNorm_mono hq0 s
        (fun i y => ballMaximal_split_indicator_le n (f i) (hf i) E hE y) x
    _ ≤ _ :=
      vmNorm_add_le hq s
        (fun i => ballMaximal volume (E.indicator (f i)))
        (fun i => ballMaximal volume ((Eᶜ).indicator (f i))) x

/-- The weak endpoint applied to a common measurable restriction of the inputs. -/
private theorem vector_maximal_restricted_weak (n : ℕ) [NeZero n]
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι)
      (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∀ (E : Set (Space n)), MeasurableSet E →
      ∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        volume {x | α <
          vmNorm q s (fun i => ballMaximal volume (E.indicator (f i))) x} ≤
          C * α⁻¹ * ∫⁻ x in E, vmNorm q s f x := by
  obtain ⟨C, hC⟩ := vector_maximal_weak n hq
  refine ⟨C, ?_⟩
  intro ι s f hf E hE α hα0 hαtop
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h := hC ι s (fun i => E.indicator (f i))
    (fun i => (hf i).indicator hE) α hα0 hαtop
  change
    volume {x | α <
      vmNorm q s (fun i => ballMaximal volume (E.indicator (f i))) x} ≤
      (C : ℝ≥0∞) * α⁻¹ *
        ∫⁻ x, vmNorm q s (fun i => E.indicator (f i)) x at h
  simpa only [vmNorm_indicator hq0, lintegral_indicator hE] using h

/-- The strong diagonal endpoint applied to a common measurable restriction. -/
private theorem vector_maximal_restricted_diagonal (n : ℕ) [NeZero n]
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι)
      (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∀ (E : Set (Space n)), MeasurableSet E →
        (∫⁻ x,
          vmNorm q s (fun i => ballMaximal volume (E.indicator (f i))) x ^ q) ≤
          C * ∫⁻ x in E, vmNorm q s f x ^ q := by
  obtain ⟨C, hC⟩ := vector_maximal_ge n (p := q) hq le_rfl
  refine ⟨C, ?_⟩
  intro ι s f hf E hE
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h :
      (∫⁻ x,
        vmNorm q s (fun i => ballMaximal volume (E.indicator (f i))) x ^ q) ≤
        (C : ℝ≥0∞) *
          ∫⁻ x, vmNorm q s (fun i => E.indicator (f i)) x ^ q := by
    simpa only [vmNorm_rpow] using
      hC ι s (fun i => E.indicator (f i))
        (fun i => (hf i).indicator hE)
  rw [lintegral_vmNorm_indicator_rpow volume hq0 hq0 s f E hE] at h
  exact h

/-- Markov's inequality for a positive real power of an extended nonnegative
function. The function itself need not be finite almost everywhere. -/
private theorem measure_superlevel_le_inv_rpow_lintegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q : ℝ} (hq : 0 < q) {g : X → ℝ≥0∞}
    (hg : Measurable g) {α : ℝ≥0∞}
    (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ {x | α < g x} ≤ (α ^ q)⁻¹ * ∫⁻ x, g x ^ q ∂μ := by
  have hcancel : q * (1 / q) = 1 := by
    field_simp [ne_of_gt hq]
  have hpow0 : α ^ q ≠ 0 := by
    intro hz
    have hz' := congrArg (fun z : ℝ≥0∞ => z ^ (1 / q)) hz
    rw [← ENNReal.rpow_mul, hcancel, ENNReal.rpow_one,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] at hz'
    exact hα0 hz'
  have hpowtop : α ^ q ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hq.le hαtop).ne
  have hmarkov :
      (α ^ q) * μ {x | α < g x} ≤ ∫⁻ x, g x ^ q ∂μ := by
    calc
      (α ^ q) * μ {x | α < g x} ≤
          (α ^ q) * μ {x | α ^ q ≤ g x ^ q} :=
        mul_le_mul' le_rfl
          (measure_mono fun x hx =>
            ENNReal.rpow_le_rpow (le_of_lt hx) hq.le)
      _ ≤ ∫⁻ x, g x ^ q ∂μ :=
        mul_meas_ge_le_lintegral (hg.pow_const q) (α ^ q)
  calc
    μ {x | α < g x} =
        (α ^ q)⁻¹ * ((α ^ q) * μ {x | α < g x}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hpow0 hpowtop, one_mul]
    _ ≤ (α ^ q)⁻¹ * ∫⁻ x, g x ^ q ∂μ :=
      mul_le_mul' le_rfl hmarkov

/-- The scalar distribution-to-moment step of interpolation. Its hypothesis
already incorporates the high/low split and Markov's inequality. -/
private theorem power_moment_lt_of_split_distribution
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ} (hp : 1 < p) (hpq : p < q) (C₁ Cq : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (F u : X → ℝ≥0∞),
      Measurable F → Measurable u →
      (∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        μ {x | α + α < u x} ≤
          C₁ * α⁻¹ * (∫⁻ x in {x | α < F x}, F x ∂μ) +
            Cq * (α ^ q)⁻¹ *
              ∫⁻ x in {x | F x ≤ α}, F x ^ q ∂μ) →
      (∫⁻ x, u x ^ p ∂μ) ≤
        C * ∫⁻ x, F x ^ p ∂μ := by
  have hq0 : 0 < q := by linarith
  set K : ℝ≥0∞ := ENNReal.ofReal (p * (1 / 2) ^ (1 - p) / (p - 1)) * (C₁ * ENNReal.ofReal 2) +
    ENNReal.ofReal (p * (1 / 2) ^ (q - p) / (q - p)) * (Cq * ENNReal.ofReal (2 ^ q)) with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by finiteness, by finiteness⟩
  refine ⟨K.toNNReal, fun F u hF hu hsplit => ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  refine TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le hF.aemeasurable hu.aemeasurable one_pos hp hpq
    (by norm_num : (0 : ℝ) < 1 / 2) fun t ht => ?_
  have ht2 : 0 < 1 / 2 * t := by positivity
  have h := hsplit (ENNReal.ofReal (1 / 2 * t)) (ENNReal.ofReal_pos.2 ht2).ne' ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add ht2.le ht2.le, show 1 / 2 * t + 1 / 2 * t = t by ring] at h
  refine h.trans (le_of_eq ?_)
  simp only [ENNReal.rpow_one]
  have e1 : (ENNReal.ofReal (1 / 2 * t))⁻¹ = ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (-1 : ℝ)) := by
    rw [← ENNReal.ofReal_inv_of_pos ht2, ← ENNReal.ofReal_mul zero_le_two, Real.rpow_neg_one]
    congr 1
    field_simp
  have e2 : (ENNReal.ofReal (1 / 2 * t) ^ q)⁻¹ =
      ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (t ^ (-q)) := by
    rw [ENNReal.ofReal_rpow_of_pos ht2, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by norm_num) ht.le, Real.rpow_neg ht.le, one_div, Real.inv_rpow zero_le_two,
      mul_inv, inv_inv]
  rw [e1, e2, ← mul_assoc, ← mul_assoc]

/-- Scalar interpolation after a high/low split of the input norm.
The high part has a restricted weak `(1,1)` estimate, and the low part
has a restricted strong `(q,q)` estimate. -/
private theorem power_moment_lt_of_restricted_endpoints
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {p q : ℝ} (hp : 1 < p) (hpq : p < q) (C₁ Cq : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (F u : X → ℝ≥0∞)
      (a b : ℝ≥0∞ → X → ℝ≥0∞),
      Measurable F → Measurable u →
      (∀ α, Measurable (a α)) →
      (∀ α, Measurable (b α)) →
      (∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        ∀ x, u x ≤ a α x + b α x) →
      (∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        μ {x | α < a α x} ≤
          C₁ * α⁻¹ * ∫⁻ x in {x | α < F x}, F x ∂μ) →
      (∀ α : ℝ≥0∞, α ≠ 0 → α ≠ ⊤ →
        (∫⁻ x, b α x ^ q ∂μ) ≤
          Cq * ∫⁻ x in {x | F x ≤ α}, F x ^ q ∂μ) →
      (∫⁻ x, u x ^ p ∂μ) ≤
        C * ∫⁻ x, F x ^ p ∂μ := by
  obtain ⟨C, hC⟩ :=
    power_moment_lt_of_split_distribution μ hp hpq C₁ Cq
  refine ⟨C, ?_⟩
  intro F u a b hF hu ha hb hsplit hweak hstrong
  apply hC F u hF hu
  intro α hα0 hαtop
  have hq0 : 0 < q := lt_trans (lt_trans zero_lt_one hp) hpq
  have hset :
      {x | α + α < u x} ⊆
        {x | α < a α x} ∪ {x | α < b α x} := by
    intro x hx
    by_cases hax : α < a α x
    · exact Or.inl hax
    · right
      by_contra hbx
      have hab : a α x + b α x ≤ α + α :=
        add_le_add (le_of_not_gt hax) (le_of_not_gt hbx)
      exact (not_lt_of_ge ((hsplit α hα0 hαtop x).trans hab)) hx
  have hlow :
      μ {x | α < b α x} ≤
        (Cq : ℝ≥0∞) * (α ^ q)⁻¹ *
          ∫⁻ x in {x | F x ≤ α}, F x ^ q ∂μ := by
    calc
      μ {x | α < b α x} ≤
          (α ^ q)⁻¹ * ∫⁻ x, b α x ^ q ∂μ :=
        measure_superlevel_le_inv_rpow_lintegral μ hq0 (hb α) hα0 hαtop
      _ ≤ (α ^ q)⁻¹ *
          ((Cq : ℝ≥0∞) * ∫⁻ x in {x | F x ≤ α}, F x ^ q ∂μ) :=
        mul_le_mul' le_rfl (hstrong α hα0 hαtop)
      _ = (Cq : ℝ≥0∞) * (α ^ q)⁻¹ *
          ∫⁻ x in {x | F x ≤ α}, F x ^ q ∂μ := by
        ac_rfl
  calc
    μ {x | α + α < u x} ≤
        μ ({x | α < a α x} ∪ {x | α < b α x}) :=
      measure_mono hset
    _ ≤ μ {x | α < a α x} + μ {x | α < b α x} :=
      measure_union_le _ _
    _ ≤ _ :=
      add_le_add (hweak α hα0 hαtop) hlow

/-- The remaining interpolation range, strictly below the diagonal. -/
private theorem vector_maximal_lt (n : ℕ) [NeZero n]
    {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι)
      (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (p / q) ≤
        C * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (p / q) := by
  have hq : 1 < q := lt_trans hp hpq
  obtain ⟨C₁, hweak⟩ := vector_maximal_restricted_weak n hq
  obtain ⟨Cq, hstrong⟩ := vector_maximal_restricted_diagonal n hq
  obtain ⟨C, hC⟩ :=
    power_moment_lt_of_restricted_endpoints
      (volume : Measure (Space n)) hp hpq C₁ Cq
  refine ⟨C, ?_⟩
  intro ι s f hf
  let F : Space n → ℝ≥0∞ := vmNorm q s f
  let u : Space n → ℝ≥0∞ :=
    vmNorm q s (fun i => ballMaximal volume (f i))
  let a : ℝ≥0∞ → Space n → ℝ≥0∞ := fun α =>
    vmNorm q s
      (fun i =>
        ballMaximal volume (({x : Space n | α < F x}).indicator (f i)))
  let b : ℝ≥0∞ → Space n → ℝ≥0∞ := fun α =>
    vmNorm q s
      (fun i =>
        ballMaximal volume (({x : Space n | α < F x}ᶜ).indicator (f i)))
  have hF : Measurable F := measurable_vmNorm q s f hf
  have hE (α : ℝ≥0∞) : MeasurableSet {x : Space n | α < F x} :=
    measurableSet_lt measurable_const hF
  have hmoment :
      (∫⁻ x, u x ^ p) ≤ (C : ℝ≥0∞) * ∫⁻ x, F x ^ p := by
    apply hC F u a b hF (measurable_vmMaximal n q s f)
    · intro α
      exact measurable_vmMaximal n q s
        (fun i => ({x : Space n | α < F x}).indicator (f i))
    · intro α
      exact measurable_vmMaximal n q s
        (fun i => ({x : Space n | α < F x}ᶜ).indicator (f i))
    · intro α hα0 hαtop x
      exact vmMaximal_split_indicator_le n hq.le s f hf
        {x : Space n | α < F x} (hE α) x
    · intro α hα0 hαtop
      exact hweak ι s f hf
        {x : Space n | α < F x} (hE α) α hα0 hαtop
    · intro α hα0 hαtop
      have h := hstrong ι s f hf
        ({x : Space n | α < F x}ᶜ) (hE α).compl
      simpa only [b, F, Set.compl_ofPred, not_lt] using h
  simpa only [u, F, vmNorm_rpow] using hmoment

/-- **Fefferman and Stein**: the maximal function is bounded on `L^p(ℓ^q)`, `1 < p, q < ∞`. -/
theorem vector_maximal (n : ℕ) [NeZero n] {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (ι : Type) (s : Finset ι) (f : ι → Space n → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, (∑ i ∈ s, ballMaximal volume (f i) x ^ q) ^ (p / q) ≤
        C * ∫⁻ x, (∑ i ∈ s, f i x ^ q) ^ (p / q) := by
  rcases le_or_gt q p with hpq | hpq
  · exact vector_maximal_ge n hq hpq
  · exact vector_maximal_lt n hp hpq

end ConeMultiplier
