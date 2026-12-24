/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Slices
public import ConeMultiplier.Many.SignedLP
public import ConeMultiplier.Many.Khintchine
public import ConeMultiplier.Many.ProductLPSigns
public import ConeMultiplier.Upper.JoinTime
public import ConeMultiplier.Upper.Limits
public import ConeMultiplier.Upper.WavePointwise

/-!
# Littlewood-Paley theory in the two variables `x` and `t`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The signed symbols -/

section Annular

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {N : ℕ}
  {χ : V → ℂ}

private theorem annular_compact (h : IsAnnular N χ) : HasCompactSupport χ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ((2 : ℝ) ^ (N : ℤ)))
    fun v hv => by simpa using (h.annulus v hv).2

private theorem annular_dilate_compact (h : IsAnnular N χ) (k : ℤ) :
    HasCompactSupport fun v => χ ((2 : ℝ) ^ (-k) • v) :=
  (annular_compact h).comp_smul (by positivity)

omit [FiniteDimensional ℝ V] in
private theorem annular_dilate_smooth (h : IsAnnular N χ) (k : ℤ) :
    ContDiff ℝ ∞ fun v => χ ((2 : ℝ) ^ (-k) • v) :=
  h.smooth.comp (contDiff_const_smul _)

private theorem signed_compact (h : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ) :
    HasCompactSupport fun v => ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) • v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((annular_dilate_compact h k).mul_left (f := fun _ => ε k)).add ih

omit [FiniteDimensional ℝ V] in
private theorem signed_smooth (h : IsAnnular N χ) (s : Finset ℤ) (ε : ℤ → ℂ) :
    ContDiff ℝ ∞ fun v => ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) • v) :=
  ContDiff.sum fun k _ => contDiff_const.mul (annular_dilate_smooth h k)

end Annular

private theorem annular_line {N : ℕ} {χ : ℝ → ℂ} (h : IsAnnular N χ) :
    IsAnnular N fun v : Space 1 => χ (v 0) where
  smooth := h.smooth.comp (by fun_prop)
  even v := by simpa using h.even (v 0)
  annulus v hv := by
    have h1 : ‖v‖ = ‖v 0‖ := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [h1]
    exact h.annulus (v 0) hv

private theorem spatial_signed {n N : ℕ} [NeZero n] {χ : Space n → ℂ} (hχ : IsAnnular N χ) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) → ∀ f : 𝓢(Spacetime n, ℂ),
      eLpNorm (symbolOp (fun w => ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) • spatial w)) f)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := signed_littlewoodPaley hχ hp
  exact ⟨C, hC, fun s ε hε f => symbolOp_spatial_bound hp.le (signed_smooth hχ s ε)
    (signed_compact hχ s ε) (h s ε hε) f⟩

private theorem temporal_signed {n N : ℕ} {χ : ℝ → ℂ} (hχ : IsAnnular N χ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (ε : ℤ → ℂ), (∀ k, ‖ε k‖ ≤ 1) → ∀ f : 𝓢(Spacetime n, ℂ),
      eLpNorm (symbolOp (fun w => ∑ k ∈ s, ε k * χ ((2 : ℝ) ^ (-k) * temporal w)) f)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := signed_littlewoodPaley (annular_line hχ) hp
  exact ⟨C, hC, fun s ε hε f => symbolOp_temporal_bound hp.le (signed_smooth hχ s ε)
    (signed_compact hχ s ε) (h s ε hε) f⟩

/-! ## The product of a symbol in `ξ` and a symbol in `τ` -/

private theorem continuous_spatial {n : ℕ} : Continuous (spatial (n := n)) := by
  unfold spatial
  fun_prop

private theorem continuous_temporal {n : ℕ} : Continuous (temporal (n := n)) := by
  unfold temporal
  fun_prop

/-- A smooth multiplier in `t` maps Schwartz functions to Schwartz functions. -/
private theorem exists_temporal_schwartz {n : ℕ} {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) (f : 𝓢(Spacetime n, ℂ)) :
    ∃ g : 𝓢(Spacetime n, ℂ), (g : Spacetime n → ℂ) = symbolOp (fun w => m (temporal w)) f ∧
      ∀ w, 𝓕 (g : Spacetime n → ℂ) w = m (temporal w) * 𝓕 (f : Spacetime n → ℂ) w := by
  have ht : Function.HasTemperateGrowth fun w : Spacetime n => m (temporal w) :=
    (hc.hasTemperateGrowth hm).comp
      (EuclideanSpace.proj (Fin.last n) : Spacetime n →L[ℝ] ℝ).hasTemperateGrowth
  have h1 : ∀ w, (SchwartzMap.smulLeftCLM ℂ (fun w : Spacetime n => m (temporal w)) (𝓕 f) :
      𝓢(Spacetime n, ℂ)) w = m (temporal w) * 𝓕 (f : Spacetime n → ℂ) w := fun w => by
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, SchwartzMap.fourier_coe]
  refine ⟨SchwartzMap.fourierMultiplierCLM ℂ (fun w => m (temporal w)) f, ?_, fun w => ?_⟩
  · rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, symbolOp]
    exact congrArg _ (funext h1)
  · rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq]
    exact h1 w

private theorem symbolOp_product_bound {n : ℕ} {q B₁ B₂ : ℝ≥0∞} {m₁ : Space n → ℂ} {m₂ : ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m₂) (hc : HasCompactSupport m₂)
    (h₁ : ∀ g : 𝓢(Spacetime n, ℂ), eLpNorm (symbolOp (fun w => m₁ (spatial w)) g) q volume ≤
      B₁ * eLpNorm g q volume)
    (h₂ : ∀ g : 𝓢(Spacetime n, ℂ), eLpNorm (symbolOp (fun w => m₂ (temporal w)) g) q volume ≤
      B₂ * eLpNorm g q volume) (f : 𝓢(Spacetime n, ℂ)) :
    eLpNorm (symbolOp (fun w => m₁ (spatial w) * m₂ (temporal w)) f) q volume ≤
      B₁ * B₂ * eLpNorm f q volume := by
  obtain ⟨g, hg, hgf⟩ := exists_temporal_schwartz hm hc f
  have h : symbolOp (fun w => m₁ (spatial w) * m₂ (temporal w)) f =
      symbolOp (fun w => m₁ (spatial w)) g := by
    rw [symbolOp, symbolOp]
    refine congrArg _ (funext fun w => ?_)
    rw [hgf w, mul_assoc]
  rw [h, mul_assoc]
  refine (h₁ g).trans ?_
  gcongr
  rw [hg]
  exact h₂ f

/-- An `L^p` bound as a bound for the integrals. -/
private theorem lintegral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {u g : X → ℂ} (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) {B : ℝ≥0∞}
    (h : eLpNorm u (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖u x‖ₑ ^ p ∂μ ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [← eLpNorm_ofReal_rpow hp hu, ← eLpNorm_ofReal_rpow hp hg, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow h hp.le

/-! ## The pieces -/

/-- The symbol `χ₁(2^{-l} ξ) χ₂(2^{-k} τ)`. -/
private noncomputable def piece {n : ℕ} (χ₁ : Space n → ℂ) (χ₂ : ℝ → ℂ) (l k : ℤ)
    (w : Spacetime n) : ℂ :=
  χ₁ ((2 : ℝ) ^ (-l) • spatial w) * χ₂ ((2 : ℝ) ^ (-k) * temporal w)

private theorem rectSymbol_eq_piece {n : ℕ} (χ₁ : Space n → ℂ) (χ₂ : ℝ → ℂ) (j k : ℤ) :
    rectSymbol (bandSymbol χ₁ χ₂) j k = piece χ₁ χ₂ (j + k) k := by
  have h : ∀ (x : Space n) (t : ℝ), spatial (joinTime x t) = x := fun x t => by
    ext i
    simp [spatial]
  funext w
  simp only [rectSymbol, rectPoint, bandSymbol, piece, h, WaveRep.temporal_joinTime]

private theorem continuous_piece {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular N χ₁)
    (h₂ : IsAnnular N χ₂) (l k : ℤ) : Continuous (piece χ₁ χ₂ l k) :=
  ((annular_dilate_smooth h₁ l).continuous.comp continuous_spatial).mul
    ((annular_dilate_smooth h₂ k).continuous.comp continuous_temporal)

private theorem bounded_piece {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular N χ₁)
    (h₂ : IsAnnular N χ₂) (l k : ℤ) : ∃ B : ℝ, ∀ w, ‖piece χ₁ χ₂ l k w‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := (annular_compact h₁).exists_bound_of_continuous h₁.smooth.continuous
  obtain ⟨B₂, hB₂⟩ := (annular_compact h₂).exists_bound_of_continuous h₂.smooth.continuous
  refine ⟨B₁ * B₂, fun w => ?_⟩
  rw [piece, norm_mul]
  exact mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hB₁ 0))

/-- The signed sum of the pieces is the operator with the product of the signed symbols. -/
private theorem signed_pieces {n N : ℕ} {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ} (h₁ : IsAnnular N χ₁)
    (h₂ : IsAnnular N χ₂) (s t : Finset ℤ) (ε δ : ℤ → ℂ) (f : 𝓢(Spacetime n, ℂ))
    (z : Spacetime n) :
    ∑ l ∈ s, ∑ k ∈ t, ε l * δ k * symbolOp (piece χ₁ χ₂ l k) f z =
      symbolOp (fun w => (∑ l ∈ s, ε l * χ₁ ((2 : ℝ) ^ (-l) • spatial w)) *
        ∑ k ∈ t, δ k * χ₂ ((2 : ℝ) ^ (-k) * temporal w)) f z := by
  have h := symbolOp_sum (s ×ˢ t) (fun q => ε q.1 * δ q.2) (m := fun q => piece χ₁ χ₂ q.1 q.2)
    (fun q _ => (continuous_piece h₁ h₂ q.1 q.2).aestronglyMeasurable)
    (fun q _ => bounded_piece h₁ h₂ q.1 q.2) f z
  rw [Finset.sum_product] at h
  rw [← h]
  refine congrFun (congrArg (fun m => symbolOp m f) (funext fun w => ?_)) z
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [piece]
  ring

/-- The sum over a set of rectangles is at most the sum over a product. -/
private theorem sum_le_product (S : Finset (ℤ × ℤ)) (G : ℤ → ℤ → ℝ≥0∞) :
    ∑ q ∈ S, G (q.1 + q.2) q.2 ≤
      ∑ l ∈ S.image (fun q => q.1 + q.2), ∑ k ∈ S.image Prod.snd, G l k := by
  classical
  have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.1 + q.2, q.2)) S := by
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    simpa using h1
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun r : ℤ × ℤ => G r.1 r.2) hinj]
  refine Finset.sum_le_sum_of_subset fun r hr => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
  exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨q, hq, rfl⟩, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩

/-- The constants. -/
private theorem const_eq {p C B : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B) (I : ℝ≥0∞) :
    ENNReal.ofReal C * (ENNReal.ofReal B ^ p * I) = ENNReal.ofReal (C * B ^ p) * I := by
  rw [ENNReal.ofReal_rpow_of_nonneg hB hp, ← mul_assoc, ← ENNReal.ofReal_mul hC]

/-! ## The theorems -/

/-- The square function of the pieces in rectangles. -/
theorem product_littlewoodPaley {n N : ℕ} [NeZero n] {χ₁ : Space n → ℂ} {χ₂ : ℝ → ℂ}
    (h₁ : IsAnnular N χ₁) (h₂ : IsAnnular N χ₂) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (ℤ × ℤ)) (f : 𝓢(Spacetime n, ℂ)),
      ∫⁻ z, (∑ q ∈ S, ‖symbolOp (rectSymbol (bandSymbol χ₁ χ₂) q.1 q.2) f z‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, h₀⟩ := square_of_signs (volume : Measure (Spacetime n)) hp0
  obtain ⟨C₁, hC₁, hs⟩ := spatial_signed h₁ hp
  obtain ⟨C₂, hC₂, ht⟩ := temporal_signed (n := n) h₂ hp
  refine ⟨C₀ * (C₁ * C₂) ^ p, by positivity, fun S f => ?_⟩
  simp only [rectSymbol_eq_piece]
  refine (lintegral_mono fun z => ENNReal.rpow_le_rpow (sum_le_product S fun l k =>
    ‖symbolOp (piece χ₁ χ₂ l k) f z‖ₑ ^ (2 : ℝ)) (by positivity)).trans ?_
  rw [← const_eq hp0.le hC₀ (by positivity)]
  refine h₀ _ _ (fun l k => symbolOp (piece χ₁ χ₂ l k) f)
    (fun l k => (continuous_symbolOp _ _).measurable) _ fun ε δ hε hδ => ?_
  simp only [signed_pieces h₁ h₂]
  refine lintegral_bound hp0 (continuous_symbolOp _ _).aestronglyMeasurable
    f.continuous.aestronglyMeasurable ?_
  rw [ENNReal.ofReal_mul hC₁]
  exact symbolOp_product_bound (m₁ := fun v => ∑ l ∈ _, ε l * χ₁ ((2 : ℝ) ^ (-l) • v))
    (signed_smooth h₂ _ δ) (signed_compact h₂ _ δ) (hs _ ε hε) (ht _ δ hδ) f

/-- The square function of the pieces in the temporal frequency. -/
theorem temporal_littlewoodPaley {n N : ℕ} {χ : ℝ → ℂ} (hχ : IsAnnular N χ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      ∫⁻ z, (∑ k ∈ s, ‖symbolOp (fun w => χ ((2 : ℝ) ^ (-k) * temporal w)) f z‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, h₀⟩ := square_of_signs (volume : Measure (Spacetime n)) hp0
  obtain ⟨C₁, hC₁, h₁⟩ := temporal_signed (n := n) hχ hp
  refine ⟨C₀ * C₁ ^ p, by positivity, fun s f => ?_⟩
  rw [← const_eq hp0.le hC₀ hC₁]
  have h := h₀ {0} s (fun _ k => symbolOp (fun w => χ ((2 : ℝ) ^ (-k) * temporal w)) f)
    (fun _ k => (continuous_symbolOp _ _).measurable)
    (ENNReal.ofReal C₁ ^ p * ∫⁻ z, ‖f z‖ₑ ^ p) fun ε δ hε hδ => ?_
  · simpa only [Finset.sum_singleton] using h
  obtain ⟨B, hB⟩ := (annular_compact hχ).exists_bound_of_continuous hχ.smooth.continuous
  have hsum : ∀ z, ∑ k ∈ s, ε 0 * δ k * symbolOp (fun w => χ ((2 : ℝ) ^ (-k) * temporal w)) f z =
      symbolOp (fun w => ∑ k ∈ s, ε 0 * δ k * χ ((2 : ℝ) ^ (-k) * temporal w)) f z := fun z =>
    (symbolOp_sum s (fun k => ε 0 * δ k)
      (fun k _ => ((annular_dilate_smooth hχ k).continuous.comp
        continuous_temporal).aestronglyMeasurable) (fun k _ => ⟨B, fun w => hB _⟩) f z).symm
  simp only [Finset.sum_singleton, hsum]
  refine lintegral_bound hp0 (continuous_symbolOp _ _).aestronglyMeasurable
    f.continuous.aestronglyMeasurable (h₁ s (fun k => ε 0 * δ k) (fun k => ?_) f)
  rw [norm_mul]
  exact (mul_le_mul (hε 0) (hδ k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end ConeMultiplier
