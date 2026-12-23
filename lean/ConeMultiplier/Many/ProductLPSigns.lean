/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.Khintchine

/-!
# Khintchine's inequality under the integral

Bounds for all signed double sums give a bound for the square function.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

/-- The signed sum over the subtypes. -/
private noncomputable def signedSum (s t : Finset ℤ) (c : ℤ → ℤ → ℂ) (ε : s → Bool)
    (δ : t → Bool) : ℂ :=
  ∑ l : s, ∑ k : t, ((boolSignR (ε l) * boolSignR (δ k) : ℝ) : ℂ) * c l k

/-- The signs as a function on `ℤ`. -/
private noncomputable def extendSign (s : Finset ℤ) (ε : s → Bool) (l : ℤ) : ℂ :=
  if hl : l ∈ s then ((boolSignR (ε ⟨l, hl⟩) : ℝ) : ℂ) else 0

private theorem norm_extendSign (s : Finset ℤ) (ε : s → Bool) (l : ℤ) : ‖extendSign s ε l‖ ≤ 1 := by
  have h : ∀ b, ‖((boolSignR b : ℝ) : ℂ)‖ ≤ 1 := fun b => by cases b <;> simp [boolSignR]
  rw [extendSign]
  split_ifs
  · exact h _
  · simp

private theorem extendSign_coe (s : Finset ℤ) (ε : s → Bool) (l : s) :
    extendSign s ε l = ((boolSignR (ε l) : ℝ) : ℂ) := by
  simp [extendSign]

private theorem signedSum_eq (s t : Finset ℤ) (c : ℤ → ℤ → ℂ) (ε : s → Bool) (δ : t → Bool) :
    signedSum s t c ε δ = ∑ l ∈ s, ∑ k ∈ t, extendSign s ε l * extendSign t δ k * c l k := by
  rw [signedSum, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extendSign_coe, extendSign_coe, Complex.ofReal_mul]

private theorem square_ofReal (s t : Finset ℤ) (c : ℤ → ℤ → ℂ) :
    ∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two]

private theorem signs_ofReal {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (hp : 0 < p) (S : Ω → Ω' → ℂ) :
    ∑ ε, ∑ δ, ‖S ε δ‖ₑ ^ p = ENNReal.ofReal (∑ ε, ∑ δ, ‖S ε δ‖ ^ p) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun ε _ =>
    Finset.sum_nonneg fun δ _ => Real.rpow_nonneg (norm_nonneg _) _]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun δ _ => Real.rpow_nonneg (norm_nonneg _) _]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The weight of one choice of signs. -/
private noncomputable def signWeight (s t : Finset ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (s.card + t.card))⁻¹

private theorem signWeight_mul (s t : Finset ℤ) (B : ℝ≥0∞) :
    signWeight s t * ∑ _ε : s → Bool, ∑ _δ : t → Bool, B = B := by
  have h : signWeight s t * ((2 ^ s.card : ℕ) : ℝ≥0∞) * ((2 ^ t.card : ℕ) : ℝ≥0∞) = 1 := by
    rw [mul_assoc, ← Nat.cast_mul, ← pow_add, signWeight, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hc : ∀ s : Finset ℤ, Fintype.card (s → Bool) = 2 ^ s.card := fun s => by simp
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hc, hc, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, ← mul_assoc, h, one_mul]

/-- **Khintchine's inequality** at one point, with values in `[0, ∞]`. -/
private theorem khintchine_enorm (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℤ) (c : ℤ → ℤ → ℂ),
      (∑ l ∈ s, ∑ k ∈ t, ‖c l k‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal C * (signWeight s t * ∑ ε, ∑ δ, ‖signedSum s t c ε δ‖ₑ ^ p) := by
  obtain ⟨C, hC, h⟩ := khintchine_double hp
  refine ⟨C, hC, fun s t c => ?_⟩
  rw [square_ofReal, signs_ofReal hp, signWeight, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hC, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h s t c)

private theorem measurable_signedSum (s t : Finset ℤ) {u : ℤ → ℤ → X → ℂ}
    (hu : ∀ l k, Measurable (u l k)) (ε : s → Bool) (δ : t → Bool) :
    Measurable fun z => ‖signedSum s t (fun l k => u l k z) ε δ‖ₑ ^ p := by
  have h : Measurable fun z => signedSum s t (fun l k => u l k z) ε δ :=
    Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun k _ =>
      (hu l k).const_mul _
  exact h.enorm.pow_const p

private theorem lintegral_signs {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {F : Ω → Ω' → X → ℝ≥0∞}
    (hF : ∀ ε δ, Measurable (F ε δ)) :
    ∫⁻ z, ∑ ε, ∑ δ, F ε δ z ∂μ = ∑ ε, ∑ δ, ∫⁻ z, F ε δ z ∂μ := by
  rw [lintegral_finsetSum _ fun ε _ => Finset.measurable_fun_sum _ fun δ _ => hF ε δ]
  exact Finset.sum_congr rfl fun ε _ => lintegral_finsetSum _ fun δ _ => hF ε δ

/-- Bounds for all signed double sums give a bound for the square function. -/
theorem square_of_signs (μ : Measure X) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℤ) (u : ℤ → ℤ → X → ℂ), (∀ l k, Measurable (u l k)) →
      ∀ B : ℝ≥0∞, (∀ ε δ : ℤ → ℂ, (∀ l, ‖ε l‖ ≤ 1) → (∀ k, ‖δ k‖ ≤ 1) →
        ∫⁻ z, ‖∑ l ∈ s, ∑ k ∈ t, ε l * δ k * u l k z‖ₑ ^ p ∂μ ≤ B) →
      ∫⁻ z, (∑ l ∈ s, ∑ k ∈ t, ‖u l k z‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ≤ ENNReal.ofReal C * B := by
  obtain ⟨C, hC, h⟩ := khintchine_enorm hp
  refine ⟨C, hC, fun s t u hu B hB => ?_⟩
  have hB' : ∀ ε δ, ∫⁻ z, ‖signedSum s t (fun l k => u l k z) ε δ‖ₑ ^ p ∂μ ≤ B := fun ε δ => by
    simp only [signedSum_eq]
    exact hB _ _ (norm_extendSign s ε) (norm_extendSign t δ)
  refine (lintegral_mono fun z => h s t fun l k => u l k z).trans ?_
  have hw : signWeight s t ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hw,
    lintegral_signs fun ε δ => measurable_signedSum s t hu ε δ]
  refine mul_le_mul_right ((mul_le_mul_right ?_ _).trans_eq (signWeight_mul s t B)) _
  exact Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun δ _ => hB' ε δ

end ConeMultiplier
