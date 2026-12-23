/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectShell
public import ConeMultiplier.Many.TemporalMax
public import ConeMultiplier.Many.ProductLP
public import ConeMultiplier.Many.Interior
public import ConeMultiplier.Many.ShellsLtTwoGrid
public import ConeMultiplier.Many.ShellsLtTwoDeriv
public import ConeMultiplier.Many.ShellsLtTwoNumbers

/-!
# One shell over many octaves, `1 < p < 2`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

namespace ShellsLt

/-! ### The norms at finitely many apertures -/

/-- `grid_bound` as a bound for norms. -/
private theorem grid_lp {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖rectOp φ R s f q.1 q.2 z‖ₑ) volume ≤
        ENNReal.ofReal (C * rootLog (J.card * A.card) *
          R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := grid_bound hn hφ hs hp hp2 hε
  refine ⟨C, hC, fun R hR J A hA s f => lpNorm_le_of_rpow hp0 ?_⟩
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_ofReal_rpow hp0 f.continuous.aestronglyMeasurable]
  refine le_trans (lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ hp0.le) (h R hR J A hA s f)
  refine iSup₂_mono fun q hq => ?_
  simp only [rectOp, rectSymbol_eq_cutSym _ _ _ (hA _ (Finset.mem_product.1 hq).2), le_refl]

/-- One aperture. -/
private theorem single_lp {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (j : ℤ), ∀ b ∈ Icc (1 : ℝ) 2, ∀ (s : Finset ℤ)
      (f : 𝓢(Spacetime n, ℂ)), lpNorm p (fun z => ‖rectOp φ R s f j b z‖ₑ) volume ≤
        ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := grid_lp hn hφ hs hp hp2 hε
  refine ⟨C * rootLog 1, mul_nonneg hC (rootLog_pos 1).le, fun R hR j b hb s f => ?_⟩
  have h1 := h R hR {j} {b} (fun a ha => by rwa [Finset.mem_singleton.1 ha]) s f
  rw [Finset.card_singleton, Finset.card_singleton, mul_one] at h1
  refine (lpNorm_mono (by linarith) fun z => ?_).trans h1
  exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ ({j} : Finset ℤ) ×ˢ ({b} : Finset ℝ)) =>
    ‖rectOp φ R s f q.1 q.2 z‖ₑ) (j, b) (by simp)

private theorem measurable_slice {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) (j : ℤ) (b : ℝ) : Measurable fun z => rectOp φ R s f j b z :=
  Finset.measurable_fun_sum s fun _ _ => (continuous_symbolOp _ _).measurable

/-- The derivative in the aperture costs one power of `R`. -/
private theorem deriv_lp {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (j : ℤ), ∀ b ∈ Icc (1 : ℝ) 2, ∀ (s : Finset ℤ)
      (f : 𝓢(Spacetime n, ℂ)), lpNorm p (fun z => ‖rectDeriv φ R s f j b z‖ₑ) volume ≤
        ENNReal.ofReal (C * (R * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hφ₁ := contDiff_deriv hφ
  have hs₁ := deriv_support hφ hs
  have hφ₂ : ContDiff ℝ ∞ fun y => y * deriv φ y := contDiff_id.mul hφ₁
  obtain ⟨C₁, hC₁, h₁⟩ := single_lp hn hφ₁ hs₁ hp hp2 hε
  obtain ⟨C₂, hC₂, h₂⟩ := single_lp hn hφ₂ (fun y hy => hs₁ y (right_ne_zero_of_mul hy)) hp hp2 hε
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun R hR j b hb s f => ?_⟩
  have hR0 : 0 < R := by linarith
  have m₁ := (measurable_slice (deriv φ) R s f j b).enorm
  have m₂ := (measurable_slice (fun y => y * deriv φ y) R s f j b).enorm
  have hpt : ∀ z, ‖rectDeriv φ R s f j b z‖ₑ ≤ ENNReal.ofReal (2 * R) * ‖rectOp (deriv φ) R s f j b z‖ₑ +
      ENNReal.ofReal 2 * ‖rectOp (fun y => y * deriv φ y) R s f j b z‖ₑ := by
    intro z
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb0 : 0 < b := by linarith [hb.1]
    rw [rectDeriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : 2 / b ≤ 2 := (div_le_iff₀ hb0).2 (by linarith [hb.1])
    have h4 := norm_sub_le ((R : ℂ) * rectOp (deriv φ) R s f j b z)
      (rectOp (fun y => y * deriv φ y) R s f j b z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at h4
    calc _ ≤ 2 * (R * ‖rectOp (deriv φ) R s f j b z‖ +
          ‖rectOp (fun y => y * deriv φ y) R s f j b z‖) :=
          mul_le_mul h3 h4 (norm_nonneg _) zero_le_two
      _ = _ := by ring
  set P := R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε) with hP
  have hP0 : 0 < P := by positivity
  calc _ ≤ _ := lpNorm_mono hp0.le hpt
    _ ≤ _ := lpNorm_add_le hp.le (m₁.const_mul _).aemeasurable (m₂.const_mul _).aemeasurable
    _ ≤ ENNReal.ofReal (2 * R) * (ENNReal.ofReal (C₁ * P) * eLpNorm f (ENNReal.ofReal p) volume) +
        ENNReal.ofReal 2 * (ENNReal.ofReal (C₂ * P) * eLpNorm f (ENNReal.ofReal p) volume) := by
        rw [lpNorm_const_mul hp0 _ m₁.aemeasurable, lpNorm_const_mul hp0 _ m₂.aemeasurable]
        exact add_le_add (mul_le_mul_right (h₁ R hR j b hb s f) _)
          (mul_le_mul_right (h₂ R hR j b hb s f) _)
    _ = ENNReal.ofReal (2 * R * (C₁ * P) + 2 * (C₂ * P)) * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h5 : C₂ * P ≤ C₂ * (R * P) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0.le (by linarith)) hC₂
        linarith

/-! ### The error between the points of the grid -/

/-- The sum over the octaves of the integrals over the apertures of the derivatives. -/
private noncomputable def errorSum {n : ℕ} (φ : ℝ → ℝ) (R p : ℝ) (J s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) : ℝ≥0∞ :=
  ∑ j ∈ J, ∫⁻ b in Ioc (1 : ℝ) 2, ‖rectDeriv φ R s f j b z‖ₑ ^ p

private theorem measurable_errorPart {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (R p : ℝ)
    (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) (j : ℤ) :
    Measurable fun q : Spacetime n × ℝ => ‖rectDeriv φ R s f j q.2 q.1‖ₑ ^ p :=
  (((measurable_rectDeriv hφ R s f j).comp measurable_swap).enorm).pow_const p

private theorem measurable_errorSum {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (R p : ℝ)
    (J s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) : Measurable (errorSum φ R p J s f) :=
  Finset.measurable_fun_sum J fun j _ => (measurable_errorPart hφ R p s f j).lintegral_prod_right'

private theorem errorSum_lp {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R p : ℝ} (hp : 0 < p)
    (J s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)) {K : ℝ≥0∞}
    (hK : ∀ j, ∀ b ∈ Icc (1 : ℝ) 2, lpNorm p (fun z => ‖rectDeriv φ R s f j b z‖ₑ) volume ≤ K) :
    lpNorm p (fun z => errorSum φ R p J s f z ^ (1 / p)) volume ≤ (J.card : ℝ≥0∞) ^ (1 / p) * K := by
  refine lpNorm_le_of_rpow hp ?_
  have h1 : ∀ z, (errorSum φ R p J s f z ^ (1 / p)) ^ p = errorSum φ R p J s f z := fun z => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp only [h1]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]
  simp only [errorSum]
  rw [lintegral_finsetSum J fun j _ => (measurable_errorPart hφ R p s f j).lintegral_prod_right',
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  rw [lintegral_lintegral_swap (measurable_errorPart hφ R p s f j).aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioc (1 : ℝ) 2, K ^ p := by
        refine setLIntegral_mono' measurableSet_Ioc fun b hb => ?_
        rw [← lpNorm_rpow hp]
        exact ENNReal.rpow_le_rpow (hK j b ⟨hb.1.le, hb.2⟩) hp.le
    _ = K ^ p := by
        rw [setLIntegral_const, Real.volume_Ioc]
        norm_num

/-! ### The grid -/

/-- The points `1 + i/H`, `0 ≤ i ≤ H`. -/
private noncomputable def grid (H : ℕ) : Finset ℝ :=
  (Finset.range (H + 1)).image fun i : ℕ => 1 + (i : ℝ) / H

private theorem card_grid (H : ℕ) : (grid H).card ≤ H + 1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

private theorem grid_mem {H : ℕ} (hH : 0 < H) {a : ℝ} (ha : a ∈ grid H) : a ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 : (i : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h2 : (i : ℝ) / H ≤ 1 := (div_le_one hH0).2 h1
  have h3 : 0 ≤ (i : ℝ) / H := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem exists_grid {H : ℕ} (hH : 0 < H) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) :
    ∃ b ∈ grid H, b ≤ a ∧ a - b ≤ 1 / H := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have h0 : 0 ≤ (a - 1) * H := mul_nonneg (by linarith [ha.1]) hH0.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((a - 1) * H)
  set i := ⌊(a - 1) * H⌋₊ with hi
  refine ⟨1 + (i : ℝ) / H, Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩, ?_, ?_⟩
  · have h3 : (i : ℝ) ≤ H := h1.trans (mul_le_of_le_one_left hH0.le (by linarith [ha.2]))
    exact Nat.lt_succ_iff.2 (by exact_mod_cast h3)
  · have := (div_le_iff₀ hH0).2 h1
    linarith
  · have h4 : a - 1 ≤ ((i : ℝ) + 1) / H := ((lt_div_iff₀ hH0).2 h2).le
    rw [add_div] at h4
    linarith

/-- All apertures against the grid and the error. -/
private theorem sup_le_grid {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p : ℝ} (hp : 1 < p) (R : ℝ) (J : Finset ℤ)
    {A : Finset ℝ} (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) {H : ℕ} (hH : 0 < H) (s : Finset ℤ)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    (⨆ q ∈ J ×ˢ A, ‖rectOp φ R s f q.1 q.2 z‖ₑ) ≤
      (⨆ q ∈ J ×ˢ grid H, ‖rectOp φ R s f q.1 q.2 z‖ₑ) +
        ENNReal.ofReal (1 / H) ^ (1 - 1 / p) * errorSum φ R p J s f z ^ (1 / p) := by
  refine iSup₂_le fun q hq => ?_
  obtain ⟨hj, ha⟩ := Finset.mem_product.1 hq
  obtain ⟨b, hb, hba, hab⟩ := exists_grid hH (hA _ ha)
  refine (enorm_le_of_hasDerivAt hp (fun b hb => hasDerivAt_rectOp hφ hs R s f q.1 z hb)
    (continuousOn_rectDeriv hφ hs R s f q.1 z) (grid_mem hH hb).1 hba (hA _ ha).2 hab).trans ?_
  refine add_le_add ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _)
  · exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ grid H) => ‖rectOp φ R s f q.1 q.2 z‖ₑ)
      (q.1, b) (Finset.mem_product.2 ⟨hj, hb⟩)
  · exact Finset.single_le_sum
      (f := fun j => ∫⁻ b in Ioc (1 : ℝ) 2, ‖rectDeriv φ R s f j b z‖ₑ ^ p) (fun _ _ => zero_le) hj

/-- Finitely many scales. -/
private theorem finite_bound {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ (s : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
      lpNorm p (fun z => ⨆ q ∈ J ×ˢ A, ‖rectOp φ R s f q.1 q.2 z‖ₑ) volume ≤
        ENNReal.ofReal (C * rootLog J.card * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1 - 1 / p))
  rw [div_le_iff₀ hθ] at hN
  obtain ⟨C₀, hC₀, h₀⟩ := grid_lp hn hφ hs hp hp2 (half_pos hε)
  obtain ⟨C₁, hC₁, h₁⟩ := deriv_lp hn hφ hs hp hp2 (half_pos hε)
  obtain ⟨C₂, hC₂, h₂⟩ := rootLog_grid N (half_pos hε)
  have hL0 := rootLog_pos 0
  refine ⟨C₀ * C₂ + C₁ / rootLog 0, by positivity, fun R hR J A hA s f => ?_⟩
  have hR0 : 0 < R := by linarith
  set H := gridSize N J.card R with hHdef
  have hH : 0 < H := gridSize_pos N J.card hR
  set γ := ((n : ℝ) + 1) * (1 / p - 1 / 2) with hγ
  set P := R ^ (γ + ε / 2) with hP
  have hP0 : 0 < P := by positivity
  have hRε : 1 ≤ R ^ (ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hPε : P * R ^ (ε / 2) = R ^ (γ + ε) := by
    rw [hP, ← Real.rpow_add hR0]
    congr 1
    ring
  have hL := rootLog_pos J.card
  have hL1 : rootLog 0 ≤ rootLog J.card := rootLog_mono (Nat.zero_le _)
  -- the grid
  have t₁ := h₀ R hR J (grid H) (fun a ha => grid_mem hH ha) s f
  have t₁' : C₀ * rootLog (J.card * (grid H).card) * P ≤ C₀ * C₂ * rootLog J.card * R ^ (γ + ε) := by
    have h3 : rootLog (J.card * (grid H).card) ≤ C₂ * rootLog J.card * R ^ (ε / 2) :=
      (rootLog_mono (Nat.mul_le_mul_left _ (card_grid H))).trans (h₂ J.card R hR)
    calc _ ≤ C₀ * (C₂ * rootLog J.card * R ^ (ε / 2)) * P := by gcongr
      _ = C₀ * C₂ * rootLog J.card * (P * R ^ (ε / 2)) := by ring
      _ = _ := by rw [hPε]
  -- the error
  have t₂ := errorSum_lp hφ hp0 J s f fun j b hb => h₁ R hR j b hb s f
  have t₂' : (1 / (H : ℝ)) ^ (1 - 1 / p) * ((J.card : ℝ) ^ (1 / p) * (C₁ * (R * P))) ≤
      C₁ / rootLog 0 * rootLog J.card * R ^ (γ + ε) := by
    have h3 := grid_error hp hN J.card hR
    calc _ = (1 / (H : ℝ)) ^ (1 - 1 / p) * (J.card : ℝ) ^ (1 / p) * R * (C₁ * P) := by ring
      _ ≤ 1 * (C₁ * P) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (rootLog J.card / rootLog 0) * (C₁ * (P * R ^ (ε / 2))) :=
          mul_le_mul ((one_le_div hL0).2 hL1)
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hP0.le hRε) hC₁) (by positivity)
            (by positivity)
      _ = _ := by rw [hPε]; ring
  have m₁ : Measurable fun z => ⨆ q ∈ J ×ˢ grid H, ‖rectOp φ R s f q.1 q.2 z‖ₑ :=
    Measurable.biSup _ (J ×ˢ grid H).countable_toSet fun q _ =>
      (measurable_slice _ R s f q.1 q.2).enorm
  have m₂ : Measurable fun z => errorSum φ R p J s f z ^ (1 / p) :=
    (measurable_errorSum hφ R p J s f).pow_const _
  have e₂ : ENNReal.ofReal (1 / H) ^ (1 - 1 / p) * ((J.card : ℝ≥0∞) ^ (1 / p) *
      (ENNReal.ofReal (C₁ * (R * P)) * eLpNorm f (ENNReal.ofReal p) volume)) =
      ENNReal.ofReal ((1 / (H : ℝ)) ^ (1 - 1 / p) * ((J.card : ℝ) ^ (1 / p) * (C₁ * (R * P)))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le, ← ENNReal.ofReal_natCast J.card,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc (_ ^ _)]
  calc _ ≤ _ := lpNorm_mono hp0.le fun z => sup_le_grid hφ hs hp R J hA hH s f z
    _ ≤ _ := lpNorm_add_le hp.le m₁.aemeasurable (m₂.const_mul _).aemeasurable
    _ ≤ ENNReal.ofReal (C₀ * C₂ * rootLog J.card * R ^ (γ + ε)) * eLpNorm f (ENNReal.ofReal p) volume +
        ENNReal.ofReal (C₁ / rootLog 0 * rootLog J.card * R ^ (γ + ε)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
        refine add_le_add (t₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal t₁') _)) ?_
        rw [lpNorm_const_mul hp0 _ m₂.aemeasurable]
        refine (mul_le_mul_right t₂ _).trans ?_
        rw [e₂]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal t₂') _
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-! ### All scales -/

private theorem coneHeight_rectPoint {n : ℕ} (j : ℤ) (a : ℝ) (w : Spacetime n) :
    coneHeight a (rectPoint j 0 w) = coneHeight ((2 : ℝ) ^ j * a) w := by
  have h : (0 : ℝ) < 2 ^ j := by positivity
  rw [coneHeight, coneHeight, ← norm_spatial, ← norm_spatial, spatial_rectPoint, temporal_rectPoint,
    norm_smul, Real.norm_of_nonneg (by positivity), add_zero, neg_zero, zpow_zero, one_mul, zpow_neg,
    mul_pow, inv_pow, mul_assoc (_ ^ j), mul_pow (_ ^ j), inv_mul_eq_div, div_div]

private theorem tendsto_rectOp {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) (R : ℝ) (j : ℤ) {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2)
    (f : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    Tendsto (fun M : ℕ => rectOp φ R (Finset.Icc (-(M : ℤ)) M) f j a z) atTop
      (𝓝 (symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ j * a)) f z)) := by
  obtain ⟨M, hM⟩ := profile_bound hφ hs
  have hM' : ∀ y, |shellProfile φ R y| ≤ M := fun y => hM _
  have hm : Measurable (shellProfile φ R) :=
    hφ.continuous.measurable.comp (measurable_const.mul measurable_id)
  have hc : ∀ (k : ℤ) (w : Spacetime n), cutSym (shellProfile φ R) j k a w =
      dilateSymbol (coneFamily (shellProfile φ R) a) k (rectPoint j 0 w) := fun k w => by
    rw [← rectSymbol_eq_cutSym _ _ _ ha, rectSymbol_eq_dilate]
  have h1 : ∀ t : Finset ℤ, rectOp φ R t f j a z =
      symbolOp (fun w => ∑ k ∈ t, cutSym (shellProfile φ R) j k a w) f z := fun t =>
    (Octave.symbolOp_sum t (fun k _ => measurable_cutSym_slice hm j k a)
      (fun k _ => ⟨M, norm_cutSym_le hM' j k a⟩) f z).symm
  simp only [h1]
  refine Octave.tendsto_symbolOp (M := M)
    (fun i => Finset.measurable_fun_sum _ fun k _ => measurable_cutSym_slice hm j k a)
    (fun i w => ?_) ?_ f z
  · simp only [hc]
    exact Octave.norm_sum_dilate_le hM' ha _ _
  · filter_upwards [Octave.ae_temporal_ne_zero n] with w hw
    simp only [hc]
    have h2 : temporal (rectPoint j 0 w) ≠ 0 := by
      rw [temporal_rectPoint]
      exact mul_ne_zero (by positivity) hw
    have h3 := (hasSum_dilate_coneFamily (shellProfile φ R) ha h2).comp tendsto_Icc_int
    rw [coneHeight_rectPoint] at h3
    exact h3

end ShellsLt

/-- The maximal function over the apertures `2^j a`, `j ∈ J`, `a ∈ A`, of one shell. -/
theorem shell_lt_two {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ (J : Finset ℤ) (A : Finset ℝ),
      (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) → ∀ f : 𝓢(Spacetime n, ℂ),
      lpNorm p (fun z => ⨆ j ∈ J, ⨆ a ∈ A,
        ‖symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ j * a)) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * rootLog J.card * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) *
            eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := ShellsLt.finite_bound hn hφ hs hp hp2 hε
  refine ⟨C, hC, fun R hR J A hA f => ?_⟩
  have h1 := lpNorm_iSup_le_of_tendsto (μ := volume) hp0 (J ×ˢ A)
    (F := fun (M : ℕ) (q : ℤ × ℝ) z => ShellsLt.rectOp φ R (Finset.Icc (-(M : ℤ)) M) f q.1 q.2 z)
    (F₀ := fun q => symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ q.1 * q.2)) f)
    (fun M q _ => ShellsLt.measurable_slice _ R _ f q.1 q.2)
    (fun q hq z => ShellsLt.tendsto_rectOp hφ hs R q.1 (hA _ (Finset.mem_product.1 hq).2) f z)
    (fun M => h R hR J A hA _ f)
  refine (lpNorm_mono hp0.le fun z => ?_).trans h1
  refine iSup₂_le fun j hj => iSup₂_le fun a ha => ?_
  exact le_iSup₂ (f := fun (q : ℤ × ℝ) (_ : q ∈ J ×ˢ A) =>
    ‖symbolOp (heightSymbol (shellProfile φ R) ((2 : ℝ) ^ q.1 * q.2)) f z‖ₑ) (j, a)
    (Finset.mem_product.2 ⟨hj, ha⟩)

end ConeMultiplier
