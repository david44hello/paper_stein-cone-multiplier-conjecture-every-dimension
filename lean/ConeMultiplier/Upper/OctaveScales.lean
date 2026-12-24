/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.FamilyTwo
public import ConeMultiplier.Upper.FamilySharp
public import ConeMultiplier.Upper.ConeEnergy
public import ConeMultiplier.Upper.ConeKernel
public import ConeMultiplier.Upper.OctaveSymbol
public import ConeMultiplier.Upper.OctaveLimit

/-!
# One octave of apertures: from one scale to all scales
-/

@[expose] public section

namespace ConeMultiplier.Octave

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- `j` is smaller than any power of `2^j`. -/
theorem natCast_le_rpow {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    (j : ℝ) ≤ 1 / (ε * Real.log 2) * ((2 : ℝ) ^ j) ^ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.log_le_rpow_div (x := (2 : ℝ) ^ j) (by positivity) hε
  rw [Real.log_pow] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hε] at h
  linarith

/-- The constants of `family_sharp` for a shell of width `2^{-j}`. -/
theorem constants_le {D b K s ε c : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hε : 0 < ε) (L₀ e j : ℕ) (hc : (j : ℝ) ≤ c * ((2 : ℝ) ^ j) ^ ε) :
    D * (1 + b + ((L₀ + 1 + e * j : ℕ) : ℝ) * (K * ((2 : ℝ) ^ j) ^ s)) ≤
      D * (1 + b + (L₀ + 1 + e * c) * K) * ((2 : ℝ) ^ j) ^ (s + ε) := by
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h0 : (0 : ℝ) < 2 ^ j := by positivity
  have hs1 : 1 ≤ ((2 : ℝ) ^ j) ^ s := Real.one_le_rpow h1 hs
  have hε1 : 1 ≤ ((2 : ℝ) ^ j) ^ ε := Real.one_le_rpow h1 hε.le
  set u := ((2 : ℝ) ^ j) ^ s
  set v := ((2 : ℝ) ^ j) ^ ε
  rw [Real.rpow_add h0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  have h2 : ((L₀ + 1 + e * j : ℕ) : ℝ) ≤ (L₀ + 1 + e * c) * v := by
    push_cast
    have h3 : (L₀ + 1 : ℝ) ≤ (L₀ + 1) * v := le_mul_of_one_le_right (by positivity) hε1
    have h4 : (e : ℝ) * j ≤ e * (c * v) := mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  have h3 : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hs1 hε1
  have h4 : 1 + b ≤ (1 + b) * (u * v) := le_mul_of_one_le_right (by linarith) h3
  have h5 : ((L₀ + 1 + e * j : ℕ) : ℝ) * (K * u) ≤ (L₀ + 1 + e * c) * v * (K * u) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  calc _ ≤ (1 + b) * (u * v) + (L₀ + 1 + e * c) * v * (K * u) := add_le_add h4 h5
    _ = _ := by ring

/-- The bound for finitely many scales, uniform in the set of the scales, for all widths. -/
theorem finite_scales (n : ℕ) {p : ℝ} (hp : 2 < p) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : ∀ y, φ y ≠ 0 → 1 / 8 < y ∧ y < 2) {K s ε : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (A : Finset ℝ), (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      (∀ f : 𝓢(Spacetime n, ℂ),
        lpNorm p (fun z => ⨆ a ∈ A, ‖symbolOp (coneFamily (shellProfile φ (2 ^ j)) a) f z‖ₑ) volume ≤
          ENNReal.ofReal (K * ((2 : ℝ) ^ j) ^ s) * eLpNorm f (ENNReal.ofReal p) volume) →
      ∀ (t : Finset ℤ) (f : 𝓢(Spacetime n, ℂ)),
        lpNorm p (fun z => ⨆ a ∈ A,
            ‖∑ k ∈ t, symbolOp (dilateSymbol (coneFamily (shellProfile φ (2 ^ j)) a) k) f z‖ₑ) volume ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (s + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hφ0 : ∀ y, y ≤ 0 → φ y = 0 := fun y hy => by
    by_contra h
    linarith [(hφs y h).1]
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2))
    fun y hy => by_contra fun h => hy ⟨(hφs y h).1.le, (hφs y h).2.le⟩
  obtain ⟨C₁, e, hC₁, hker⟩ := coneFamily_kernel_bound n hφ hφc hφ0
  obtain ⟨C₂, hC₂, hen⟩ := coneFamily_energy n hφ hφs
  obtain ⟨D, hD, hsharp⟩ := family_sharp (d := n + 1) hp 3
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt C₁ (one_lt_two : (1 : ℝ) < 2)
  set b := √((2 * (3 : ℕ) + 1) * (C₂ + 2 * √(C₂ * C₂))) with hb
  set c := 1 / (ε * Real.log 2) with hc
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 ≤ c := by positivity
  refine ⟨D.toReal * (1 + b + (L₀ + 1 + e * c) * K), by positivity, fun j A hA hone t f => ?_⟩
  have hR : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hR0 : (0 : ℝ) < 2 ^ j := by positivity
  have hfam : SymbolFamily 3 (coneFamily (n := n) (shellProfile φ (2 ^ j))) :=
    symbolFamily_coneFamily (hφ.comp (contDiff_const.mul contDiff_id))
      fun y hy => hφ0 _ (mul_nonpos_of_nonneg_of_nonpos hR0.le hy)
  have hL : C₁ * ((2 : ℝ) ^ j) ^ e ≤ 2 ^ (L₀ + 1 + e * j) := by
    calc _ ≤ (2 : ℝ) ^ L₀ * (2 ^ j) ^ e := mul_le_mul_of_nonneg_right hL₀.le (by positivity)
      _ = 2 ^ (L₀ + e * j) := by rw [← pow_mul, ← pow_add, mul_comm j e]
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  have htwo := fun (t : Finset ℤ) (g : ℤ → Space (n + 1) → ℂ) hg1 hg2 hg3 =>
    family_two hfam (fun w => (hen _ hR w).1) (fun w => (hen _ hR w).2.1)
      (fun w => (hen _ hR w).2.2) hA t (g := g) hg1 hg2 hg3
  rw [show C₂ / (2 : ℝ) ^ j * (C₂ * 2 ^ j) = C₂ * C₂ by field_simp] at htwo
  have h := hsharp _ hfam A (C₁ * ((2 : ℝ) ^ j) ^ e) (L₀ + 1 + e * j) (by positivity) (by omega) hL
    (fun a ha z => (hker _ hR a (hA a ha) z).1) (fun a ha z => (hker _ hR a (hA a ha) z).2)
    (ENNReal.ofReal b) (ENNReal.ofReal (K * ((2 : ℝ) ^ j) ^ s)) ENNReal.ofReal_ne_top
    htwo hone t f
  refine h.trans (mul_le_mul_left ?_ _)
  have hconst := constants_le (D := D.toReal) (b := b) ENNReal.toReal_nonneg (Real.sqrt_nonneg _) hK hs
    hε L₀ e j (natCast_le_rpow hε j)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hconst)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (p := ((L₀ + 1 + e * j : ℕ) : ℝ)) (by positivity),
    ENNReal.ofReal_natCast]

/-- The sum over all scales. -/
theorem all_scales {n : ℕ} {p : ℝ} (hp : 0 < p) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {M : ℝ}
    (hM : ∀ y, |Φ y| ≤ M) (hsum : ∀ a ∈ Icc (1 : ℝ) 2, ∀ w : Spacetime n, temporal w ≠ 0 →
      HasSum (fun k : ℤ => dilateSymbol (coneFamily Φ a) k w) ((Φ (coneHeight a w) : ℝ) : ℂ))
    {A : Finset ℝ} (hA : ∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) (f : 𝓢(Spacetime n, ℂ)) {B : ℝ≥0∞}
    (hB : ∀ t : Finset ℤ, lpNorm p (fun z => ⨆ a ∈ A,
      ‖∑ k ∈ t, symbolOp (dilateSymbol (coneFamily Φ a) k) f z‖ₑ) volume ≤ B) :
    lpNorm p (fun z => ⨆ a ∈ A,
      ‖symbolOp (fun w => ((Φ (coneHeight a w) : ℝ) : ℂ)) f z‖ₑ) volume ≤ B := by
  refine lpNorm_sup_le_of_tendsto hp (l := (atTop : Filter (Finset ℤ))) A
    (F := fun t a z => ∑ k ∈ t, symbolOp (dilateSymbol (coneFamily Φ a) k) f z)
    (fun t a => Finset.measurable_sum _ fun k _ => (continuous_symbolOp _ _).measurable)
    (fun a ha z => ?_) hB
  have ha' := hA a ha
  have h1 : ∀ t : Finset ℤ, ∑ k ∈ t, symbolOp (dilateSymbol (coneFamily Φ a) k) f z =
      symbolOp (fun w => ∑ k ∈ t, dilateSymbol (coneFamily Φ a) k w) f z := fun t => by
    refine (symbolOp_sum t (fun k _ => measurable_dilate hΦ ha' k) (fun k _ => ⟨M, fun w => ?_⟩) f z).symm
    simpa using norm_sum_dilate_le hM ha' {k} w
  simp only [h1]
  refine tendsto_symbolOp (M := M)
    (fun t => Finset.measurable_sum _ fun k _ => measurable_dilate hΦ ha' k)
    (fun t w => norm_sum_dilate_le hM ha' t w) ?_ f z
  filter_upwards [ae_temporal_ne_zero n] with w hw
  exact hsum a ha' w hw

end ConeMultiplier.Octave
