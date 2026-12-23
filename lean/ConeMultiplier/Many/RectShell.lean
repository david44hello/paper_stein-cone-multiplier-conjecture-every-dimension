/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Many.RectTwo
public import ConeMultiplier.Many.RectNear
public import ConeMultiplier.Many.Dominate
public import ConeMultiplier.Many.ShellKernel
public import ConeMultiplier.Many.Interpolate
public import ConeMultiplier.Upper.ConeEnergy
public import ConeMultiplier.Upper.FamilyTwo

/-!
# The shells in all rectangles, `1 < p ≤ 2` (the estimate below the square integrable exponent)
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-! ## The square function as an operator on functions with values in `ℓ²(S)` -/

private theorem continuous_shellKernel (n : ℕ) (φ : ℝ → ℝ) (R a : ℝ) :
    Continuous (shellKernel n φ R a) :=
  continuous_fourierInv_any _

private theorem bdd_shellKernel (n : ℕ) (φ : ℝ → ℝ) (R a : ℝ) :
    BddAbove (range fun z => ‖shellKernel n φ R a z‖) := by
  refine ⟨∫ w, ‖coneFamily (n := n) (shellProfile φ R) a w‖, ?_⟩
  rintro _ ⟨z, rfl⟩
  change ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤ _
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

private theorem continuous_rectKernel {n : ℕ} {K : Spacetime n → ℂ} (hK : Continuous K) (j k : ℤ) :
    Continuous (rectKernel K j k) := by
  have h : rectKernel K j k = fun z => (((rectVol n j k)⁻¹ : ℝ) : ℂ) * K (rectDil n j k z) :=
    funext fun z => rectKernel_eq K j k z
  rw [h]
  exact continuous_const.mul (hK.comp (rectDil n j k).continuous)

private theorem bdd_rectKernel {n : ℕ} {K : Spacetime n → ℂ} (hK : BddAbove (range fun z => ‖K z‖))
    (j k : ℤ) : BddAbove (range fun z => ‖rectKernel K j k z‖) := by
  obtain ⟨B, hB⟩ := hK
  refine ⟨‖(((rectVol n j k)⁻¹ : ℝ) : ℂ)‖ * B, ?_⟩
  rintro _ ⟨z, rfl⟩
  change ‖rectKernel K j k z‖ ≤ _
  rw [rectKernel_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB ⟨_, rfl⟩) (norm_nonneg _)

/-- The square function is measurable. -/
private theorem measurable_rectSquare {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ)
    (S : Finset (ℤ × ℤ)) {g : ℤ × ℤ → Spacetime n → ℂ} (hg : ∀ q, Integrable (g q)) :
    Measurable (rectSquare φ R A S g) := by
  unfold rectSquare
  refine (Finset.measurable_fun_sum S fun q _ => ?_).pow_const _
  refine (Measurable.biSup _ A.countable_toSet fun a _ => ?_).pow_const _
  exact (continuous_convolveKernel (hg q)
    (continuous_rectKernel (continuous_shellKernel n φ R a) q.1 q.2)
    (bdd_rectKernel (bdd_shellKernel n φ R a) q.1 q.2)).measurable.enorm

private theorem convolve_add {d : ℕ} {K : Space d → ℂ} (hK : Continuous K)
    (hB : BddAbove (range fun z => ‖K z‖)) {g h : Space d → ℂ} (hg : Integrable g)
    (hh : Integrable h) (z : Space d) :
    convolveKernel K (g + h) z = convolveKernel K g z + convolveKernel K h z := by
  unfold convolveKernel
  simp only [Pi.add_apply, add_smul]
  exact integral_add (integrable_convolveKernel_integrand hg hK hB z)
    (integrable_convolveKernel_integrand hh hK hB z)

/-- The square function is subadditive. -/
private theorem rectSquare_add_le {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ)
    (S : Finset (ℤ × ℤ)) {g h : ℤ × ℤ → Spacetime n → ℂ} (hg : ∀ q, Integrable (g q))
    (hh : ∀ q, Integrable (h q)) (z : Spacetime n) :
    rectSquare φ R A S (fun q => g q + h q) z ≤ rectSquare φ R A S g z + rectSquare φ R A S h z := by
  unfold rectSquare
  refine le_trans (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun q _ =>
    ENNReal.rpow_le_rpow ?_ zero_le_two) (by norm_num)) (ENNReal.Lp_add_le S
      (fun q => ⨆ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ)
      (fun q => ⨆ a ∈ A, ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (h q) z‖ₑ)
      one_le_two)
  refine iSup₂_le fun a ha => ?_
  change ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q + h q) z‖ₑ ≤ _
  rw [convolve_add (continuous_rectKernel (continuous_shellKernel n φ R a) q.1 q.2)
    (bdd_rectKernel (bdd_shellKernel n φ R a) q.1 q.2) (hg q) (hh q)]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun a (_ : a ∈ A) =>
      ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (g q) z‖ₑ) a ha
  · exact le_iSup₂ (f := fun a (_ : a ∈ A) =>
      ‖convolveKernel (rectKernel (shellKernel n φ R a) q.1 q.2) (h q) z‖ₑ) a ha

/-- The components of a function with values in `ℓ²(S)`, and `0` outside of `S`. -/
private noncomputable def component {n : ℕ} (S : Finset (ℤ × ℤ))
    (G : Spacetime n → EuclideanSpace ℂ S) (q : ℤ × ℤ) (z : Spacetime n) : ℂ :=
  if h : q ∈ S then G z ⟨q, h⟩ else 0

private theorem component_mem {n : ℕ} {S : Finset (ℤ × ℤ)} (G : Spacetime n → EuclideanSpace ℂ S)
    {q : ℤ × ℤ} (h : q ∈ S) : component S G q = fun z => G z ⟨q, h⟩ :=
  funext fun _ => dite_eq_left h

private theorem component_notMem {n : ℕ} {S : Finset (ℤ × ℤ)}
    (G : Spacetime n → EuclideanSpace ℂ S) {q : ℤ × ℤ} (h : q ∉ S) :
    component S G q = fun _ => 0 :=
  funext fun _ => dite_eq_right h

private theorem component_measurable {n : ℕ} {S : Finset (ℤ × ℤ)}
    {G : Spacetime n → EuclideanSpace ℂ S} (hG : Measurable G) (q : ℤ × ℤ) :
    Measurable (component S G q) := by
  by_cases h : q ∈ S
  · rw [component_mem G h]
    have h1 : Continuous fun v : EuclideanSpace ℂ S => v ⟨q, h⟩ := by fun_prop
    exact h1.measurable.comp hG
  · rw [component_notMem G h]
    exact measurable_const

private theorem component_integrable {n : ℕ} {S : Finset (ℤ × ℤ)}
    {G : Spacetime n → EuclideanSpace ℂ S} (hG : Integrable G) (q : ℤ × ℤ) :
    Integrable (component S G q) := by
  by_cases h : q ∈ S
  · rw [component_mem G h]
    exact hG.eval_piLp ⟨q, h⟩
  · rw [component_notMem G h]
    exact integrable_zero _ _ _

private theorem component_bdd {n : ℕ} {S : Finset (ℤ × ℤ)}
    {G : Spacetime n → EuclideanSpace ℂ S} (hG : ∃ B : ℝ, ∀ z, ‖G z‖ ≤ B) (q : ℤ × ℤ) :
    ∃ B : ℝ, ∀ z, ‖component S G q z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hG
  refine ⟨B, fun z => ?_⟩
  by_cases h : q ∈ S
  · rw [component_mem G h]
    exact (PiLp.norm_apply_le (G z) ⟨q, h⟩).trans (hB z)
  · rw [component_notMem G h, norm_zero]
    exact (norm_nonneg _).trans (hB z)

private theorem component_add {n : ℕ} (S : Finset (ℤ × ℤ)) (G H : Spacetime n → EuclideanSpace ℂ S) :
    component S (fun z => G z + H z) = fun q => component S G q + component S H q := by
  funext q z
  by_cases h : q ∈ S <;> simp [component, h]

/-- The norm of `ℓ²(S)` is the square function. -/
private theorem enorm_euclidean_rpow {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (s : ℝ) :
    ‖v‖ₑ ^ s = (∑ i, ‖v i‖ₑ ^ (2 : ℝ)) ^ (s / 2) := by
  have h : ‖v‖ₑ ^ (2 : ℝ) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
    simp only [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  rw [← h, ← ENNReal.rpow_mul, mul_div_cancel₀ s two_ne_zero]

private theorem sum_component {n : ℕ} {S : Finset (ℤ × ℤ)} (G : Spacetime n → EuclideanSpace ℂ S)
    (z : Spacetime n) (s : ℝ) :
    (∑ q ∈ S, ‖component S G q z‖ₑ ^ (2 : ℝ)) ^ (s / 2) = ‖G z‖ₑ ^ s := by
  rw [enorm_euclidean_rpow, ← Finset.sum_coe_sort S]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_mem G i.2]

open Classical in
/-- The square function as an operator on functions with values in `ℓ²(S)`. It is `∞` for
functions that are not integrable, so that it is subadditive on all functions. -/
private noncomputable def squareOp {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ) (S : Finset (ℤ × ℤ))
    (G : Spacetime n → EuclideanSpace ℂ S) (z : Spacetime n) : ℝ≥0∞ :=
  if Integrable G then rectSquare φ R A S (component S G) z else ⊤

private theorem squareOp_of_integrable {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ)
    {S : Finset (ℤ × ℤ)} {G : Spacetime n → EuclideanSpace ℂ S} (hG : Integrable G) :
    squareOp φ R A S G = rectSquare φ R A S (component S G) :=
  funext fun _ => ite_eq_left hG

private theorem squareOp_of_not {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ)
    {S : Finset (ℤ × ℤ)} {G : Spacetime n → EuclideanSpace ℂ S} (hG : ¬ Integrable G) :
    squareOp φ R A S G = fun _ => ⊤ :=
  funext fun _ => ite_eq_right hG

private theorem squareOp_add_le {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ) (S : Finset (ℤ × ℤ))
    (G H : Spacetime n → EuclideanSpace ℂ S) (z : Spacetime n) :
    squareOp φ R A S (fun y => G y + H y) z ≤ squareOp φ R A S G z + squareOp φ R A S H z := by
  by_cases hG : Integrable G
  · by_cases hH : Integrable H
    · have hGH : Integrable fun y => G y + H y := hG.add hH
      rw [squareOp_of_integrable φ R A hG, squareOp_of_integrable φ R A hH,
        squareOp_of_integrable φ R A hGH, component_add]
      exact rectSquare_add_le φ R A S (component_integrable hG) (component_integrable hH) z
    · rw [squareOp_of_not φ R A hH]
      simp
  · rw [squareOp_of_not φ R A hG]
    simp

private theorem aemeasurable_squareOp {n : ℕ} (φ : ℝ → ℝ) (R : ℝ) (A : Finset ℝ)
    (S : Finset (ℤ × ℤ)) (G : Spacetime n → EuclideanSpace ℂ S) :
    AEMeasurable (squareOp φ R A S G) := by
  by_cases hG : Integrable G
  · rw [squareOp_of_integrable φ R A hG]
    exact (measurable_rectSquare φ R A S (component_integrable hG)).aemeasurable
  · rw [squareOp_of_not φ R A hG]
    exact aemeasurable_const

/-! ## The exponents -/

/-- For `r > 1` close to `1` the interpolation between `L^r` and `L²` costs an arbitrarily small
power more than `(n+1)(1/p - 1/2)`. Here `κ = 1 - θ`. -/
private theorem exists_exponents (n : ℕ) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ r κ : ℝ, 1 < r ∧ r < p ∧ 0 < κ ∧ κ < 1 ∧ 1 / p = κ / r + (1 - κ) / 2 ∧
      (((n : ℝ) + 1) / 2 + ε / 2) * κ ≤ ((n : ℝ) + 1) * (1 / p - 1 / 2) + ε := by
  have hp0 : 0 < p := by linarith
  set s : ℝ := 1 / p - 1 / 2 with hs
  have hs0 : 0 < s := by
    have := one_div_lt_one_div_of_lt hp0 hp2
    linarith
  have hs1 : s < 1 / 2 := by
    have := one_div_lt_one_div_of_lt one_pos hp
    linarith
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgap : 0 < (1 / (2 * s) - 1) / 2 := by
    have : 1 < 1 / (2 * s) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨η, hη0, hη⟩ := exists_between (lt_min (div_pos hε hn) hgap)
  have hη1 : η * ((n : ℝ) + 1) < ε := (lt_div_iff₀ hn).1 (hη.trans_le (min_le_left _ _))
  have hκ1 : 2 * s * (1 + η) < 1 := by
    have h1 : 1 + η < 1 / (2 * s) := by
      have := hη.trans_le (min_le_right _ _)
      linarith
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * s)).1 h1
    linarith
  have hinv : 1 / (2 * (1 + η) / (2 + η)) = 1 / (2 * (1 + η)) + 1 / 2 := by
    field_simp
    ring
  have hr0 : 0 < 2 * (1 + η) / (2 + η) := by positivity
  refine ⟨2 * (1 + η) / (2 + η), 2 * s * (1 + η), ?_, ?_, by positivity, hκ1, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · refine (one_div_lt_one_div hp0 hr0).1 ?_
    rw [hinv]
    have h1 : s < 1 / (2 * (1 + η)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · have h1 : 2 * s * (1 + η) / (2 * (1 + η) / (2 + η)) = s * (2 + η) := by
      field_simp
    rw [h1, show 1 / p = s + 1 / 2 by rw [hs]; ring]
    ring
  · have h1 : ((n : ℝ) + 1) * s * η ≤ ε / 2 := by nlinarith
    have h2 : ε / 2 * (2 * s * (1 + η)) ≤ ε / 2 := mul_le_of_le_one_right (by positivity) hκ1.le
    nlinarith

/-- The constant of the interpolation. -/
private theorem constant_le {C : ℝ≥0} {C₀ C₁ R u v κ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    (huv : u * κ ≤ v) :
    (C : ℝ≥0∞) * ((Real.toNNReal (C₀ * R ^ u) : ℝ≥0) : ℝ≥0∞) ^ κ *
        ((Real.toNNReal C₁ : ℝ≥0) : ℝ≥0∞) ^ (1 - κ) ≤
      ENNReal.ofReal (C * C₀ ^ κ * C₁ ^ (1 - κ) * R ^ v) := by
  have hR0 : 0 < R := by linarith
  have hRu : 0 < R ^ u := Real.rpow_pos_of_pos hR0 _
  change (C : ℝ≥0∞) * ENNReal.ofReal (C₀ * R ^ u) ^ κ * ENNReal.ofReal C₁ ^ (1 - κ) ≤ _
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hC₁,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hC₀.le hRu.le, ← Real.rpow_mul hR0.le]
  have h := Real.rpow_le_rpow_of_exponent_le hR huv
  calc (C : ℝ) * (C₀ ^ κ * R ^ (u * κ)) * C₁ ^ (1 - κ)
      = C * C₀ ^ κ * C₁ ^ (1 - κ) * R ^ (u * κ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ## The estimate -/

/-- **Lemma 2.3.** -/
theorem rectSquare_bound {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ y, φ y ≠ 0 → 1 / 2 < y ∧ y < 2) {p ε : ℝ} (hp : 1 < p) (hp2 : p < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ A : Finset ℝ, (∀ a ∈ A, a ∈ Icc (1 : ℝ) 2) →
      ∀ (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → Spacetime n → ℂ), (∀ q, Measurable (g q)) →
      (∀ q, Integrable (g q)) → (∀ q, ∃ B : ℝ, ∀ z, ‖g q z‖ ≤ B) →
      ∫⁻ z, rectSquare φ R A S g z ^ p ≤
        ENNReal.ofReal (C * R ^ (((n : ℝ) + 1) * (1 / p - 1 / 2) + ε)) ^ p *
          ∫⁻ z, (∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨r, κ, hr1, hrp, hκ0, hκ1, hκ, hpow⟩ := exists_exponents n hp hp2 hε
  obtain ⟨C, hint⟩ := interpolate_two (θ := 1 - κ) hr1.le hrp hp2 ⟨by linarith, by linarith⟩
    (by rw [hκ]; ring)
  obtain ⟨C₀, hC₀, hnear⟩ := rectSquare_near_one hn hφ hs hr1 (half_pos hε)
  obtain ⟨C₁, hC₁, htwo⟩ := rectSquare_two n hφ hs
  refine ⟨C * (C₀ + 1) ^ κ * (C₁ + 1) ^ (1 - κ), by positivity,
    fun R hR A hA S g hgm hgi hgb => ?_⟩
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  set G : Spacetime n → EuclideanSpace ℂ S := fun z => WithLp.toLp 2 fun i => g i z with hG
  have hGc : ∀ q ∈ S, component S G q = g q := fun q hq => by
    rw [component_mem G hq]
  have hGi : Integrable G := Integrable.of_eval_piLp fun i => hgi i
  have hGm : Measurable G := by
    have h1 : Measurable fun (z : Spacetime n) (i : S) => g i z := measurable_pi_iff.2 fun i => hgm i
    exact (PiLp.continuous_toLp 2 fun _ : S => ℂ).measurable.comp h1
  have hGb : ∃ B : ℝ, ∀ z, ‖G z‖ ≤ B := by
    choose B hB using hgb
    refine ⟨√(∑ i : S, B i ^ 2), fun z => ?_⟩
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i z) 2)
  set A₀ : ℝ≥0 := Real.toNNReal ((C₀ + 1) * R ^ (((n : ℝ) + 1) / 2 + ε / 2)) with hA₀
  set A₁ : ℝ≥0 := Real.toNNReal (C₁ + 1) with hA₁
  have h := hint (Spacetime n) (EuclideanSpace ℂ S) volume (squareOp φ R A S) A₀ A₁
    (Real.toNNReal_pos.2 (by positivity)) (Real.toNNReal_pos.2 (by positivity))
    (fun G H _ _ => Eventually.of_forall (squareOp_add_le φ R A S G H))
    (fun G _ => aemeasurable_squareOp φ R A S G)
    (fun G hGm hGi hGb => by
      rw [squareOp_of_integrable φ R A hGi]
      refine (hnear R hR A hA S (component S G) (component_measurable hGm)
        (component_integrable hGi) (component_bdd hGb)).trans ?_
      simp only [sum_component]
      refine mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hr0.le) _
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (fun G hGm hGi hGb => by
      rw [squareOp_of_integrable φ R A hGi]
      refine (htwo R hR A hA S (component S G) (component_measurable hGm)
        (component_integrable hGi) (component_bdd hGb)).trans ?_
      have h2 : ∀ z, ∑ q ∈ S, ‖component S G q z‖ₑ ^ (2 : ℝ) = ‖G z‖ₑ ^ (2 : ℝ) := fun z => by
        rw [← sum_component G z 2, div_self two_ne_zero, ENNReal.rpow_one]
      simp only [h2]
      refine mul_le_mul_left ?_ _
      change _ ≤ ENNReal.ofReal (C₁ + 1) ^ (2 : ℝ)
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      nlinarith)
    G hGm hGi hGb
  rw [squareOp_of_integrable φ R A hGi] at h
  have hsq : rectSquare φ R A S (component S G) = rectSquare φ R A S g := by
    funext z
    unfold rectSquare
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hGc q hq]
  have hsum : ∀ z, ‖G z‖ₑ ^ p = (∑ q ∈ S, ‖g q z‖ₑ ^ (2 : ℝ)) ^ (p / 2) := fun z => by
    rw [← sum_component G z p]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hGc q hq]
  simp only [hsq, hsum, sub_sub_cancel] at h
  refine h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hp0.le) _)
  exact constant_le (by positivity) (by positivity) (by linarith) hpow

end ConeMultiplier
