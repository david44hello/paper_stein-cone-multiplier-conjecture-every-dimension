/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.Defs
public import OAI.Analysis.Fourier.Radial.BRAsymptotic

/-!
# The kernel of the Bochner-Riesz multiplier at infinity, for every order `λ ≥ 0`
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

open OAI.Analysis.Fourier.Radial

variable {n : ℕ}

private theorem ballSymbol_neg (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ballSymbol lam (-ξ) = ballSymbol lam ξ := by
  simp [ballSymbol]

private theorem ballSymbol_zero_apply (ξ : EuclideanSpace ℝ (Fin n)) :
    ballSymbol 0 ξ =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
        (fun _ => (1 : ℝ)) ξ := by
  simp [ballSymbol, Set.indicator, Metric.mem_ball, dist_zero_right]

private theorem ballSymbol_eq_bochnerRiesz_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ballSymbol (n := n) lam =
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1 := by
  funext ξ
  by_cases hξ : ‖ξ‖ < 1
  · have hsq : ‖ξ‖ * ‖ξ‖ ≤ (1 : ℝ) * 1 :=
      mul_le_mul hξ.le hξ.le (norm_nonneg ξ) (by norm_num)
    have hbase : 0 ≤ 1 - ‖ξ‖ ^ 2 := by
      nlinarith
    simp [ballSymbol,
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol,
      hξ, max_eq_left hbase]
  · have hξ' : 1 ≤ ‖ξ‖ := le_of_not_gt hξ
    have hsq : (1 : ℝ) * 1 ≤ ‖ξ‖ * ‖ξ‖ :=
      mul_le_mul hξ' hξ' (by norm_num) (norm_nonneg ξ)
    have hbase : 1 - ‖ξ‖ ^ 2 ≤ 0 := by
      nlinarith
    simp [ballSymbol,
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol,
      hξ, max_eq_right hbase, Real.zero_rpow (ne_of_gt hlam)]

private theorem continuous_ballSymbol_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Continuous (ballSymbol (n := n) lam) := by
  rw [ballSymbol_eq_bochnerRiesz_of_pos hlam]
  exact OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hlam.le 1

private theorem integrable_ballSymbol_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Integrable (ballSymbol (n := n) lam) := by
  rw [ballSymbol_eq_bochnerRiesz_of_pos hlam]
  exact integrable_bochnerRieszSymbol_unit hlam

private theorem integrable_ballSymbol_zero :
    Integrable (ballSymbol (n := n) 0) := by
  have hmajorant :
      Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
          (fun _ => (1 : ℝ))) := by
    apply (integrable_indicator_iff measurableSet_closedBall).2
    exact integrable_unitBallVolume (n := n) (w := fun _ => (1 : ℝ))
      continuous_const
  have hmeas :
      AEStronglyMeasurable (ballSymbol (n := n) 0) volume := by
    change AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) => ballSymbol 0 ξ) volume
    simp_rw [ballSymbol_zero_apply]
    exact
      ((measurable_const :
          Measurable (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))).indicator
        measurableSet_ball).aestronglyMeasurable
  refine hmajorant.mono' hmeas ?_
  filter_upwards [] with ξ
  by_cases hξ : ‖ξ‖ < 1
  · have hmem :
        ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hξ.le
    simp [ballSymbol, hξ, hmem]
  · by_cases hmem :
        ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    · simp [ballSymbol, hξ, hmem]
    · simp [ballSymbol, hξ, hmem]

private theorem integrable_ballSymbol {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (ballSymbol (n := n) lam) := by
  rcases eq_or_lt_of_le hlam with hzero | hpos
  · subst lam
    exact integrable_ballSymbol_zero
  · exact integrable_ballSymbol_of_pos hpos

private theorem radial_cosine_asymptotic_rescale
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {s a : ℝ} (ha : 1 ≤ a)
    (hK : ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
        |‖x‖ ^ s * K x -
          (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
        |‖x‖ ^ s * K (a • x) -
          (A * Real.cos (a * ‖x‖) + B * Real.sin (a * ‖x‖))| ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, hbound⟩ := hK
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let d : ℝ := a ^ s
  have hd : 0 < d := Real.rpow_pos_of_pos ha0 s
  refine ⟨A / d, B / d, C / (d * a),
    div_nonneg hC (mul_nonneg hd.le ha0.le), ?_, ?_⟩
  · have hsq :
        (A / d) ^ 2 + (B / d) ^ 2 = (A ^ 2 + B ^ 2) / d ^ 2 := by
      field_simp [ne_of_gt hd]
    rw [hsq]
    exact div_pos hAB (sq_pos_of_pos hd)
  · intro x hx
    have hr : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hnorm : ‖a • x‖ = a * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
    have hax : 1 ≤ ‖a • x‖ := by
      rw [hnorm]
      simpa using
        (mul_le_mul ha hx (by norm_num : (0 : ℝ) ≤ 1) ha0.le)
    have hb := hbound (a • x) hax
    rw [hnorm, Real.mul_rpow ha0.le (norm_nonneg x)] at hb
    change
      |d * ‖x‖ ^ s * K (a • x) -
        (A * Real.cos (a * ‖x‖) + B * Real.sin (a * ‖x‖))| ≤
          C / (a * ‖x‖) at hb
    calc
      |‖x‖ ^ s * K (a • x) -
          (A / d * Real.cos (a * ‖x‖) +
            B / d * Real.sin (a * ‖x‖))| =
          |(d * ‖x‖ ^ s * K (a • x) -
            (A * Real.cos (a * ‖x‖) + B * Real.sin (a * ‖x‖))) / d| := by
              congr 1
              field_simp [ne_of_gt hd]
      _ = |d * ‖x‖ ^ s * K (a • x) -
            (A * Real.cos (a * ‖x‖) + B * Real.sin (a * ‖x‖))| / d := by
              rw [abs_div, abs_of_pos hd]
      _ ≤ (C / (a * ‖x‖)) / d :=
        div_le_div_of_nonneg_right hb hd.le
      _ = (C / (d * a)) / ‖x‖ := by
        field_simp [ne_of_gt hd, ne_of_gt ha0, ne_of_gt hr]

private theorem ballCosine_asymptotic_of_pos (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
        |‖x‖ ^ (((n : ℝ) + 1) / 2 + lam) *
            ballCosineKernel (ballSymbol lam) x -
          (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  have hexp :
      ((n : ℝ) + 2 * lam + 1) / 2 = ((n : ℝ) + 1) / 2 + lam := by
    ring
  have h := bochnerRiesz_ball_radial_asymptotic (n := n) hn hlam
  simpa only [hexp, ← ballSymbol_eq_bochnerRiesz_of_pos (n := n) hlam] using h

/-- Lowering the decay exponent by one retains the nonzero derivative oscillation. -/
private theorem cosine_lowering_asymptotic
    {f g h : ℝ → ℝ} {m q : ℝ}
    (hlower : ∀ r, 1 ≤ r → h r = q * f r + r / 2 * g r)
    (hasym : ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ r, 1 ≤ r →
        |r ^ m * f r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
        |r ^ m * g r + m * r ^ (m - 1) * f r -
          (-A * Real.sin r + B * Real.cos r)| ≤ C / r) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ r, 1 ≤ r →
        |r ^ (m - 1) * h r -
          (A * Real.cos r + B * Real.sin r)| ≤ C / r := by
  obtain ⟨A, B, C, hC, hAB, hbound⟩ := hasym
  let k : ℝ := q - m / 2
  let D : ℝ := |A| + |B| + C
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨B / 2, -A / 2, C / 2 + |k| * D, ?_, ?_, ?_⟩
  · positivity
  · nlinarith [hAB]
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hpow : r ^ m = r ^ (m - 1) * r := by
      calc
        r ^ m = r ^ ((m - 1) + 1) := by
          congr 1
          ring
        _ = r ^ (m - 1) * r := by
          rw [Real.rpow_add hr0, Real.rpow_one]
    let U : ℝ := r ^ m * f r
    let V : ℝ := r ^ m * g r + m * r ^ (m - 1) * f r
    have hUerror :
        |U - (A * Real.cos r + B * Real.sin r)| ≤ C / r :=
      (hbound r hr).1
    have hVerror :
        |V - (-A * Real.sin r + B * Real.cos r)| ≤ C / r :=
      (hbound r hr).2
    have hwave :
        |A * Real.cos r + B * Real.sin r| ≤ |A| + |B| := by
      calc
        |A * Real.cos r + B * Real.sin r| ≤
            |A * Real.cos r| + |B * Real.sin r| := abs_add_le _ _
        _ = |A| * |Real.cos r| + |B| * |Real.sin r| := by
          rw [abs_mul, abs_mul]
        _ ≤ |A| * 1 + |B| * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one r) (abs_nonneg A))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one r) (abs_nonneg B))
        _ = |A| + |B| := by ring
    have hCr : C / r ≤ C := by
      apply (div_le_iff₀ hr0).2
      nlinarith
    have hU : |U| ≤ D := by
      calc
        |U| = |(U - (A * Real.cos r + B * Real.sin r)) +
            (A * Real.cos r + B * Real.sin r)| := by
          congr 1
          ring
        _ ≤ |U - (A * Real.cos r + B * Real.sin r)| +
            |A * Real.cos r + B * Real.sin r| := abs_add_le _ _
        _ ≤ C / r + (|A| + |B|) := add_le_add hUerror hwave
        _ ≤ D := by
          dsimp [D]
          linarith
    have hidentity :
        r ^ (m - 1) * h r -
            (B / 2 * Real.cos r + (-A / 2) * Real.sin r) =
          (V - (-A * Real.sin r + B * Real.cos r)) / 2 + k * U / r := by
      dsimp [U, V, k]
      rw [hlower r hr]
      simp only [hpow]
      field_simp [ne_of_gt hr0]
      ring
    calc
      |r ^ (m - 1) * h r -
          (B / 2 * Real.cos r + (-A / 2) * Real.sin r)| =
          |(V - (-A * Real.sin r + B * Real.cos r)) / 2 + k * U / r| :=
        congrArg abs hidentity
      _ ≤ |(V - (-A * Real.sin r + B * Real.cos r)) / 2| +
          |k * U / r| := abs_add_le _ _
      _ = |V - (-A * Real.sin r + B * Real.cos r)| / 2 +
          |k| * |U| / r := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hr0]
        norm_num
      _ ≤ (C / r) / 2 + |k| * D / r :=
        add_le_add
          (div_le_div_of_nonneg_right hVerror (by norm_num))
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU (abs_nonneg k)) hr0.le)
      _ = (C / 2 + |k| * D) / r := by ring

/-- The order-lowering identity at positive order and positive radius. -/
private theorem ballCosine_order_lowering_axis_of_pos
    {p r : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) (hr : 0 < r) :
    2 * (p + 1) *
        ballCosineKernel
          (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) =
      ((n : ℝ) + 2 * p + 2) *
          ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1)
            (r • b i) +
        r * ballCosineLineDeriv
          (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1)
          0 (b i) r := by
  let K : ℝ → ℝ → ℝ := fun q t =>
    ballCosineKernel
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol q 1) (t • b i)
  let G : ℝ → ℝ → ℝ := fun q t =>
    ballCosineLineDeriv
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol q 1) 0 (b i) t
  have hp1 : 0 < p + 1 := by linarith
  have hK :
      HasDerivAt (K (p + 1)) (G (p + 1) r) r := by
    simpa only [K, G, zero_add] using
      (hasDerivAt_ballCosineLine
        (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol
          hp1.le 1) 0 (b i) r)
  have hG :
      HasDerivAt (G p)
        (-((n : ℝ) + 2 * p + 1) / r * G p r - K p r) r := by
    exact hasDerivAt_bochnerRiesz_ball_bessel hp b i hr
  have heq :
      (fun t : ℝ => t * K (p + 1) t) =
        (fun t : ℝ => -2 * (p + 1) * G p t) := by
    funext t
    exact bochnerRiesz_ball_integration_by_parts hp
      (by simp : ‖b i‖ = 1) t
  have hleft :
      HasDerivAt (fun t : ℝ => t * K (p + 1) t)
        (K (p + 1) r + r * G (p + 1) r) r := by
    exact (show HasDerivAt (fun t : ℝ => t * K (p + 1) t) (1 * K (p + 1) r + r * G (p + 1) r) r from
      (hasDerivAt_id r).mul hK).congr_deriv (by rw [one_mul])
  have hright := hG.const_mul (-2 * (p + 1))
  rw [← heq] at hright
  have hder :
      K (p + 1) r + r * G (p + 1) r =
        -2 * (p + 1) *
          (-((n : ℝ) + 2 * p + 1) / r * G p r - K p r) :=
    hleft.unique hright
  have hIBP :
      r * K (p + 1) r = -2 * (p + 1) * G p r :=
    congrFun heq r
  have hden : 2 * (p + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt hp1)
  have hGvalue :
      G p r = -(r * K (p + 1) r) / (2 * (p + 1)) := by
    apply (eq_div_iff hden).2
    nlinarith only [hIBP]
  have hder' :
      K (p + 1) r + r * G (p + 1) r =
        -((n : ℝ) + 2 * p + 1) * K (p + 1) r +
          2 * (p + 1) * K p r := by
    calc
      K (p + 1) r + r * G (p + 1) r =
          -2 * (p + 1) *
            (-((n : ℝ) + 2 * p + 1) / r * G p r - K p r) := hder
      _ = -((n : ℝ) + 2 * p + 1) * K (p + 1) r +
          2 * (p + 1) * K p r := by
        rw [hGvalue]
        field_simp [ne_of_gt hr, ne_of_gt hp1]
        ring
  change
    2 * (p + 1) * K p r =
      ((n : ℝ) + 2 * p + 2) * K (p + 1) r + r * G (p + 1) r
  nlinarith only [hder']

/-- Integrals against the symbols of order `q j` converge if the symbols converge at every point. -/
private theorem tendsto_integral_symbol {q : ℕ → ℝ} (hq : ∀ j, 0 < q j)
    {w₀ h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ ξ, Tendsto (fun j => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j) 1 ξ) atTop (𝓝 (w₀ ξ)))
    (hc : Continuous h) (hb : ∀ᵐ ξ ∂unitBallVolume n, |h ξ| ≤ 1) :
    Tendsto (fun j => ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j) 1 ξ * h ξ ∂unitBallVolume n)
      atTop (𝓝 (∫ ξ, w₀ ξ * h ξ ∂unitBallVolume n)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun j => ?_)
    (integrable_unitBallVolume continuous_const) (fun j => ?_) (Eventually.of_forall fun ξ => (hw ξ).mul_const _)
  · exact ((OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (hq j).le 1).mul hc).aestronglyMeasurable
  · filter_upwards [hb] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_le_one (hq j).le _ _)).trans hξ

private theorem tendsto_symbol_zero {q : ℕ → ℝ} (hq : ∀ j, 0 < q j) (hq0 : Tendsto q atTop (𝓝 0))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j) 1 ξ) atTop
      (𝓝 (ballSymbol 0 ξ)) := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, ballSymbol, Real.rpow_zero]
  split_ifs with h
  · have h1 : 0 < max (1 - ‖ξ‖ ^ 2) 0 := lt_max_of_lt_left (by nlinarith [norm_nonneg ξ])
    have h2 := (Real.continuousAt_const_rpow (a := max (1 - ‖ξ‖ ^ 2) 0) (b := 0) h1.ne').tendsto.comp hq0
    simpa [Function.comp_def] using h2
  · have h1 : max (1 - ‖ξ‖ ^ 2) 0 = 0 := max_eq_right (by nlinarith [not_lt.1 h])
    simp only [h1, Real.zero_rpow (hq _).ne', tendsto_const_nhds_iff]

private theorem tendsto_symbol_one {q : ℕ → ℝ} (hq0 : Tendsto q atTop (𝓝 0))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j + 1) 1 ξ) atTop
      (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1 ξ)) := by
  have h1 : Tendsto (fun j => q j + 1) atTop (𝓝 1) := by simpa using hq0.add_const 1
  exact (Real.continuousAt_const_rpow' (a := max (1 - (‖ξ‖ / 1) ^ 2) 0) one_ne_zero).tendsto.comp h1

/-- The endpoint identity, the limit `p → 0` of the one at positive order. -/
private theorem ballCosine_zero_order_one_axis
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) {r : ℝ} (hr : 0 < r) :
    ballCosineKernel (ballSymbol 0) (r • b i) =
      ((n : ℝ) + 2) / 2 *
          ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) (r • b i) +
        r / 2 *
          ballCosineLineDeriv
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) 0 (b i) r := by
  set q : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hqdef
  have hq : ∀ j, 0 < q j := fun j => by positivity
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcos : ∀ᵐ ξ ∂unitBallVolume n, |Real.cos (inner ℝ (r • b i) ξ)| ≤ 1 :=
    Eventually.of_forall fun ξ => Real.abs_cos_le_one _
  have h0 := tendsto_integral_symbol hq (tendsto_symbol_zero hq hq0)
    (h := fun ξ : EuclideanSpace ℝ (Fin n) => Real.cos (inner ℝ (r • b i) ξ)) (by fun_prop) hcos
  have h1 := tendsto_integral_symbol (fun j => add_pos (hq j) one_pos) (tendsto_symbol_one hq0)
    (h := fun ξ : EuclideanSpace ℝ (Fin n) => Real.cos (inner ℝ (r • b i) ξ)) (by fun_prop) hcos
  have h2 := tendsto_integral_symbol (fun j => add_pos (hq j) one_pos) (tendsto_symbol_one hq0)
    (h := fun ξ : EuclideanSpace ℝ (Fin n) => -(inner ℝ (b i) ξ) * Real.sin (inner ℝ (0 + r • b i) ξ))
    (by fun_prop) (by
      filter_upwards [ae_unitBall_inner_bound (b i)] with ξ hξ
      have hb : ‖b i‖ = 1 := by simp
      rw [hb] at hξ
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hξ).trans (Real.abs_sin_le_one _))
  have h3 : ∀ j, 2 * (q j + 1) * ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j) 1) (r • b i) =
      ((n : ℝ) + 2 * q j + 2) * ballCosineKernel
          (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j + 1) 1) (r • b i) +
        r * ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j + 1) 1 ξ *
          (-(inner ℝ (b i) ξ) * Real.sin (inner ℝ (0 + r • b i) ξ)) ∂unitBallVolume n := fun j => by
    rw [ballCosine_order_lowering_axis_of_pos (hq j) b i hr, ballCosineLineDeriv]
    congr 3
    funext ξ
    ring
  have h4 : Tendsto (fun j => 2 * (q j + 1) * ballCosineKernel
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (q j) 1) (r • b i)) atTop
      (𝓝 (2 * (0 + 1) * ballCosineKernel (ballSymbol 0) (r • b i))) :=
    ((hq0.add_const 1).const_mul 2).mul h0
  have h5 := (((((hq0.const_mul 2).const_add (n : ℝ)).add_const 2).mul h1).add (h2.const_mul r))
  have h6 := tendsto_nhds_unique (h4.congr h3) h5
  have h7 : ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) 0 (b i) r =
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1 ξ *
        (-(inner ℝ (b i) ξ) * Real.sin (inner ℝ (0 + r • b i) ξ)) ∂unitBallVolume n := by
    rw [ballCosineLineDeriv]
    congr 1
    funext ξ
    ring
  rw [h7]
  change 2 * (0 + 1) * ballCosineKernel (ballSymbol 0) (r • b i) = ((n : ℝ) + 2 * 0 + 2) *
    ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) (r • b i) + r * _ at h6
  linarith

/-- The remaining endpoint step, before the Fourier normalization is applied. -/
private theorem ballCosine_asymptotic_zero (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
        |‖x‖ ^ (((n : ℝ) + 1) / 2) *
            ballCosineKernel (ballSymbol 0) x -
          (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  have hexp :
      ((n : ℝ) + 2 * (1 : ℝ) + 1) / 2 = ((n : ℝ) + 3) / 2 := by
    ring
  have haxis := cosine_lowering_asymptotic
    (f := fun r : ℝ =>
      ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) (r • b i))
    (g := ballCosineLineDeriv
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol 1 1) 0 (b i))
    (h := fun r : ℝ => ballCosineKernel (ballSymbol 0) (r • b i))
    (m := ((n : ℝ) + 3) / 2)
    (q := ((n : ℝ) + 2) / 2)
    (fun r hr => ballCosine_zero_order_one_axis b i (one_pos.trans_le hr))
    (by
      simpa only [hexp] using
        (bochnerRiesz_ball_axis_asymptotic (p := (1 : ℝ)) (by norm_num) b i))
  obtain ⟨A, B, C, hC, hAB, hbound⟩ := haxis
  have hv : ‖b i‖ = 1 := by simp
  have hrot :
      ∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (ξ : EuclideanSpace ℝ (Fin n)), ballSymbol 0 (e ξ) = ballSymbol 0 ξ := by
    intro e ξ
    simp only [ballSymbol, e.norm_map]
  have hexp0 : ((n : ℝ) + 3) / 2 - 1 = ((n : ℝ) + 1) / 2 := by
    ring
  refine ⟨A, B, C, hC, hAB, ?_⟩
  intro x hx
  rw [ballCosineKernel_radial hrot hv x]
  simpa only [hexp0] using hbound ‖x‖ hx

private theorem ballCosine_asymptotic (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
        |‖x‖ ^ (((n : ℝ) + 1) / 2 + lam) *
            ballCosineKernel (ballSymbol lam) x -
          (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  rcases eq_or_lt_of_le hlam with hzero | hpos
  · subst lam
    simpa only [add_zero] using (ballCosine_asymptotic_zero (n := n) hn)
  · exact ballCosine_asymptotic_of_pos hn hpos

private theorem integrable_mul_cos_inner
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Integrable w)
    (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ => w ξ * Real.cos (inner ℝ v ξ)) := by
  have hc :
      Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.cos (inner ℝ v ξ)) := by
    fun_prop
  refine hw.norm.mono'
    (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards [] with ξ
  simp only [Real.norm_eq_abs, abs_mul]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one (inner ℝ v ξ)) (abs_nonneg (w ξ)))

private theorem integral_real_to_complex
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (_ : Integrable f) :
    (∫ ξ, (f ξ : ℂ)) = Complex.ofReal (∫ ξ, f ξ) := integral_ofReal

/-- The imaginary part of the inverse transform of an integrable even real function vanishes. -/
private theorem fourierInv_even_real_integral
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Integrable w)
    (heven : ∀ ξ, w (-ξ) = w ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ => (w ξ : ℂ)) x =
      ((∫ ξ, w ξ * Real.cos (inner ℝ ((2 * Real.pi) • x) ξ)) : ℂ) := by
  let phase : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ => inner ℝ ((2 * Real.pi) • x) ξ
  let F : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ => Complex.exp ((phase ξ : ℂ) * Complex.I) * (w ξ : ℂ)
  have hphase :
      Continuous
        (fun ξ : EuclideanSpace ℝ (Fin n) =>
          Complex.exp ((phase ξ : ℂ) * Complex.I)) := by
    dsimp [phase]
    fun_prop
  have hFnorm (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖F ξ‖ = ‖w ξ‖ := by
    simp [F, Complex.norm_exp, Complex.mul_re, Complex.norm_real, Real.norm_eq_abs]
  have hF : Integrable F := by
    refine hw.norm.mono' ?_ ?_
    · exact hphase.aestronglyMeasurable.mul hw.ofReal.aestronglyMeasurable
    · filter_upwards [] with ξ
      exact (hFnorm ξ).le
  have hFre (ξ : EuclideanSpace ℝ (Fin n)) :
      (F ξ).re = w ξ * Real.cos (phase ξ) := by
    simp [F, Complex.mul_re, Complex.mul_im,
      Complex.exp_re, Complex.exp_im, mul_comm]
  have hFim (ξ : EuclideanSpace ℝ (Fin n)) :
      (F ξ).im = w ξ * Real.sin (phase ξ) := by
    simp [F, Complex.mul_re, Complex.mul_im,
      Complex.exp_re, Complex.exp_im, mul_comm]
  have hphase_neg (ξ : EuclideanSpace ℝ (Fin n)) :
      phase (-ξ) = -phase ξ := by
    simp [phase]
  have hodd (ξ : EuclideanSpace ℝ (Fin n)) :
      (F (-ξ)).im = -(F ξ).im := by
    simp only [hFim, heven, hphase_neg, Real.sin_neg, mul_neg]
  have him_zero : (∫ ξ, (F ξ).im) = 0 := by
    have hh : (∫ ξ, (F ξ).im) = -(∫ ξ, (F ξ).im) := by
      calc
        (∫ ξ, (F ξ).im) = ∫ ξ, (F (-ξ)).im :=
          (integral_neg_eq_self
            (fun ξ : EuclideanSpace ℝ (Fin n) => (F ξ).im) volume).symm
        _ = ∫ ξ, -(F ξ).im := by
          apply integral_congr_ae
          filter_upwards [] with ξ
          exact hodd ξ
        _ = -(∫ ξ, (F ξ).im) := integral_neg _
    linarith
  have hFourier :
      𝓕⁻ (fun ξ => (w ξ : ℂ)) x = ∫ ξ, F ξ := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [] with ξ
    have hp : 2 * Real.pi * inner ℝ ξ x = phase ξ := by
      dsimp [phase]
      rw [real_inner_smul_left, real_inner_comm x ξ]
    simp only [F, smul_eq_mul, hp]
  rw [hFourier]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_real_to_complex
    (integrable_mul_cos_inner hw ((2 * Real.pi) • x))]
  apply Complex.ext
  · change (∫ ξ, F ξ).re =
        ∫ ξ, w ξ * Real.cos (inner ℝ ((2 * Real.pi) • x) ξ)
    calc
      (∫ ξ, F ξ).re = ∫ ξ, (F ξ).re :=
        (integral_re hF).symm
      _ = ∫ ξ, w ξ * Real.cos (inner ℝ ((2 * Real.pi) • x) ξ) := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        exact hFre ξ
  · change (∫ ξ, F ξ).im = 0
    calc
      (∫ ξ, F ξ).im = ∫ ξ, (F ξ).im :=
        (integral_im hF).symm
      _ = 0 := him_zero

/-- Evenness removes the imaginary part of the inverse Fourier integral. -/
private theorem ballKernel_eq_ballCosine {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) => (ballSymbol lam ξ : ℂ)) x =
      (ballCosineKernel (ballSymbol lam) ((2 * Real.pi) • x) : ℂ) := by
  rw [fourierInv_even_real_integral
    (integrable_ballSymbol hlam) (ballSymbol_neg lam) x]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_real_to_complex
    (integrable_mul_cos_inner (integrable_ballSymbol hlam) ((2 * Real.pi) • x))]
  apply congrArg (fun t : ℝ => (t : ℂ))
  symm
  unfold ballCosineKernel unitBallVolume
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  have hgt : 1 < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have hnot : ¬‖ξ‖ < 1 := not_lt_of_ge hgt.le
  simp [ballSymbol, hnot]

/-- The kernel is `|x|^{-(n+1)/2-λ}` times a wave of frequency one, up to a factor `1 + O(1/|x|)`. -/
theorem ballKernel_asymptotic (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 1) / 2 + lam) : ℝ) : ℂ) * 𝓕⁻ (fun ξ => (ballSymbol lam ξ : ℂ)) x -
        ((A * Real.cos (2 * Real.pi * ‖x‖) + B * Real.sin (2 * Real.pi * ‖x‖) : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  have ha : 1 ≤ 2 * Real.pi := by
    linarith [Real.pi_gt_three]
  obtain ⟨A, B, C, hC, hAB, hbound⟩ :=
    radial_cosine_asymptotic_rescale (a := 2 * Real.pi) ha
      (ballCosine_asymptotic hn hlam)
  refine ⟨A, B, C, hC, hAB, ?_⟩
  intro x hx
  rw [ballKernel_eq_ballCosine hlam x]
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using hbound x hx

end ConeMultiplier
