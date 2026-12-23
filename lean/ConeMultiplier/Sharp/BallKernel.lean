/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.BallKernelAnnuli
public import ConeMultiplier.Upper.Theorem11Dual
public import OAI.Analysis.Fourier.Radial.BRAsymptotic
public import OAI.Analysis.Fourier.BochnerRiesz.Pairing
public import OAI.Analysis.Fourier.BochnerRiesz.DualityNorm
public import OAI.Analysis.Fourier.BochnerRiesz.SchwartzDuality

/-!
# The Bochner-Riesz multiplier is unbounded at and below the critical order
-/

@[expose] public section

set_option maxHeartbeats 1600000

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace ContDiff

private theorem ballSymbol_eq_bochnerRieszSymbol {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) :
    ballSymbol (n := n) lam =
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1 := by
  funext ξ
  by_cases hξ : ‖ξ‖ < 1
  · rw [ballSymbol, ite_eq_left hξ,
      OAI.Analysis.Fourier.Radial.bochnerRieszSymbol_unit_eq_positivePower]
    unfold OAI.Analysis.Fourier.Radial.positivePower
    have hbase : 0 ≤ 1 - ‖ξ‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg ξ) (sub_nonneg.mpr hξ.le)]
    rw [max_eq_left hbase]
  · rw [ballSymbol, ite_eq_right hξ,
      OAI.Analysis.Fourier.Radial.bochnerRieszSymbol_unit_zero
        hlam (le_of_not_gt hξ)]

private theorem ballSymbol_neg {n : ℕ} (lam : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ballSymbol lam (-ξ) = ballSymbol lam ξ := by
  simp only [ballSymbol, norm_neg]

private theorem continuous_ballSymbol {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) :
    Continuous (ballSymbol (n := n) lam) := by
  rw [ballSymbol_eq_bochnerRieszSymbol hlam]
  exact OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol
    hlam.le 1

private theorem integrable_ballSymbol {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) :
    Integrable (ballSymbol (n := n) lam) := by
  rw [ballSymbol_eq_bochnerRieszSymbol hlam]
  exact OAI.Analysis.Fourier.Radial.integrable_bochnerRieszSymbol_unit hlam

private theorem ballSymbol_bounds {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballSymbol lam ξ ∧ ballSymbol lam ξ ≤ 1 := by
  constructor
  · rw [ballSymbol_eq_bochnerRieszSymbol hlam]
    exact OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg lam 1 ξ
  · rw [ballSymbol_eq_bochnerRieszSymbol hlam]
    exact OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_le_one
      hlam.le 1 ξ

private theorem norm_ballSymbol_le_one {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖(ballSymbol lam ξ : ℂ)‖ ≤ 1 := by
  obtain ⟨hzero, hone⟩ := ballSymbol_bounds hlam ξ
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzero] using hone

/-- The unnormalized angular inverse integral is absolutely integrable. -/
private theorem integrable_ballSymbol_oscillatory {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        (ballSymbol lam ξ : ℂ)) := by
  have hcont :
      Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          (ballSymbol lam ξ : ℂ)) := by
    apply Continuous.mul
    · fun_prop
    · exact Complex.continuous_ofReal.comp (continuous_ballSymbol hlam)
  refine (integrable_ballSymbol hlam).norm.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with ξ
  simp only [norm_mul,
    OAI.Analysis.Fourier.Restriction.norm_spherical_character x ξ,
    one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]

/-- For a norm lower bound, identifying the real part of the angular
integral suffices; no cancellation argument for its imaginary part is needed. -/
private theorem ballKernel_eq_re_oscillatoryIntegral {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.Radial.ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x =
      (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          (ballSymbol lam ξ : ℂ)).re := by
  calc
    OAI.Analysis.Fourier.Radial.ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1 ξ *
            Real.cos (inner ℝ x ξ) := by
      exact (OAI.Analysis.Fourier.Radial.integral_bochnerRiesz_mul_eq_ball
        hlam (fun ξ => Real.cos (inner ℝ x ξ))).symm
    _ = ∫ ξ : EuclideanSpace ℝ (Fin n),
        ballSymbol lam ξ * Real.cos (inner ℝ x ξ) := by
      rw [ballSymbol_eq_bochnerRieszSymbol hlam]
    _ = (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          (ballSymbol lam ξ : ℂ)).re := by
      calc
        (∫ ξ : EuclideanSpace ℝ (Fin n),
            ballSymbol lam ξ * Real.cos (inner ℝ x ξ)) =
            ∫ ξ : EuclideanSpace ℝ (Fin n),
              (Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
                (ballSymbol lam ξ : ℂ)).re := by
          apply integral_congr_ae
          filter_upwards [] with ξ
          simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, mul_comm]
        _ = _ := by
          exact integral_re (integrable_ballSymbol_oscillatory hlam x)

private theorem ballKernel_le_norm_oscillatoryIntegral {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    |OAI.Analysis.Fourier.Radial.ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| ≤
      ‖∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          (ballSymbol lam ξ : ℂ)‖ := by
  rw [ballKernel_eq_re_oscillatoryIntegral hlam]
  exact Complex.abs_re_le_norm _

/-- An inverse Fourier transform of a smooth compactly supported cutoff
has Fourier transform equal to one throughout the unit ball. -/
private theorem exists_schwartz_fourier_plateau {n : ℕ} :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ < 1 → 𝓕 g ξ = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hsupport :
      Function.support
          (fun ξ : EuclideanSpace ℝ (Fin n) => (b ξ : ℂ)) =
        Function.support
          (fun ξ : EuclideanSpace ℝ (Fin n) => b ξ) := by
    ext ξ
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
  have hcompact :
      HasCompactSupport
        (fun ξ : EuclideanSpace ℝ (Fin n) => (b ξ : ℂ)) := by
    simpa only [HasCompactSupport, tsupport, hsupport] using b.hasCompactSupport
  have hsmooth :
      ContDiff ℝ ∞
        (fun ξ : EuclideanSpace ℝ (Fin n) => (b ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    hcompact.toSchwartzMap hsmooth
  have hφ :
      𝓕 (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = φ := by
    simp
  refine ⟨(𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)), ?_⟩
  intro ξ hξ
  change
    (𝓕 (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 1
  rw [hφ]
  have hbξ : b ξ = 1 := by
    apply b.one_of_mem_closedBall
    simpa [b] using hξ.le
  change (b ξ : ℂ) = 1
  rw [hbξ, Complex.ofReal_one]

/-- A Fourier plateau removes the Schwartz factor from the multiplier. -/
private theorem ballOp_eq_fourierInv_ballSymbol {n : ℕ} {lam : ℝ}
    {g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hg : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ < 1 → 𝓕 g ξ = 1) :
    ballOp lam g =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) => (ballSymbol lam ξ : ℂ)) := by
  have hmul :
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ξ : ℂ) * 𝓕 g ξ) =
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ξ : ℂ)) := by
    funext ξ
    by_cases hξ : ‖ξ‖ < 1
    · rw [hg ξ hξ, mul_one]
    · simp [ballSymbol, hξ]
  unfold ballOp
  rw [hmul]

/-- The Fourier-side integrand is integrable because the symbol has norm at
most one and the Fourier transform of the input is Schwartz. -/
private theorem integrable_ballSymbol_mul_fourier {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      (ballSymbol lam ξ : ℂ) *
        (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ) := by
  have hcont :
      Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ξ : ℂ) *
          (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ) :=
    (Complex.continuous_ofReal.comp (continuous_ballSymbol hlam)).mul
      (𝓕 g).continuous
  refine (𝓕 g).integrable.norm.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with ξ
  rw [norm_mul]
  calc
    ‖(ballSymbol lam ξ : ℂ)‖ *
        ‖(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ≤
        1 * ‖(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ :=
      mul_le_mul_of_nonneg_right (norm_ballSymbol_le_one hlam ξ) (norm_nonneg _)
    _ = ‖(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ := one_mul _

/-- Evenness of the symbol gives the bilinear transpose identity on
Schwartz functions. This form does not require conjugating either test. -/
private theorem ballOp_integral_pairing {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, g x * ballOp lam f x) =
      ∫ x, f x * ballOp lam g x := by
  unfold ballOp
  exact OAI.Analysis.Fourier.BochnerRiesz.even_multiplier_integral_pairing
    (m := fun ξ : EuclideanSpace ℝ (Fin n) => (ballSymbol lam ξ : ℂ))
    (fun ξ => by rw [ballSymbol_neg])
    f g
    (integrable_ballSymbol_mul_fourier hlam f)
    (integrable_ballSymbol_mul_fourier hlam g)

/-- The leading oscillation has period `2π`. -/
private theorem ball_phase_add_period (A B t : ℝ) (j : ℕ) :
    A * Real.cos (t + (2 * Real.pi) * (j : ℝ)) +
        B * Real.sin (t + (2 * Real.pi) * (j : ℝ)) =
      A * Real.cos t + B * Real.sin t := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      have harg :
          t + (2 * Real.pi) * ((j + 1 : ℕ) : ℝ) =
            (t + (2 * Real.pi) * (j : ℝ)) + 2 * Real.pi := by
        push_cast
        ring
      rw [harg]
      simpa only [Real.cos_add, Real.sin_add, Real.cos_two_pi,
        Real.sin_two_pi, mul_one, mul_zero, sub_zero, add_zero] using ih

/-- A nonzero leading oscillation is nonzero at either `0` or `π / 2`. -/
private theorem ball_phase_pos_somewhere {A B : ℝ}
    (hAB : 0 < A ^ 2 + B ^ 2) :
    ∃ θ : ℝ, 0 < |A * Real.cos θ + B * Real.sin θ| := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := by
      intro hB
      simp [hA, hB] at hAB
    refine ⟨Real.pi / 2, ?_⟩
    simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, mul_one, zero_add] using (abs_pos.mpr hB)
  · refine ⟨0, ?_⟩
    simpa using (abs_pos.mpr hA)

/-- Fixed-width windows in every period on which the leading oscillation
is bounded below by one positive constant. -/
private theorem ball_phase_windows {A B : ℝ}
    (hAB : 0 < A ^ 2 + B ^ 2) :
    ∃ θ δ eps : ℝ, 0 < δ ∧ δ ≤ Real.pi / 3 ∧ 0 < eps ∧
      ∀ (j : ℕ) (r : ℝ),
        |r - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ →
        2 * eps ≤ |A * Real.cos r + B * Real.sin r| := by
  obtain ⟨θ, hθ⟩ := ball_phase_pos_somewhere hAB
  let F : ℝ → ℝ := fun r => |A * Real.cos r + B * Real.sin r|
  have hcont : Continuous F := by
    dsimp [F]
    fun_prop
  obtain ⟨η, hη, hclose⟩ :=
    (Metric.continuousAt_iff.mp
      (hcont.continuousAt : ContinuousAt F θ))
      (F θ / 2) (half_pos hθ)
  let δ : ℝ := min (η / 2) (Real.pi / 3)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (half_pos hη) (div_pos Real.pi_pos (by norm_num))
  have hδpi : δ ≤ Real.pi / 3 := min_le_right _ _
  have heps : 0 < F θ / 4 := div_pos hθ (by norm_num)
  refine ⟨θ, δ, F θ / 4, hδ, hδpi, heps, ?_⟩
  intro j r hr
  let s : ℝ := r - (2 * Real.pi) * (j : ℝ)
  have hs : |s - θ| ≤ δ := by
    have hid :
        s - θ = r - (θ + (2 * Real.pi) * (j : ℝ)) := by
      dsimp [s]
      ring
    rw [hid]
    exact hr
  have hδη : δ < η := by
    exact lt_of_le_of_lt
      (min_le_left (η / 2) (Real.pi / 3)) (half_lt_self hη)
  have hsη : dist s θ < η := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hs hδη
  have hc : |F s - F θ| < F θ / 2 := by
    simpa only [Real.dist_eq] using (hclose hsη)
  have hfs : F θ / 2 ≤ F s := by
    have hleft := (abs_lt.mp hc).1
    linarith
  have hperiod : F r = F s := by
    have H := ball_phase_add_period A B s j
    have hid : s + (2 * Real.pi) * (j : ℝ) = r := by
      dsimp [s]
      ring
    rw [hid] at H
    exact congrArg (fun u : ℝ => |u|) H
  change 2 * (F θ / 4) ≤ F r
  rw [hperiod]
  linarith

/-- After discarding finitely many periods, every point of every window
has radius at least the prescribed threshold. -/
private theorem ball_annuli_eventually_large (θ δ R : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ r : ℝ, |r - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ →
        R ≤ r := by
  obtain ⟨J, hJ⟩ :=
    exists_nat_ge ((R + δ - θ) / (2 * Real.pi))
  refine ⟨J, ?_⟩
  intro j hj r hr
  have hcast : (J : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast hj
  have hbase : R + δ - θ ≤ (j : ℝ) * (2 * Real.pi) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
      (hJ.trans hcast)
  have hleft := (abs_le.mp hr).1
  nlinarith

/-- On a sufficiently large radius where the leading oscillation has size
at least `2 * eps`, the asymptotic error loses at most `eps`. -/
private theorem ballKernel_lower_of_asymptotic
    {n : ℕ} {lam A B C : ℝ}
    (hasymp : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) *
          OAI.Analysis.Fourier.Radial.ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖)
    {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : max 1 (C / eps) ≤ ‖x‖)
    (hphase : 2 * eps ≤ |A * Real.cos ‖x‖ + B * Real.sin ‖x‖|) :
    eps / ‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) ≤
      |OAI.Analysis.Fourier.Radial.ballCosineKernel
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| := by
  let m : ℝ := ((n : ℝ) + 2 * lam + 1) / 2
  let k : ℝ := OAI.Analysis.Fourier.Radial.ballCosineKernel
    (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x
  let t : ℝ := A * Real.cos ‖x‖ + B * Real.sin ‖x‖
  have hx1 : (1 : ℝ) ≤ ‖x‖ :=
    (le_max_left 1 (C / eps)).trans hx
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hC : C ≤ ‖x‖ * eps :=
    (div_le_iff₀ heps).mp ((le_max_right 1 (C / eps)).trans hx)
  have herr : C / ‖x‖ ≤ eps := by
    apply (div_le_iff₀ hx0).mpr
    calc
      C ≤ ‖x‖ * eps := hC
      _ = eps * ‖x‖ := mul_comm _ _
  have he : |‖x‖ ^ m * k - t| ≤ C / ‖x‖ := hasymp x hx1
  have ht : 2 * eps ≤ |t| := hphase
  have htriangle : |t| ≤ |‖x‖ ^ m * k - t| + |‖x‖ ^ m * k| := by
    calc
      |t| = |(t - ‖x‖ ^ m * k) + ‖x‖ ^ m * k| := by
        congr 1
        ring
      _ ≤ |t - ‖x‖ ^ m * k| + |‖x‖ ^ m * k| := abs_add_le _ _
      _ = |‖x‖ ^ m * k - t| + |‖x‖ ^ m * k| := by
        rw [abs_sub_comm t (‖x‖ ^ m * k)]
  have hpow : 0 < ‖x‖ ^ m := Real.rpow_pos_of_pos hx0 m
  rw [abs_mul, abs_of_pos hpow] at htriangle
  change eps / ‖x‖ ^ m ≤ |k|
  apply (div_le_iff₀ hpow).mpr
  nlinarith

/-- The supplied radial asymptotic yields a quantitative lower bound on
every large-radius region where its nonzero leading oscillation is large. -/
private theorem ballKernel_eventual_lower {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧
      ∀ eps : ℝ, 0 < eps →
      ∀ x : EuclideanSpace ℝ (Fin n),
        max 1 (C / eps) ≤ ‖x‖ →
        2 * eps ≤ |A * Real.cos ‖x‖ + B * Real.sin ‖x‖| →
        eps / ‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) ≤
          |OAI.Analysis.Fourier.Radial.ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| := by
  obtain ⟨A, B, C, hC, hAB, hasymp⟩ :=
    OAI.Analysis.Fourier.Radial.bochnerRiesz_ball_radial_asymptotic hn hlam
  refine ⟨A, B, C, hC, hAB, ?_⟩
  intro eps heps x hx hphase
  exact ballKernel_lower_of_asymptotic hasymp heps hx hphase

/-- Uniform power lower bounds on an arithmetic family of annuli.
The width and lower-bound constant are independent of the annulus. -/
private theorem ballKernel_annular_lower {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ θ δ eps R : ℝ,
      0 < δ ∧ δ ≤ Real.pi / 3 ∧ 0 < eps ∧ 1 ≤ R ∧
      ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        R ≤ ‖x‖ →
        |‖x‖ - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ →
        eps / ‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) ≤
          |OAI.Analysis.Fourier.Radial.ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| := by
  obtain ⟨A, B, C, hC, hAB, hlower⟩ :=
    ballKernel_eventual_lower hn hlam
  obtain ⟨θ, δ, eps, hδ, hδpi, heps, hphase⟩ :=
    ball_phase_windows hAB
  refine ⟨θ, δ, eps, max 1 (C / eps),
    hδ, hδpi, heps, le_max_left _ _, ?_⟩
  intro j x hx hj
  exact hlower eps heps x hx (hphase j ‖x‖ hj)

private theorem ball_critical_ne_two {n : ℕ} {p lam : ℝ}
    (hlam : 0 < lam)
    (h : lam ≤ n * |1 / p - 1 / 2| - 1 / 2) :
    p ≠ 2 := by
  intro hp2
  subst p
  norm_num at h
  linarith

private theorem ball_critical_power_le {n : ℕ} {p lam : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2)
    (h : lam ≤ n * |1 / p - 1 / 2| - 1 / 2) :
    p * (((n : ℝ) + 1) / 2 + lam) ≤ n := by
  have hrecip : (1 : ℝ) / 2 ≤ 1 / p := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hp).2
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hrecip)] at h
  have hmul := mul_le_mul_of_nonneg_right h hp.le
  have heq :
      ((n : ℝ) * (1 / p - 1 / 2) - 1 / 2) * p =
        n - n * p / 2 - p / 2 := by
    field_simp [ne_of_gt hp]
  rw [heq] at hmul
  nlinarith

/-- At or below the critical order the annular lower bound can be weakened
to the single borderline decay exponent `n / p`. -/
private theorem ballKernel_annular_lower_critical {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) {lam : ℝ} (hlam : 0 < lam)
    (hcrit : p * (((n : ℝ) + 1) / 2 + lam) ≤ n) :
    ∃ θ δ eps R : ℝ,
      0 < δ ∧ δ ≤ Real.pi / 3 ∧ 0 < eps ∧ 1 ≤ R ∧
      ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        R ≤ ‖x‖ →
        |‖x‖ - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ →
        eps / ‖x‖ ^ ((n : ℝ) / p) ≤
          |OAI.Analysis.Fourier.Radial.ballCosineKernel
            (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| := by
  obtain ⟨θ, δ, eps, R, hδ, hδpi, heps, hR, hlower⟩ :=
    ballKernel_annular_lower hn hlam
  have hexponent :
      ((n : ℝ) + 2 * lam + 1) / 2 ≤ (n : ℝ) / p := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [hcrit]
  refine ⟨θ, δ, eps, R, hδ, hδpi, heps, hR, ?_⟩
  intro j x hx hj
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hR.trans hx
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hpow :
      ‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) ≤
        ‖x‖ ^ ((n : ℝ) / p) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexponent
  have hdiv :
      eps / ‖x‖ ^ ((n : ℝ) / p) ≤
        eps / ‖x‖ ^ (((n : ℝ) + 2 * lam + 1) / 2) := by
    apply (div_le_div_iff₀
      (Real.rpow_pos_of_pos hx0 _)
      (Real.rpow_pos_of_pos hx0 _)).mpr
    exact mul_le_mul_of_nonneg_left hpow heps.le
  exact hdiv.trans (hlower j x hx hj)

private theorem ball_conjugate_data {p : ℝ} (hp : 2 < p) :
    1 < p / (p - 1) ∧
      p / (p - 1) < 2 ∧
      |1 / (p / (p - 1)) - 1 / 2| = |1 / p - 1 / 2| := by
  have hp0 : 0 < p := by linarith
  have hden : 0 < p - 1 := by linarith
  constructor
  · apply (lt_div_iff₀ hden).2
    linarith
  constructor
  · apply (div_lt_iff₀ hden).2
    linarith
  · have hid :
        1 / (p / (p - 1)) - 1 / 2 = -(1 / p - 1 / 2) := by
      field_simp [ne_of_gt hp0, ne_of_gt hden]
      ring
    rw [hid, abs_neg]

/-- A finite Schwartz operator bound implies membership of every image in
the target `Lp` space. -/
private theorem ballOp_memLp_of_bound {n : ℕ} {p lam : ℝ} {C : ℝ≥0}
    (hC : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤
        C * eLpNorm g (ENNReal.ofReal p))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    MemLp (ballOp lam g) (ENNReal.ofReal p) := by
  change eLpNorm (ballOp lam g) (ENNReal.ofReal p) < ⊤
  exact (hC g).trans_lt
    (ENNReal.mul_lt_top (by simp) (g.memLp _ volume).eLpNorm_lt_top)

/-- A single Schwartz image outside the target `Lp` space rules out every
finite operator bound. -/
private theorem ballOp_unbounded_of_not_memLp {n : ℕ} {p lam : ℝ}
    (hw : ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ¬ MemLp (ballOp lam g) (ENNReal.ofReal p)) :
    ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤
        C * eLpNorm g (ENNReal.ofReal p) := by
  rintro ⟨C, hC⟩
  obtain ⟨g, hg⟩ := hw
  exact hg (ballOp_memLp_of_bound hC g)

/-- The inverse Fourier transform of the symbol at `x` is the oscillatory
integral at `2πx`. -/
private theorem fourierInv_ballSymbol_eq {n : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) => (ballSymbol lam ξ : ℂ)) x =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((inner ℝ ((2 * Real.pi) • x) ξ : ℝ) : ℂ)) *
          (ballSymbol lam ξ : ℂ) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
      (ballSymbol lam ξ : ℂ) =
    Complex.exp (Complex.I * ((inner ℝ ((2 * Real.pi) • x) ξ : ℝ) : ℂ)) *
      (ballSymbol lam ξ : ℂ)
  rw [real_inner_smul_left, real_inner_comm x ξ, mul_comm Complex.I]

/-- A cutoff in frequency identifies one Schwartz image with the scaled
radial kernel, whose power integral diverges. -/
private theorem ballOp_not_memLp_below_two {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {lam : ℝ} (hlam : 0 < lam)
    (hcrit : p * (((n : ℝ) + 1) / 2 + lam) ≤ n) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ¬ MemLp (ballOp lam g) (ENNReal.ofReal p) := by
  obtain ⟨g, hg⟩ := exists_schwartz_fourier_plateau (n := n)
  refine ⟨g, ?_⟩
  rw [ballOp_eq_fourierInv_ballSymbol hg]
  obtain ⟨θ, δ, eps, R, hδ, hδpi, heps, hR, hlower⟩ :=
    ballKernel_annular_lower_critical
      (by omega : 1 ≤ n) (lt_trans zero_lt_one hp) hlam hcrit
  obtain ⟨J, hJ⟩ := ball_annuli_eventually_large θ δ R
  have htail (j : ℕ) (hj : J ≤ j)
      (x : EuclideanSpace ℝ (Fin n))
      (hx : |‖x‖ - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ) :
      eps / ‖x‖ ^ ((n : ℝ) / p) ≤
        |OAI.Analysis.Fourier.Radial.ballCosineKernel
          (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol lam 1) x| :=
    hlower j x (hJ j hj ‖x‖ hx) hx
  have htail_osc (j : ℕ) (hj : J ≤ j)
      (x : EuclideanSpace ℝ (Fin n))
      (hx : |‖x‖ - (θ + (2 * Real.pi) * (j : ℝ))| ≤ δ) :
      eps / ‖x‖ ^ ((n : ℝ) / p) ≤
        ‖∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
            (ballSymbol lam ξ : ℂ)‖ :=
    (htail j hj x hx).trans
      (ballKernel_le_norm_oscillatoryIntegral hlam x)
  have hs : δ < θ + 2 * Real.pi * (J : ℝ) := by
    have h1 := hJ J le_rfl (θ + 2 * Real.pi * (J : ℝ) - δ)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
    linarith
  refine not_memLp_of_annular_lower (by omega : 1 ≤ n) (lt_trans zero_lt_one hp)
    heps hδ hδpi hs fun j x hx => ?_
  have hnorm : ‖(2 * Real.pi) • x‖ = 2 * Real.pi * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hx' : |‖(2 * Real.pi) • x‖ - (θ + (2 * Real.pi) * ((J + j : ℕ) : ℝ))| ≤ δ := by
    have e1 : θ + (2 * Real.pi) * ((J + j : ℕ) : ℝ) =
        θ + 2 * Real.pi * (J : ℝ) + 2 * Real.pi * (j : ℝ) := by
      push_cast
      ring
    rw [hnorm, e1]
    exact hx
  rw [fourierInv_ballSymbol_eq, ← hnorm]
  exact htail_osc (J + j) (Nat.le_add_right J j) _ hx'

/-- Below two no bound holds, including the endpoint: one Schwartz input has
an image with a divergent power integral. -/
private theorem ballOp_unbounded_below_two {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {lam : ℝ} (hlam : 0 < lam)
    (hcrit : p * (((n : ℝ) + 1) / 2 + lam) ≤ n) :
    ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤
        C * eLpNorm g (ENNReal.ofReal p) := by
  exact ballOp_unbounded_of_not_memLp
    (ballOp_not_memLp_below_two hn hp hp2 hlam hcrit)

/-- The image of a Schwartz function is continuous. -/
private theorem continuous_ballOp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Continuous (ballOp lam g) := by
  have hcont :
      Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (ballSymbol lam ξ : ℂ) *
          (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ) :=
    (Complex.continuous_ofReal.comp (continuous_ballSymbol hlam)).mul
      (𝓕 g).continuous
  have h : ballOp lam g = fun x => ∫ ξ : EuclideanSpace ℝ (Fin n),
      Real.fourierChar (inner ℝ ξ x) • ((ballSymbol lam ξ : ℂ) *
        (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ) :=
    funext fun x => Real.fourierInv_eq _ x
  have hchar := Real.continuous_fourierChar
  rw [h]
  refine continuous_of_dominated
    (bound := fun ξ => ‖(ballSymbol lam ξ : ℂ) *
      (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖)
    (fun x => ?_) (fun x => Eventually.of_forall fun ξ => by rw [Circle.norm_smul])
    (integrable_ballSymbol_mul_fourier hlam g).norm (Eventually.of_forall fun ξ => ?_)
  · exact ((hchar.comp (by fun_prop :
      Continuous fun ξ : EuclideanSpace ℝ (Fin n) => inner ℝ ξ x)).smul hcont).aestronglyMeasurable
  · simp only [Circle.smul_def]
    fun_prop

/-- The even symbol transfers a Schwartz operator bound to the conjugate
exponent with the same constant. -/
private theorem ballOp_bound_conjugate {n : ℕ} {p : ℝ}
    (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam) {C : ℝ≥0}
    (hC : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤
        C * eLpNorm g (ENNReal.ofReal p)) :
    ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal (p / (p - 1))) ≤
        C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) := by
  have hpair (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      (∫ x, g x * ballOp lam f x) =
        ∫ x, f x * ballOp lam g x :=
    ballOp_integral_pairing hlam f g
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  intro g
  have htests (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      ‖∫ x, f x * ballOp lam g x‖ₑ ≤
        ((C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal (p / (p - 1)))) *
          eLpNorm f (ENNReal.ofReal p) := by
    rw [← hpair f g]
    calc
      _ ≤ eLpNorm g (ENNReal.ofReal (p / (p - 1))) *
          eLpNorm (ballOp lam f) (ENNReal.ofReal p) :=
        OAI.Analysis.Fourier.BochnerRiesz.enorm_integral_mul_le_eLpNorm
          volume g.continuous.aestronglyMeasurable
          (continuous_ballOp hlam f).aestronglyMeasurable hpq.symm
      _ ≤ eLpNorm g (ENNReal.ofReal (p / (p - 1))) *
          ((C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p)) :=
        mul_le_mul' le_rfl (hC f)
      _ = _ := by ac_rfl
  have hq : 1 < p / (p - 1) :=
    (Real.holderConjugate_iff.mp hpq.symm).1
  have hdual : (p / (p - 1)) / (p / (p - 1) - 1) = p :=
    ((Real.holderConjugate_iff_eq_conjExponent hq).mp hpq.symm).symm
  refine eLpNorm_le_of_continuous_of_pairing hq (continuous_ballOp hlam g) fun f => ?_
  simpa only [hdual] using htests f

theorem ballOp_unbounded {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam)
    (h : lam ≤ n * |1 / p - 1 / 2| - 1 / 2) :
    ¬ ∃ C : ℝ≥0, ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (ballOp lam g) (ENNReal.ofReal p) ≤ C * eLpNorm g (ENNReal.ofReal p) := by
  have hp_ne_two : p ≠ 2 := ball_critical_ne_two hlam h
  by_cases hp2 : p < 2
  · exact ballOp_unbounded_below_two hn hp hp2 hlam
      (ball_critical_power_le (lt_trans zero_lt_one hp) hp2.le h)
  · have hpgt : 2 < p := by
      rcases lt_or_eq_of_le (le_of_not_gt hp2) with hlt | heq
      · exact hlt
      · exact (hp_ne_two heq.symm).elim
    obtain ⟨hq, hq2, habs⟩ := ball_conjugate_data hpgt
    have hqcrit :
        lam ≤ n * |1 / (p / (p - 1)) - 1 / 2| - 1 / 2 := by
      rw [habs]
      exact h
    have hqpower :
        p / (p - 1) * (((n : ℝ) + 1) / 2 + lam) ≤ n :=
      ball_critical_power_le (lt_trans zero_lt_one hq) hq2.le hqcrit
    rintro ⟨C, hC⟩
    exact (ballOp_unbounded_below_two hn hq hq2 hlam hqpower)
      ⟨C, ballOp_bound_conjugate hp hlam hC⟩

end ConeMultiplier
