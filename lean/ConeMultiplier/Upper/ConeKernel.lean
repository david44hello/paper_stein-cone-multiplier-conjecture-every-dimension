/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.Family

/-!
# The symbols of the shells and of the interior: support, smoothness and kernels
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

private theorem coneKernel_spatialNorm_sq {n : ℕ} (w : Spacetime n) :
    spatialNorm w ^ 2 = ∑ i : Fin n, w i.castSucc ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (w i.castSucc))

private theorem coneKernel_spacetime_norm_sq {n : ℕ} (w : Spacetime n) :
    ‖w‖ ^ 2 = spatialNorm w ^ 2 + temporal w ^ 2 := by
  have hw : ‖w‖ ^ 2 = ∑ i : Fin (n + 1), w i ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq w
  rw [hw, Fin.sum_univ_castSucc, coneKernel_spatialNorm_sq]
  rfl

private theorem coneKernel_contDiff_spatialNorm_sq (n : ℕ) :
    ContDiff ℝ ∞ (fun w : Spacetime n => spatialNorm w ^ 2) := by
  have h : ContDiff ℝ ∞
      (fun w : Spacetime n => ∑ i : Fin n, w i.castSucc ^ 2) := by
    fun_prop
  simpa only [coneKernel_spatialNorm_sq] using h

private theorem coneKernel_contDiff_temporal (n : ℕ) :
    ContDiff ℝ ∞ (temporal (n := n)) := by
  unfold temporal
  fun_prop

private theorem coneKernel_apertureCut_zero_of_le {b : ℝ} (hb : b ≤ 3 / 4) :
    apertureCut b = 0 := by
  have hd : (3 / 4 : ℝ) ≤ dist b (3 / 2 : ℝ) := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  apply apertureCut.zero_of_le_dist
  exact hd

private theorem coneKernel_apertureCut_zero_of_ge {b : ℝ} (hb : 9 / 4 ≤ b) :
    apertureCut b = 0 := by
  have hd : (3 / 4 : ℝ) ≤ dist b (3 / 2 : ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  apply apertureCut.zero_of_le_dist
  exact hd

private theorem coneKernel_apertureCut_bounds {b : ℝ} (hb : apertureCut b ≠ 0) :
    3 / 4 < b ∧ b < 9 / 4 := by
  constructor
  · by_contra h
    exact hb (coneKernel_apertureCut_zero_of_le (le_of_not_gt h))
  · by_contra h
    exact hb (coneKernel_apertureCut_zero_of_ge (le_of_not_gt h))

private theorem coneKernel_timeCut_abs_bounds {t : ℝ}
    (ht : timeCut t + timeCut (-t) ≠ 0) :
    1 / 2 < |t| ∧ |t| < 2 := by
  by_cases hp : timeCut t = 0
  · have hn : timeCut (-t) ≠ 0 := by
      intro hn
      exact ht (by simp [hp, hn])
    have hs := positiveDyadicPower_support (δ := 0) hn
    have hneg : t < 0 := by linarith [hs.1]
    simpa only [abs_of_neg hneg] using hs
  · have hs := positiveDyadicPower_support (δ := 0) hp
    have hpos : 0 < t := by linarith [hs.1]
    simpa only [abs_of_pos hpos] using hs

private theorem coneKernel_contDiffAt_of_eventually_zero {n : ℕ}
    {f : ℝ × Spacetime n → ℂ} {q : ℝ × Spacetime n}
    (h : f =ᶠ[𝓝 q] fun _ => 0) :
    ContDiffAt ℝ ∞ f q := by
  have hz : ContDiffAt ℝ ∞ (fun _ : ℝ × Spacetime n => (0 : ℂ)) q :=
    contDiffAt_const
  exact hz.congr_of_eventuallyEq h

private theorem coneKernel_contDiff_coneFamily {n : ℕ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun q : ℝ × Spacetime n => coneFamily Φ q.1 q.2) := by
  have htime : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => temporal q.2) :=
    (coneKernel_contDiff_temporal n).comp contDiff_snd
  have hspace : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => spatialNorm q.2 ^ 2) :=
    (coneKernel_contDiff_spatialNorm_sq n).comp contDiff_snd
  have hac : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => apertureCut q.1) :=
    apertureCut.contDiff.comp contDiff_fst
  have htc : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n =>
        timeCut (temporal q.2) + timeCut (-temporal q.2)) :=
    ((contDiff_positiveDyadicPower 0).comp htime).add
      ((contDiff_positiveDyadicPower 0).comp htime.neg)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hb : q.1 = 0
  · apply coneKernel_contDiffAt_of_eventually_zero
    have hnear : ∀ᶠ r : ℝ × Spacetime n in 𝓝 q, r.1 < (3 / 4 : ℝ) := by
      apply (isOpen_lt continuous_fst continuous_const).mem_nhds
      change q.1 < (3 / 4 : ℝ)
      rw [hb]
      norm_num
    filter_upwards [hnear] with r hr
    have hz := coneKernel_apertureCut_zero_of_le (le_of_lt hr)
    simp [coneFamily, hz]
  by_cases ht : temporal q.2 = 0
  · apply coneKernel_contDiffAt_of_eventually_zero
    have hnear : ∀ᶠ r : ℝ × Spacetime n in 𝓝 q,
        |temporal r.2| < (1 / 2 : ℝ) := by
      apply (isOpen_lt htime.continuous.abs continuous_const).mem_nhds
      change |temporal q.2| < (1 / 2 : ℝ)
      rw [ht]
      norm_num
    filter_upwards [hnear] with r hr
    have hz₁ : timeCut (temporal r.2) = 0 :=
      positiveDyadicPower_zero_near 0 (le_of_lt hr)
    have hz₂ : timeCut (-temporal r.2) = 0 :=
      positiveDyadicPower_zero_near 0 (by
        simpa only [abs_neg] using le_of_lt hr)
    simp [coneFamily, hz₁, hz₂]
  have hh : ContDiffAt ℝ ∞
      (fun r : ℝ × Spacetime n => coneHeight r.1 r.2) q := by
    unfold coneHeight
    exact contDiffAt_const.sub
      (hspace.contDiffAt.div
        ((contDiff_fst.mul htime).pow 2).contDiffAt
        (pow_ne_zero 2 (mul_ne_zero hb ht)))
  have hreal : ContDiffAt ℝ ∞
      (fun r : ℝ × Spacetime n =>
        apertureCut r.1 *
          (timeCut (temporal r.2) + timeCut (-temporal r.2)) *
            Φ (coneHeight r.1 r.2)) q :=
    (hac.contDiffAt.mul htc.contDiffAt).mul (hΦ.contDiffAt.comp q hh)
  simpa [coneFamily, Function.comp_def] using
    Complex.ofRealCLM.contDiff.contDiffAt.comp q hreal

private theorem coneKernel_sq_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ 2 < y ^ 2 := by
  have hp : 0 < (y - x) * (y + x) :=
    mul_pos (sub_pos.mpr hxy) (by linarith)
  nlinarith only [hp]

private theorem coneKernel_le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  have hlt : y < x := lt_of_not_ge hxy
  have hp : 0 < (x - y) * (x + y) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith only [hp, h]

private theorem coneKernel_coneFamily_annulus {n : ℕ} {Φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → Φ y = 0) (b : ℝ) (w : Spacetime n)
    (hm : coneFamily Φ b w ≠ 0) :
    (2 : ℝ) ^ (-(3 : ℤ)) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (3 : ℤ) := by
  have hr :
      apertureCut b * (timeCut (temporal w) + timeCut (-temporal w)) *
        Φ (coneHeight b w) ≠ 0 := by
    intro hr
    apply hm
    simp only [coneFamily, hr, Complex.ofReal_zero]
  rcases mul_ne_zero_iff.mp hr with ⟨hct, hprofile⟩
  rcases mul_ne_zero_iff.mp hct with ⟨hcut, htime⟩
  have hb := coneKernel_apertureCut_bounds hcut
  have hτ := coneKernel_timeCut_abs_bounds htime
  have hbpos : 0 < b := by linarith [hb.1]
  have htne : temporal w ≠ 0 := by
    intro ht
    rw [ht, abs_zero] at hτ
    norm_num at hτ
  have hh : 0 < coneHeight b w := by
    by_contra h
    exact hprofile (hs _ (le_of_not_gt h))
  have hdenpos : 0 < (b * temporal w) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hbpos.ne' htne)
  have hdiv : spatialNorm w ^ 2 / (b * temporal w) ^ 2 < 1 := by
    unfold coneHeight at hh
    linarith
  have hsp : spatialNorm w ^ 2 < (b * temporal w) ^ 2 :=
    (div_lt_one hdenpos).mp hdiv
  have hbτ : |b * temporal w| < (9 / 2 : ℝ) := by
    calc
      |b * temporal w| = b * |temporal w| := by
        rw [abs_mul, abs_of_pos hbpos]
      _ < (9 / 4 : ℝ) * |temporal w| :=
        mul_lt_mul_of_pos_right hb.2 (by linarith [hτ.1])
      _ < (9 / 4 : ℝ) * 2 :=
        mul_lt_mul_of_pos_left hτ.2 (by norm_num)
      _ = 9 / 2 := by norm_num
  have hden_lt : (b * temporal w) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
    have h := coneKernel_sq_lt_sq (abs_nonneg (b * temporal w)) hbτ
    simpa only [sq_abs] using h
  have hτlo : (1 / 2 : ℝ) ^ 2 < temporal w ^ 2 := by
    have h := coneKernel_sq_lt_sq
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ.1
    simpa only [sq_abs] using h
  have hτhi : temporal w ^ 2 < (2 : ℝ) ^ 2 := by
    have h := coneKernel_sq_lt_sq (abs_nonneg (temporal w)) hτ.2
    simpa only [sq_abs] using h
  have hnorm := coneKernel_spacetime_norm_sq w
  have hlo : (1 / 8 : ℝ) ≤ ‖w‖ := by
    apply coneKernel_le_of_sq_le_sq (norm_nonneg w)
    nlinarith only [hnorm, hτlo, sq_nonneg (spatialNorm w)]
  have hhi : ‖w‖ ≤ (8 : ℝ) := by
    apply coneKernel_le_of_sq_le_sq (by norm_num)
    nlinarith only [hnorm, hsp, hden_lt, hτhi]
  constructor
  · calc
      (2 : ℝ) ^ (-(3 : ℤ)) = 1 / 8 := by norm_num
      _ ≤ ‖w‖ := hlo
  · calc
      ‖w‖ ≤ 8 := hhi
      _ = (2 : ℝ) ^ (3 : ℤ) := by norm_num

private theorem coneKernel_tsupport_coneFamily_subset {n : ℕ} {Φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → Φ y = 0) (b : ℝ) :
    tsupport (coneFamily (n := n) Φ b) ⊆
      closedBall (0 : Spacetime n) 8 := by
  apply closure_minimal ?_ isClosed_closedBall
  intro w hw
  have hnorm := (coneKernel_coneFamily_annulus hs b w hw).2
  norm_num at hnorm
  simpa only [mem_closedBall, dist_zero_right] using hnorm

private theorem coneKernel_hasCompactSupport_coneFamily {n : ℕ} {Φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → Φ y = 0) (b : ℝ) :
    HasCompactSupport (coneFamily (n := n) Φ b) := by
  exact (isCompact_closedBall (0 : Spacetime n) 8).of_isClosed_subset
    (isClosed_tsupport _) (coneKernel_tsupport_coneFamily_subset hs b)

/-- The symbols form a family in the annulus `1/8 ≤ |w| ≤ 8`. -/
theorem symbolFamily_coneFamily {n : ℕ} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hs : ∀ y, y ≤ 0 → Φ y = 0) : SymbolFamily 3 (coneFamily (n := n) Φ) := by
  refine ⟨coneKernel_contDiff_coneFamily hΦ, ?_⟩
  intro b w hw
  exact coneKernel_coneFamily_annulus hs b w hw

private theorem coneKernel_contDiff_shellProfile {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (R : ℝ) :
    ContDiff ℝ ∞ (shellProfile φ R) := by
  unfold shellProfile
  exact hφ.comp (contDiff_const.mul contDiff_id)

private theorem coneKernel_shellProfile_zero_of_nonpos {φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∀ y, y ≤ 0 → shellProfile φ R y = 0 := by
  intro y hy
  exact hs (R * y) (mul_nonpos_of_nonneg_of_nonpos hR hy)

private theorem coneKernel_contDiff_shellSymbol {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (R a : ℝ) :
    ContDiff ℝ ∞ (coneFamily (n := n) (shellProfile φ R) a) := by
  have hjoint :=
    coneKernel_contDiff_coneFamily (n := n)
      (coneKernel_contDiff_shellProfile hφ R)
  exact hjoint.comp (contDiff_const.prodMk contDiff_id)

private theorem coneKernel_hasCompactSupport_shellSymbol {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R) (a : ℝ) :
    HasCompactSupport (coneFamily (n := n) (shellProfile φ R) a) := by
  exact coneKernel_hasCompactSupport_coneFamily
    (coneKernel_shellProfile_zero_of_nonpos hs hR) a

private theorem coneKernel_scaled_comp_iteratedFDeriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {g : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    {J j : ℕ} {M H R : ℝ}
    (hM : 0 ≤ M) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hφbound : ∀ i, i ≤ J → ∀ t, ‖iteratedFDeriv ℝ i φ t‖ ≤ M)
    (hgbound : ∀ i, 1 ≤ i → i ≤ J → ∀ x,
      ‖iteratedFDeriv ℝ i g x‖ ≤ H)
    (hj : j ≤ J) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => φ (R * g y)) x‖ ≤
      ((j.factorial : ℝ) * M * H ^ j) * R ^ J := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hRH : (1 : ℝ) ≤ R * H := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ R * H := mul_le_mul hR hH zero_le_one hR0
  let L : ℝ →L[ℝ] ℝ := R • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR0 ?_
    intro t
    change ‖R * t‖ ≤ R * ‖t‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hR0]
  have hscaled : ContDiff ℝ ∞ (fun y => R * g y) :=
    contDiff_const.mul hg
  have hscale : ∀ i, 1 ≤ i → i ≤ j →
      ‖iteratedFDeriv ℝ i (fun y => R * g y) x‖ ≤ (R * H) ^ i := by
    intro i hi hij
    calc
      ‖iteratedFDeriv ℝ i (fun y => R * g y) x‖ =
          ‖iteratedFDeriv ℝ i (L ∘ g) x‖ := rfl
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i g x‖ :=
        L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp)
      _ ≤ R * H :=
        mul_le_mul hL (hgbound i hi (hij.trans hj) x) (norm_nonneg _) hR0
      _ = (R * H) ^ 1 := by rw [pow_one]
      _ ≤ (R * H) ^ i := pow_le_pow_right₀ hRH hi
  have hcomp :=
    norm_iteratedFDeriv_comp_le
      (𝕜 := ℝ) (n := j) (C := M) (D := R * H)
      hφ hscaled (by simp) x
      (fun i hi => hφbound i (hi.trans hj) _)
      hscale
  calc
    ‖iteratedFDeriv ℝ j (fun y => φ (R * g y)) x‖ ≤
        (j.factorial : ℝ) * M * (R * H) ^ j := by
      simpa only [Function.comp_def] using hcomp
    _ = ((j.factorial : ℝ) * M * H ^ j) * R ^ j := by
      rw [mul_pow]
      ring
    _ ≤ ((j.factorial : ℝ) * M * H ^ j) * R ^ J :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) (by positivity)

private theorem coneKernel_iteratedFDeriv_ofReal_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => (f y : ℂ)) x‖ ≤
      ‖iteratedFDeriv ℝ j f x‖ := by
  have hL : ‖Complex.ofRealCLM‖ ≤ (1 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro t
    change ‖(t : ℂ)‖ ≤ 1 * ‖t‖
    simp
  calc
    ‖iteratedFDeriv ℝ j (fun y => (f y : ℂ)) x‖ ≤
        ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j f x‖ :=
      Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)
    _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ :=
      mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j f x‖ := one_mul _

private theorem coneKernel_uniform_cutoff_profile_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ) {χ g : E → ℝ} {φ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g)
    (hφ : ContDiff ℝ ∞ φ)
    {K H M : ℝ} (hK : 0 ≤ K) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hχbound : ∀ j, j ≤ J → ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ K)
    (hgbound : ∀ j, 1 ≤ j → j ≤ J → ∀ x,
      ‖iteratedFDeriv ℝ j g x‖ ≤ H)
    (hφbound : ∀ j, j ≤ J → ∀ t, ‖iteratedFDeriv ℝ j φ t‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j, j ≤ J → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => ((χ y * φ (R * g y) : ℝ) : ℂ)) x‖ ≤
        C * R ^ J := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  let B : ℕ → ℝ := fun j =>
    ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * K * (((j - i).factorial : ℝ) * M * H ^ (j - i))
  have hB : ∀ j, 0 ≤ B j := by
    intro j
    dsimp only [B]
    exact Finset.sum_nonneg fun i _ => by positivity
  refine ⟨∑ j ∈ Finset.range (J + 1), B j,
    Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro R hR j hj x
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hprof : ContDiff ℝ ∞ (fun y => φ (R * g y)) :=
    hφ.comp (contDiff_const.mul hg)
  have hreal :
      ‖iteratedFDeriv ℝ j (fun y => χ y * φ (R * g y)) x‖ ≤ B j * R ^ J := by
    calc
      ‖iteratedFDeriv ℝ j (fun y => χ y * φ (R * g y)) x‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
              ‖iteratedFDeriv ℝ (j - i) (fun y => φ (R * g y)) x‖ :=
        norm_iteratedFDeriv_mul_le hχ hprof x (by simp)
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * K *
            ((((j - i).factorial : ℝ) * M * H ^ (j - i)) * R ^ J) := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hcut := hχbound i (hij.trans hj) x
        have hcomposition :=
          coneKernel_scaled_comp_iteratedFDeriv_bound hφ hg hM hH hR
            hφbound hgbound ((Nat.sub_le j i).trans hj) x
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _))
          hcomposition (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hK)
      _ = B j * R ^ J := by
        dsimp only [B]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hBj : B j ≤ ∑ l ∈ Finset.range (J + 1), B l :=
    Finset.single_le_sum (fun l _ => hB l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  calc
    ‖iteratedFDeriv ℝ j (fun y => ((χ y * φ (R * g y) : ℝ) : ℂ)) x‖ ≤
        ‖iteratedFDeriv ℝ j (fun y => χ y * φ (R * g y)) x‖ :=
      coneKernel_iteratedFDeriv_ofReal_bound (hχ.mul hprof) j x
    _ ≤ B j * R ^ J := hreal
    _ ≤ (∑ l ∈ Finset.range (J + 1), B l) * R ^ J :=
      mul_le_mul_of_nonneg_right hBj (pow_nonneg hR0 J)

private theorem coneKernel_decay_from_power_bounds
    {J : ℕ} {r u A : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hzero : u ≤ A) (hpower : r ^ J * u ≤ A) :
    u ≤ ((2 : ℝ) ^ J * A) / (r + 1) ^ J := by
  have hweighted : (r + 1) ^ J * u ≤ (2 : ℝ) ^ J * A := by
    by_cases hsmall : r ≤ 1
    · have hp : (r + 1) ^ J ≤ (2 : ℝ) ^ J := by
        gcongr
        linarith
      calc
        (r + 1) ^ J * u ≤ (2 : ℝ) ^ J * u :=
          mul_le_mul_of_nonneg_right hp hu
        _ ≤ (2 : ℝ) ^ J * A :=
          mul_le_mul_of_nonneg_left hzero (by positivity)
    · have hp : (r + 1) ^ J ≤ (2 * r) ^ J := by
        gcongr
        linarith
      calc
        (r + 1) ^ J * u ≤ (2 * r) ^ J * u :=
          mul_le_mul_of_nonneg_right hp hu
        _ = (2 : ℝ) ^ J * (r ^ J * u) := by
          rw [mul_pow]
          ring
        _ ≤ (2 : ℝ) ^ J * A :=
          mul_le_mul_of_nonneg_left hpower (by positivity)
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < r + 1) J)).mpr
  calc
    u * (r + 1) ^ J = (r + 1) ^ J * u := mul_comm _ _
    _ ≤ (2 : ℝ) ^ J * A := hweighted

private theorem coneKernel_decay_from_power_bounds_rpow
    (n : ℕ) {r u A : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hzero : u ≤ A)
    (hpower : r ^ (n + 3) * u ≤ A) :
    u ≤ ((2 : ℝ) ^ (n + 3) * A) *
      (r + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) := by
  have h := coneKernel_decay_from_power_bounds hr hu hzero hpower
  have he : -(((n + 1 : ℕ) : ℝ) + 2) = -((n + 3 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  simpa only [div_eq_mul_inv] using h

private noncomputable def coneKernel_heightSpaceBump (n : ℕ) :
    ContDiffBump (0 : Spacetime n) where
  rIn := 9
  rOut := 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def coneKernel_symbolSpaceBump (n : ℕ) :
    ContDiffBump (0 : Spacetime n) where
  rIn := 8
  rOut := 9
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def coneKernel_timeOriginBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem coneKernel_apertureCut_one {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) :
    apertureCut a = 1 := by
  apply apertureCut.one_of_mem_closedBall
  change dist a (3 / 2 : ℝ) ≤ 1 / 2
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩

private theorem coneKernel_heightSpaceBump_one {n : ℕ} {w : Spacetime n}
    (hw : ‖w‖ ≤ 9) :
    coneKernel_heightSpaceBump n w = 1 := by
  apply (coneKernel_heightSpaceBump n).one_of_mem_closedBall
  change dist w 0 ≤ (9 : ℝ)
  simpa only [dist_zero_right] using hw

private theorem coneKernel_symbolSpaceBump_one {n : ℕ} {w : Spacetime n}
    (hw : ‖w‖ ≤ 8) :
    coneKernel_symbolSpaceBump n w = 1 := by
  apply (coneKernel_symbolSpaceBump n).one_of_mem_closedBall
  change dist w 0 ≤ (8 : ℝ)
  simpa only [dist_zero_right] using hw

private theorem coneKernel_heightSpaceBump_zero {n : ℕ} {w : Spacetime n}
    (hw : 10 ≤ ‖w‖) :
    coneKernel_heightSpaceBump n w = 0 := by
  apply (coneKernel_heightSpaceBump n).zero_of_le_dist
  change (10 : ℝ) ≤ dist w 0
  simpa only [dist_zero_right] using hw

private theorem coneKernel_symbolSpaceBump_zero {n : ℕ} {w : Spacetime n}
    (hw : 9 ≤ ‖w‖) :
    coneKernel_symbolSpaceBump n w = 0 := by
  apply (coneKernel_symbolSpaceBump n).zero_of_le_dist
  change (9 : ℝ) ≤ dist w 0
  simpa only [dist_zero_right] using hw

private theorem coneKernel_timeOriginBump_one {t : ℝ} (ht : |t| ≤ 1 / 4) :
    coneKernel_timeOriginBump t = 1 := by
  apply coneKernel_timeOriginBump.one_of_mem_closedBall
  change dist t 0 ≤ (1 / 4 : ℝ)
  simpa only [Real.dist_eq, sub_zero] using ht

private theorem coneKernel_timeOriginBump_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    coneKernel_timeOriginBump t = 0 := by
  apply coneKernel_timeOriginBump.zero_of_le_dist
  change (1 / 2 : ℝ) ≤ dist t 0
  simpa only [Real.dist_eq, sub_zero] using ht

/-- A compactly supported smooth replacement for the height. -/
private noncomputable def coneKernel_heightExtension {n : ℕ}
    (q : ℝ × Spacetime n) : ℝ :=
  apertureCut q.1 * coneKernel_heightSpaceBump n q.2 *
    (1 - coneKernel_timeOriginBump (temporal q.2)) * coneHeight q.1 q.2

private theorem coneKernel_contDiff_heightExtension (n : ℕ) :
    ContDiff ℝ ∞ (coneKernel_heightExtension (n := n)) := by
  have htime : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => temporal q.2) :=
    (coneKernel_contDiff_temporal n).comp contDiff_snd
  have hspace : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => spatialNorm q.2 ^ 2) :=
    (coneKernel_contDiff_spatialNorm_sq n).comp contDiff_snd
  have hac : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => apertureCut q.1) :=
    apertureCut.contDiff.comp contDiff_fst
  have hsb : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n => coneKernel_heightSpaceBump n q.2) :=
    (coneKernel_heightSpaceBump n).contDiff.comp contDiff_snd
  have htb : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n =>
        1 - coneKernel_timeOriginBump (temporal q.2)) :=
    contDiff_const.sub (coneKernel_timeOriginBump.contDiff.comp htime)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hb : q.1 = 0
  · have hnear : ∀ᶠ r : ℝ × Spacetime n in 𝓝 q, r.1 < (3 / 4 : ℝ) := by
      apply (isOpen_lt continuous_fst continuous_const).mem_nhds
      change q.1 < (3 / 4 : ℝ)
      rw [hb]
      norm_num
    have heq : coneKernel_heightExtension (n := n) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hnear] with r hr
      have hz := coneKernel_apertureCut_zero_of_le (le_of_lt hr)
      simp [coneKernel_heightExtension, hz]
    have hz : ContDiffAt ℝ ∞ (fun _ : ℝ × Spacetime n => (0 : ℝ)) q :=
      contDiffAt_const
    exact hz.congr_of_eventuallyEq heq
  by_cases ht : temporal q.2 = 0
  · have hnear : ∀ᶠ r : ℝ × Spacetime n in 𝓝 q,
        |temporal r.2| < (1 / 4 : ℝ) := by
      apply (isOpen_lt htime.continuous.abs continuous_const).mem_nhds
      change |temporal q.2| < (1 / 4 : ℝ)
      rw [ht]
      norm_num
    have heq : coneKernel_heightExtension (n := n) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hnear] with r hr
      have hz := coneKernel_timeOriginBump_one (le_of_lt hr)
      simp [coneKernel_heightExtension, hz]
    have hz : ContDiffAt ℝ ∞ (fun _ : ℝ × Spacetime n => (0 : ℝ)) q :=
      contDiffAt_const
    exact hz.congr_of_eventuallyEq heq
  have hh : ContDiffAt ℝ ∞
      (fun r : ℝ × Spacetime n => coneHeight r.1 r.2) q := by
    unfold coneHeight
    exact contDiffAt_const.sub
      (hspace.contDiffAt.div
        ((contDiff_fst.mul htime).pow 2).contDiffAt
        (pow_ne_zero 2 (mul_ne_zero hb ht)))
  exact ((hac.contDiffAt.mul hsb.contDiffAt).mul htb.contDiffAt).mul hh

private theorem coneKernel_hasCompactSupport_heightExtension (n : ℕ) :
    HasCompactSupport (coneKernel_heightExtension (n := n)) := by
  have hS : IsCompact
      (Icc (0 : ℝ) 3 ×ˢ closedBall (0 : Spacetime n) 10) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Spacetime n) 10)
  apply hS.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ (isClosed_Icc.prod isClosed_closedBall)
  intro q hq
  have hcut : apertureCut q.1 ≠ 0 := by
    intro hz
    exact hq (by simp [coneKernel_heightExtension, hz])
  have hb := coneKernel_apertureCut_bounds hcut
  refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
  have hnorm : ‖q.2‖ ≤ 10 := by
    by_contra h
    have hz := coneKernel_heightSpaceBump_zero (le_of_lt (lt_of_not_ge h))
    exact hq (by simp [coneKernel_heightExtension, hz])
  simpa only [mem_closedBall, dist_zero_right] using hnorm

private theorem coneKernel_heightExtension_eq {n : ℕ} {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 2) {w : Spacetime n}
    (ht : 1 / 2 ≤ |temporal w|) (hw : ‖w‖ ≤ 9) :
    coneKernel_heightExtension (a, w) = coneHeight a w := by
  simp only [coneKernel_heightExtension, coneKernel_apertureCut_one ha,
    coneKernel_heightSpaceBump_one hw, coneKernel_timeOriginBump_zero ht,
    sub_zero, one_mul]

/-- A fixed compact amplitude; it equals the original time cutoff on the symbol support. -/
private noncomputable def coneKernel_amplitude {n : ℕ} (w : Spacetime n) : ℝ :=
  (timeCut (temporal w) + timeCut (-temporal w)) * coneKernel_symbolSpaceBump n w

private theorem coneKernel_contDiff_amplitude (n : ℕ) :
    ContDiff ℝ ∞ (coneKernel_amplitude (n := n)) := by
  have ht := coneKernel_contDiff_temporal n
  exact (((contDiff_positiveDyadicPower 0).comp ht).add
    ((contDiff_positiveDyadicPower 0).comp ht.neg)).mul
      (coneKernel_symbolSpaceBump n).contDiff

private theorem coneKernel_hasCompactSupport_amplitude (n : ℕ) :
    HasCompactSupport (coneKernel_amplitude (n := n)) := by
  apply (isCompact_closedBall (0 : Spacetime n) 9).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal ?_ isClosed_closedBall
  intro w hw
  have hnorm : ‖w‖ ≤ 9 := by
    by_contra h
    have hz := coneKernel_symbolSpaceBump_zero (le_of_lt (lt_of_not_ge h))
    exact hw (by simp [coneKernel_amplitude, hz])
  simpa only [mem_closedBall, dist_zero_right] using hnorm

private theorem coneKernel_symbolSpaceBump_mul_shellSymbol {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R)
    (a : ℝ) (w : Spacetime n) :
    (coneKernel_symbolSpaceBump n w : ℂ) *
        coneFamily (shellProfile φ R) a w =
      coneFamily (shellProfile φ R) a w := by
  by_cases hm : coneFamily (shellProfile φ R) a w = 0
  · simp only [hm, mul_zero]
  have hn := (coneKernel_coneFamily_annulus
    (coneKernel_shellProfile_zero_of_nonpos hs hR) a w hm).2
  have hnorm : ‖w‖ ≤ 8 := by
    norm_num at hn
    exact hn
  simp only [coneKernel_symbolSpaceBump_one hnorm, Complex.ofReal_one, one_mul]

private theorem coneKernel_shellSymbol_factorization {n : ℕ} {φ : ℝ → ℝ}
    (hs : ∀ y, y ≤ 0 → φ y = 0) {R : ℝ} (hR : 0 ≤ R)
    {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (w : Spacetime n) :
    coneFamily (shellProfile φ R) a w =
      ((coneKernel_amplitude w *
        φ (R * coneKernel_heightExtension (a, w)) : ℝ) : ℂ) := by
  have hmul := coneKernel_symbolSpaceBump_mul_shellSymbol hs hR a w
  by_cases ht : timeCut (temporal w) + timeCut (-temporal w) = 0
  · simp [coneFamily, coneKernel_amplitude, ht]
  by_cases hb : coneKernel_symbolSpaceBump n w = 0
  · have hm : coneFamily (shellProfile φ R) a w = 0 := by
      simpa only [hb, Complex.ofReal_zero, zero_mul] using hmul.symm
    simp [hm, coneKernel_amplitude, hb]
  have hnorm : ‖w‖ ≤ 9 := by
    by_contra h
    exact hb (coneKernel_symbolSpaceBump_zero (le_of_lt (lt_of_not_ge h)))
  have heq := coneKernel_heightExtension_eq ha
    (le_of_lt (coneKernel_timeCut_abs_bounds ht).1) hnorm
  calc
    coneFamily (shellProfile φ R) a w =
        (coneKernel_symbolSpaceBump n w : ℂ) *
          coneFamily (shellProfile φ R) a w := hmul.symm
    _ = ((coneKernel_amplitude w *
          φ (R * coneKernel_heightExtension (a, w)) : ℝ) : ℂ) := by
      rw [heq]
      simp only [coneFamily, shellProfile, coneKernel_amplitude,
        coneKernel_apertureCut_one ha, one_mul, Complex.ofReal_mul]
      ring

private theorem coneKernel_norm_iteratedFDeriv_comp_right_le
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤
      ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  calc
    ‖(iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L)‖ ≤
        ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖ := by
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j := by simp
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * 1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg L) hL) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j f (L x)‖ := mul_one _

private theorem coneKernel_norm_iteratedFDeriv_slice_le
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f (a, y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (a, x)‖ := by
  let L : E →L[ℝ] ℝ × E :=
    (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro y
    change ‖((0 : ℝ), y)‖ ≤ 1 * ‖y‖
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y), one_mul]
    exact le_rfl
  have hshift : ContDiff ℝ ∞
      (fun q : ℝ × E => f ((a, (0 : E)) + q)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have heq : (fun y : E => f (a, y)) =
      (fun q : ℝ × E => f ((a, (0 : E)) + q)) ∘ L := by
    funext y
    simp [L]
  calc
    ‖iteratedFDeriv ℝ j (fun y => f (a, y)) x‖ =
        ‖iteratedFDeriv ℝ j
          ((fun q : ℝ × E => f ((a, (0 : E)) + q)) ∘ L) x‖ := by rw [heq]
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun q : ℝ × E => f ((a, (0 : E)) + q)) (L x)‖ :=
      coneKernel_norm_iteratedFDeriv_comp_right_le hshift L hL j x
    _ = ‖iteratedFDeriv ℝ j f (a, x)‖ := by
      rw [iteratedFDeriv_comp_add_left]
      simp [L]

/-- Uniform symbol derivative bounds, obtained first on the product space and then on slices. -/
private theorem coneKernel_compact_profile_symbol_bounds
    (n : ℕ) {χ : Spacetime n → ℝ} {g : ℝ × Spacetime n → ℝ} {φ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : ℝ,
      ∀ j, j ≤ n + 3 → ∀ w : Spacetime n,
        ‖iteratedFDeriv ℝ j
          (fun y : Spacetime n => ((χ y * φ (R * g (a, y)) : ℝ) : ℂ)) w‖ ≤
            C * R ^ (n + 3) := by
  obtain ⟨K, hK, hχbound⟩ :=
    hcχ.exists_bound_iteratedFDeriv hχ (n + 3)
  obtain ⟨H, hH, hgbound⟩ :=
    hcg.exists_bound_iteratedFDeriv hg (n + 3)
  obtain ⟨M, hM, hφbound⟩ :=
    hcφ.exists_bound_iteratedFDeriv hφ (n + 3)
  let π : (ℝ × Spacetime n) →L[ℝ] Spacetime n :=
    ContinuousLinearMap.snd ℝ ℝ (Spacetime n)
  have hπ : ‖π‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro q
    change ‖q.2‖ ≤ 1 * ‖q‖
    rw [one_mul, Prod.norm_def]
    exact le_max_right _ _
  have hχjoint : ContDiff ℝ ∞ (fun q : ℝ × Spacetime n => χ q.2) :=
    hχ.comp contDiff_snd
  have hχjointbound : ∀ j, j ≤ n + 3 → ∀ q : ℝ × Spacetime n,
      ‖iteratedFDeriv ℝ j (fun r : ℝ × Spacetime n => χ r.2) q‖ ≤ K := by
    intro j hj q
    calc
      ‖iteratedFDeriv ℝ j (fun r : ℝ × Spacetime n => χ r.2) q‖ =
          ‖iteratedFDeriv ℝ j (χ ∘ π) q‖ := rfl
      _ ≤ ‖iteratedFDeriv ℝ j χ (π q)‖ :=
        coneKernel_norm_iteratedFDeriv_comp_right_le hχ π hπ j q
      _ ≤ K := hχbound j hj (π q)
  have hgjointbound : ∀ j, 1 ≤ j → j ≤ n + 3 → ∀ q,
      ‖iteratedFDeriv ℝ j g q‖ ≤ max 1 H := by
    intro j hj₁ hj q
    exact (hgbound j hj q).trans (le_max_right 1 H)
  obtain ⟨C, hC, hbound⟩ :=
    coneKernel_uniform_cutoff_profile_derivatives (n + 3)
      hχjoint hg hφ hK (le_max_left (1 : ℝ) H) hM
      hχjointbound hgjointbound hφbound
  refine ⟨C, hC, ?_⟩
  intro R hR a j hj w
  have hjoint : ContDiff ℝ ∞
      (fun q : ℝ × Spacetime n =>
        ((χ q.2 * φ (R * g q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (hχjoint.mul (hφ.comp (contDiff_const.mul hg)))
  calc
    ‖iteratedFDeriv ℝ j
        (fun y : Spacetime n => ((χ y * φ (R * g (a, y)) : ℝ) : ℂ)) w‖ ≤
        ‖iteratedFDeriv ℝ j
          (fun q : ℝ × Spacetime n =>
            ((χ q.2 * φ (R * g q) : ℝ) : ℂ)) (a, w)‖ :=
      coneKernel_norm_iteratedFDeriv_slice_le hjoint a j w
    _ ≤ C * R ^ (n + 3) := hbound R hR j hj (a, w)

/-- All norm moments of derivatives of a smooth compactly supported symbol are integrable. -/
private theorem coneKernel_integrable_moment_iteratedFDeriv
    (n : ℕ) {σ : Spacetime n → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ) (i j : ℕ) :
    Integrable
      (fun w : Spacetime n => ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) := by
  have hd : Continuous (iteratedFDeriv ℝ j σ) :=
    hσ.continuous_iteratedFDeriv (by simp)
  have hcont : Continuous
      (fun w : Spacetime n => ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) :=
    (continuous_norm.pow i).mul hd.norm
  have hsupp :
      tsupport (fun w : Spacetime n => ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) ⊆
        tsupport σ := by
    apply closure_minimal ?_ (isClosed_tsupport σ)
    intro w hw
    have hnonzero : iteratedFDeriv ℝ j σ w ≠ 0 := by
      intro hz
      exact hw (by simp only [hz, norm_zero, mul_zero])
    exact (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := σ) j)
      (subset_closure hnonzero)
  exact hcont.integrable_of_hasCompactSupport
    (hcσ.of_isClosed_subset (isClosed_tsupport _) hsupp)

/-- A common compact support converts uniform derivative bounds into uniform
bounds on the zeroth and first norm moments. -/
private theorem coneKernel_integral_moment_bound_on_compact
    (n : ℕ) {K : Set (Spacetime n)} (hK : IsCompact K)
    {L : ℝ} (hL : 1 ≤ L) (hLK : ∀ w ∈ K, ‖w‖ ≤ L)
    {σ : Spacetime n → ℂ} (hsupp : tsupport σ ⊆ K)
    {B : ℝ} (_ : 0 ≤ B) {j : ℕ}
    (hderiv : ∀ w, ‖iteratedFDeriv ℝ j σ w‖ ≤ B)
    {i : ℕ} (hi : i ≤ 1) :
    (∫ w : Spacetime n, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) ≤
      (L * volume.real K) * B := by
  have hzero (w : Spacetime n) (hw : w ∉ K) :
      iteratedFDeriv ℝ j σ w = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hw (hsupp
      ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := σ) j) hmem))
  have heq :
      (∫ w : Spacetime n, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) =
        ∫ w in K, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖ := by
    rw [← integral_indicator hK.measurableSet]
    congr 1
    funext w
    by_cases hw : w ∈ K
    · simp only [Set.indicator_of_mem hw]
    · simp only [Set.indicator_of_notMem hw, hzero w hw, norm_zero, mul_zero]
  have hpoint : ∀ w ∈ K,
      ‖‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖‖ ≤ L * B := by
    intro w hw
    have hpow : ‖w‖ ^ i ≤ L := by
      calc
        ‖w‖ ^ i ≤ L ^ i := pow_le_pow_left₀ (norm_nonneg w) (hLK w hw) i
        _ ≤ L ^ 1 := pow_le_pow_right₀ hL hi
        _ = L := pow_one _
    have hp :
        ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖ ≤ L * B :=
      mul_le_mul hpow (hderiv w) (norm_nonneg _)
        (le_trans zero_le_one hL)
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg w) i) (norm_nonneg _))]
      using hp
  have hb := norm_setIntegral_le_of_norm_le_const_ae'
    (μ := volume) (s := K)
    (f := fun w : Spacetime n => ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖)
    hK.measure_lt_top
    (Filter.Eventually.of_forall fun w hw => hpoint w hw)
  have hn :
      0 ≤ ∫ w in K, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖ :=
    integral_nonneg fun w =>
      mul_nonneg (pow_nonneg (norm_nonneg w) i) (norm_nonneg _)
  rw [heq]
  calc
    (∫ w in K, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) ≤
        (L * B) * volume.real K := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb
    _ = (L * volume.real K) * B := by ring

/-- The Fourier integration-by-parts step, expressed only in terms of the
finitely many integrable derivative moments it uses. -/
private theorem coneKernel_fourier_power_bound_of_moments
    (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ σ : Spacetime n → ℂ,
      ContDiff ℝ ∞ σ → HasCompactSupport σ →
      ∀ A : ℝ, 0 ≤ A →
      (∀ i, i ≤ 1 → ∀ j, j ≤ n + 3 →
        (∫ w : Spacetime n, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) ≤ A) →
      ∀ z : Spacetime n,
        ‖𝓕⁻ σ z‖ ≤ D * A ∧
        ‖z‖ ^ (n + 3) * ‖𝓕⁻ σ z‖ ≤ D * A ∧
        ‖fderiv ℝ (𝓕⁻ σ) z‖ ≤ D * A ∧
        ‖z‖ ^ (n + 3) * ‖fderiv ℝ (𝓕⁻ σ) z‖ ≤ D * A := by
  refine ⟨2 * Real.pi * 4 ^ (n + 3) * (2 * (n + 4)), by positivity, ?_⟩
  intro σ hσ hc A hA hmom z
  have hint : ∀ k m : ℕ, Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ m σ v‖) := by
    intro k m
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_norm.pow k).mul (hσ.continuous_iteratedFDeriv (mod_cast le_top)).norm
    · exact ((hc.iteratedFDeriv m).norm).mul_left
  have key : ∀ k, k ≤ 1 → ∀ m, m ≤ n + 3 →
      ‖z‖ ^ m * ‖iteratedFDeriv ℝ k (𝓕⁻ σ) z‖ ≤ 2 * Real.pi * 4 ^ (n + 3) * (2 * (n + 4)) * A := by
    intro k hk m hm
    have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f := σ) hσ
      (fun k m _ _ => hint k m) (k := k) (n := m) le_top le_top (-z)
    have h2 : 𝓕⁻ σ = 𝓕 σ ∘ (LinearIsometryEquiv.neg ℝ : Spacetime n ≃ₗᵢ[ℝ] Spacetime n) := by
      funext w
      simp [Real.fourierInv_eq_fourier_neg]
    have h3 : ‖iteratedFDeriv ℝ k (𝓕⁻ σ) z‖ = ‖iteratedFDeriv ℝ k (𝓕 σ) (-z)‖ := by
      rw [h2, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
      rfl
    rw [h3]
    rw [norm_neg] at h1
    refine h1.trans ?_
    have hsum : ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ v‖ ≤ (2 * ((n : ℝ) + 4)) * A := by
      refine (Finset.sum_le_card_nsmul _ _ A ?_).trans ?_
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact hmom p.1 (by omega) p.2 (by omega)
      · rw [Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hA
        have h4 : ((k + 1) * (m + 1) : ℕ) ≤ 2 * (n + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        calc (((k + 1) * (m + 1) : ℕ) : ℝ) ≤ ((2 * (n + 4) : ℕ) : ℝ) := by exact_mod_cast h4
          _ = _ := by push_cast; ring
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h5 : (2 * Real.pi) ^ k ≤ 2 * Real.pi := by
      calc (2 * Real.pi) ^ k ≤ (2 * Real.pi) ^ 1 := pow_le_pow_right₀ hpi hk
        _ = _ := pow_one _
    have h6 : (2 * (k : ℝ) + 2) ^ m ≤ 4 ^ (n + 3) := by
      have h7 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      calc (2 * (k : ℝ) + 2) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ ≤ 4 ^ (n + 3) := pow_le_pow_right₀ (by norm_num) hm
    have h8 : 0 ≤ ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ v‖ :=
      Finset.sum_nonneg fun p _ => integral_nonneg fun v => by positivity
    calc (2 * Real.pi) ^ k * (2 * (k : ℝ) + 2) ^ m *
          ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
            ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ v‖
        ≤ (2 * Real.pi * 4 ^ (n + 3)) * ((2 * ((n : ℝ) + 4)) * A) := by
          refine mul_le_mul (mul_le_mul h5 h6 (by positivity) (by positivity)) hsum h8 (by positivity)
      _ = _ := by ring
  have h00 := key 0 (by omega) 0 (by omega)
  have h01 := key 0 (by omega) (n + 3) le_rfl
  have h10 := key 1 le_rfl 0 (by omega)
  have h11 := key 1 le_rfl (n + 3) le_rfl
  rw [norm_iteratedFDeriv_zero] at h00 h01
  rw [norm_iteratedFDeriv_one] at h10 h11
  rw [pow_zero, one_mul] at h00 h10
  exact ⟨h00, h01, h10, h11⟩

/-- The remaining integration-by-parts estimate, before converting power bounds to decay. -/
private theorem coneKernel_uniform_compact_symbol_fourier_power_bound
    (n : ℕ) (K : Set (Spacetime n)) (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ σ : Spacetime n → ℂ,
      ContDiff ℝ ∞ σ → tsupport σ ⊆ K →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j, j ≤ n + 3 → ∀ w, ‖iteratedFDeriv ℝ j σ w‖ ≤ B) →
      ∀ z : Spacetime n,
        ‖𝓕⁻ σ z‖ ≤ D * B ∧
        ‖z‖ ^ (n + 3) * ‖𝓕⁻ σ z‖ ≤ D * B ∧
        ‖fderiv ℝ (𝓕⁻ σ) z‖ ≤ D * B ∧
        ‖z‖ ^ (n + 3) * ‖fderiv ℝ (𝓕⁻ σ) z‖ ≤ D * B := by
  obtain ⟨L, hL, hLK⟩ := hK.isBounded.exists_pos_norm_le
  let T : ℝ := max 1 L
  have hT : 1 ≤ T := le_max_left 1 L
  have hKT : ∀ w ∈ K, ‖w‖ ≤ T := by
    intro w hw
    exact (hLK w hw).trans (le_max_right 1 L)
  let V : ℝ := T * volume.real K
  have hV : 0 ≤ V :=
    mul_nonneg (le_trans zero_le_one hT) ENNReal.toReal_nonneg
  obtain ⟨D, hD, hfourier⟩ := coneKernel_fourier_power_bound_of_moments n
  refine ⟨D * V, mul_nonneg hD hV, ?_⟩
  intro σ hσ hsupp B hB hderiv z
  have hcσ : HasCompactSupport σ :=
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hmoment : ∀ i, i ≤ 1 → ∀ j, j ≤ n + 3 →
      (∫ w : Spacetime n, ‖w‖ ^ i * ‖iteratedFDeriv ℝ j σ w‖) ≤ V * B := by
    intro i hi j hj
    exact coneKernel_integral_moment_bound_on_compact n hK hT hKT hsupp hB
      (hderiv j hj) hi
  simpa only [mul_assoc] using
    hfourier σ hσ hcσ (V * B) (mul_nonneg hV hB) hmoment z

/-- The remaining Fourier estimate: fixed compact support and finitely many uniform
derivative bounds control both the inverse Fourier transform and its first derivative. -/
private theorem coneKernel_uniform_compact_symbol_fourier_bound
    (n : ℕ) (K : Set (Spacetime n)) (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ σ : Spacetime n → ℂ,
      ContDiff ℝ ∞ σ → tsupport σ ⊆ K →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j, j ≤ n + 3 → ∀ w, ‖iteratedFDeriv ℝ j σ w‖ ≤ B) →
      ∀ z : Spacetime n,
        ‖𝓕⁻ σ z‖ ≤
          D * B * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) ∧
        ‖fderiv ℝ (𝓕⁻ σ) z‖ ≤
          D * B * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) := by
  obtain ⟨D, hD, hbound⟩ :=
    coneKernel_uniform_compact_symbol_fourier_power_bound n K hK
  refine ⟨(2 : ℝ) ^ (n + 3) * D, mul_nonneg (by positivity) hD, ?_⟩
  intro σ hσ hsupp B hB hderiv z
  obtain ⟨hzero, hpower, hzero', hpower'⟩ :=
    hbound σ hσ hsupp B hB hderiv z
  constructor
  · have h := coneKernel_decay_from_power_bounds_rpow n
      (norm_nonneg z) (norm_nonneg (𝓕⁻ σ z)) hzero hpower
    simpa only [mul_assoc] using h
  · have h := coneKernel_decay_from_power_bounds_rpow n
      (norm_nonneg z) (norm_nonneg (fderiv ℝ (𝓕⁻ σ) z)) hzero' hpower'
    simpa only [mul_assoc] using h

/-- The remaining analytic estimate, with all singular cone-height expressions removed.
The expected scale exponent is the number `n + 3` of integrations by parts. -/
private theorem coneKernel_compact_profile_fourier_bound
    (n : ℕ) {χ : Spacetime n → ℝ} {g : ℝ × Spacetime n → ℝ} {φ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2,
      ∀ z : Spacetime n,
        ‖𝓕⁻ (fun w : Spacetime n => ((χ w * φ (R * g (a, w)) : ℝ) : ℂ)) z‖ ≤
          C * R ^ (n + 3) * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) ∧
        ‖fderiv ℝ
            (𝓕⁻ (fun w : Spacetime n => ((χ w * φ (R * g (a, w)) : ℝ) : ℂ))) z‖ ≤
          C * R ^ (n + 3) * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) := by
  obtain ⟨C, hC, hderiv⟩ :=
    coneKernel_compact_profile_symbol_bounds n hχ hcχ hg hcg hφ hcφ
  obtain ⟨D, hD, hfourier⟩ :=
    coneKernel_uniform_compact_symbol_fourier_bound n (tsupport χ) hcχ
  refine ⟨D * C, mul_nonneg hD hC, ?_⟩
  intro R hR a ha z
  let σ : Spacetime n → ℂ :=
    fun w => ((χ w * φ (R * g (a, w)) : ℝ) : ℂ)
  have hslice : ContDiff ℝ ∞ (fun w : Spacetime n => g (a, w)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hσ : ContDiff ℝ ∞ σ :=
    Complex.ofRealCLM.contDiff.comp
      (hχ.mul (hφ.comp (contDiff_const.mul hslice)))
  have hsupp : tsupport σ ⊆ tsupport χ := by
    apply closure_minimal ?_ (isClosed_tsupport χ)
    intro w hw
    by_contra h
    have hz : χ w = 0 := by
      by_contra hn
      exact h (subset_closure hn)
    exact hw (by simp [σ, hz])
  have hB : 0 ≤ C * R ^ (n + 3) :=
    mul_nonneg hC (pow_nonneg (le_trans zero_le_one hR) _)
  have hb : ∀ j, j ≤ n + 3 → ∀ w,
      ‖iteratedFDeriv ℝ j σ w‖ ≤ C * R ^ (n + 3) :=
    hderiv R hR a
  simpa only [mul_assoc] using
    hfourier σ hσ hsupp (C * R ^ (n + 3)) hB hb z

/-- The kernels of the shells and their gradients decay fast, with a constant that is polynomial in
`R`, uniformly in the aperture. -/
theorem coneFamily_kernel_bound (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y, y ≤ 0 → φ y = 0) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a ∈ Icc (1 : ℝ) 2, ∀ z : Spacetime n,
      ‖𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a) z‖ ≤
        C * R ^ e * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) ∧
      ‖fderiv ℝ (𝓕⁻ (coneFamily (n := n) (shellProfile φ R) a)) z‖ ≤
        C * R ^ e * (‖z‖ + 1) ^ (-(((n + 1 : ℕ) : ℝ) + 2)) := by
  obtain ⟨C, hC, hbound⟩ :=
    coneKernel_compact_profile_fourier_bound n
      (coneKernel_contDiff_amplitude n)
      (coneKernel_hasCompactSupport_amplitude n)
      (coneKernel_contDiff_heightExtension n)
      (coneKernel_hasCompactSupport_heightExtension n) hφ hc
  refine ⟨C, n + 3, hC, ?_⟩
  intro R hR a ha z
  have heq : coneFamily (n := n) (shellProfile φ R) a =
      fun w : Spacetime n =>
        ((coneKernel_amplitude w *
          φ (R * coneKernel_heightExtension (a, w)) : ℝ) : ℂ) := by
    funext w
    exact coneKernel_shellSymbol_factorization hs
      (le_trans zero_le_one hR) ha w
  rw [heq]
  exact hbound R hR a ha z

end ConeMultiplier
