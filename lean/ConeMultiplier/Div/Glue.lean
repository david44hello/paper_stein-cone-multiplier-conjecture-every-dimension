/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Block
public import ConeMultiplier.Div.ConeImage
public import ConeMultiplier.Div.Eta
public import ConeMultiplier.Div.Selection

/-!
# Theorem 1.4: gluing the blocks
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

/-- An aperture below all frequency ratios of `F` annihilates `F`. -/
theorem coneOp_eq_zero_of_ratio {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a)
    {F : 𝓢(Spacetime n, ℂ)}
    (h : ∀ w, 𝓕 F w ≠ 0 → temporal w ≠ 0 ∧ a < spatialNorm w / |temporal w|) (z : Spacetime n) :
    coneOp lam a F z = 0 := by
  have h1 := coneOp_near hlam a F 0 (δ := 0) (fun w hw => by
    obtain ⟨h2, h3⟩ := h w hw
    rw [coneSymbol_eq_profile ha h2, profile,
      ite_eq_right (not_lt.2 ((one_le_div ha).2 h3.le))]
    simp) z
  simpa using h1

/-- An aperture far above all frequency ratios of `F` changes `F` only a little. -/
theorem coneOp_sub_le_of_ratio {lam Lam a ρ : ℝ} (hlam : 0 ≤ lam) (hLam : lam ≤ Lam) (ha : 0 < a)
    (hρ : ρ ≤ a) {F : 𝓢(Spacetime n, ℂ)}
    (h : ∀ w, 𝓕 F w ≠ 0 → temporal w ≠ 0 ∧ spatialNorm w / |temporal w| < ρ) (z : Spacetime n) :
    ‖coneOp lam a F z - F z‖ ≤ max 1 Lam * (ρ / a) ^ 2 * ∫ w, ‖𝓕 F w‖ := by
  have h1 := coneOp_near hlam a F 1 (δ := max 1 Lam * (ρ / a) ^ 2) (fun w hw => by
    obtain ⟨h2, h3⟩ := h w hw
    have h0 : 0 ≤ spatialNorm w / |temporal w| := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hs0 : 0 ≤ spatialNorm w / |temporal w| / a := div_nonneg h0 ha.le
    have hs1 : spatialNorm w / |temporal w| / a < 1 := (div_lt_one ha).2 (h3.trans_le hρ)
    have h4 := one_sub_profile hlam hLam hs0 hs1
    rw [coneSymbol_eq_profile ha h2, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev, Real.norm_of_nonneg h4.1]
    refine h4.2.trans ?_
    gcongr) z
  simpa using h1

theorem tsum_half_pow_succ : ∑' β : ℕ, (1 / 2 : ℝ) ^ (β + 1) = 1 := by
  simp only [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

theorem summable_half_pow_succ : Summable fun β : ℕ => (1 / 2 : ℝ) ^ (β + 1) :=
  (summable_nat_add_iff 1).2 summable_geometric_two

/-- **Theorem 1.4** with a prescribed positive function `η`: the function `f` satisfies `|f| ≤ η`. -/
theorem divergence (hn : 1 ≤ n) {η : 𝓢(Spacetime n, ℂ)} {e : Spacetime n → ℝ}
    (hη : ∀ z, η z = (e z : ℂ)) (he : ∀ z, 0 < e z)
    (hsupp : HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ))) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlim : Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) :
    ∃ f : Spacetime n → ℝ, Continuous f ∧ (∀ z, |f z| ≤ e z) ∧
      ∃ u : ℝ → ℝ → Spacetime n → ℝ,
        (∀ b lam, 0 < b → 0 < lam → Continuous (u b lam) ∧
          IsConeImage lam b (fun z => (f z : ℂ)) fun z => (u b lam z : ℂ)) ∧
        ∀ᵐ z, ∃ (β₀ : ℕ) (k : ℕ → ℕ), StrictMono k ∧ ∀ β, β₀ ≤ β →
          ∀ lam ∈ Icc (1 / ((β : ℝ) + 1)) (β + 1),
            ((β : ℝ) - 1) * e z - 2 ≤ |u (a (k β)) lam z| := by
  -- the constants
  have hQfin : ∀ β : ℕ, volume (Metric.closedBall (0 : Spacetime n) β) ≠ ∞ := fun β =>
    measure_closedBall_lt_top.ne
  choose m B ε hm hB hε hV hgain using fun β : ℕ =>
    exists_blockConstants (volume (Metric.closedBall (0 : Spacetime n) β)).toNNReal β
  choose Lam hLam0 hblock using fun β => finite_block hn hη he hsupp (hm β) (hB β) (hε β)
  set c : ℕ → ℝ := fun β => (1 / 2) ^ (β + 1) / B β with hc
  have hB0 : ∀ β, (0 : ℝ) < B β := fun β => by exact_mod_cast hB β
  have hB1 : ∀ β, (1 : ℝ) ≤ B β := fun β => by exact_mod_cast hB β
  have hc0 : ∀ β, 0 < c β := fun β => div_pos (by positivity) (hB0 β)
  have hcB : ∀ β, c β * B β = (1 / 2) ^ (β + 1) := fun β => div_mul_cancel₀ _ (hB0 β).ne'
  have hc1 : ∀ β, c β ≤ 1 := fun β => by
    refine (div_le_self (by positivity) (hB1 β)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  -- the factors that make a block invisible
  set x : ℕ → ℕ → ℝ := fun σ γ => ((σ : ℝ) + 1) * (c γ * Lam γ * 2 ^ (γ + 1)) with hx
  have hx0 : ∀ σ γ, 0 ≤ x σ γ := fun σ γ =>
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hc0 γ).le (hLam0 γ)) (by positivity))
  set X : ℕ → ℝ := fun σ => 1 + ∑ γ ∈ Finset.range (σ + 1), x σ γ with hX
  have hX1 : ∀ σ, 1 ≤ X σ := fun σ => by
    have := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.range (σ + 1)) => hx0 σ γ
    simp only [hX]
    linarith
  have hXm : Monotone X := by
    intro σ τ h
    simp only [hX]
    gcongr 1 + ?_
    refine (Finset.sum_le_sum fun γ _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun γ _ _ => hx0 τ γ)
    simp only [hx]
    have : (σ : ℝ) ≤ τ := by exact_mod_cast h
    have := hLam0 γ
    have := hc0 γ
    gcongr
  have hxX : ∀ σ γ, γ ≤ σ → x σ γ ≤ X σ := fun σ γ h => by
    have := Finset.single_le_sum (fun γ (_ : γ ∈ Finset.range (σ + 1)) => hx0 σ γ)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    simp only [hX]
    linarith
  -- the apertures and the blocks
  obtain ⟨κ, hκ8, hκm, hκsep, hκfix⟩ := exists_blocks ha hlim (fun β => 2 ^ m β - 1)
    (fun β => by have := Nat.one_lt_two_pow (n := m β) (by have := hm β; omega); omega) hX1 hXm
  have hlamβ : ∀ β : ℕ, (0 : ℝ) < 1 / ((β : ℝ) + 1) := fun β => by positivity
  have hlamle : ∀ β : ℕ, 1 / ((β : ℝ) + 1) ≤ (β : ℝ) + 1 := fun β => by
    have h : (1 : ℝ) ≤ (β : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) β]
    exact (div_le_self zero_le_one h).trans h
  choose F F' hF hFB hFL hFsupp E hE hEz using fun β =>
    hblock β (1 / ((β : ℝ) + 1)) ((β : ℝ) + 1) (hlamβ β) (hlamle β) (fun j => a (κ β j))
      (fun j => ha _) (hκ8 β) (Metric.closedBall 0 β)
  -- a block seen from far away
  have hinvis : ∀ γ σ : ℕ, γ ≤ σ → ∀ b : ℝ, 0 < b →
      ((∀ i, 3 * b ≤ a (κ γ i)) ∨ ∀ i, X σ * a (κ γ i) ≤ b) → ∀ lam : ℝ, 0 ≤ lam →
      lam ≤ (σ : ℝ) + 1 → ∀ z, ‖(c γ : ℂ) * coneOp lam b (F γ) z‖ ≤ (1 / 2) ^ (γ + 1) * (e z + 1) := by
    intro γ σ hγσ b hb hfar lam hlam hlamσ z
    have hez := he z
    rcases hfar with hfar | hfar
    · rw [coneOp_eq_zero_of_ratio hlam hb (fun w hw => ?_) z]
      · simp only [mul_zero, norm_zero]
        positivity
      · obtain ⟨h1, j, h2, -⟩ := hFsupp γ w hw
        exact ⟨h1, by linarith [hfar j]⟩
    · have hXσ := hX1 σ
      have hXpos : 0 < X σ := by linarith
      have hρ : b / X σ ≤ b := div_le_self hb.le hXσ
      have h1 := coneOp_sub_le_of_ratio hlam hlamσ hb hρ (F := F γ) (fun w hw => by
        obtain ⟨h1, j, -, h2⟩ := hFsupp γ w hw
        refine ⟨h1, h2.trans_le ?_⟩
        rw [le_div_iff₀ hXpos]
        have := hfar j
        have := ha (κ γ j)
        nlinarith) z
      have hσ1 : (1 : ℝ) ≤ (σ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) σ]
      rw [max_eq_right hσ1] at h1
      have h2 : c γ * (((σ : ℝ) + 1) * (b / X σ / b) ^ 2 * ∫ w, ‖𝓕 (F γ) w‖) ≤
          (1 / 2) ^ (γ + 1) := by
        have h3 : (b / X σ / b) ^ 2 ≤ 1 / X σ := by
          rw [show b / X σ / b = 1 / X σ by field_simp, sq]
          exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one hXpos]; exact hXσ)
        have h4 : x σ γ / X σ ≤ 1 := (div_le_one hXpos).2 (hxX σ γ hγσ)
        have h5 : (0 : ℝ) ≤ ∫ w, ‖𝓕 (F γ) w‖ := integral_nonneg fun _ => norm_nonneg _
        have h6 := hFL γ
        have h7 := hc0 γ
        calc c γ * (((σ : ℝ) + 1) * (b / X σ / b) ^ 2 * ∫ w, ‖𝓕 (F γ) w‖)
            ≤ c γ * (((σ : ℝ) + 1) * (1 / X σ) * Lam γ) := by gcongr
          _ = x σ γ / X σ * (1 / 2) ^ (γ + 1) := by
              simp only [hx]
              have : (2 : ℝ) ^ (γ + 1) * (1 / 2) ^ (γ + 1) = 1 := by
                rw [← mul_pow]; norm_num
              linear_combination (-(c γ * ((σ : ℝ) + 1) * Lam γ / X σ)) * this
          _ ≤ (1 / 2) ^ (γ + 1) := mul_le_of_le_one_left (by positivity) h4
      have h8 : ‖F γ z‖ ≤ B γ * e z := by
        rw [hF, Complex.norm_real]
        exact hFB γ z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 γ).le]
      have h9 : ‖coneOp lam b (F γ) z‖ ≤ ‖coneOp lam b (F γ) z - F γ z‖ + ‖F γ z‖ := by
        have := norm_add_le (coneOp lam b (F γ) z - F γ z) (F γ z)
        rwa [sub_add_cancel] at this
      calc c γ * ‖coneOp lam b (F γ) z‖
          ≤ c γ * (((σ : ℝ) + 1) * (b / X σ / b) ^ 2 * ∫ w, ‖𝓕 (F γ) w‖) + c γ * (B γ * e z) := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (h9.trans (add_le_add h1 h8)) (hc0 γ).le
        _ ≤ (1 / 2) ^ (γ + 1) + (1 / 2) ^ (γ + 1) * e z := by
            have h10 : c γ * (B γ * e z) = (1 / 2) ^ (γ + 1) * e z := by rw [← hcB, mul_assoc]
            rw [h10]
            linarith
        _ = _ := by ring
  -- the function `f`
  have hterm : ∀ β z, |c β * F' β z| ≤ (1 / 2) ^ (β + 1) * e z := fun β z => by
    rw [abs_mul, abs_of_pos (hc0 β), ← hcB, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFB β z) (hc0 β).le
  obtain ⟨Emax, hEmax⟩ : ∃ Emax : ℝ, ∀ z, e z ≤ Emax := by
    obtain ⟨C, hC⟩ := η.decay 0 0
    refine ⟨C, fun z => ?_⟩
    have h := hC.2 z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, hη, Complex.norm_real] at h
    exact (le_abs_self _).trans h
  have hEmax0 : 0 ≤ Emax := (he 0).le.trans (hEmax 0)
  have hF'c : ∀ β, Continuous (F' β) := fun β => by
    have : F' β = fun z => (F β z).re := funext fun z => by rw [hF, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp (F β).continuous
  have hsumf : ∀ z, Summable fun β => c β * F' β z := fun z =>
    Summable.of_norm_bounded (summable_half_pow_succ.mul_right (e z)) fun β => hterm β z
  have hfe : ∀ z (s : Finset ℕ), ‖∑' β, c β * F' β z - ∑ β ∈ s, c β * F' β z‖ ≤
      (∑' β : ℕ, (1 / 2 : ℝ) ^ (β + 1) - ∑ β ∈ s, (1 / 2 : ℝ) ^ (β + 1)) * e z := by
    intro z s
    have h1 := (hsumf z).sum_add_tsum_compl (s := s)
    have h2 := summable_half_pow_succ.sum_add_tsum_compl (s := s)
    rw [← h1, ← h2, add_sub_cancel_left, add_sub_cancel_left, ← tsum_mul_right]
    exact tsum_of_norm_bounded
      ((summable_half_pow_succ.subtype _).mul_right (e z)).hasSum fun β => hterm β z
  set f : Spacetime n → ℝ := fun z => ∑' β, c β * F' β z with hf
  have hfc : Continuous f := by
    refine continuous_tsum (fun β => continuous_const.mul (hF'c β))
      (summable_half_pow_succ.mul_right Emax) fun β z => (hterm β z).trans ?_
    exact mul_le_mul_of_nonneg_left (hEmax z) (by positivity)
  have hfle : ∀ z, |f z| ≤ e z := fun z => by
    have h := hfe z ∅
    simp only [Finset.sum_empty, sub_zero, tsum_half_pow_succ, one_mul] at h
    exact h
  -- the partial sums
  set P : ℕ → 𝓢(Spacetime n, ℂ) := fun M => ∑ β ∈ Finset.range M, (c β : ℂ) • F β with hP
  have hPz : ∀ M z, P M z = ((∑ β ∈ Finset.range M, c β * F' β z : ℝ) : ℂ) := fun M z => by
    simp only [hP, sum_apply, smul_apply, smul_eq_mul, hF]
    push_cast
    rfl
  have hfL : MemLp (fun z => (f z : ℂ)) 2 := by
    refine MemLp.of_le (η.memLp 2 volume)
      (Complex.continuous_ofReal.comp hfc).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [hη, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (he z).le]
    exact hfle z
  have hPf : Tendsto (fun M => eLpNorm (⇑(P M) - fun z => (f z : ℂ)) 2) atTop (𝓝 0) := by
    have h1 : ∀ M, eLpNorm (⇑(P M) - fun z => (f z : ℂ)) 2 ≤
        ENNReal.ofReal (∑' β : ℕ, (1 / 2 : ℝ) ^ (β + 1) -
          ∑ β ∈ Finset.range M, (1 / 2 : ℝ) ^ (β + 1)) * eLpNorm η 2 := by
      intro M
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((P M).continuous.sub (Complex.continuous_ofReal.comp hfc)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_) 2
      rw [Pi.sub_apply, hPz]
      change ‖((∑ β ∈ Finset.range M, c β * F' β z : ℝ) : ℂ) - ((f z : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev, hη, Complex.norm_real, Real.norm_of_nonneg (he z).le]
      exact hfe z _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h1
    have h2 := (summable_half_pow_succ.hasSum.tendsto_sum_nat).const_sub
      (∑' β : ℕ, (1 / 2 : ℝ) ^ (β + 1))
    rw [sub_self] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := eLpNorm η 2) (ENNReal.tendsto_ofReal h2)
      (Or.inr (η.memLp 2 volume).eLpNorm_ne_top)
    simpa using h3
  -- the images
  have hbound : ∀ b lam : ℝ, 0 < b → 0 < lam → ∃ g : ℕ → ℝ, Summable g ∧
      ∀ γ z, ‖(c γ : ℂ) * coneOp lam b (F γ) z‖ ≤ g γ := by
    intro b lam hb hlam
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge lam
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (hκfix b hb)
    refine ⟨fun γ => if max M₁ M₂ ≤ γ then (1 / 2) ^ (γ + 1) * (Emax + 1) else c γ * Lam γ, ?_,
      fun γ z => ?_⟩
    · refine (summable_half_pow_succ.mul_right (Emax + 1)).congr_atTop ?_
      filter_upwards [eventually_ge_atTop (max M₁ M₂)] with γ hγ
      rw [ite_eq_left hγ]
    · simp only
      split_ifs with h
      · have h1 : (M₁ : ℝ) ≤ γ := by exact_mod_cast (le_max_left _ _).trans h
        refine (hinvis γ γ le_rfl b hb (hM₂ γ ((le_max_right _ _).trans h)) lam hlam.le
          (by linarith) z).trans ?_
        gcongr
        exact hEmax z
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 γ).le]
        exact mul_le_mul_of_nonneg_left ((norm_coneOp_le hlam.le b _ z).trans (hFL γ)) (hc0 γ).le
  set uc : ℝ → ℝ → Spacetime n → ℂ := fun b lam z => ∑' γ, (c γ : ℂ) * coneOp lam b (F γ) z with huc
  have hreal : ∀ b lam z, uc b lam z = (((uc b lam z).re : ℝ) : ℂ) := fun b lam z => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    simp only [huc, Complex.conj_tsum, map_mul, Complex.conj_ofReal]
    exact tsum_congr fun γ => by rw [conj_coneOp lam b (hF γ)]
  refine ⟨f, hfc, hfle, fun b lam z => (uc b lam z).re, fun b lam hb hlam => ?_, ?_⟩
  · obtain ⟨g, hg, hgz⟩ := hbound b lam hb hlam
    have h1 : Continuous (uc b lam) :=
      continuous_tsum (fun γ => continuous_const.mul (continuous_coneOp hlam.le b (F γ))) hg hgz
    refine ⟨Complex.continuous_re.comp h1, ?_⟩
    simp only [← hreal]
    refine isConeImage_of_tendsto hlam.le b P hfL hPf fun z => ?_
    have h2 : Summable fun γ => (c γ : ℂ) * coneOp lam b (F γ) z :=
      Summable.of_norm_bounded hg fun γ => hgz γ z
    refine h2.hasSum.tendsto_sum_nat.congr fun M => ?_
    rw [hP, coneOp_sum hlam.le]
  -- Borel–Cantelli
  have hBC : ∑' β, volume (E β) ≠ ∞ := by
    have h1 : ∀ β, volume (E β) ≤ ENNReal.ofReal ((1 / 2) ^ β) := fun β => by
      refine (hE β).trans ?_
      rw [← ENNReal.coe_toNNReal (hQfin β), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by have := hε β; positivity)]
      exact ENNReal.ofReal_le_ofReal (hV β)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun β => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hBC] with z hz
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1 hz
  obtain ⟨β₂, hβ₂⟩ := exists_nat_ge ‖z‖
  have hNpos : ∀ β, 0 < 2 ^ m β - 1 := fun β => by
    have := Nat.one_lt_two_pow (n := m β) (by have := hm β; omega)
    omega
  have hj : ∀ β, ∃ j : Fin (2 ^ m β - 1), max β₁ β₂ ≤ β →
      ∀ lam ∈ Icc (1 / ((β : ℝ) + 1)) ((β : ℝ) + 1),
        ((m β : ℝ) / 3 - 1 - max 1 ((β : ℝ) + 1)) * e z - 1 ≤
          ‖coneOp lam (a (κ β j)) (F β) z‖ := fun β => by
    by_cases h : max β₁ β₂ ≤ β
    · have hzβ : z ∈ Metric.closedBall (0 : Spacetime n) β := by
        rw [mem_closedBall_zero_iff]
        exact hβ₂.trans (by exact_mod_cast (le_max_right _ _).trans h)
      obtain ⟨j, hj⟩ := hEz β z ⟨hzβ, hβ₁ β ((le_max_left _ _).trans h)⟩
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hNpos β⟩, fun h' => absurd h' h⟩
  choose j hj using hj
  refine ⟨max β₁ β₂, fun β => κ β (j β), fun β γ h => hκm β γ _ _ h, fun β hβ lam hlam => ?_⟩
  have hlam0 : 0 < lam := (hlamβ β).trans_le hlam.1
  have hb := ha (κ β (j β))
  obtain ⟨g, hg, hgz⟩ := hbound _ lam hb hlam0
  have hs : Summable fun γ => (c γ : ℂ) * coneOp lam (a (κ β (j β))) (F γ) z :=
    Summable.of_norm_bounded hg fun γ => hgz γ z
  have habs : |(uc (a (κ β (j β))) lam z).re| = ‖uc (a (κ β (j β))) lam z‖ := by
    conv_rhs => rw [hreal, Complex.norm_real]
    rfl
  rw [habs]
  have hsplit := hs.tsum_eq_add_tsum_ite β
  have hrest : ‖∑' γ, if γ = β then (0 : ℂ) else (c γ : ℂ) * coneOp lam (a (κ β (j β))) (F γ) z‖ ≤
      e z + 1 := by
    have h1 : HasSum (fun γ : ℕ => (1 / 2 : ℝ) ^ (γ + 1) * (e z + 1)) (1 * (e z + 1)) := by
      have h2 := summable_half_pow_succ.hasSum.mul_right (e z + 1)
      rwa [tsum_half_pow_succ] at h2
    refine (tsum_of_norm_bounded h1 fun γ => ?_).trans_eq (one_mul _)
    have hez := he z
    split_ifs with h
    · rw [norm_zero]
      positivity
    · refine hinvis γ (max β γ) (le_max_right _ _) _ hb (hκsep β γ (Ne.symm h) (j β)) lam hlam0.le
        (hlam.2.trans ?_) z
      have : (β : ℝ) ≤ ((max β γ : ℕ) : ℝ) := by exact_mod_cast le_max_left β γ
      linarith
  have hmain := hj β hβ lam hlam
  have h1 : (β : ℝ) * e z - 1 ≤ ‖(c β : ℂ) * coneOp lam (a (κ β (j β))) (F β) z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 β).le]
    have h2 : (β : ℝ) ≤ c β * ((m β : ℝ) / 3 - 1 - max 1 ((β : ℝ) + 1)) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hgain β) (hc0 β).le)
      have h3 : (1 / 2 : ℝ) ^ (β + 1) * 2 ^ (β + 1) = 1 := by rw [← mul_pow]; norm_num
      have h4 := hcB β
      linear_combination (-(β : ℝ)) * h3 - (β : ℝ) * 2 ^ (β + 1) * h4
    have h5 := mul_le_mul_of_nonneg_left hmain (hc0 β).le
    have h6 := mul_le_mul_of_nonneg_right h2 (he z).le
    have h7 := hc1 β
    linarith
  have h2 := norm_sub_le_norm_add ((c β : ℂ) * coneOp lam (a (κ β (j β))) (F β) z)
    (∑' γ, if γ = β then (0 : ℂ) else (c γ : ℂ) * coneOp lam (a (κ β (j β))) (F γ) z)
  simp only [huc]
  rw [hsplit]
  linarith

end ConeMultiplier
