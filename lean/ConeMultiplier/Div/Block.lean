/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Carriers
public import ConeMultiplier.Div.Modulate
public import ConeMultiplier.Div.TreePackets

/-!
# The Finite Block Lemma (Lemma 5.1)
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n N : ℕ}

/-- The packet function with carriers `w` and phases `θ`. -/
noncomputable def packetSum (K : Fin N → Finset (Fin N → ℤ)) (C : Fin N → (Fin N → ℤ) → ℂ)
    (w : Fin N → Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (θ : Fin N → UnitAddCircle) :
    𝓢(Spacetime n, ℂ) :=
  ∑ q ∈ Finset.univ.sigma K, (C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)) •
    modulate (∑ i, (q.2 i : ℝ) • w i) η

/-- The phases at the point `z`. -/
noncomputable def phaseAt (w : Fin N → Spacetime n) (z : Spacetime n) (θ : Fin N → UnitAddCircle) :
    Fin N → UnitAddCircle :=
  fun i => ((⟪w i, z⟫ : ℝ) : UnitAddCircle) + θ i

theorem char_eq_fourier (x : ℝ) (k : ℤ) :
    (Real.fourierChar ((k : ℝ) * x) : ℂ) = fourier k (x : UnitAddCircle) := by
  rw [Real.fourierChar_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem char_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (Real.fourierChar (∑ i ∈ s, x i) : ℂ) = ∏ i ∈ s, (Real.fourierChar (x i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

theorem modulate_phase (w : Fin N → Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (k : Fin N → ℤ)
    (θ : Fin N → UnitAddCircle) (z : Spacetime n) :
    (∏ i, (fourier (k i) (θ i) : ℂ)) * modulate (∑ i, (k i : ℝ) • w i) η z =
      (∏ i, (fourier (k i) (phaseAt w z θ i) : ℂ)) * η z := by
  rw [modulate_apply, sum_inner]
  have h1 : (Real.fourierChar (∑ i, ⟪(k i : ℝ) • w i, z⟫) : ℂ) =
      ∏ i, (fourier (k i) ((⟪w i, z⟫ : ℝ) : UnitAddCircle) : ℂ) := by
    simp only [real_inner_smul_left, ← char_eq_fourier, char_sum]
  rw [h1, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [phaseAt, fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, mul_comm]

theorem packetSum_apply (K : Fin N → Finset (Fin N → ℤ)) (C : Fin N → (Fin N → ℤ) → ℂ)
    (w : Fin N → Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (θ : Fin N → UnitAddCircle)
    (z : Spacetime n) :
    packetSum K C w η θ z =
      (∑ j, ∑ k ∈ K j, C j k * ∏ i, (fourier (k i) (phaseAt w z θ i) : ℂ)) * η z := by
  rw [packetSum, sum_apply, Finset.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_eq_mul, mul_assoc, modulate_phase, mul_assoc]

theorem norm_coef (_K : Fin N → Finset (Fin N → ℤ)) (C : Fin N → (Fin N → ℤ) → ℂ)
    (θ : Fin N → UnitAddCircle) (q : (_ : Fin N) × (Fin N → ℤ)) :
    ‖C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)‖ = ‖C q.1 q.2‖ := by
  rw [norm_mul, norm_prod]
  simp [fourier_apply]

theorem fourier_packetSum (K : Fin N → Finset (Fin N → ℤ)) (C : Fin N → (Fin N → ℤ) → ℂ)
    (w : Fin N → Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (θ : Fin N → UnitAddCircle)
    (v : Spacetime n) :
    𝓕 (packetSum K C w η θ) v = ∑ q ∈ Finset.univ.sigma K,
      (C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)) * 𝓕 η (v - ∑ i, (q.2 i : ℝ) • w i) := by
  have h1 : (𝓕 (packetSum K C w η θ) : 𝓢(Spacetime n, ℂ)) = ∑ q ∈ Finset.univ.sigma K,
      (C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)) •
        𝓕 (modulate (∑ i, (q.2 i : ℝ) • w i) η) := by
    have := map_sum (SchwartzMap.fourierTransformCLM ℂ : 𝓢(Spacetime n, ℂ) →L[ℂ] _)
      (fun q : (_ : Fin N) × (Fin N → ℤ) => (C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)) •
        modulate (∑ i, (q.2 i : ℝ) • w i) η) (Finset.univ.sigma K)
    rw [packetSum]
    simpa only [SchwartzMap.fourierTransformCLM_apply, map_smul] using this
  rw [h1, sum_apply]
  simp only [smul_apply, smul_eq_mul, fourier_modulate]

theorem integral_fourier_packetSum_le (K : Fin N → Finset (Fin N → ℤ))
    (C : Fin N → (Fin N → ℤ) → ℂ) (w : Fin N → Spacetime n) (η : 𝓢(Spacetime n, ℂ))
    (θ : Fin N → UnitAddCircle) :
    ∫ v, ‖𝓕 (packetSum K C w η θ) v‖ ≤
      (∑ q ∈ Finset.univ.sigma K, ‖C q.1 q.2‖) * ∫ v, ‖𝓕 η v‖ := by
  have hi : ∀ u, Integrable fun v => ‖𝓕 η (v - u)‖ := fun u =>
    ((𝓕 η : 𝓢(Spacetime n, ℂ)).integrable.comp_sub_right u).norm
  calc ∫ v, ‖𝓕 (packetSum K C w η θ) v‖
      ≤ ∫ v, ∑ q ∈ Finset.univ.sigma K, ‖C q.1 q.2‖ * ‖𝓕 η (v - ∑ i, (q.2 i : ℝ) • w i)‖ := by
        refine integral_mono (𝓕 (packetSum K C w η θ)).integrable.norm
          (integrable_finsetSum _ fun q _ => (hi _).const_mul _) fun v => ?_
        simp only [fourier_packetSum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [norm_mul, norm_coef K C θ q]
    _ = _ := by
        rw [integral_finsetSum _ fun q _ => (hi _).const_mul _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul, integral_sub_right_eq_self (fun v => ‖𝓕 η v‖)]

/-- A good choice of the phases: the average of the exceptional measure over the torus is the
measure of the exceptional set of the torus. -/
theorem exists_phase (w : Fin N → Spacetime n) {bad : Set (Fin N → UnitAddCircle)}
    (hbad : MeasurableSet bad) (Q : Set (Spacetime n)) :
    ∃ θ, volume {z ∈ Q | phaseAt w z θ ∈ bad} ≤ volume bad * volume Q := by
  have hcont : Continuous fun p : (Fin N → UnitAddCircle) × Spacetime n => phaseAt w p.2 p.1 := by
    refine continuous_pi fun i => ?_
    exact ((AddCircle.continuous_mk' 1).comp (by fun_prop)).add (by fun_prop)
  have hS : MeasurableSet {p : (Fin N → UnitAddCircle) × Spacetime n | phaseAt w p.2 p.1 ∈ bad} :=
    hcont.measurable hbad
  have hslice : ∀ θ, volume.restrict Q {z | phaseAt w z θ ∈ bad} =
      volume {z ∈ Q | phaseAt w z θ ∈ bad} := fun θ => by
    have h1 : MeasurableSet {z | phaseAt w z θ ∈ bad} := hS.preimage measurable_prodMk_left
    rw [Measure.restrict_apply h1]
    congr 1
    ext z
    exact and_comm
  have hz : ∀ z, volume {θ : Fin N → UnitAddCircle | phaseAt w z θ ∈ bad} = volume bad := fun z =>
    measure_preimage_add volume (fun i => ((⟪w i, z⟫ : ℝ) : UnitAddCircle)) bad
  have hprob : IsProbabilityMeasure (volume : Measure (Fin N → UnitAddCircle)) := by
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
    exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => volume))
  obtain ⟨θ, hθ⟩ := exists_le_lintegral (μ := (volume : Measure (Fin N → UnitAddCircle)))
    (f := fun θ => volume.restrict Q {z | phaseAt w z θ ∈ bad})
    (measurable_measure_prodMk_left hS).aemeasurable
  refine ⟨θ, (hslice θ).symm.trans_le (hθ.trans_eq ?_)⟩
  have h1 := Measure.prod_apply (μ := (volume : Measure (Fin N → UnitAddCircle)))
    (ν := volume.restrict Q) hS
  have h2 := Measure.prod_apply_symm (μ := (volume : Measure (Fin N → UnitAddCircle)))
    (ν := volume.restrict Q) hS
  calc ∫⁻ θ, volume.restrict Q {z | phaseAt w z θ ∈ bad}
      = ∫⁻ z in Q, volume {θ : Fin N → UnitAddCircle | phaseAt w z θ ∈ bad} := h1.symm.trans h2
    _ = volume bad * volume Q := by simp only [hz, lintegral_const, Measure.restrict_apply_univ]

/-- **The Finite Block Lemma** (Lemma 5.1), for a positive Schwartz function `η` with compactly
supported Fourier transform. The bound `Λ` for the `L¹` norm of the Fourier transform depends on
`m`, `B`, `ε`, `η` only. -/
theorem finite_block (hn : 1 ≤ n) {η : 𝓢(Spacetime n, ℂ)} {e : Spacetime n → ℝ}
    (hη : ∀ z, η z = (e z : ℂ)) (he : ∀ z, 0 < e z)
    (hsupp : HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ))) {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Lam : ℝ, 0 ≤ Lam ∧ ∀ (lam₀ lam₁ : ℝ), 0 < lam₀ → lam₀ ≤ lam₁ → ∀ a : Fin (2 ^ m - 1) → ℝ,
      (∀ j, 0 < a j) → (∀ i j, i < j → 8 * a i ≤ a j) → ∀ Q : Set (Spacetime n),
      ∃ (F : 𝓢(Spacetime n, ℂ)) (F' : Spacetime n → ℝ), (∀ z, F z = (F' z : ℂ)) ∧
        (∀ z, |F' z| ≤ B * e z) ∧ (∫ w, ‖𝓕 F w‖ ≤ Lam) ∧
        (∀ w, 𝓕 F w ≠ 0 → temporal w ≠ 0 ∧ ∃ j, a j / 3 < spatialNorm w / |temporal w| ∧
          spatialNorm w / |temporal w| < 2 * a j / 3) ∧
        ∃ X : Set (Spacetime n), volume X ≤ ENNReal.ofReal (m / B ^ 2 + ε) * volume Q ∧
          ∀ z ∈ Q \ X, ∃ j, ∀ lam ∈ Icc lam₀ lam₁,
            ((m : ℝ) / 3 - 1 - max 1 lam₁) * e z - 1 ≤ ‖coneOp lam (a j) F z‖ := by
  obtain ⟨K, C, ord, G, hG, hK, hGc, hG1, hGB, hbad⟩ := exists_treePackets hm hB hε
  set M : ℝ := ∑ q ∈ Finset.univ.sigma K, ‖C q.1 q.2‖ with hM
  set I : ℝ := ∫ v, ‖𝓕 η v‖ with hI
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨M * I, mul_nonneg hM0 hI0, fun lam₀ lam₁ h₀ hle a ha hsep Q => ?_⟩
  have hδ' : 0 < 1 / (M * I + 1) := by positivity
  obtain ⟨δ, hδ, hprof⟩ := exists_profile_near ha hsep (lam₁ := lam₁) h₀ hδ'
  obtain ⟨ρ, hρ⟩ := hsupp.isCompact.isBounded.exists_norm_le
  obtain ⟨w, hw⟩ := exists_carriers hn ord K hK a ha ρ hδ
  -- the frequencies of the packets
  have hfreq : ∀ j, ∀ k ∈ K j, ∀ v, 𝓕 η (v - ∑ i, (k i : ℝ) • w i) ≠ 0 →
      temporal v ≠ 0 ∧ |spatialNorm v / |temporal v| - a j / 2| ≤ δ := by
    intro j k hk v hv
    have h1 := hw j k hk (v - ∑ i, (k i : ℝ) • w i) (hρ _ (subset_tsupport _ hv))
    simpa only [add_sub_cancel] using h1
  have hbadm : MeasurableSet {φ : Fin (2 ^ m - 1) → UnitAddCircle |
      ∀ j, |∑ i ∈ Finset.Iic j, G i φ| < (m : ℝ) / 3 - 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => (isOpen_lt
      (continuous_finsetSum _ fun i _ => hGc i).abs continuous_const).measurableSet
  obtain ⟨θ, hθ⟩ := exists_phase w hbadm Q
  have hval : ∀ z, packetSum K C w η θ z = (((∑ j, G j (phaseAt w z θ)) * e z : ℝ) : ℂ) := by
    intro z
    rw [packetSum_apply, hη]
    push_cast
    simp only [hG]
  refine ⟨packetSum K C w η θ, fun z => (∑ j, G j (phaseAt w z θ)) * e z, hval, fun z => ?_,
    integral_fourier_packetSum_le K C w η θ, fun v hv => ?_, _, hθ.trans (by gcongr), ?_⟩
  · rw [abs_mul, abs_of_pos (he z)]
    exact mul_le_mul_of_nonneg_right (hGB _) (he z).le
  · rw [fourier_packetSum] at hv
    obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have h1 := hfreq q.1 q.2 (Finset.mem_sigma.1 hq).2 v (right_ne_zero_of_mul hq0)
    exact ⟨h1.1, q.1, (hprof q.1 q.1 lam₀ ⟨le_rfl, hle⟩ _ h1.2).1⟩
  · rintro z ⟨hzQ, hzX⟩
    have hz : ∃ j, (m : ℝ) / 3 - 1 ≤ |∑ i ∈ Finset.Iic j, G i (phaseAt w z θ)| := by
      by_contra hcon
      push Not at hcon
      exact hzX ⟨hzQ, hcon⟩
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, fun lam hlam => ?_⟩
    have hlam0 : 0 ≤ lam := h₀.le.trans hlam.1
    -- the main term
    set p : Fin (2 ^ m - 1) → ℝ := fun i => profile lam (a i / 2 / a j) with hp
    have hmain : ‖coneOp lam (a j) (packetSum K C w η θ) z -
        (((∑ i, p i * G i (phaseAt w z θ)) * e z : ℝ) : ℂ)‖ ≤ 1 := by
      have hrew : (((∑ i, p i * G i (phaseAt w z θ)) * e z : ℝ) : ℂ) =
          ∑ q ∈ Finset.univ.sigma K, (C q.1 q.2 * ∏ i, (fourier (q.2 i) (θ i) : ℂ)) *
            ((p q.1 : ℂ) * modulate (∑ i, (q.2 i : ℝ) • w i) η z) := by
        push_cast
        simp only [hG]
        rw [Finset.sum_sigma, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 := modulate_phase w η k θ z
        rw [hη] at h1
        linear_combination (-(C i k) * (p i : ℂ)) * h1
      rw [packetSum, coneOp_sum hlam0, hrew, ← Finset.sum_sub_distrib]
      calc ‖∑ q ∈ Finset.univ.sigma K, _‖
          ≤ ∑ q ∈ Finset.univ.sigma K, ‖C q.1 q.2‖ * (1 / (M * I + 1) * I) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            rw [← mul_sub, norm_mul, norm_coef K C θ q]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (coneOp_near hlam0 (a j) _ (p q.1 : ℂ) (δ := 1 / (M * I + 1))
              (fun v hv => ?_) z).trans_eq (by rw [integral_norm_fourier_modulate])
            rw [fourier_modulate] at hv
            have h1 := hfreq q.1 q.2 (Finset.mem_sigma.1 hq).2 v hv
            rw [coneSymbol_eq_profile (ha j) h1.1, ← Complex.ofReal_sub, Complex.norm_real]
            exact (hprof q.1 j lam hlam _ h1.2).2
        _ = M * I / (M * I + 1) := by rw [← Finset.sum_mul, ← hM]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
    obtain ⟨hzero, hsum⟩ := sum_one_sub_profile ha hsep hlam0 hlam.2 j
    have hrestrict : ∑ i, p i * G i (phaseAt w z θ) =
        ∑ i ∈ Finset.Iic j, p i * G i (phaseAt w z θ) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [hp]
      simp only [hzero i (not_le.1 fun h => hi (Finset.mem_Iic.2 h)), zero_mul]
    have hlow : (m : ℝ) / 3 - 1 - max 1 lam₁ ≤ |∑ i, p i * G i (phaseAt w z θ)| := by
      have h1 : |∑ i ∈ Finset.Iic j, G i (phaseAt w z θ) -
          ∑ i ∈ Finset.Iic j, p i * G i (phaseAt w z θ)| ≤ max 1 lam₁ := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hsum)
        rw [show G i (phaseAt w z θ) - p i * G i (phaseAt w z θ) =
          (1 - p i) * G i (phaseAt w z θ) by ring, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hG1 i _)
      rw [hrestrict]
      have h2 := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.Iic j, G i (phaseAt w z θ))
        (∑ i ∈ Finset.Iic j, p i * G i (phaseAt w z θ))
      linarith
    have h3 := norm_sub_norm_le (((∑ i, p i * G i (phaseAt w z θ)) * e z : ℝ) : ℂ)
      (coneOp lam (a j) (packetSum K C w η θ) z)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (he z)] at h3
    have h4 := mul_le_mul_of_nonneg_right hlow (he z).le
    linarith

end ConeMultiplier
