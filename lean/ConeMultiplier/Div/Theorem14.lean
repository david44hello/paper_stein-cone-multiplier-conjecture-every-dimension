/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Glue

/-!
# Theorem 1.4: universal simultaneous divergence almost everywhere
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- **Theorem 1.4** with one Schwartz function `η` that dominates `f`, for all sequences of apertures. -/
theorem universal_divergence {n : ℕ} (hn : 1 ≤ n) :
    ∃ η : 𝓢(Spacetime n, ℂ), HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ)) ∧ ∀ a : ℕ → ℝ, (∀ k, 0 < a k) →
      (Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) →
      ∃ f : Spacetime n → ℝ, Continuous f ∧ (∀ z, |f z| ≤ ‖η z‖) ∧ ∃ u : ℝ → ℝ → Spacetime n → ℝ,
        (∀ b lam, 0 < b → 0 < lam → Continuous (u b lam) ∧
          IsConeImage lam b (fun z => (f z : ℂ)) fun z => (u b lam z : ℂ)) ∧
        ∀ᵐ z,
          (∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j => ⨅ lam : Icc lam₀ lam₁, |u (a (k j)) lam z|) atTop atTop) ∧
          ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, ∃ᶠ k in atTop, M < |u (a k) lam z| := by
  obtain ⟨η, e, hη, he, hsupp⟩ := exists_eta n
  refine ⟨η, hsupp, fun a ha hlim => ?_⟩
  obtain ⟨f, hfc, hfe, u, hu, hdiv⟩ := divergence hn hη he hsupp ha hlim
  refine ⟨f, hfc, fun z => ?_, u, hu, ?_⟩
  · rw [hη, Complex.norm_real, Real.norm_of_nonneg (he z).le]
    exact hfe z
  · filter_upwards [hdiv] with z hz
    obtain ⟨β₀, k, hk, hkz⟩ := hz
    have hgrow : Tendsto (fun β : ℕ => ((β : ℝ) - 1) * e z - 2) atTop atTop := by
      have h1 : Tendsto (fun β : ℕ => (β : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact tendsto_atTop_add_const_right _ _ (h1.atTop_mul_const (he z))
    have hmain : ∀ lam₀ lam₁ : ℝ, 0 < lam₀ → ∀ᶠ β : ℕ in atTop, ∀ lam ∈ Icc lam₀ lam₁,
        ((β : ℝ) - 1) * e z - 2 ≤ |u (a (k β)) lam z| := by
      intro lam₀ lam₁ h₀
      obtain ⟨M₁, hM₁⟩ := exists_nat_ge (1 / lam₀)
      obtain ⟨M₂, hM₂⟩ := exists_nat_ge lam₁
      filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop M₁, eventually_ge_atTop M₂]
        with β h1 h2 h3 lam hlam
      have h4 : (M₁ : ℝ) ≤ β := by exact_mod_cast h2
      have h5 : (M₂ : ℝ) ≤ β := by exact_mod_cast h3
      refine hkz β h1 lam ⟨le_trans ?_ hlam.1, by linarith [hlam.2]⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ h₀] at hM₁
      nlinarith
    refine ⟨fun lam₀ lam₁ h₀ hle => ?_, fun lam hlam M => ?_⟩
    · refine ⟨k, hk, tendsto_atTop_mono' atTop ?_ hgrow⟩
      have : Nonempty (Icc lam₀ lam₁) := ⟨⟨lam₀, le_rfl, hle⟩⟩
      filter_upwards [hmain lam₀ lam₁ h₀] with β hβ
      exact le_ciInf fun lam => hβ lam lam.2
    · have h1 : ∀ᶠ β : ℕ in atTop, M < |u (a (k β)) lam z| := by
        filter_upwards [hmain lam lam hlam, hgrow.eventually_gt_atTop M] with β h2 h3
        exact h3.trans_le (h2 lam ⟨le_rfl, le_rfl⟩)
      exact hk.tendsto_atTop.frequently h1.frequently

theorem theorem_1_4_proof {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (hlim : Tendsto a atTop atTop ∨ Tendsto a atTop (𝓝 0)) :
    ∃ f : Spacetime n → ℝ, Continuous f ∧ (∀ N : ℕ, ∃ C : ℝ, ∀ z, (1 + ‖z‖) ^ N * |f z| ≤ C) ∧
      ∃ u : ℝ → ℝ → Spacetime n → ℝ,
        (∀ b lam, 0 < b → 0 < lam → Continuous (u b lam) ∧
          IsConeImage lam b (fun z => (f z : ℂ)) fun z => (u b lam z : ℂ)) ∧
        ∀ᵐ z,
          (∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j => ⨅ lam : Icc lam₀ lam₁, |u (a (k j)) lam z|) atTop atTop) ∧
          ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, ∃ᶠ k in atTop, M < |u (a k) lam z| := by
  obtain ⟨η, -, hη⟩ := universal_divergence hn
  obtain ⟨f, hfc, hfe, hu⟩ := hη a ha hlim
  refine ⟨f, hfc, fun N => ⟨2 ^ N * ((Finset.Iic (N, 0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2)) η, fun z => ?_⟩, hu⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
    le_rfl le_rfl η z
  rw [norm_iteratedFDeriv_zero] at h
  exact (mul_le_mul_of_nonneg_left (hfe z) (by positivity)).trans h

end ConeMultiplier
