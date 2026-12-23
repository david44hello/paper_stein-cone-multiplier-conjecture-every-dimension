/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Fefferman.Defs

/-!
# Integrals of a function of two coordinates times a product
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- Splitting off the first coordinate. -/
private theorem lintegral_cons {k : ℕ} {G : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ a : ℝ, ∫⁻ r : Fin k → ℝ, G (Fin.cons a r) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  rw [← h.lintegral_comp hG]
  have hm : Measurable fun z : ℝ × (Fin k → ℝ) =>
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z) := hG.comp h.measurable
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun r => congrArg G ?_
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private theorem measurable_prod_comp {g : ℝ → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    Measurable fun r : Fin k → ℝ => ∏ i, g (r i) :=
  Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)

private theorem lintegral_prod_pow {g : ℝ → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ r : Fin k → ℝ, ∏ i, g (r i) = (∫⁻ t, g t) ^ k := by
  induction k with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty]
    simp
  | succ k ih =>
    rw [lintegral_cons (measurable_prod_comp hg (k + 1))]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [lintegral_const_mul _ (measurable_prod_comp hg k), ih]
    rw [lintegral_mul_const _ hg, pow_succ']

theorem lintegral_plane_mul_prod {d : ℕ} {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : Space (d + 2), F (x 0, x 1) * ∏ i : Fin d, g (x i.succ.succ) =
      (∫⁻ z, F z) * (∫⁻ t, g t) ^ d := by
  set G : (Fin (d + 2) → ℝ) → ℝ≥0∞ := fun x => F (x 0, x 1) * ∏ i : Fin d, g (x i.succ.succ) with hG
  have hGm : Measurable G :=
    (hF.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).mul
      (Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply _))
  have h1 : ∫⁻ x : Space (d + 2), F (x 0, x 1) * ∏ i : Fin d, g (x i.succ.succ) = ∫⁻ x, G x :=
    (PiLp.volume_preserving_ofLp (Fin (d + 2))).lintegral_comp hGm
  rw [h1, lintegral_cons hGm]
  have h2 : ∀ a : ℝ, ∫⁻ r : Fin (d + 1) → ℝ, G (Fin.cons a r) =
      ∫⁻ b : ℝ, F (a, b) * (∫⁻ t, g t) ^ d := fun a => by
    have hm : Measurable fun r : Fin (d + 1) → ℝ => G (Fin.cons a r) :=
      hGm.comp (measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; exact measurable_const
        · simp only [Fin.cons_succ]; exact measurable_pi_apply j)
    rw [lintegral_cons hm]
    refine lintegral_congr fun b => ?_
    have h3 : ∀ r : Fin d → ℝ, G (Fin.cons a (Fin.cons b r)) = F (a, b) * ∏ i, g (r i) := fun r => by
      simp only [hG, Fin.cons_zero, Fin.cons_succ]
      rfl
    simp_rw [h3]
    rw [lintegral_const_mul _ (measurable_prod_comp hg d), lintegral_prod_pow hg]
  simp_rw [h2]
  have h4 : ∀ a : ℝ, ∫⁻ b : ℝ, F (a, b) * (∫⁻ t, g t) ^ d = (∫⁻ b, F (a, b)) * (∫⁻ t, g t) ^ d := fun a =>
    lintegral_mul_const _ (hF.comp measurable_prodMk_left)
  simp_rw [h4]
  rw [lintegral_mul_const _ hF.lintegral_prod_right', Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]

end ConeMultiplier
