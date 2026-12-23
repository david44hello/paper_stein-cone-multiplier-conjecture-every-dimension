/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Upper.WavePointwiseCoords
public import OAI.Analysis.Fourier.Radial.Sphere.Decay

/-!
# The Fourier transform of a radial function on a thin shell

`|∫ e^{2πi ξ·x} s(|ξ|) dξ| ≤ C B (hi - lo) (1 + |x|)^{-(n-1)/2}` if `|s| ≤ B` and `s(r) ≠ 0` only
for `r ∈ [lo, hi] ⊆ [1/4, 4]`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.Restriction OAI.Analysis.Fourier.Radial
open scoped ENNReal NNReal SchwartzMap FourierTransform ContDiff

/-- The measure `r^{n-1} dr` on `(0, ∞)`. -/
private noncomputable abbrev shellRadial_nu (n : ℕ) : Measure (Ioi (0 : ℝ)) :=
  Measure.volumeIoiPow (n - 1)

private theorem shellRadial_measurePreserving (n : ℕ) :
    MeasurePreserving (homeomorphUnitSphereProd (Space n))
      ((volume : Measure (Space n)).comap (↑))
      ((volume : Measure (Space n)).toSphere.prod (shellRadial_nu n)) := by
  have h := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  rwa [finrank_euclideanSpace_fin] at h

private theorem shellRadial_smul_coords {n : ℕ} (v : ({(0 : Space n)}ᶜ : Set (Space n))) :
    ((homeomorphUnitSphereProd (Space n) v).2 : ℝ) •
      ((homeomorphUnitSphereProd (Space n) v).1 : Space n) = v := by
  have hv : ‖(v : Space n)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  simp [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
    smul_smul, hv]

/-- Polar coordinates. -/
private theorem shellRadial_integral_polar {n : ℕ} (hn : 1 ≤ n) (F : Space n → ℂ) :
    ∫ ξ, F ξ = ∫ p : sphere (0 : Space n) 1 × Ioi (0 : ℝ), F ((p.2 : ℝ) • (p.1 : Space n))
      ∂((volume : Measure (Space n)).toSphere.prod (shellRadial_nu n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← (shellRadial_measurePreserving n).integral_comp (Homeomorph.measurableEmbedding _)]
  simp only [shellRadial_smul_coords]
  rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]

private theorem shellRadial_integrable_polar {n : ℕ} {F : Space n → ℂ} (hF : Integrable F) :
    Integrable (fun p : sphere (0 : Space n) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space n)))
      ((volume : Measure (Space n)).toSphere.prod (shellRadial_nu n)) := by
  rw [← (shellRadial_measurePreserving n).integrable_comp_emb (Homeomorph.measurableEmbedding _)]
  simp only [Function.comp_def, shellRadial_smul_coords]
  exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hF.integrableOn

/-- The integral of the phase over a sphere. -/
private theorem shellRadial_sphere_integral {n : ℕ} (x : Space n) (r : ℝ) :
    ∫ u : sphere (0 : Space n) 1, WaveRep.phase (inner ℝ (r • (u : Space n)) x)
        ∂(volume : Measure (Space n)).toSphere =
      sphericalExtension (fun _ : Space n => (1 : ℂ)) ((2 * Real.pi * r) • x) := by
  rw [sphericalExtension, sphereMeasure,
    (MeasurableEmbedding.subtype_coe
      (isClosed_sphere (x := (0 : Space n)) (ε := 1)).measurableSet).integral_map]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hleft : inner ℝ (r • (u : Space n)) x = r * inner ℝ x (u : Space n) := by
    rw [real_inner_smul_left, real_inner_comm]
  simp only [WaveRep.phase, mul_one, hleft, real_inner_smul_left]
  congr 1
  push_cast
  ring

/-- The decay of the Fourier transform of the sphere of the radius `r ≥ 1/4`. -/
private theorem shellRadial_sphere_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (r : ℝ), 1 / 4 ≤ r →
      ‖∫ u : sphere (0 : Space n) 1, WaveRep.phase (inner ℝ (r • (u : Space n)) x)
        ∂(volume : Measure (Space n)).toSphere‖ ≤
        C * (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := sphericalExtension_one_polynomial_decay hn
  refine ⟨C, hC.le, fun x r hr => ?_⟩
  rw [shellRadial_sphere_integral]
  refine (hbound _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ r := by linarith
  have hfactor : 1 ≤ 2 * Real.pi * r := by nlinarith [Real.pi_gt_three]
  have hnorm : ‖(2 * Real.pi * r) • x‖ = 2 * Real.pi * r * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, neg_div]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  nlinarith [norm_nonneg x]

/-- The size of a thin shell for the measure `r^{n-1} dr`. -/
private theorem shellRadial_nu_window {n : ℕ} {lo hi : ℝ} (_ : lo ≤ hi) (hhi : hi ≤ 4) :
    shellRadial_nu n {r | (r : ℝ) ∈ Icc lo hi} ≤ ENNReal.ofReal ((4 : ℝ) ^ (n - 1) * (hi - lo)) := by
  have hmeas : MeasurableSet {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc lo hi} :=
    measurable_subtype_coe measurableSet_Icc
  rw [shellRadial_nu, Measure.volumeIoiPow, withDensity_apply _ hmeas]
  calc
    ∫⁻ r in {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc lo hi}, ENNReal.ofReal ((r : ℝ) ^ (n - 1))
        ∂(volume : Measure ℝ).comap Subtype.val ≤
        ∫⁻ _r in {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc lo hi}, ENNReal.ofReal ((4 : ℝ) ^ (n - 1))
          ∂(volume : Measure ℝ).comap Subtype.val := by
      refine setLIntegral_mono measurable_const fun r hr => ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (le_of_lt r.2) (hr.2.trans hhi) _
    _ = ENNReal.ofReal ((4 : ℝ) ^ (n - 1)) *
          (volume : Measure ℝ).comap Subtype.val {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc lo hi} :=
      setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (n - 1)) * ENNReal.ofReal (hi - lo) := by
      gcongr
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply, ← Real.volume_Icc]
      exact measure_mono (by rintro _ ⟨r, hr, rfl⟩; exact hr)
    _ = ENNReal.ofReal ((4 : ℝ) ^ (n - 1) * (hi - lo)) :=
      (ENNReal.ofReal_mul (by positivity)).symm

private theorem shellRadial_integrable {n : ℕ} {s : ℝ → ℂ} {hi : ℝ} (hs : Continuous s)
    (hsupp : ∀ r, 0 ≤ r → s r ≠ 0 → r ≤ hi) (x : Space n) :
    Integrable fun ξ : Space n => WaveRep.phase (inner ℝ ξ x) * s ‖ξ‖ := by
  have hcont : Continuous fun ξ : Space n => WaveRep.phase (inner ℝ ξ x) * s ‖ξ‖ :=
    (WaveRep.continuous_phase.comp (by fun_prop)).mul (hs.comp continuous_norm)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space n) hi) fun ξ hξ => ?_)
  by_contra hne
  refine hξ ?_
  rw [mem_closedBall, dist_zero_right]
  exact hsupp _ (norm_nonneg ξ) (right_ne_zero_of_mul hne)

/-- The Fourier transform of a radial function on a thin shell. -/
theorem radial_shell_fourier_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ → ℂ) (B lo hi : ℝ), Continuous s → 0 ≤ B → (∀ r, ‖s r‖ ≤ B) →
      1 / 4 ≤ lo → lo ≤ hi → hi ≤ 4 → (∀ r, 0 ≤ r → s r ≠ 0 → r ∈ Icc lo hi) → ∀ x : Space n,
      ‖∫ ξ : Space n, WaveRep.phase (inner ℝ ξ x) * s ‖ξ‖‖ ≤
        C * B * (hi - lo) * (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) := by
  obtain ⟨C, hC, hdecay⟩ := shellRadial_sphere_decay hn
  refine ⟨C * (4 : ℝ) ^ (n - 1), by positivity, ?_⟩
  intro s B lo hi hs hB hbound hlo hlohi hhi hsupp x
  have hint := shellRadial_integrable_polar
    (shellRadial_integrable hs (fun r hr hne => (hsupp r hr hne).2) x)
  rw [shellRadial_integral_polar hn, integral_prod_symm _ hint]
  set D : ℝ := (1 + ‖x‖) ^ (-(((n : ℝ) - 1) / 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  set W : Set (Ioi (0 : ℝ)) := {r | (r : ℝ) ∈ Icc lo hi} with hW
  have hinner : ∀ r : Ioi (0 : ℝ),
      (∫ u : sphere (0 : Space n) 1,
        WaveRep.phase (inner ℝ ((r : ℝ) • (u : Space n)) x) * s ‖(r : ℝ) • (u : Space n)‖
          ∂(volume : Measure (Space n)).toSphere) =
      (∫ u : sphere (0 : Space n) 1, WaveRep.phase (inner ℝ ((r : ℝ) • (u : Space n)) x)
          ∂(volume : Measure (Space n)).toSphere) * s r := by
    intro r
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have hunit : ‖(u : Space n)‖ = 1 := by simp
    simp only [norm_smul, hunit, mul_one, Real.norm_of_nonneg (le_of_lt r.2)]
  simp only [hinner]
  have hzero : ∀ r ∉ W,
      (∫ u : sphere (0 : Space n) 1, WaveRep.phase (inner ℝ ((r : ℝ) • (u : Space n)) x)
          ∂(volume : Measure (Space n)).toSphere) * s r = 0 := by
    intro r hr
    have : s r = 0 := by
      by_contra hne
      exact hr (hsupp r (le_of_lt r.2) hne)
    rw [this, mul_zero]
  have hν := shellRadial_nu_window (n := n) hlohi hhi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ C * D * B * (shellRadial_nu n).real W := by
      refine norm_setIntegral_le_of_norm_le_const (hν.trans_lt ENNReal.ofReal_lt_top) ?_
      intro r hr
      rw [norm_mul]
      exact mul_le_mul (hdecay x r (hlo.trans hr.1)) (hbound r) (norm_nonneg _) (by positivity)
    _ ≤ C * D * B * ((4 : ℝ) ^ (n - 1) * (hi - lo)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by positivity) (sub_nonneg.2 hlohi)) hν
    _ = _ := by ring

end ConeMultiplier
