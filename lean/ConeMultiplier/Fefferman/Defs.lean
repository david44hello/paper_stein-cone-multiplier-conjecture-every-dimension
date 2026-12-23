/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Sharp.Defs
public import OAI.Analysis.Fourier.Wave.Basic

/-!
# Fefferman's theorem on the ball: half spaces, balls that fill them, and the lines of the tree
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- The projection to the positive frequencies on the line. -/
noncomputable def halfLine (φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ :=
  𝓕⁻ fun s : ℝ => if 0 < s then 𝓕 φ s else 0

/-- The multiplier of the half space `⟪v, ξ⟫ > 0`. -/
noncomputable def halfSpaceOp {d : ℕ} (v : Space d) (f : 𝓢(Space d, ℂ)) : Space d → ℂ :=
  𝓕⁻ fun ξ : Space d => if 0 < ⟪v, ξ⟫ then 𝓕 f ξ else 0

/-- The multiplier of the ball with radius `R` and centre `R v`. For a unit vector `v` these balls grow
to the half space `⟪v, ξ⟫ > 0`. -/
noncomputable def shiftedBallOp {d : ℕ} (R : ℝ) (v : Space d) (f : 𝓢(Space d, ℂ)) : Space d → ℂ :=
  𝓕⁻ fun ξ : Space d => if ‖ξ - R • v‖ < R then 𝓕 f ξ else 0

/-- The slope `∑ 2^{-(i+1)}`, sum over the `i` with `e i = true`. -/
noncomputable def treeSlope {m : ℕ} (e : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if e i then (1 / 2 : ℝ) ^ ((i : ℕ) + 1) else 0

/-- The shift `∑ 2^{-(i+1)} i/m`, sum over the `i` with `e i = true`. -/
noncomputable def treeShift {m : ℕ} (e : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if e i then (1 / 2 : ℝ) ^ ((i : ℕ) + 1) * ((i : ℕ) / m) else 0

/-- The line `y = ∑ 2^{-(i+1)} (t - i/m)`, sum over the `i` with `e i = true`. -/
noncomputable def treeLine {m : ℕ} (e : Fin m → Bool) (t : ℝ) : ℝ := treeSlope e * t - treeShift e

theorem treeLine_eq_sum {m : ℕ} (e : Fin m → Bool) (t : ℝ) :
    treeLine e t = ∑ i : Fin m, if e i then (1 / 2 : ℝ) ^ ((i : ℕ) + 1) * (t - (i : ℕ) / m) else 0 := by
  rw [treeLine, treeSlope, treeShift, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The union of the thin tubes along the lines, over `0 ≤ t ≤ 1`. -/
def treeSet (m : ℕ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ ∃ e : Fin m → Bool, x.2 - treeLine e x.1 ∈ Icc (0 : ℝ) ((1 / 2) ^ m)}

end ConeMultiplier
