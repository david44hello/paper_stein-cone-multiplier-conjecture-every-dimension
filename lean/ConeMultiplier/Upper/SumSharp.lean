/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import OAI.Analysis.Fourier.SquareFunction.LittlewoodPaley

/-!
# Sums of dilated convolution operators with values in a normed space, `p > 2`

`sum_sharp`: let `T f = ∑_k K_k * f_k`, where the kernels `K_k` have values in a normed space `H`,
live at the scales `2^{-k}` and satisfy polynomial bounds with a constant `C ≤ 2^L`. Then the norm
of `T` from `L^p(ℓ²)` to `L^p(H)` is at most a constant times `1 + B₂ + L B_p`, where `B₂` is an
`L²` bound for the partial sums and `B_p` bounds the single operators on `L^p`. The proof is the
one of the dyadic sharp function. The norm of `H` stays outside the sum over `k`, so with
`H = ℓ^∞` this bounds a maximal function of sums without a further loss.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set Metric
open OAI.Analysis.Fourier.SquareFunction OAI.Analysis.Fourier.Wave
open scoped ENNReal NNReal

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The square sum `(∑_{k ∈ s} |f_k|²)^{1/2}`. -/
noncomputable def sqSum (s : Finset ℤ) (f : ℤ → Space n → ℂ) (x : Space n) : ℝ :=
  √(∑ k ∈ s, ‖f k x‖ ^ 2)

theorem sqSum_nonneg (s : Finset ℤ) (f : ℤ → Space n → ℂ) (x : Space n) : 0 ≤ sqSum s f x :=
  Real.sqrt_nonneg _

theorem norm_le_sqSum {s : Finset ℤ} (f : ℤ → Space n → ℂ) (x : Space n) {k : ℤ} (hk : k ∈ s) :
    ‖f k x‖ ≤ sqSum s f x :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun k => ‖f k x‖ ^ 2) (fun _ _ => by positivity) hk)

theorem measurable_sqSum (s : Finset ℤ) {f : ℤ → Space n → ℂ} (hf : ∀ k, Measurable (f k)) :
    Measurable (sqSum s f) :=
  (Finset.measurable_sum s fun k _ => (hf k).norm.pow_const 2).sqrt

theorem bddAbove_sqSum (s : Finset ℤ) {f : ℤ → Space n → ℂ}
    (hf : ∀ k, BddAbove (range fun x => ‖f k x‖)) : BddAbove (range (sqSum s f)) := by
  choose b hb using hf
  refine ⟨√(∑ k ∈ s, b k ^ 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hb k ⟨x, rfl⟩) 2

theorem sqSum_indicator (s : Finset ℤ) (f : ℤ → Space n → ℂ) (P : Set (Space n)) (x : Space n) :
    sqSum s (fun k => P.indicator (f k)) x = P.indicator (sqSum s f) x := by
  by_cases hx : x ∈ P <;> simp [sqSum, hx]

private theorem two_zpow_low (k j L : ℤ) :
    (2 : ℝ) ^ (k - j) = 2 ^ (-L) * (1 / 2 : ℝ) ^ ((j - L) - k) := by
  rw [one_div, inv_zpow', ← zpow_add₀ two_ne_zero]
  congr 1
  ring

private theorem two_zpow_high (k j L : ℤ) :
    (2 : ℝ) ^ (-(k - j)) = 2 ^ (-L) * (1 / 2 : ℝ) ^ (k - (j + L)) := by
  rw [one_div, inv_zpow', ← zpow_add₀ two_ne_zero]
  congr 1
  ring

theorem sum_low_le (s : Finset ℤ) (j L : ℤ) :
    ∑ k ∈ s with k ≤ j - L, (2 : ℝ) ^ (k - j) ≤ 2 * 2 ^ (-L) := by
  simp only [two_zpow_low _ j L]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (finite_geometric_lower (by norm_num) (by norm_num) fun k hk =>
    (Finset.mem_filter.1 hk).2).trans (by norm_num)

theorem sum_high_le (s : Finset ℤ) (j L : ℤ) :
    ∑ k ∈ s with j + L ≤ k, (2 : ℝ) ^ (-(k - j)) ≤ 2 * 2 ^ (-L) := by
  simp only [two_zpow_high _ j L]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (finite_geometric_upper (by norm_num) (by norm_num) fun k hk =>
    (Finset.mem_filter.1 hk).2).trans (by norm_num)

/-- The maximal function of the square sum. -/
noncomputable def maxSq (s : Finset ℤ) (f : ℤ → Space n → ℂ) (z : Space n) : ℝ≥0∞ :=
  ballMaximal volume (fun y => ENNReal.ofReal (sqSum s f y)) z

theorem maximal_le_maxSq {s : Finset ℤ} (f : ℤ → Space n → ℂ) {k : ℤ} (hk : k ∈ s) (z : Space n) :
    ballMaximal volume (fun y => ‖f k y‖ₑ) z ≤ maxSq s f z := by
  refine ballMaximal_mono volume (fun y => ?_) z
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_sqSum f y hk)

/-- The scales far below the scale of the cube. -/
theorem low_scales (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ} (hd : 0 < d)
    (hside : ∀ i, Q.upper i - Q.lower i = d) (hq : 0 < q) (hC : 0 ≤ C)
    {K : ℤ → Space n → H} {f : ℤ → Space n → ℂ} (hKd : ∀ k, Differentiable ℝ (K k))
    (hK : ∀ k u, ‖fderiv ℝ (K k) u‖ ≤ C * (((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k) *
      ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q))
    (hB : ∀ k, BddAbove (range fun x => ‖K k x‖)) (hfm : ∀ k, Measurable (f k))
    (hfi : ∀ k, Integrable (f k)) {j L : ℤ} (hL : 0 ≤ L)
    (hj : (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)) ≤ 1) {x z : Space n} (hx : x ∈ euclideanBox Q)
    (hz : z ∈ euclideanBox Q) :
    ∑ k ∈ s with k ≤ j - L, ‖convolveKernel (K k) (f k) x -
        convolveKernel (K k) (f k) (cubeCorner Q)‖ₑ ≤
      ENNReal.ofReal (2 * 2 ^ q * (C * 2 ^ (-L))) *
        (polynomialKernelMass n q * maxSq s f z) := by
  have hterm : ∀ k ∈ s.filter (fun k => k ≤ j - L), ‖convolveKernel (K k) (f k) x -
      convolveKernel (K k) (f k) (cubeCorner Q)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (k - j)) *
        (polynomialKernelMass n q * maxSq s f z) := by
    intro k hk
    obtain ⟨hks, hkj⟩ := Finset.mem_filter.1 hk
    have ha : 0 < (2 : ℝ) ^ k := zpow_pos two_pos _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (2 : ℝ) ^ k * (2 * (((n : ℝ) + 1) * d)) ≤ 2 ^ (k - j) := reference_scale_upper hj k
    have h2 : (2 : ℝ) ^ (k - j) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ k * ((n : ℝ) * d) ≤ (2 : ℝ) ^ k * (2 * (((n : ℝ) + 1) * d)) := by
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      nlinarith [mul_nonneg hn0 hd.le]
    have h4 : (2 : ℝ) ^ k * (2 * (n : ℝ) * d) ≤ 1 := by
      refine le_trans ?_ (h1.trans h2)
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      nlinarith
    refine (low_convolution_on_cube Q hd hside ha hq hC h4 (hKd k) (hK k) (hB k) (hfm k) (hfi k)
      hx hz).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right (maximal_le_maxSq f hks z) _)
    have h5 : (2 : ℝ) ^ k * ((n : ℝ) * d) ≤ 2 ^ (k - j) := h3.trans h1
    calc C * 2 ^ q * (2 : ℝ) ^ k * ((n : ℝ) * d) = C * 2 ^ q * ((2 : ℝ) ^ k * ((n : ℝ) * d)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← Finset.mul_sum]
  calc C * 2 ^ q * ∑ k ∈ s with k ≤ j - L, (2 : ℝ) ^ (k - j)
      ≤ C * 2 ^ q * (2 * 2 ^ (-L)) := mul_le_mul_of_nonneg_left (sum_low_le s j L) (by positivity)
    _ = _ := by ring

/-- The scales far above the scale of the cube, away from the cube. -/
theorem high_scales (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ} (hd : 0 < d)
    (hside : ∀ i, Q.upper i - Q.lower i = d) (hq : 1 < q) (hC : 0 ≤ C)
    {K : ℤ → Space n → H} {f : ℤ → Space n → ℂ}
    (hK : ∀ k u, ‖K k u‖ ≤ C * ((2 : ℝ) ^ k) ^ n * ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ k, Measurable (f k)) {j L : ℤ}
    (hj : 1 / 2 < (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d))) {x z : Space n}
    (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ∑ k ∈ s with j + L ≤ k, ‖convolveKernel (K k)
        ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f k)) x‖ₑ ≤
      ENNReal.ofReal (2 * 2 ^ q * (C * 2 ^ (-L))) *
        (polynomialKernelMass n (q - 1) * maxSq s f z) := by
  have hterm : ∀ k ∈ s.filter (fun k => j + L ≤ k), ‖convolveKernel (K k)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f k)) x‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (-(k - j))) *
        (polynomialKernelMass n (q - 1) * maxSq s f z) := by
    intro k hk
    obtain ⟨hks, -⟩ := Finset.mem_filter.1 hk
    have ha : 0 < (2 : ℝ) ^ k := zpow_pos two_pos _
    refine (tail_convolution_on_cube Q hd hside ha (r := q - 1) (by linarith) (by linarith) hC
      (hK k) (hfm k) hx hz).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right (maximal_le_maxSq f hks z) _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show q - 1 - q = -1 by ring, Real.rpow_neg_one, zpow_neg]
    refine inv_anti₀ (zpow_pos two_pos _) ?_
    rw [show (2 : ℝ) ^ k * (4 * (((n : ℝ) + 1) * d)) =
      2 ^ (k - j) * (2 * (2 ^ j * (2 * (((n : ℝ) + 1) * d)))) by
        rw [show (2 : ℝ) ^ k = 2 ^ (k - j) * 2 ^ j by
          rw [← zpow_add₀ two_ne_zero]; congr 1; ring]
        ring]
    exact le_mul_of_one_le_right (zpow_pos two_pos _).le (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← Finset.mul_sum]
  calc C * 2 ^ q * ∑ k ∈ s with j + L ≤ k, (2 : ℝ) ^ (-(k - j))
      ≤ C * 2 ^ q * (2 * 2 ^ (-L)) := mul_le_mul_of_nonneg_left (sum_high_le s j L) (by positivity)
    _ = _ := by ring

omit [NormedSpace ℂ H] [CompleteSpace H] in
theorem vectorNorm_unit (v : H) : vectorNorm (fun _ : Unit => v) = ‖v‖ := by
  rw [vectorNorm, PiLp.norm_eq_of_L2]
  simp

/-- The envelope of the mean oscillation. -/
noncomputable def sumEnvelope (s : Finset ℤ) (K : ℤ → Space n → H) (f : ℤ → Space n → ℂ)
    (p q c : ℝ) (B : ℝ≥0∞) (L : ℕ) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal c * (polynomialKernelMass n q * maxSq s f z) +
    cubeBallRatio n * (((2 * L : ℕ) : ℝ≥0∞) *
      (∑ k ∈ s, ballMaximal volume (fun y => ‖convolveKernel (K k) (f k) y‖ₑ) z ^ p) ^ (1 / p)) +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ENNReal.ofReal (sqSum s f y ^ 2)) z) ^
      (1 / 2 : ℝ) +
    ENNReal.ofReal c * (polynomialKernelMass n (q - 1) * maxSq s f z)

/-- The mean oscillation of `|∑_k K_k * f_k|` on a cube. -/
theorem sum_cube_oscillation [NeZero n] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (s : Finset ℤ) {K : ℤ → Space n → H} {f : ℤ → Space n → ℂ}
    {p q C : ℝ} (hp : 0 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ k, Differentiable ℝ (K k))
    (hK : ∀ k u, ‖K k u‖ ≤ C * ((2 : ℝ) ^ k) ^ n * ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ k u, ‖fderiv ℝ (K k) u‖ ≤ C * (((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k) *
      ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ k, Measurable (f k)) (hfi : ∀ k, Integrable (f k)) (hf2 : ∀ k, MemLp (f k) 2)
    {B : ℝ≥0∞}
    (h2 : ∀ s' ⊆ s, ∀ g : ℤ → Space n → ℂ, (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
      (∀ k, MemLp (g k) 2) → eLpNorm (fun x => ∑ k ∈ s', convolveKernel (K k) (g k) x) 2 volume ≤
        B * eLpNorm (sqSum s g) 2 volume)
    {L : ℕ} (hL : 1 ≤ L) (hCL : C ≤ 2 ^ L) (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖‖∑ k ∈ s, convolveKernel (K k) (f k) x‖ - c‖ₑ) /
        volume (euclideanBox Q) ≤ sumEnvelope s K f p q (2 * 2 ^ q) B L z := by
  classical
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  set d := Q.upper i₀ - Q.lower i₀ with hddef
  have hd : 0 < d := sub_pos.mpr (Q.lower_lt_upper i₀)
  have hside : ∀ i, Q.upper i - Q.lower i = d := fun i => hQ i i₀
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_reference
    (show 0 < 2 * (((n : ℝ) + 1) * d) by positivity)
  set P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)) with hPdef
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hq0 : 0 ≤ q := by linarith
  have hB : ∀ k, BddAbove (range fun x => ‖K k x‖) := fun k => by
    refine ⟨C * ((2 : ℝ) ^ k) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK k) x
  have hcont : ∀ k, Continuous (convolveKernel (K k) (f k)) := fun k =>
    continuous_convolveKernel (hfi k) (hKd k).continuous (hB k)
  have hcontP : ∀ k, Continuous (convolveKernel (K k) (P.indicator (f k))) := fun k =>
    continuous_convolveKernel ((hfi k).indicator hP) (hKd k).continuous (hB k)
  set lo := s.filter fun k => k ≤ j - L with hlo
  set hi := s.filter fun k => j + L ≤ k with hhi
  set mid := s.filter fun k => ¬ k ≤ j - L ∧ ¬ j + L ≤ k with hmid
  have hsplit : ∀ {M : Type _} [AddCommMonoid M] (g : ℤ → M),
      ∑ k ∈ s, g k = ∑ k ∈ lo, g k + ∑ k ∈ mid, g k + ∑ k ∈ hi, g k := by
    intro M _ g
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k ≤ j - L) g,
      ← Finset.sum_filter_add_sum_filter_not (s.filter fun k => ¬ k ≤ j - L) (fun k => j + L ≤ k) g,
      Finset.filter_filter, Finset.filter_filter]
    have h1 : s.filter (fun k => ¬ k ≤ j - L ∧ j + L ≤ k) = hi := by
      refine Finset.filter_congr fun k _ => ?_
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [h1, add_assoc, add_comm (∑ k ∈ mid, g k)]
  set w : H := ∑ k ∈ lo, convolveKernel (K k) (f k) (cubeCorner Q) with hw
  have hpow : C * (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hCL (by positivity)
  have hconst : 2 * (2 : ℝ) ^ q * (C * 2 ^ (-(L : ℤ))) ≤ 2 * 2 ^ q :=
    mul_le_of_le_one_right (by positivity) hpow
  have hV0 : volume (euclideanBox Q) ≠ 0 := by rw [volume_euclideanBox]; exact volume_box_ne_zero Q
  have hVtop : volume (euclideanBox Q) ≠ ∞ := by
    rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne
  refine ⟨‖w‖, fun z hz => ?_⟩
  set c₁ := ENNReal.ofReal (2 * 2 ^ q) * (polynomialKernelMass n q * maxSq s f z) with hc₁
  set c₂ := ENNReal.ofReal (2 * 2 ^ q) * (polynomialKernelMass n (q - 1) * maxSq s f z) with hc₂
  set m : Space n → ℝ≥0∞ := fun x => ∑ k ∈ mid, ‖convolveKernel (K k) (f k) x‖ₑ with hm
  set g : Space n → H := fun x => ∑ k ∈ hi, convolveKernel (K k) (P.indicator (f k)) x with hg
  have hgc : Continuous g := continuous_finsetSum _ fun k _ => hcontP k
  have hmm : Measurable m := Finset.measurable_sum _ fun k _ => (hcont k).measurable.enorm
  have hpt : ∀ x ∈ euclideanBox Q, ‖‖∑ k ∈ s, convolveKernel (K k) (f k) x‖ - ‖w‖‖ₑ ≤
      c₁ + m x + ‖g x‖ₑ + c₂ := by
    intro x hx
    have h1 : ∑ k ∈ s, convolveKernel (K k) (f k) x - w =
        ∑ k ∈ lo, (convolveKernel (K k) (f k) x - convolveKernel (K k) (f k) (cubeCorner Q)) +
          ∑ k ∈ mid, convolveKernel (K k) (f k) x + g x +
            ∑ k ∈ hi, convolveKernel (K k) (Pᶜ.indicator (f k)) x := by
      rw [hsplit, hw, hg, Finset.sum_sub_distrib]
      have h2 : ∑ k ∈ hi, convolveKernel (K k) (f k) x =
          ∑ k ∈ hi, convolveKernel (K k) (P.indicator (f k)) x +
            ∑ k ∈ hi, convolveKernel (K k) (Pᶜ.indicator (f k)) x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ =>
          convolveKernel_indicator_add_compl (hfi k) (hKd k).continuous (hB k) hP x
      rw [h2]
      abel
    have h3 : ‖‖∑ k ∈ s, convolveKernel (K k) (f k) x‖ - ‖w‖‖ₑ ≤
        ‖∑ k ∈ s, convolveKernel (K k) (f k) x - w‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le _ _)
    refine h3.trans ?_
    rw [h1]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
      ((enorm_add_le _ _).trans (add_le_add ?_ (enorm_sum_le _ _))) le_rfl)) ?_)
    · refine (enorm_sum_le _ _).trans ((low_scales s Q hd hside (by linarith) hC hKd hK' hB hfm hfi
        (Int.natCast_nonneg L) hjhi hx hz).trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _
    · refine (enorm_sum_le _ _).trans ((high_scales s Q hd hside (by linarith) hC hK hfm hjlo
        hx hz).trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _
  -- the average of the scales near the cube
  have hzball : z ∈ P := by
    have h1 := euclideanBox_subset_ball Q hd hside hz
    refine mem_ball.2 ((mem_ball.1 h1).trans_le ?_)
    nlinarith [mul_nonneg hn0 hd.le]
  have hQP : euclideanBox Q ⊆ P := (euclideanBox_subset_ball Q hd hside).trans
    (ball_subset_ball (by nlinarith [mul_nonneg hn0 hd.le]))
  have hvol : volume P ≤ cubeBallRatio n * volume (euclideanBox Q) := by
    have h1 := (volume_enlarged_cube_ball Q hd (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le
    simpa only [cubeBallRatio, mul_assoc] using h1
  set y : ℤ → ℝ≥0∞ := fun k =>
    ballMaximal volume (fun y => ‖convolveKernel (K k) (f k) y‖ₑ) z with hy
  have hmavg : (∫⁻ x in euclideanBox Q, m x) / volume (euclideanBox Q) ≤
      cubeBallRatio n * (((2 * L : ℕ) : ℝ≥0∞) * (∑ k ∈ s, y k ^ p) ^ (1 / p)) := by
    rw [hm, lintegral_finsetSum _ fun k _ => (hcont k).measurable.enorm, ENNReal.div_eq_inv_mul,
      Finset.mul_sum]
    calc ∑ k ∈ mid, (volume (euclideanBox Q))⁻¹ *
          ∫⁻ x in euclideanBox Q, ‖convolveKernel (K k) (f k) x‖ₑ
        ≤ ∑ k ∈ mid, cubeBallRatio n * (∑ k ∈ s, y k ^ p) ^ (1 / p) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← ENNReal.div_eq_inv_mul]
          refine (average_le_ballMaximal_of_volume_ratio _ hV0 hVtop hQP hzball hvol).trans ?_
          refine mul_le_mul_right ?_ _
          have hks : k ∈ s := (Finset.mem_filter.1 hk).1
          calc y k = (y k ^ p) ^ (1 / p) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
            _ ≤ _ := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun k => y k ^ p)
                (fun _ _ => bot_le) hks) (by positivity)
      _ = (mid.card : ℝ≥0∞) * (cubeBallRatio n * (∑ k ∈ s, y k ^ p) ^ (1 / p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * L : ℕ) : ℝ≥0∞) * (cubeBallRatio n * (∑ k ∈ s, y k ^ p) ^ (1 / p)) := by
          refine mul_le_mul_left ?_ _
          have h1 : mid ⊆ s.filter (fun k => j - (L : ℤ) < k ∧ k < j + L) := by
            intro k hk
            obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
            exact Finset.mem_filter.2 ⟨h1, by omega, by omega⟩
          have h2 := (Finset.card_le_card h1).trans middle_window_card
          have h3 : (2 * (L : ℤ)).toNat = 2 * L := by omega
          rw [h3] at h2
          exact_mod_cast h2
      _ = _ := by ring
  -- the average of the local part
  have hgavg : (∫⁻ x in euclideanBox Q, ‖g x‖ₑ) / volume (euclideanBox Q) ≤
      B * (cubeBallRatio n * ballMaximal volume (fun y => ENNReal.ofReal (sqSum s f y ^ 2)) z) ^
        (1 / 2 : ℝ) := by
    have h1 := h2 hi (Finset.filter_subset _ _) (fun k => P.indicator (f k))
      (fun k => (hfm k).indicator hP) (fun k => (hfi k).indicator hP)
      (fun k => (hf2 k).indicator hP.nullMeasurableSet)
    have hWm : Measurable fun x => (sqSum s f x : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_sqSum s hfm)
    have h3 : eLpNorm (sqSum s fun k => P.indicator (f k)) 2 volume =
        eLpNorm (P.indicator fun x => (sqSum s f x : ℂ)) 2 volume := by
      refine eLpNorm_congr_norm_ae
        (measurable_sqSum s fun k => (hfm k).indicator hP).aestronglyMeasurable
        (hWm.indicator hP).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [sqSum_indicator]
      by_cases hx : x ∈ P <;> simp [hx]
    rw [h3] at h1
    have h4 := localized_common_vector_average (I := Unit) Q hd hside (fun _ => g)
      (fun x => (sqSum s f x : ℂ)) (fun _ => hgc.measurable) hWm (B := B)
      (by simpa only [vectorNorm_unit, eLpNorm_norm _ hgc.aestronglyMeasurable] using h1) hz
    simp only [vectorNorm_unit, ofReal_norm] at h4
    refine h4.trans_eq ?_
    congr 4
    ext x
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sqSum_nonneg s f x),
      ENNReal.ofReal_rpow_of_nonneg (sqSum_nonneg s f x) (by norm_num)]
    norm_num
  -- conclusion
  have hconstavg : ∀ c : ℝ≥0∞, (∫⁻ _ in euclideanBox Q, c) / volume (euclideanBox Q) = c :=
    fun c => by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.mul_div_cancel_right hV0 hVtop]
  calc (∫⁻ x in euclideanBox Q, ‖‖∑ k ∈ s, convolveKernel (K k) (f k) x‖ - ‖w‖‖ₑ) /
        volume (euclideanBox Q)
      ≤ (∫⁻ x in euclideanBox Q, (c₁ + m x + ‖g x‖ₑ + c₂)) / volume (euclideanBox Q) :=
        ENNReal.div_le_div_right (setLIntegral_mono' (measurable_euclideanBox Q) hpt) _
    _ = c₁ + (∫⁻ x in euclideanBox Q, m x) / volume (euclideanBox Q) +
        (∫⁻ x in euclideanBox Q, ‖g x‖ₑ) / volume (euclideanBox Q) + c₂ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_add_right _ hgc.measurable.enorm, lintegral_add_right _ hmm, ENNReal.add_div,
          ENNReal.add_div, ENNReal.add_div, hconstavg, hconstavg]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hmavg) hgavg) le_rfl

/-- The constant of the maximal theorem. -/
noncomputable def maxConst (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)

theorem maxConst_ne_top {n : ℕ} {p : ℝ} (hp : 0 < p) : maxConst n p ≠ ∞ :=
  ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

/-- The `L^p` norm of a function with values in `[0, ∞]`. -/
theorem eLpNorm_ennreal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℝ≥0∞}
    (hg : Measurable g) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [enorm_eq_self]

theorem eLpNorm_rpow_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X)
    {g : X → E} (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem sum_moment_le_sqSum (s : Finset ℤ) (f : ℤ → Space n → ℂ) {p : ℝ} (hp : 2 ≤ p)
    (x : Space n) : ∑ k ∈ s, ‖f k x‖ₑ ^ p ≤ ‖sqSum s f x‖ₑ ^ p := by
  have hsq : ‖sqSum s f x‖ₑ ^ (2 : ℝ) = ∑ k ∈ s, ‖f k x‖ₑ ^ (2 : ℝ) := by
    rw [Real.enorm_eq_ofReal (sqSum_nonneg s f x),
      ENNReal.ofReal_rpow_of_nonneg (sqSum_nonneg s f x) (by norm_num), Real.rpow_two, sqSum,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have h1 : ∀ a : ℝ≥0∞, (a ^ (2 : ℝ)) ^ (p / 2) = a ^ p := fun a => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have h2 := sum_rpow_le_rpow_sum s (fun k => ‖f k x‖ₑ ^ (2 : ℝ)) (q := p / 2) (by linarith)
  simpa only [h1, ← hsq] using h2

/-- **Sums of dilated operators, `p > 2`.** -/
theorem sum_sharp (n : ℕ) [NeZero n] {p q : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (s : Finset ℤ)
      (K : ℤ → Space n → H) (f : ℤ → Space n → ℂ) (C : ℝ) (L : ℕ), 0 ≤ C → 1 ≤ L → C ≤ 2 ^ L →
      (∀ k, Differentiable ℝ (K k)) →
      (∀ k u, ‖K k u‖ ≤ C * ((2 : ℝ) ^ k) ^ n * ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q)) →
      (∀ k u, ‖fderiv ℝ (K k) u‖ ≤ C * (((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k) *
        ((2 : ℝ) ^ k * ‖u‖ + 1) ^ (-q)) →
      (∀ k, Measurable (f k)) → (∀ k, Integrable (f k)) → (∀ k, MemLp (f k) 2) →
      (∀ k, BddAbove (range fun x => ‖f k x‖)) → ∀ B₂ Bp : ℝ≥0∞, B₂ ≠ ∞ →
      (∀ s' ⊆ s, ∀ g : ℤ → Space n → ℂ, (∀ k, Measurable (g k)) → (∀ k, Integrable (g k)) →
        (∀ k, MemLp (g k) 2) →
          eLpNorm (fun x => ∑ k ∈ s', convolveKernel (K k) (g k) x) 2 volume ≤
            B₂ * eLpNorm (sqSum s g) 2 volume) →
      (∀ k ∈ s, eLpNorm (convolveKernel (K k) (f k)) (ENNReal.ofReal p) volume ≤
        Bp * eLpNorm (f k) (ENNReal.ofReal p) volume) →
      eLpNorm (fun x => ∑ k ∈ s, convolveKernel (K k) (f k) x) (ENNReal.ofReal p) volume ≤
        D * (1 + B₂ + L * Bp) * eLpNorm (sqSum s f) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set S := sharpLpConstant n p with hS
  have hStop : S ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  set c := ENNReal.ofReal (2 * 2 ^ q) with hc
  set m₁ := polynomialKernelMass n q with hm₁
  set m₂ := polynomialKernelMass n (q - 1) with hm₂
  have hm₁t : m₁ ≠ ∞ := (polynomialKernelMass_lt_top (by linarith)).ne
  have hm₂t : m₂ ≠ ∞ := (polynomialKernelMass_lt_top (by linarith)).ne
  set M := maxConst n p with hM
  have hMt : M ≠ ∞ := maxConst_ne_top hp0
  set ρ := cubeBallRatio n with hρ
  have hρt : ρ ≠ ∞ := (cubeBallRatio_lt_top n).ne
  set M₂ : ℝ≥0∞ :=
    ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p) with hM₂
  have hM₂t : M₂ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hρ2 : ρ ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hρt
  refine ⟨S * (c * m₁ * M + 2 * ρ * M + ρ ^ (1 / 2 : ℝ) * M₂ + c * m₂ * M), ?_, ?_⟩
  · refine ENNReal.mul_ne_top hStop (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩)
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm₁t) hMt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hρt) hMt
    · exact ENNReal.mul_ne_top hρ2 hM₂t
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm₂t) hMt
  intro H _ _ _ _ _ _ s K f C L hC hL hCL hKd hK hK' hfm hfi hf2 hfb B₂ Bp hB₂ h2 hbp
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKB : ∀ k, BddAbove (range fun x => ‖K k x‖) := fun k => by
    refine ⟨C * ((2 : ℝ) ^ k) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK k) x
  have hKi : ∀ k, Integrable (K k) := fun k => integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd k).continuous.aestronglyMeasurable (hK k)
  have huc : ∀ k, Continuous (convolveKernel (K k) (f k)) := fun k =>
    continuous_convolveKernel (hfi k) (hKd k).continuous (hKB k)
  have hui : ∀ k, Integrable (convolveKernel (K k) (f k)) := fun k =>
    integrable_convolveKernel (hfi k) (hKi k)
  have hub : ∀ k, BddAbove (range fun x => ‖convolveKernel (K k) (f k) x‖) := fun k => by
    obtain ⟨b, hb⟩ := hKB k
    refine ⟨(∫ y, ‖f k y‖) * b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact norm_convolveKernel_le (hfi k) (hKd k).continuous (fun x => hb ⟨x, rfl⟩) x
  set W := sqSum s f with hW
  have hWm : Measurable W := measurable_sqSum s hfm
  have hWb : BddAbove (range W) := bddAbove_sqSum s hfb
  have hW0 : ∀ x, 0 ≤ W x := sqSum_nonneg s f
  set N := eLpNorm W (ENNReal.ofReal p) volume with hN
  -- the four parts of the envelope
  set y : ℤ → Space n → ℝ≥0∞ := fun k =>
    ballMaximal volume (fun y => ‖convolveKernel (K k) (f k) y‖ₑ) with hy
  have hym : ∀ k, Measurable (y k) := fun k => measurable_ballMaximal volume _
  have hMm : Measurable (maxSq s f) := measurable_ballMaximal volume _
  have hM2m : Measurable (ballMaximal volume fun x => ENNReal.ofReal (W x ^ 2)) :=
    measurable_ballMaximal volume _
  have hMid : Measurable fun z => (∑ k ∈ s, y k z ^ p) ^ (1 / p) :=
    (Finset.measurable_sum s fun k _ => (hym k).pow_const p).pow_const _
  set E := sumEnvelope s K f p q (2 * 2 ^ q) B₂ L with hE
  have hEm : Measurable E := by
    refine (((((hMm.const_mul _).const_mul _)).add ((hMid.const_mul _).const_mul _)).add
      (((hM2m.const_mul _).pow_const _).const_mul _)).add ((hMm.const_mul _).const_mul _)
  have hMfin : ∀ z, maxSq s f z ≠ ∞ := fun z => ballMaximal_ofReal_ne_top_of_bounded hWb z
  have hEfin : ∀ z, E z ≠ ∞ := fun z => by
    have h1 : ∀ k, y k z ≠ ∞ := fun k => by
      have := ballMaximal_ofReal_ne_top_of_bounded (hub k) z
      simpa only [ofReal_norm] using this
    have h3 : ballMaximal volume (fun x => ENNReal.ofReal (W x ^ 2)) z ≠ ∞ := by
      obtain ⟨b, hb⟩ := hWb
      refine ballMaximal_ofReal_ne_top_of_bounded ⟨b ^ 2, ?_⟩ z
      rintro _ ⟨x, rfl⟩
      exact pow_le_pow_left₀ (hW0 x) (hb ⟨x, rfl⟩) 2
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hm₁t (hMfin z))
    · refine ENNReal.mul_ne_top hρt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.sum_ne_top.2 fun k _ => ?_)))
      exact ENNReal.rpow_ne_top_of_nonneg hp0.le (h1 k)
    · exact ENNReal.mul_ne_top hB₂ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top hρt h3))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hm₂t (hMfin z))
  have hosc := sum_cube_oscillation s hp0 hq hC hKd hK hK' hfm hfi hf2 h2 hL hCL
  have hFc : Continuous fun x => ∑ k ∈ s, convolveKernel (K k) (f k) x :=
    continuous_finsetSum _ fun k _ => huc k
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => ‖∑ k ∈ s, convolveKernel (K k) (f k) x‖) E (fun _ => norm_nonneg _) hFc.norm
    (integrable_finsetSum s fun k _ => hui k).norm hEm hEfin (by linarith : 1 < p)
    (sharpParameter_pos n p) (sharpParameter_small n p) hosc
  rw [eLpNorm_norm _ hFc.aestronglyMeasurable] at hsharp
  -- the norms of the four parts
  have hN1 : eLpNorm (maxSq s f) (ENNReal.ofReal p) volume ≤ M * N :=
    eLpNorm_euclidean_ballMaximal_le hWm hW0 (by linarith : 1 < p)
  have hN2 : eLpNorm (fun z => (∑ k ∈ s, y k z ^ p) ^ (1 / p)) (ENNReal.ofReal p) volume ≤
      M * Bp * N := by
    have e1 : ∀ k ∈ s, ∫⁻ z, y k z ^ p ≤ (M * Bp) ^ p * ∫⁻ z, ‖f k z‖ₑ ^ p := by
      intro k hk
      have h1 := eLpNorm_euclidean_ballMaximal_le (huc k).norm.measurable
        (fun x => norm_nonneg _) (by linarith : 1 < p)
      simp only [ofReal_norm] at h1
      rw [eLpNorm_norm _ (huc k).aestronglyMeasurable] at h1
      have h3 := h1.trans (mul_le_mul_right (hbp k hk) _)
      rw [← mul_assoc] at h3
      have h4 := ENNReal.rpow_le_rpow h3 hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eLpNorm_rpow_eq volume
        (hfm k).aestronglyMeasurable hp0, eLpNorm_ennreal_eq volume (hym k) hp0, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h4
      exact h4
    rw [eLpNorm_ennreal_eq volume hMid hp0]
    have e2 : ∀ z, ((∑ k ∈ s, y k z ^ p) ^ (1 / p)) ^ p = ∑ k ∈ s, y k z ^ p := fun z => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    simp only [e2]
    rw [lintegral_finsetSum s fun k _ => (hym k).pow_const p]
    calc (∑ k ∈ s, ∫⁻ z, y k z ^ p) ^ (1 / p)
        ≤ ((M * Bp) ^ p * N ^ p) ^ (1 / p) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [hN, eLpNorm_rpow_eq volume hWm.aestronglyMeasurable hp0]
          calc ∑ k ∈ s, ∫⁻ z, y k z ^ p ≤ ∑ k ∈ s, (M * Bp) ^ p * ∫⁻ z, ‖f k z‖ₑ ^ p :=
                Finset.sum_le_sum e1
            _ = (M * Bp) ^ p * ∫⁻ z, ∑ k ∈ s, ‖f k z‖ₑ ^ p := by
                rw [← Finset.mul_sum, lintegral_finsetSum s fun k _ =>
                  (hfm k).enorm.pow_const p]
            _ ≤ _ := mul_le_mul_right (lintegral_mono fun z =>
                sum_moment_le_sqSum s f hp.le z) _
      _ = M * Bp * N := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hN3 : eLpNorm (fun z => (ρ * ballMaximal volume (fun x => ENNReal.ofReal (W x ^ 2)) z) ^
      (1 / 2 : ℝ)) (ENNReal.ofReal p) volume ≤ ρ ^ (1 / 2 : ℝ) * (M₂ * N) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [eLpNorm_ennreal_const_mul volume (hM2m.pow_const _) _ hp0]
    exact mul_le_mul_right (eLpNorm_square_maximal_le hWm hW0 hp) _
  have hEN : eLpNorm E (ENNReal.ofReal p) volume ≤
      c * (m₁ * (M * N)) + ρ * (((2 * L : ℕ) : ℝ≥0∞) * (M * Bp * N)) +
        B₂ * (ρ ^ (1 / 2 : ℝ) * (M₂ * N)) + c * (m₂ * (M * N)) := by
    refine (eLpNorm_ennreal_four_add_le volume _ _ _ _ hp1).trans ?_
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · rw [eLpNorm_ennreal_const_mul volume (hMm.const_mul _) _ hp0,
        eLpNorm_ennreal_const_mul volume hMm _ hp0]
      gcongr
    · rw [eLpNorm_ennreal_const_mul volume (hMid.const_mul _) _ hp0,
        eLpNorm_ennreal_const_mul volume hMid _ hp0]
      gcongr
    · rw [eLpNorm_ennreal_const_mul volume ((hM2m.const_mul _).pow_const _) _ hp0]
      gcongr
    · rw [eLpNorm_ennreal_const_mul volume (hMm.const_mul _) _ hp0,
        eLpNorm_ennreal_const_mul volume hMm _ hp0]
      gcongr
  refine hsharp.trans ((mul_le_mul_right hEN S).trans ?_)
  have e1 : c * (m₁ * (M * N)) ≤ c * m₁ * M * (1 + B₂ + L * Bp) * N := by
    calc c * (m₁ * (M * N)) = c * m₁ * M * 1 * N := by ring
      _ ≤ _ := by gcongr; rw [add_assoc]; exact le_self_add
  have e2 : ρ * (((2 * L : ℕ) : ℝ≥0∞) * (M * Bp * N)) ≤ 2 * ρ * M * (1 + B₂ + L * Bp) * N := by
    calc ρ * (((2 * L : ℕ) : ℝ≥0∞) * (M * Bp * N)) = 2 * ρ * M * (L * Bp) * N := by
          push_cast; ring
      _ ≤ _ := by gcongr; exact le_add_self
  have e3 : B₂ * (ρ ^ (1 / 2 : ℝ) * (M₂ * N)) ≤ ρ ^ (1 / 2 : ℝ) * M₂ * (1 + B₂ + L * Bp) * N := by
    calc B₂ * (ρ ^ (1 / 2 : ℝ) * (M₂ * N)) = ρ ^ (1 / 2 : ℝ) * M₂ * B₂ * N := by ring
      _ ≤ _ := by gcongr; exact le_add_self.trans le_self_add
  have e4 : c * (m₂ * (M * N)) ≤ c * m₂ * M * (1 + B₂ + L * Bp) * N := by
    calc c * (m₂ * (M * N)) = c * m₂ * M * 1 * N := by ring
      _ ≤ _ := by gcongr; rw [add_assoc]; exact le_self_add
  calc S * (c * (m₁ * (M * N)) + ρ * (((2 * L : ℕ) : ℝ≥0∞) * (M * Bp * N)) +
        B₂ * (ρ ^ (1 / 2 : ℝ) * (M₂ * N)) + c * (m₂ * (M * N)))
      ≤ S * (c * m₁ * M * (1 + B₂ + L * Bp) * N + 2 * ρ * M * (1 + B₂ + L * Bp) * N +
        ρ ^ (1 / 2 : ℝ) * M₂ * (1 + B₂ + L * Bp) * N + c * m₂ * M * (1 + B₂ + L * Bp) * N) := by
        gcongr
    _ = _ := by ring

end ConeMultiplier
