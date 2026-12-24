/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ConeMultiplier.Div.Eta
public import ConeMultiplier.Div.Glue

/-!
# Proposition 5.2: the lower bound for the weak `L^p` norm of the maximal operator

Every input is dominated by one fixed positive Schwartz function `η` and is tested on the cube
`[0, 1]^{n+1}`.
-/

@[expose] public section

namespace ConeMultiplier

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace

variable {n : ℕ}

/-- If the maximal function of `f` exceeds `α` on a part `S` of `Q`, a weak bound on `Q` with the
constant `K` gives `α |S|^{1/p} ≤ K ‖η‖_p` for every `η` that dominates `f`. -/
theorem weak_test {p lam : ℝ} {E : Set ℝ} {K : ℝ≥0} {Q : Set (Spacetime n)}
    {f η : 𝓢(Spacetime n, ℂ)} (hf : ∀ z, ‖f z‖ ≤ ‖η z‖)
    (hK : weakNorm p (Q.indicator (maxOp lam E f)) ≤ K * eLpNorm f (ENNReal.ofReal p))
    {S : Set (Spacetime n)} (hSQ : S ⊆ Q) {α : ℝ} (hα : 0 ≤ α)
    (hp : 1 ≤ p) (hS : ∀ z ∈ S, ∃ a ∈ E, α < ‖coneOp lam a f z‖) :
    α * (volume S).toReal ^ (1 / p) ≤ K * (eLpNorm η (ENNReal.ofReal p)).toReal := by
  have hp0 : 0 ≤ 1 / p := by positivity
  have hsub : S ⊆ {z | ((α.toNNReal : ℝ≥0) : ℝ≥0∞) < Q.indicator (maxOp lam E f) z} := by
    intro z hz
    obtain ⟨a, ha, h⟩ := hS z hz
    have h1 : ((α.toNNReal : ℝ≥0) : ℝ≥0∞) < ‖coneOp lam a f z‖ₑ := by
      rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hα,
        coe_nnnorm]
      exact h
    change _ < Q.indicator (maxOp lam E f) z
    rw [indicator_of_mem (hSQ hz)]
    exact h1.trans_le (le_iSup₂ (f := fun (a : ℝ) (_ : a ∈ E) => ‖coneOp lam a f z‖ₑ) a ha)
  have h1 : ((α.toNNReal : ℝ≥0) : ℝ≥0∞) * volume S ^ (1 / p) ≤
      K * eLpNorm η (ENNReal.ofReal p) := by
    refine le_trans ?_ (hK.trans (mul_le_mul_right
      (eLpNorm_mono f.continuous.aestronglyMeasurable hf) _))
    refine le_trans ?_ (le_iSup (fun β : ℝ≥0 => (β : ℝ≥0∞) *
      volume {z | (β : ℝ≥0∞) < Q.indicator (maxOp lam E f) z} ^ (1 / p)) α.toNNReal)
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) hp0) _
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (η.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hα] at h2

/-- A set of apertures that meets at least `4 N` octaves contains `N` apertures with ratios at
least `8`: take every fourth octave. -/
theorem exists_separated {E : Set ℝ} {N : ℕ} (hN : ((4 * N : ℕ) : ℕ∞) ≤ octaveCount E) :
    ∃ a : Fin N → ℝ, (∀ j, a j ∈ E) ∧ ∀ i j, i < j → 8 * a i ≤ a j := by
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_encard_eq hN
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hcard
  have hcard' : hfin.toFinset.card = 4 * N := by
    have h1 := hfin.encard_eq_coe_toFinset_card
    rw [hcard] at h1
    exact_mod_cast h1.symm
  set g := hfin.toFinset.orderEmbOfFin hcard' with hgdef
  have hg : ∀ i, g i ∈ s := fun i => hfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard' i)
  have hb' : ∀ i, ∃ x, x ∈ E ∧ x ∈ Ico ((2 : ℝ) ^ g i) ((2 : ℝ) ^ (g i + 1)) := fun i => hs (hg i)
  choose b hbE hb using hb'
  have hlt : ∀ j : Fin N, 4 * (j : ℕ) < 4 * N := fun j => by omega
  refine ⟨fun j => b ⟨4 * (j : ℕ), hlt j⟩, fun j => hbE _, fun i j hij => ?_⟩
  have hij' : (i : ℕ) < j := hij
  have hjN : (j : ℕ) < N := j.2
  have hstep : ∀ (k l : ℕ) (hl : k + l < 4 * N),
      g ⟨k, by omega⟩ + (l : ℤ) ≤ g ⟨k + l, hl⟩ := by
    intro k l
    induction l with
    | zero => intro hl; simp
    | succ l ih =>
      intro hl
      have h2 := ih (by omega)
      have h3 : g ⟨k + l, by omega⟩ < g ⟨k + (l + 1), hl⟩ :=
        g.strictMono (by simp [Fin.lt_def])
      push_cast
      omega
  have h4 : g ⟨4 * (i : ℕ), hlt i⟩ + 4 ≤ g ⟨4 * (j : ℕ), hlt j⟩ := by
    have h2 := hstep (4 * (i : ℕ)) 4 (by omega)
    have h3 : g ⟨4 * (i : ℕ) + 4, by omega⟩ ≤ g ⟨4 * (j : ℕ), hlt j⟩ :=
      g.monotone (by simp only [Fin.le_def]; omega)
    push_cast at h2
    exact h2.trans h3
  have h5 := (hb ⟨4 * (i : ℕ), hlt i⟩).2
  have h6 := (hb ⟨4 * (j : ℕ), hlt j⟩).1
  calc 8 * b ⟨4 * (i : ℕ), hlt i⟩ ≤ 8 * (2 : ℝ) ^ (g ⟨4 * (i : ℕ), hlt i⟩ + 1) := by linarith
    _ = (2 : ℝ) ^ (g ⟨4 * (i : ℕ), hlt i⟩ + 4) := by
        rw [show g ⟨4 * (i : ℕ), hlt i⟩ + 4 = 3 + (g ⟨4 * (i : ℕ), hlt i⟩ + 1) by ring,
          zpow_add₀ (two_ne_zero) 3]
        norm_num
    _ ≤ (2 : ℝ) ^ g ⟨4 * (j : ℕ), hlt j⟩ := zpow_le_zpow_right₀ (by norm_num) h4
    _ ≤ _ := h6

theorem norm_modulate (v : Spacetime n) (η : 𝓢(Spacetime n, ℂ)) (z : Spacetime n) :
    ‖modulate v η z‖ = ‖η z‖ := by
  rw [modulate_apply, norm_mul, Circle.norm_coe, one_mul]

/-- A carrier far out on the temporal axis: the multiplier of one aperture hardly changes the
modulated function. -/
theorem exists_axis_carrier {η : 𝓢(Spacetime n, ℂ)}
    (hsupp : HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ))) {lam a ε : ℝ} (hlam : 0 ≤ lam)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ v : Spacetime n, ∀ z, ‖coneOp lam a (modulate v η) z - modulate v η z‖ ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M : ℝ := max 1 lam * ∫ w, ‖𝓕 η w‖ with hM
  have hM0 : 0 ≤ M := mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (integral_nonneg fun _ => norm_nonneg _)
  set s : ℝ := ε / (M + ε) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hMs : M * s ^ 2 ≤ ε := by
    have h1 : M * s ≤ ε := by
      rw [hs, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc M * s ^ 2 = M * s * s := by ring
      _ ≤ M * s * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ ≤ ε := by linarith
  set T : ℝ := R + 2 * R / (a * s) with hT
  refine ⟨EuclideanSpace.single (Fin.last n) T, fun z => ?_⟩
  set v : Spacetime n := EuclideanSpace.single (Fin.last n) T with hv
  have h := coneOp_sub_le_of_ratio hlam le_rfl ha (ρ := a * s) (mul_le_of_le_one_right ha.le hs1)
    (F := modulate v η) (fun w hw => ?_) z
  · rw [integral_norm_fourier_modulate, mul_div_cancel_left₀ _ ha.ne'] at h
    refine h.trans (le_trans (le_of_eq ?_) hMs)
    rw [hM]
    ring
  · rw [fourier_modulate] at hw
    have h1 : ‖w - v‖ ≤ R := (hR₀ _ (subset_tsupport _ hw)).trans (le_max_left _ _)
    have h2 : spatialNorm w = spatialNorm (w - v) := by
      simp only [spatialNorm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : v i.castSucc = 0 := by
        rw [hv, PiLp.single_apply, ite_eq_right (Fin.castSucc_lt_last i).ne]
      rw [PiLp.sub_apply, h3, sub_zero]
    have h3 : temporal w = T + temporal (w - v) := by
      have h4 : v (Fin.last n) = T := by rw [hv, PiLp.single_apply, ite_eq_left rfl]
      simp only [temporal, PiLp.sub_apply, h4]
      ring
    have h4 := abs_le.1 ((abs_temporal_le (w - v)).trans h1)
    have h5 : 2 * R / (a * s) ≤ temporal w := by rw [h3, hT]; linarith [h4.1]
    have h6 : 0 < 2 * R / (a * s) := by positivity
    have h7 : 0 < temporal w := h6.trans_le h5
    refine ⟨h7.ne', ?_⟩
    rw [abs_of_pos h7, div_lt_iff₀ h7, h2]
    have h8 : a * s * (2 * R / (a * s)) = 2 * R := by field_simp
    have h9 : a * s * (2 * R / (a * s)) ≤ a * s * temporal w :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h10 := (spatialNorm_le (w - v)).trans h1
    linarith

/-- The two lower bounds for the constant `K` of a weak `L^p` inequality on a compact set `Q` for the
inputs that are dominated by `η`: from one aperture, and from `2^m - 1` separated apertures. -/
theorem exists_weak_constant (hn : 1 ≤ n) {η : 𝓢(Spacetime n, ℂ)} {e : Spacetime n → ℝ}
    (hη : ∀ z, η z = (e z : ℂ)) (he : ∀ z, 0 < e z)
    (hsupp : HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ))) {Q : Set (Spacetime n)}
    (hQc : IsCompact Q) (hQ0 : volume Q ≠ 0) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ 1 ≤ m₀ ∧ ∀ (E : Set ℝ) (K : ℝ≥0), E ⊆ Ioi 0 →
      (∀ f : 𝓢(Spacetime n, ℂ), (∀ z, ‖f z‖ ≤ ‖η z‖) →
        weakNorm p (Q.indicator (maxOp lam E f)) ≤ K * eLpNorm f (ENNReal.ofReal p)) →
      (E.Nonempty → c ≤ K) ∧ ∀ m : ℕ, m₀ ≤ m → ∀ a : Fin (2 ^ m - 1) → ℝ, (∀ j, a j ∈ E) →
        (∀ i j, i < j → 8 * a i ≤ a j) → c * √m ≤ K := by
  have hηe : ∀ z, ‖η z‖ = e z := fun z => by
    rw [hη, Complex.norm_real, Real.norm_of_nonneg (he z).le]
  have hec : Continuous e := by
    have h1 : e = fun z => ‖η z‖ := funext fun z => (hηe z).symm
    rw [h1]
    exact η.continuous.norm
  obtain ⟨z₀, hz₀, hmin⟩ := hQc.exists_isMinOn (nonempty_of_measure_ne_zero hQ0) hec.continuousOn
  set e₀ : ℝ := e z₀ with he₀
  have he₀0 : 0 < e₀ := he z₀
  have hQe : ∀ z ∈ Q, e₀ ≤ e z := fun z hz => hmin hz
  have hQfin : volume Q ≠ ∞ := hQc.measure_lt_top.ne
  set W : ℝ := (volume Q).toReal with hW
  have hW0 : 0 < W := ENNReal.toReal_pos hQ0 hQfin
  set P : ℝ≥0∞ := ENNReal.ofReal p with hP
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hηfin : eLpNorm η P ≠ ∞ := (η.memLp P volume).eLpNorm_ne_top
  set h : ℝ := (eLpNorm η P).toReal with hh
  have hh0 : 0 < h := by
    refine ENNReal.toReal_pos (fun h0 => ?_) hηfin
    rw [eLpNorm_eq_zero_iff hP0] at h0
    obtain ⟨z, hz⟩ := h0.exists
    have h1 := hηe z
    rw [hz, Pi.zero_apply, norm_zero] at h1
    exact (he z).ne h1
  set L : ℝ := max 1 lam with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  set V : ℝ := (W / 2) ^ (1 / p) with hV
  have hV0 : 0 < V := Real.rpow_pos_of_pos (by linarith) _
  have hp0 : 0 ≤ 1 / p := by positivity
  refine ⟨e₀ * V / (36 * h), ⌈6 * (1 + L)⌉₊ + ⌈12 / e₀⌉₊ + 1, by positivity, by omega,
    fun E K hE hK => ⟨fun hne => ?_, fun m hm a haE hsep => ?_⟩⟩
  · -- one aperture
    obtain ⟨a, ha⟩ := hne
    obtain ⟨v, hv⟩ := exists_axis_carrier hsupp hlam.le (hE ha) (half_pos he₀0)
    have hle : ∀ z, ‖modulate v η z‖ ≤ ‖η z‖ := fun z => (norm_modulate v η z).le
    have h1 := weak_test hle (hK _ hle) Subset.rfl (α := e₀ / 3) (by positivity) hp
      fun z hz => ⟨a, ha, by
        have h2 := norm_sub_norm_le (modulate v η z) (coneOp lam a (modulate v η) z)
        rw [norm_sub_rev, norm_modulate, hηe] at h2
        linarith [hv z, hQe z hz]⟩
    rw [← hW, ← hh] at h1
    have h3 : V ≤ W ^ (1 / p) := Real.rpow_le_rpow (by linarith) (by linarith) hp0
    rw [div_le_iff₀ (by positivity)]
    have h4 : e₀ * V ≤ e₀ * W ^ (1 / p) := mul_le_mul_of_nonneg_left h3 he₀0.le
    have h5 : 0 ≤ (K : ℝ) * h := by positivity
    linarith
  · -- many apertures
    have hm1 : 1 ≤ m := by omega
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmL : 6 * (1 + L) ≤ m := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈6 * (1 + L)⌉₊ ≤ m)
    have hme : 12 < m * e₀ := by
      have h1 : 12 / e₀ < m := by
        refine (Nat.le_ceil _).trans_lt ?_
        exact_mod_cast (by omega : ⌈12 / e₀⌉₊ < m)
      rwa [div_lt_iff₀ he₀0] at h1
    set r : ℝ := √m with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hmR
    have hrr : r * r = m := Real.mul_self_sqrt (by linarith)
    set B : ℕ := ⌈2 * r⌉₊ with hB
    have hB2 : 2 * r ≤ B := Nat.le_ceil _
    have hB3 : (B : ℝ) ≤ 3 * r := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * r by linarith)
      linarith
    have hB1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ B := by linarith
      exact_mod_cast h1
    obtain ⟨Lam, -, hblock⟩ := finite_block hn hη he hsupp hm1 hB1 (ε := 1 / 4) (by norm_num)
    obtain ⟨F, F', hF, hFB, -, -, X, hX, hgood⟩ :=
      hblock lam lam hlam le_rfl a (fun j => hE (haE j)) hsep Q
    -- the input `F / B` is dominated by `η`
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    have hle : ∀ z, ‖(((B : ℝ)⁻¹ : ℂ) • F) z‖ ≤ ‖η z‖ := fun z => by
      rw [smul_apply, norm_smul, hF, ← Complex.ofReal_inv, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hB0.le), Real.norm_eq_abs, hηe,
        inv_mul_le_iff₀ hB0]
      exact hFB z
    have h1 := weak_test hle (hK _ hle) (S := Q \ X) sdiff_subset (α := (B : ℝ)⁻¹ * (m * e₀ / 12))
      (by positivity) hp fun z hz => by
        obtain ⟨j, hj⟩ := hgood z hz
        refine ⟨a j, haE j, ?_⟩
        have h2 := coneOp_sum hlam.le (a j) (Finset.univ : Finset (Fin 1))
          (fun _ => ((B : ℝ)⁻¹ : ℂ)) ![F] z
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.cons_val_zero] at h2
        rw [h2, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.2 hB0.le)]
        refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (hj lam ⟨le_rfl, le_rfl⟩)) (inv_pos.2 hB0)
        have h3 : (m : ℝ) / 6 ≤ m / 3 - 1 - L := by linarith
        have h4 : (m : ℝ) / 6 * e₀ ≤ (m / 3 - 1 - L) * e z :=
          mul_le_mul h3 (hQe z hz.1) he₀0.le (by linarith)
        linarith
    -- the measure of the good set
    have hXW : (volume X).toReal ≤ W / 2 := by
      have h2 : (m : ℝ) / B ^ 2 + 1 / 4 ≤ 1 / 2 := by
        have h3 : (m : ℝ) / B ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQfin) hX
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hW] at h3
      have h4 := mul_le_mul_of_nonneg_right h2 hW0.le
      linarith
    have hXfin : volume X ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQfin) hX
    have hSfin : volume (Q \ X) ≠ ∞ := ne_top_of_le_ne_top hQfin (measure_mono sdiff_subset)
    have hSW : W / 2 ≤ (volume (Q \ X)).toReal := by
      have h2 : volume Q ≤ volume (Q \ X) + volume X := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        rw [sdiff_union_self]
        exact subset_union_left
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hSfin, hXfin⟩) h2
      rw [ENNReal.toReal_add hSfin hXfin, ← hW] at h3
      linarith
    have hSV : V ≤ (volume (Q \ X)).toReal ^ (1 / p) :=
      Real.rpow_le_rpow (by linarith) hSW hp0
    rw [← hh, mul_assoc, inv_mul_le_iff₀ hB0] at h1
    have hKh : 0 ≤ (K : ℝ) * h := by positivity
    have h2 : m * e₀ / 12 * V ≤ 3 * r * (K * h) :=
      (mul_le_mul_of_nonneg_left hSV (by positivity)).trans
        (h1.trans (mul_le_mul_of_nonneg_right hB3 hKh))
    have h3 : r * (r * e₀ * V) ≤ r * (K * (36 * h)) := by
      rw [← hrr] at h2
      linarith
    have h4 := le_of_mul_le_mul_left h3 (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- The cube `[0, 1]^{n+1}` is compact. -/
theorem isCompact_cube : IsCompact {z : Spacetime n | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
  have h := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ : Fin (n + 1) => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  convert h using 1
  ext z
  exact ⟨fun hz i _ => hz i, fun hz i => hz i trivial⟩

/-- The cube `[0, 1]^{n+1}` has positive measure. -/
theorem volume_cube_ne_zero : volume {z : Spacetime n | ∀ i, z i ∈ Icc (0 : ℝ) 1} ≠ 0 := by
  have hopen : IsOpen {z : Spacetime n | ∀ i, z i ∈ Ioo (0 : ℝ) 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hne : {z : Spacetime n | ∀ i, z i ∈ Ioo (0 : ℝ) 1}.Nonempty :=
    ⟨WithLp.toLp 2 fun _ => 1 / 2, fun i => by constructor <;> norm_num⟩
  exact ((hopen.measure_pos volume hne).trans_le
    (measure_mono fun z hz i => Ioo_subset_Icc_self (hz i))).ne'

/-- **Proposition 5.2, tested on one cube**: the lower bound needs only the values of the maximal function on the
cube `[0, 1]^{n+1}` and only inputs that are dominated by one fixed Schwartz function `η`, which does not depend on
`p`, `λ` or `E`. -/
theorem weak_lower_bound_local (hn : 1 ≤ n) :
    ∃ η : 𝓢(Spacetime n, ℂ), HasCompactSupport (𝓕 η : 𝓢(Spacetime n, ℂ)) ∧ ∀ p lam : ℝ, 1 ≤ p → 0 < lam →
      ∃ c : ℝ≥0, 0 < c ∧ ∀ (E : Set ℝ) (K : ℝ≥0∞), E.Nonempty → E ⊆ Ioi 0 →
        (∀ f : 𝓢(Spacetime n, ℂ), (∀ z, ‖f z‖ ≤ ‖η z‖) →
          weakNorm p ({z : Spacetime n | ∀ i, z i ∈ Icc (0 : ℝ) 1}.indicator (maxOp lam E f)) ≤
            K * eLpNorm f (ENNReal.ofReal p)) →
        c * entropyGrowth (octaveCount E) ≤ K := by
  obtain ⟨η, e, hη, he, hsupp⟩ := exists_eta n
  refine ⟨η, hsupp, fun p lam hp hlam => ?_⟩
  obtain ⟨c, m₀, hc, hm₀, hcE⟩ :=
    exists_weak_constant hn hη he hsupp isCompact_cube volume_cube_ne_zero hp hlam
  set s : ℝ := √(m₀ + 3) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨(c / (2 + s)).toNNReal, Real.toNNReal_pos.2 (by positivity), fun E C hne hE hC => ?_⟩
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  lift C to ℝ≥0 using hCtop
  obtain ⟨hone, hmany⟩ := hcE E C hE hC
  have hone := hone hne
  have hmany' : ∀ m : ℕ, m₀ ≤ m → ((4 * (2 ^ m - 1) : ℕ) : ℕ∞) ≤ octaveCount E → c * √m ≤ C := by
    intro m hm hcount
    obtain ⟨a, haE, hsep⟩ := exists_separated hcount
    exact hmany m hm a haE hsep
  rcases eq_or_ne (octaveCount E) ⊤ with htop | hfin
  · exfalso
    obtain ⟨m, hm⟩ := exists_nat_gt ((C / c) ^ 2 : ℝ)
    have h1 := hmany' (max m m₀) (le_max_right _ _) (by rw [htop]; exact le_top)
    have h2 : (C / c : ℝ) < √(max m m₀ : ℕ) := by
      refine Real.lt_sqrt_of_sq_lt (hm.trans_le ?_)
      exact_mod_cast le_max_left m m₀
    rw [div_lt_iff₀ hc] at h2
    linarith
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hfin
    rw [← hd, entropyGrowth, ite_eq_right (ENat.natCast_ne_top d), ENat.toNat_natCast]
    change ENNReal.ofReal (c / (2 + s)) * _ ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_coe]
    set m : ℕ := Nat.log 2 (d / 4 + 1) with hm
    have hm1 : 2 ^ m ≤ d / 4 + 1 := Nat.pow_log_le_self 2 (by omega)
    have hm2 : d / 4 + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hlog : Real.log (1 + d) ≤ m + 3 := by
      have h1 : 1 + d ≤ 2 ^ (m + 3) := by
        have h2 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
        omega
      have h2 : (1 + d : ℝ) ≤ 2 ^ (m + 3) := by exact_mod_cast h1
      calc Real.log (1 + d) ≤ Real.log (2 ^ (m + 3)) := Real.log_le_log (by positivity) h2
        _ = (m + 3) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (m + 3) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [Real.log_two_lt_d9]
        _ = m + 3 := mul_one _
    have hsq : √(Real.log (1 + d)) ≤ √(m + 3) := Real.sqrt_le_sqrt hlog
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hC0 : (0 : ℝ) ≤ C := C.2
    refine (mul_le_mul_of_nonneg_left hsq hc.le).trans ?_
    rcases lt_or_ge m m₀ with hlt | hge
    · have h1 : √((m : ℝ) + 3) ≤ s := by
        refine Real.sqrt_le_sqrt ?_
        have : (m : ℝ) ≤ m₀ := by exact_mod_cast hlt.le
        linarith
      calc c * √((m : ℝ) + 3) ≤ C * s := mul_le_mul hone h1 (Real.sqrt_nonneg _) hC0
        _ ≤ C * (2 + s) := mul_le_mul_of_nonneg_left (by linarith) hC0
    · have h1 := hmany' m hge (by
        rw [← hd]
        exact_mod_cast (by omega : 4 * (2 ^ m - 1) ≤ d))
      have h2 : √((m : ℝ) + 3) ≤ 2 * √m := by
        rw [show (2 : ℝ) * √m = √(4 * m) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm₀.trans hge
        linarith
      calc c * √((m : ℝ) + 3) ≤ c * (2 * √m) := mul_le_mul_of_nonneg_left h2 hc.le
        _ = 2 * (c * √m) := by ring
        _ ≤ 2 * C := by linarith
        _ ≤ C * (2 + s) := by nlinarith

/-- **Proposition 5.2** in every dimension `n ≥ 1`. -/
theorem weak_lower_bound (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E := by
  obtain ⟨η, -, h⟩ := weak_lower_bound_local hn
  obtain ⟨c, hc, hcE⟩ := h p lam hp hlam
  refine ⟨c, hc, fun E hne hE => le_sInf fun C hC => hcE E C hne hE fun f _ => ?_⟩
  refine le_trans (iSup_mono fun α => ?_) (hC f)
  have hp0 : 0 ≤ 1 / p := by positivity
  exact mul_le_mul_right (ENNReal.rpow_le_rpow
    (measure_mono fun z hz => lt_of_lt_of_le hz (indicator_le_self _ (maxOp lam E f) z)) hp0) _

theorem proposition_5_2_proof (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ E : Set ℝ, E.Nonempty → E ⊆ Ioi 0 →
      c * entropyGrowth (octaveCount E) ≤ maxNormWeak n p lam E :=
  weak_lower_bound (by omega) hp hlam

end ConeMultiplier
