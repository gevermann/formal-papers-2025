module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18209.FeasibilityControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexamples for Section 3.4 Feasibility Concavity, Weak Upper Semicontinuity, and Clipping

Formalizes three genuine-carrier counterexamples for Section 3.4 of Kemajou-Brown et al.
(`arXiv:2505.18209v1`), proved under standard Lean axioms:

1. `not_concaveOn_feasibilityLagrangian`: for any `uMax > 0` and positive control weights `w.b`,
   `feasibilityLagrangian w t x` is strictly convex (hence not concave) on `controlBox uMax`.
2. `feasibility_not_weak_usc`: for any model parameters `p` (`0 < p.uMax`), weights `w`, horizon
   `T > 0`, and initial state `x₀ ∈ ODE.massSimplex (Fin 7) p.N`, bang-bang square-wave controls
   oscillating around `uMax / 2` converge weakly in `L¹([0, T])` (and `L²([0, T])`), induce
   uniformly convergent state trajectories on `[0, T]`, yet produce a strict positive jump in
   `feasibilityObj`, refuting weak upper semicontinuity of `J₃`.
3. `characTheoContr3_counterexample`: on strictly positive epidemiological parameters, strictly
   positive simplex initial state, and strictly positive feasibility weights where `feasibilityObj`
   attains its global maximum at a bang-bang control `uStar`, the paper's characterization formula
   `if ω₁* < u_max then u_max else ω₁*` both exceeds `u_max` (violating admissibility `[0, u_max]`)
   on a nonempty initial interval `[0, t₀]` and disagrees with `uStar` on a set of positive
   Lebesgue measure.

## Main declarations

- `not_concaveOn_feasibilityLagrangian`: refutation of control concavity of `feasibilityLagrangian`
  on `controlBox uMax`.
- `feasibility_not_weak_usc`: refutation of weak sequential upper semicontinuity of
  `feasibilityObj` along admissible bang-bang chattering controls.
- `feasCounterParams`, `feasCounterInitialState`, `feasCounterWeights`, `feasCounterHorizon`,
  `characTheoContr3_counterexample`: concrete strictly positive model instance where `J₃` attains
  its global maximum yet the paper's `max {ω₁*, u_max}` formula violates both `[0, u_max]`
  admissibility and almost-everywhere optimality.

## Source correspondence

- `Optimal_Control_Max.tex`:
  - `\eqref{objective3}` and `\eqref{optimiz3}` (lines 1133–1146):
    `not_concaveOn_feasibilityLagrangian`, `feasibility_not_weak_usc`.
  - Theorem `\label{characTheoContr3}` and `\eqref{characSyst}` (lines 1165–1328):
    `feasCounterParams`, `feasCounterInitialState`, `feasCounterWeights`, `feasCounterHorizon`,
    `characTheoContr3_counterexample`.

## Formalization Notes

Documents the Section 3.4 statement discrepancies in `arXiv:2505.18209v1` repaired in
`FeasibilityControl.lean`: maximizing the strictly convex quadratic control term fails control
concavity and weak sequential upper semicontinuity, and the two-branch `max {ωᵢ*, u_max}` formula
exceeds `u_max` and disagrees with optimal bang-bang controls on sets of positive measure.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

/-! ### 1. Failure of concavity of `feasibilityLagrangian` in `u` -/

section NonConcavity

/-- For any `uMax > 0`, `feasibilityLagrangian w t x` fails to be concave on `controlBox uMax`:
the midpoint `(1 / 2) • 0 + (1 / 2) • Pi.single 0 uMax` strictly violates Jensen's inequality
because `w.b 0 > 0`. -/
theorem not_concaveOn_feasibilityLagrangian {uMax : ℝ} (huMax : 0 < uMax)
    (w : FeasibilityWeights) (t : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    ¬ ConcaveOn ℝ (controlBox uMax) (feasibilityLagrangian w t x) := by
  intro hconc
  let u₀ : Fin 9 → ℝ := 0
  let u₁ : Fin 9 → ℝ := Pi.single 0 uMax
  have hu₀ : u₀ ∈ controlBox uMax := zero_mem_controlBox huMax.le
  have hu₁ : u₁ ∈ controlBox uMax := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [u₁, huMax.le]
    · simp only [u₁, Pi.single_eq_of_ne hi, mem_Icc]; exact ⟨le_rfl, huMax.le⟩
  have hjen := hconc.2 hu₀ hu₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hsum₀ : ∑ i : Fin 9, w.b i * (u₀ i) ^ 2 = 0 := by simp [u₀]
  have hsum₁ : ∑ i : Fin 9, w.b i * (u₁ i) ^ 2 = w.b 0 * uMax ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · simp [u₁]
    · intro i _ hi; simp [u₁, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsum_mid : ∑ i : Fin 9, w.b i * (((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) i) ^ 2 =
      (1 / 4 : ℝ) * (w.b 0 * uMax ^ 2) := by
    rw [Finset.sum_eq_single 0]
    · simp [u₀, u₁]; ring
    · intro i _ hi; simp [u₀, u₁, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  simp only [feasibilityLagrangian_apply, hsum₀, hsum₁, hsum_mid, mul_zero, add_zero,
    smul_eq_mul] at hjen
  have hexp : 0 < Real.exp (-w.sigma * t) := Real.exp_pos _
  have hpos : 0 < w.b 0 * uMax ^ 2 * Real.exp (-w.sigma * t) :=
    mul_pos (mul_pos (w.hb 0) (sq_pos_of_pos huMax)) hexp
  linarith

end NonConcavity

/-! ### 2. Private Rademacher square-wave helpers and failure of weak upper semicontinuity -/

section WeakUSCCounterexample

private noncomputable def oscWave (M t : ℝ) : ℝ :=
  if Nat.floor (M * t) % 2 = 0 then 1 else -1

private lemma measurable_oscWave (M : ℝ) : Measurable (oscWave M) := by
  have hm : Measurable (fun t : ℝ ↦ Nat.floor (M * t) % 2) :=
    (measurable_from_top (f := fun k : ℕ ↦ k % 2)).comp
      (Measurable.nat_floor (measurable_const.mul measurable_id))
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const measurable_const

private lemma abs_oscWave (M t : ℝ) : |oscWave M t| = 1 := by
  dsimp [oscWave]; split_ifs <;> norm_num

private lemma oscWave_sq (M t : ℝ) : (oscWave M t) ^ 2 = 1 := by
  rw [← sq_abs, abs_oscWave, one_pow]

private lemma oscWave_eq_one_or_neg_one (M t : ℝ) : oscWave M t = 1 ∨ oscWave M t = -1 := by
  dsimp [oscWave]; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma intervalIntegrable_oscWave (M a b : ℝ) :
    IntervalIntegrable (oscWave M) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := ((measure_mono uIoc_subset_uIcc).trans_lt
    isCompact_uIcc.measure_lt_top).ne)).mono' (measurable_oscWave M).aestronglyMeasurable ?_
  filter_upwards with s; rw [Real.norm_eq_abs, abs_oscWave]

private lemma integral_oscWave_cell {M : ℝ} (hM : 0 < M) (k : ℕ) :
    ∫ s in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), oscWave M s =
      if k % 2 = 0 then 1 / M else -(1 / M) := by
  set a : ℝ := (k : ℝ) / M; set b : ℝ := ((k + 1 : ℕ) : ℝ) / M
  have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hM.le
  have heq : EqOn (oscWave M) (fun _ ↦ if k % 2 = 0 then (1 : ℝ) else -1) (Ioo a b) :=
    fun s hs ↦ by
      have hk_le : 0 ≤ M * s :=
        mul_nonneg hM.le ((div_nonneg (Nat.cast_nonneg k) hM.le).trans hs.1.le)
      have hfl : Nat.floor (M * s) = k := by
        rw [Nat.floor_eq_iff hk_le]
        have h1 : (k : ℝ) < M * s := by have := (div_lt_iff₀ hM).mp hs.1; linarith
        have h2 : M * s < (k : ℝ) + 1 := by
          have := (lt_div_iff₀ hM).mp hs.2; push_cast at this; linarith
        exact ⟨h1.le, h2⟩
      simp only [oscWave, hfl]
  rw [intervalIntegral.integral_congr_Ioo_of_le hab heq, intervalIntegral.integral_const,
    show b - a = 1 / M by simp only [a, b]; push_cast; field_simp; ring, smul_eq_mul]
  split_ifs <;> ring

private lemma integral_oscWave_even {M : ℝ} (hM : 0 < M) (q : ℕ) :
    ∫ s in (0 : ℝ)..(((2 * q : ℕ) : ℝ) / M), oscWave M s = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_oscWave M 0 (((2 * q : ℕ) : ℝ) / M))
      (intervalIntegrable_oscWave M (((2 * q : ℕ) : ℝ) / M) (((2 * q + 1 : ℕ) : ℝ) / M))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_oscWave M 0 (((2 * q + 1 : ℕ) : ℝ) / M))
      (intervalIntegrable_oscWave M (((2 * q + 1 : ℕ) : ℝ) / M) (((2 * (q + 1) : ℕ) : ℝ) / M))
    have h1 : ∫ s in (0 : ℝ)..(((2 * (q + 1) : ℕ) : ℝ) / M), oscWave M s =
        (∫ s in (0 : ℝ)..(((2 * q : ℕ) : ℝ) / M), oscWave M s) +
        (∫ s in (((2 * q : ℕ) : ℝ) / M)..(((2 * q + 1 : ℕ) : ℝ) / M), oscWave M s) +
        (∫ s in (((2 * q + 1 : ℕ) : ℝ) / M)..(((2 * (q + 1) : ℕ) : ℝ) / M), oscWave M s) := by
      linarith
    rw [h1, ih, zero_add, show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
      integral_oscWave_cell hM (2 * q), integral_oscWave_cell hM (2 * q + 1)]
    have heven : (2 * q) % 2 = 0 := by omega
    have hodd : (2 * q + 1) % 2 ≠ 0 := by omega
    simp only [heven, ↓reduceIte, hodd]; ring

private lemma abs_integral_oscWave_le {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, oscWave M s| ≤ 2 / M := by
  set q : ℕ := Nat.floor (M * t / 2); set t₀ : ℝ := ((2 * q : ℕ) : ℝ) / M
  have ht₀_le : t₀ ≤ t := by
    have hq : (q : ℝ) ≤ M * t / 2 := Nat.floor_le (div_nonneg (mul_nonneg hM.le ht) zero_le_two)
    simp only [t₀]; push_cast; rw [div_le_iff₀ hM]; linarith
  have ht_sub : t - t₀ ≤ 2 / M := by
    have hq : M * t / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one (M * t / 2)
    simp only [t₀]; push_cast
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM]; linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_oscWave M 0 t₀) (intervalIntegrable_oscWave M t₀ t)).symm
  rw [hsplit, integral_oscWave_even hM q, zero_add]
  have hnorm : ‖∫ s in t₀..t, oscWave M s‖ ≤ ∫ _ in t₀..t, (1 : ℝ) :=
    intervalIntegral.norm_integral_le_of_norm_le ht₀_le
      (Eventually.of_forall fun s _ ↦ by rw [Real.norm_eq_abs, abs_oscWave])
      intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hnorm
  exact hnorm.trans ht_sub

private lemma abs_integral_oscWave_interval_le {M : ℝ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |∫ s in a..b, oscWave M s| ≤ 4 / M := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_oscWave M 0 a) (intervalIntegrable_oscWave M a b)
  have hsub : ∫ s in a..b, oscWave M s =
      (∫ s in (0 : ℝ)..b, oscWave M s) - ∫ s in (0 : ℝ)..a, oscWave M s := by linarith
  rw [hsub]
  have ha' := abs_integral_oscWave_le hM ha
  have hb' := abs_integral_oscWave_le hM hb
  exact (abs_sub _ _).trans ((add_le_add hb' ha').trans_eq (by ring))

private lemma tendstoUniformlyOn_integral_oscWave_smul_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Icc 0 T)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • φ s‖ ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn φ (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hφ
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * T)) (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (T / δ)
  have hK_pos : 0 < K := Nat.cast_pos.mp ((div_pos hT hδ).trans hK_gt)
  set h : ℝ := T / (K : ℝ)
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hK_pos)
  have hh_lt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr
    ((div_lt_iff₀ hδ).mp hK_gt |>.trans_eq (mul_comm _ _))
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have ha_mem (k : ℕ) (hk : k ≤ K) : a k ∈ Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le, ?_⟩
    calc (k : ℝ) * h ≤ (K : ℝ) * (T / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
      _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hK_pos.ne')
  have haK : a K = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hK_pos.ne')
  let ψ : ℝ → E := fun s ↦ ∑ k : Fin K, (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s
  have hdiff_le : ∀ s ∈ Ioc (0 : ℝ) T, ‖φ s - ψ s‖ ≤ ε / (2 * T) := fun s hs ↦ by
    let S : Finset (Fin K) := Finset.univ.filter fun k ↦ s ≤ a (k + 1)
    have hS_ne : S.Nonempty := ⟨⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only
        have hK1 : K - 1 + 1 = K := by omega
        rw [hK1, haK]; exact hs.2⟩⟩
    set k₀ : Fin K := S.min' hS_ne
    have hk₀_le : s ≤ a (k₀ + 1) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hk₀_lt : a k₀ < s := by
      rcases Nat.eq_zero_or_pos k₀.1 with hz | hpos
      · simp [a, hz, hs.1]
      · set m : ℕ := k₀.1 - 1
        have hm_lt : m < K := (Nat.sub_lt hpos zero_lt_one).trans k₀.2
        have hm_not : ⟨m, hm_lt⟩ ∉ S := fun hm ↦ by
          have := S.min'_le ⟨m, hm_lt⟩ hm
          change k₀.1 ≤ m at this; omega
        rw [Finset.mem_filter] at hm_not
        push Not at hm_not
        simpa [m, Nat.sub_add_cancel hpos] using hm_not (Finset.mem_univ _)
    have hψ_eq : ψ s = φ (a k₀) := by
      dsimp only [ψ]
      rw [Finset.sum_eq_single k₀]
      · have hmem : s ∈ Ioc (a k₀) (a (k₀ + 1)) := ⟨hk₀_lt, hk₀_le⟩
        exact Set.indicator_of_mem hmem _
      · intro k _ hne
        have hnot : s ∉ Ioc (a k) (a (k + 1)) := fun hk ↦ by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : a (k + 1) ≤ a k₀ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hh_pos.le
            linarith [hk.2, hk₀_lt]
          · have hle : a (k₀ + 1) ≤ a k :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hh_pos.le
            linarith [hk.1, hk₀_le]
        exact Set.indicator_of_notMem hnot _
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [hψ_eq, ← dist_eq_norm]
    refine (hδ_uc s (Ioc_subset_Icc_self hs) (a k₀) (ha_mem k₀ k₀.2.le) ?_).le
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk₀_lt)]
    calc s - a k₀ ≤ a (k₀ + 1) - a k₀ := sub_le_sub_right hk₀_le _
      _ = h := by dsimp [a]; push_cast; ring
      _ < δ := hh_lt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set Csum : ℝ := ∑ k : Fin K, ‖φ (a k)‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_top.eventually (Filter.eventually_ge_atTop
    (max 1 (8 * Csum / ε))))
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hcn_pos : 0 < c n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hN n hn))
  have hφ_int : IntervalIntegrable (fun s ↦ oscWave (c n) s • φ s) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    have hm : AEStronglyMeasurable (fun s ↦ oscWave (c n) s • φ s) (volume.restrict (Ioc 0 t)) :=
      (measurable_oscWave _).aestronglyMeasurable.smul
        (hφ.aestronglyMeasurable measurableSet_Icc |>.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    refine (integrableOn_const (C := max B 0) (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]
    exact (hB s (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs)).trans (le_max_left _ _)
  have hψ_term (k : Fin K) : IntegrableOn
      (fun s ↦ oscWave (c n) s • (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s)
      (Ioc 0 t) := by
    have heq : (fun s ↦ oscWave (c n) s • (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s) =
        (Ioc (a k) (a (k + 1))).indicator (fun s ↦ oscWave (c n) s • φ (a k)) := by
      ext s; by_cases hs : s ∈ Ioc (a k) (a (k + 1)) <;> simp [hs]
    rw [heq]
    refine (integrableOn_const (C := ‖φ (a k)‖) (hs := measure_Ioc_lt_top.ne)).mono'
      (((measurable_oscWave _).aestronglyMeasurable.smul_const _).indicator measurableSet_Ioc) ?_
    filter_upwards with s
    by_cases hs : s ∈ Ioc (a k) (a (k + 1))
    · simp [hs, norm_smul, Real.norm_eq_abs, abs_oscWave]
    · simp [hs]
  have hψ_int : IntervalIntegrable (fun s ↦ oscWave (c n) s • ψ s) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    simp_rw [ψ, Finset.smul_sum]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hψ_term k
  have h1 : ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • (φ s - ψ s)‖ ≤ ε / 2 := by
    have hnorm : ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • (φ s - ψ s)‖ ≤
        ∫ _ in (0 : ℝ)..t, (ε / (2 * T)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ intervalIntegrable_const
      filter_upwards with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]
      exact hdiff_le s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
    exact hnorm.trans (by
      calc t * (ε / (2 * T)) ≤ T * (ε / (2 * T)) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = ε / 2 := by field_simp [hT.ne'])
  have h2 : ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • ψ s‖ ≤ ε / 2 := by
    rw [intervalIntegral.integral_of_le ht.1]
    simp_rw [ψ, Finset.smul_sum]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hψ_term k]
    have hterm_norm (k : Fin K) :
        ‖∫ s in Ioc 0 t, oscWave (c n) s •
            (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s‖ ≤
          (4 / c n) * ‖φ (a k)‖ := by
      have heq : (fun s ↦ oscWave (c n) s •
            (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s) =
          (Ioc (a k) (a (k + 1))).indicator (fun s ↦ oscWave (c n) s • φ (a k)) := by
        ext s; by_cases hs : s ∈ Ioc (a k) (a (k + 1)) <;> simp [hs]
      have hinter : Ioc 0 t ∩ Ioc (a k) (a (k + 1)) =
          Ioc (min t (a k)) (min t (a (k + 1))) := by
        ext s; simp only [mem_inter_iff, mem_Ioc]
        constructor <;> intro hs
        · rcases le_total t (a k) with hta | hat
          · linarith [hs.1.2, hs.2.1]
          · exact ⟨by rw [min_eq_right hat]; exact hs.2.1, le_min hs.1.2 hs.2.2⟩
        · have hk_nn : 0 ≤ a k := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
          have ht_gt : a k < t := by
            by_contra hle
            rw [min_eq_left (not_lt.mp hle)] at hs
            exact absurd hs.1 (not_lt.mpr (hs.2.trans (min_le_left _ _)))
          rw [min_eq_right ht_gt.le] at hs
          exact ⟨⟨hk_nn.trans_lt hs.1, hs.2.trans (min_le_left _ _)⟩,
            hs.1, hs.2.trans (min_le_right _ _)⟩
      have hmin_le : min t (a k) ≤ min t (a (k + 1)) :=
        min_le_min le_rfl (mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le)
      rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        hinter, ← intervalIntegral.integral_of_le hmin_le, intervalIntegral.integral_smul_const,
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_integral_oscWave_interval_le hcn_pos
        (le_min ht.1 (mul_nonneg (Nat.cast_nonneg k) hh_pos.le))
        (le_min ht.1 (mul_nonneg (Nat.cast_nonneg (k + 1)) hh_pos.le))) (norm_nonneg _)
    calc ‖∑ k : Fin K, ∫ s in Ioc 0 t, oscWave (c n) s •
            (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s‖
      _ ≤ ∑ k : Fin K, ‖∫ s in Ioc 0 t, oscWave (c n) s •
            (Ioc (a k) (a (k + 1))).indicator (fun _ ↦ φ (a k)) s‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin K, (4 / c n) * ‖φ (a k)‖ := Finset.sum_le_sum fun k _ ↦ hterm_norm k
      _ = (4 / c n) * Csum := by rw [← Finset.mul_sum]
      _ ≤ ε / 2 := by
          have hbd := (le_max_right 1 (8 * Csum / ε)).trans (hN n hn)
          rw [div_le_iff₀ hε] at hbd
          have : 4 * Csum ≤ (ε / 2) * c n := by linarith
          calc (4 / c n) * Csum = (4 * Csum) / c n := by ring
            _ ≤ ((ε / 2) * c n) / c n := div_le_div_of_nonneg_right this hcn_pos.le
            _ = ε / 2 := mul_div_cancel_right₀ _ hcn_pos.ne'
  have hsub_int : IntervalIntegrable (fun s ↦ oscWave (c n) s • (φ s - ψ s)) volume 0 t := by
    have hfun : (fun s ↦ oscWave (c n) s • (φ s - ψ s)) =
        fun s ↦ oscWave (c n) s • φ s - oscWave (c n) s • ψ s := funext fun s ↦ smul_sub _ _ _
    rw [hfun]; exact hφ_int.sub hψ_int
  have hsplit : (∫ s in (0 : ℝ)..t, oscWave (c n) s • φ s) =
      (∫ s in (0 : ℝ)..t, oscWave (c n) s • (φ s - ψ s)) +
      (∫ s in (0 : ℝ)..t, oscWave (c n) s • ψ s) := by
    rw [← intervalIntegral.integral_add hsub_int hψ_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [smul_sub]
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private lemma tendstoUniformlyOn_integral_oscWave_smul_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    {g : ℝ → E} (hg : IntegrableOn g (Icc 0 T)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • g s‖ ≤ ε := by
  intro ε hε
  have hg_ind : Integrable ((Icc 0 T).indicator g) volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg
  obtain ⟨φ, _, hφ_le, hφ_cont, hφ_L1⟩ :=
    hg_ind.exists_hasCompactSupport_integral_sub_le (ε := ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := tendstoUniformlyOn_integral_oscWave_smul_continuous hT hc_top
    hφ_cont.continuousOn (ε / 2) (by positivity)
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hg_Ioc : IntegrableOn g (Ioc 0 t) := hg.mono_set hsub
  have hφ_Ioc : IntegrableOn φ (Ioc 0 t) := hφ_L1.integrableOn
  have hm_diff : AEStronglyMeasurable (fun s ↦ oscWave (c n) s • (g s - φ s))
      (volume.restrict (Ioc 0 t)) :=
    (measurable_oscWave _).aestronglyMeasurable.smul
      (hg_Ioc.aestronglyMeasurable.sub hφ_Ioc.aestronglyMeasurable)
  have hdiff_int : IntervalIntegrable (fun s ↦ oscWave (c n) s • (g s - φ s)) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    exact (hg_Ioc.sub hφ_Ioc).norm.mono' hm_diff (Eventually.of_forall fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]; exact le_rfl)
  have hφ_int : IntervalIntegrable (fun s ↦ oscWave (c n) s • φ s) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    exact hφ_Ioc.norm.mono'
      ((measurable_oscWave _).aestronglyMeasurable.smul hφ_Ioc.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul])
  have hsplit : (∫ s in (0 : ℝ)..t, oscWave (c n) s • g s) =
      (∫ s in (0 : ℝ)..t, oscWave (c n) s • (g s - φ s)) +
      (∫ s in (0 : ℝ)..t, oscWave (c n) s • φ s) := by
    rw [← intervalIntegral.integral_add hdiff_int hφ_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [smul_sub]
  have h1 : ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • (g s - φ s)‖ ≤ ε / 2 := by
    have hnorm : ‖∫ s in (0 : ℝ)..t, oscWave (c n) s • (g s - φ s)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖oscWave (c n) s • (g s - φ s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun s ↦ oscWave (c n) s • (g s - φ s)) ht.1
    have heq : (fun s ↦ ‖oscWave (c n) s • (g s - φ s)‖) = fun s ↦ ‖g s - φ s‖ :=
      funext fun s ↦ by rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]
    rw [heq] at hnorm
    have hrhs : ∫ s in (0 : ℝ)..t, ‖g s - φ s‖ = ∫ s in Ioc 0 t, ‖g s - φ s‖ :=
      intervalIntegral.integral_of_le ht.1
    rw [hrhs] at hnorm
    have hcongr : ∫ s in Ioc 0 t, ‖g s - φ s‖ =
        ∫ s in Ioc 0 t, ‖(Icc 0 T).indicator g s - φ s‖ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [Set.indicator_of_mem (hsub hs)]
    have hset : ∫ s in Ioc 0 t, ‖(Icc 0 T).indicator g s - φ s‖ ≤
        ∫ s in Icc 0 T, ‖(Icc 0 T).indicator g s - φ s‖ :=
      MeasureTheory.setIntegral_mono_set (hg_ind.sub hφ_L1).norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
    have htot : ∫ s in Icc 0 T, ‖(Icc 0 T).indicator g s - φ s‖ ≤
        ∫ s, ‖(Icc 0 T).indicator g s - φ s‖ :=
      MeasureTheory.setIntegral_le_integral (hg_ind.sub hφ_L1).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    linarith
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add h1 (hN n hn t ht))).trans_eq (by ring)

/-- **Failure of weak sequential upper semicontinuity of `feasibilityObj`**: for any `CovidParams`
with `0 < p.uMax`, any `FeasibilityWeights`, `T > 0`, and `x₀ ∈ ODE.massSimplex (Fin 7) p.N`,
square-wave controls `uSeq n` taking values in `{0, p.uMax}` converge weakly in `L¹([0, T])` (hence
weakly in `L²([0, T])`) to the constant midpoint control `uBar = p.uMax / 2` and induce uniformly
convergent state trajectories on `[0, T]`, yet `feasibilityObj` converges to a limit `L` strictly
larger than `feasibilityObj ... uBar`. -/
theorem feasibility_not_weak_usc (p : CovidParams) (huMax : 0 < p.uMax)
    (w : FeasibilityWeights) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) :
    let uBar : ℝ → (Fin 9 → ℝ) := fun _ _ ↦ p.uMax / 2
    ∃ (uSeq : ℕ → ℝ → (Fin 9 → ℝ)) (huBar : IsAdmissibleControl p.uMax T uBar)
      (huSeq : ∀ n, IsAdmissibleControl p.uMax T (uSeq n)) (L : ℝ),
      (∀ (k : Fin 9) (φ : ℝ → ℝ), IntegrableOn φ (Icc 0 T) →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, uSeq n t k * φ t) atTop
          (𝓝 (∫ t in (0 : ℝ)..T, uBar t k * φ t))) ∧
      TendstoUniformlyOn (fun n ↦ covidTraj p hT.le x₀ (uSeq n) (huSeq n).1)
        (covidTraj p hT.le x₀ uBar huBar.1) atTop (Icc 0 T) ∧
      Tendsto (fun n ↦ feasibilityObj p w hT.le x₀ (uSeq n) (huSeq n).1) atTop (𝓝 L) ∧
      feasibilityObj p w hT.le x₀ uBar huBar.1 < L := by
  intro uBar
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hc_top : Tendsto c atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let uSeq : ℕ → ℝ → (Fin 9 → ℝ) := fun n t _ ↦ (p.uMax / 2) * (1 + oscWave (c n) t)
  have huBar : IsAdmissibleControl p.uMax T uBar :=
    IsAdmissibleControl.const fun _ ↦ ⟨by linarith, by linarith⟩
  have huSeq : ∀ n, IsAdmissibleControl p.uMax T (uSeq n) := fun n ↦ by
    have hcont : Continuous (fun r : ℝ ↦ (fun _ : Fin 9 ↦ (p.uMax / 2) * (1 + r))) :=
      continuous_pi fun _ ↦ continuous_const.mul (continuous_const.add continuous_id')
    refine ⟨hcont.comp_aestronglyMeasurable (measurable_oscWave (c n)).aestronglyMeasurable,
      Eventually.of_forall fun t _ ↦ ?_⟩
    rcases oscWave_eq_one_or_neg_one (c n) t with h1 | hm1
    · dsimp only [uSeq]; rw [h1]; exact ⟨by linarith, by linarith⟩
    · dsimp only [uSeq]; rw [hm1]; exact ⟨by linarith, by linarith⟩
  have hweak : ∀ (k : Fin 9) (φ : ℝ → ℝ), IntegrableOn φ (Icc 0 T) →
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, uSeq n t k * φ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, uBar t k * φ t)) := fun k φ hφ ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := tendstoUniformlyOn_integral_oscWave_smul_integrableOn hT hc_top hφ
      (ε / p.uMax) (div_pos hε huMax)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hii_seq : IntervalIntegrable (fun t ↦ uSeq n t k * φ t) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      have hm : AEStronglyMeasurable (fun t ↦ uSeq n t k * φ t) (volume.restrict (Icc 0 T)) :=
        (((continuous_apply k).comp_aestronglyMeasurable (huSeq n).1)).mul hφ.aestronglyMeasurable
      refine (hφ.norm.const_mul p.uMax).mono' hm ?_
      filter_upwards [(huSeq n).2] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht k).1, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ht k).2 (norm_nonneg _)
    have hii_bar : IntervalIntegrable (fun t ↦ uBar t k * φ t) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact hφ.const_mul (p.uMax / 2)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hii_seq hii_bar]
    have hcongr : (∫ t in (0 : ℝ)..T, (uSeq n t k * φ t - uBar t k * φ t)) =
        (p.uMax / 2) * ∫ t in (0 : ℝ)..T, oscWave (c n) t • φ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [uSeq, uBar, smul_eq_mul]; ring
    rw [hcongr, abs_mul, abs_of_pos (half_pos huMax), ← Real.norm_eq_abs]
    have hbd := hN n hn T ⟨hT.le, le_rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hbd (half_pos huMax).le
    have hsimp : (p.uMax / 2) * (ε / p.uMax) = ε / 2 := by field_simp [huMax.ne']
    linarith
  set xBar := covidTraj p hT.le x₀ uBar huBar.1
  let xSeq (n : ℕ) := covidTraj p hT.le x₀ (uSeq n) (huSeq n).1
  have htraj_unif : TendstoUniformlyOn xSeq xBar atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let G : ℝ → EuclideanSpace ℝ (Fin 7) :=
      fun s ↦ (p.uMax / 2) • ∑ k : Fin 9, covidControlCol p (xBar s) k
    have hG_cont : ContinuousOn G (Icc 0 T) :=
      (continuousOn_const (c := p.uMax / 2)).smul (continuousOn_finsetSum Finset.univ fun k _ ↦
        (continuous_covidControlCol p k).comp_continuousOn
          (continuousOn_covidTraj p hT.le x₀ uBar huBar.1))
    set Eexp : ℝ := Real.exp ((covidLipBound p : ℝ) * T) + 1
    have hEexp_pos : 0 < Eexp := by dsimp only [Eexp]; positivity
    obtain ⟨N, hN⟩ := tendstoUniformlyOn_integral_oscWave_smul_continuous hT hc_top hG_cont
      (ε / (2 * Eexp)) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    have hgr_ineq : ∀ τ ∈ Icc 0 T,
        ‖xSeq n τ - xBar τ‖ ≤ ε / (2 * Eexp) +
          ∫ s in (0 : ℝ)..τ, (covidLipBound p : ℝ) * ‖xSeq n s - xBar s‖ := fun τ hτ ↦ by
      have heq_n := covidTraj_eq_add_intervalIntegral p hT.le hx₀ (huSeq n) τ hτ
      have heq_b := covidTraj_eq_add_intervalIntegral p hT.le hx₀ huBar τ hτ
      have hii_n := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_covidField_traj p hT.le hx₀ (huSeq n)).mono_set
          (Icc_subset_Icc_right hτ.2))
      have hii_b := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_covidField_traj p hT.le hx₀ huBar).mono_set (Icc_subset_Icc_right hτ.2))
      have hsub_eq : xSeq n τ - xBar τ =
          ∫ s in (0 : ℝ)..τ,
            (covidField p (xSeq n s) (uSeq n s) - covidField p (xBar s) (uBar s)) := by
        dsimp only [xSeq, xBar]
        rw [heq_n, heq_b, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hii_n hii_b]
      let d₂ : ℝ → EuclideanSpace ℝ (Fin 7) := fun s ↦ oscWave (c n) s • G s
      have hd₂_eq : ∀ s, covidField p (xBar s) (uSeq n s) - covidField p (xBar s) (uBar s) =
          d₂ s := fun s ↦ by
        rw [covidField_eq_affine_sum, covidField_eq_affine_sum, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        dsimp only [d₂, G, uSeq, uBar]
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← sub_smul]; congr 1; ring
      have hd₂_ii : IntervalIntegrable d₂ volume 0 τ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
        obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
        have hm : AEStronglyMeasurable d₂ (volume.restrict (Icc 0 τ)) :=
          (measurable_oscWave _).aestronglyMeasurable.smul
            ((hG_cont.mono (Icc_subset_Icc_right hτ.2)).aestronglyMeasurable measurableSet_Icc)
        refine (integrableOn_const (C := max MG 0) (hs := measure_Icc_lt_top.ne)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]
        exact (hMG s ⟨hs.1, hs.2.trans hτ.2⟩).trans (le_max_left _ _)
      let d₁ : ℝ → EuclideanSpace ℝ (Fin 7) :=
        fun s ↦ covidField p (xSeq n s) (uSeq n s) - covidField p (xBar s) (uSeq n s)
      have hd₁_ii : IntervalIntegrable d₁ volume 0 τ := by
        have hsum_d : d₁ = fun s ↦
            (covidField p (xSeq n s) (uSeq n s) - covidField p (xBar s) (uBar s)) - d₂ s :=
          funext fun s ↦ by rw [← hd₂_eq s]; dsimp only [d₁]; abel
        rw [hsum_d]; exact (hii_n.sub hii_b).sub hd₂_ii
      have hsplit : (∫ s in (0 : ℝ)..τ,
            (covidField p (xSeq n s) (uSeq n s) - covidField p (xBar s) (uBar s))) =
          (∫ s in (0 : ℝ)..τ, d₁ s) + ∫ s in (0 : ℝ)..τ, d₂ s := by
        rw [← intervalIntegral.integral_add hd₁_ii hd₂_ii]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [d₁]; rw [← hd₂_eq s]; abel
      have hlip_ii : IntervalIntegrable
          (fun s ↦ (covidLipBound p : ℝ) * ‖xSeq n s - xBar s‖) volume 0 τ :=
        ((((continuousOn_covidTraj p hT.le x₀ (uSeq n) (huSeq n).1).sub
          (continuousOn_covidTraj p hT.le x₀ uBar huBar.1)).mono
          (Icc_subset_Icc_right hτ.2)).norm.const_mul _).intervalIntegrable_of_Icc hτ.1
      have hd₁_le : ‖∫ s in (0 : ℝ)..τ, d₁ s‖ ≤
          ∫ s in (0 : ℝ)..τ, (covidLipBound p : ℝ) * ‖xSeq n s - xBar s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_ hlip_ii
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (huSeq n).2] with s hsu hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hτ.2⟩
        have hl := (lipschitzOnWith_covidField_boxCube (hsu hsT)).dist_le_mul
          (xSeq n s) (covidTraj_mem_boxCube p hT.le hx₀ (huSeq n).1 s hsT)
          (xBar s) (covidTraj_mem_boxCube p hT.le hx₀ huBar.1 s hsT)
        rwa [dist_eq_norm, dist_eq_norm] at hl
      rw [hsub_eq, hsplit]
      exact (norm_add_le _ _).trans (by linarith [hd₁_le, hN n hn τ hτ])
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (((continuousOn_covidTraj p hT.le x₀ (uSeq n) (huSeq n).1).sub
        (continuousOn_covidTraj p hT.le x₀ uBar huBar.1)).norm)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hgr_ineq t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hgr
    have hexp_le : Real.exp ((covidLipBound p : ℝ) * t) ≤ Eexp := by
      have h1 : Real.exp ((covidLipBound p : ℝ) * t) ≤
          Real.exp ((covidLipBound p : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))
      dsimp only [Eexp]; linarith
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖xSeq n t - xBar t‖
      _ ≤ (ε / (2 * Eexp)) * Real.exp ((covidLipBound p : ℝ) * t) := hgr
      _ ≤ (ε / (2 * Eexp)) * Eexp := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε / 2 := by field_simp [hEexp_pos.ne']
      _ < ε := half_lt_self hε
  set Bsum : ℝ := ∑ i : Fin 9, w.b i
  have hBsum_pos : 0 < Bsum := Finset.sum_pos (fun i _ ↦ w.hb i) Finset.univ_nonempty
  set gap : ℝ :=
    ∫ t in (0 : ℝ)..T, (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t)
  have hgap_pos : 0 < gap := by
    have hlow : ∀ t ∈ Icc 0 T,
        (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-(|w.sigma| * T)) ≤
          (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t) := fun t ht ↦ by
      have hexp : Real.exp (-(|w.sigma| * T)) ≤ Real.exp (-w.sigma * t) :=
        Real.exp_le_exp.mpr (by
          have h1 : -|w.sigma| ≤ -w.sigma := neg_le_neg (le_abs_self w.sigma)
          have h2 : -|w.sigma| * T ≤ -|w.sigma| * t := by nlinarith [ht.2, abs_nonneg w.sigma]
          have h3 : -|w.sigma| * t ≤ -w.sigma * t := mul_le_mul_of_nonneg_right h1 ht.1
          linarith)
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hii : IntervalIntegrable
        (fun t ↦ (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t)) volume 0 T :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).intervalIntegrable 0 T
    have hle := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hii hlow
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hpos_lhs : 0 < T * ((1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-(|w.sigma| * T))) := by
      positivity
    dsimp only [gap]; linarith
  set L : ℝ := feasibilityObj p w hT.le x₀ uBar huBar.1 + gap
  refine ⟨uSeq, huBar, huSeq, L, hweak, htraj_unif, ?_, by dsimp only [L]; linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let φ_osc : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t)
  have hφ_osc_cont : Continuous φ_osc :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  set Lam : ℝ := (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) * Real.exp (|w.sigma| * T) * T
  have hLam_pos : 0 < Lam := by
    have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 := by
      linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
    dsimp only [Lam]; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp htraj_unif (ε / (3 * Lam)) (by positivity))
  obtain ⟨N₂, hN₂⟩ := tendstoUniformlyOn_integral_oscWave_smul_continuous hT hc_top
    hφ_osc_cont.continuousOn (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  let stDiff (t : ℝ) : ℝ :=
    (w.lam 0 * (xSeq n t 1 - xBar t 1) + w.lam 1 * (xSeq n t 2 - xBar t 2) +
      w.lam 2 * (xSeq n t 3 - xBar t 3) + w.lam 3 * (xSeq n t 4 - xBar t 4)) *
      Real.exp (-w.sigma * t)
  have hpt : ∀ t, feasibilityLagrangian w t (xSeq n t) (uSeq n t) -
      feasibilityLagrangian w t (xBar t) (uBar t) -
      (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t) =
      stDiff t + oscWave (c n) t • φ_osc t := fun t ↦ by
    rw [feasibilityLagrangian_apply, feasibilityLagrangian_apply]
    have hsum_n : ∑ i : Fin 9, w.b i * (uSeq n t i) ^ 2 =
        Bsum * ((p.uMax / 2) ^ 2 + p.uMax ^ 2 / 4 +
          (p.uMax ^ 2 / 2) * oscWave (c n) t) := by
      dsimp only [uSeq, Bsum]
      rw [← Finset.sum_mul]
      congr 1
      have hsq := oscWave_sq (c n) t
      calc ((p.uMax / 2) * (1 + oscWave (c n) t)) ^ 2
        _ = (p.uMax ^ 2 / 4) * (1 + 2 * oscWave (c n) t + (oscWave (c n) t) ^ 2) := by ring
        _ = (p.uMax ^ 2 / 4) * (1 + 2 * oscWave (c n) t + 1) := by rw [hsq]
        _ = (p.uMax / 2) ^ 2 + p.uMax ^ 2 / 4 + (p.uMax ^ 2 / 2) * oscWave (c n) t := by ring
    have hsum_b : ∑ i : Fin 9, w.b i * (uBar t i) ^ 2 = Bsum * (p.uMax / 2) ^ 2 := by
      dsimp only [uBar, Bsum]; rw [← Finset.sum_mul]
    rw [hsum_n, hsum_b]
    dsimp only [stDiff, φ_osc, smul_eq_mul]; ring
  have hst_cont : ContinuousOn stDiff (Icc 0 T) := by
    have hd := (continuousOn_covidTraj p hT.le x₀ (uSeq n) (huSeq n).1).sub
      (continuousOn_covidTraj p hT.le x₀ uBar huBar.1)
    have hc (i : Fin 7) : ContinuousOn (fun t ↦ xSeq n t i - xBar t i) (Icc 0 T) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hd
    exact (((((continuousOn_const.mul (hc 1)).add (continuousOn_const.mul (hc 2))).add
      (continuousOn_const.mul (hc 3))).add (continuousOn_const.mul (hc 4))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn)
  have hst_ii : IntervalIntegrable stDiff volume 0 T := hst_cont.intervalIntegrable_of_Icc hT.le
  have hosc_ii : IntervalIntegrable (fun t ↦ oscWave (c n) t • φ_osc t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    obtain ⟨Mφ, hMφ⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hφ_osc_cont.continuousOn
    refine (integrableOn_const (C := max Mφ 0) (hs := measure_Icc_lt_top.ne)).mono'
      ((measurable_oscWave _).aestronglyMeasurable.smul hφ_osc_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_oscWave, one_mul]
    exact (hMφ t ht).trans (le_max_left _ _)
  have hgap_ii : IntervalIntegrable
      (fun t ↦ (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t)) volume 0 T :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).intervalIntegrable 0 T
  have hbar_ii : IntervalIntegrable
      (fun t ↦ feasibilityLagrangian w t (xBar t) (uBar t)) volume 0 T := by
    have hcont : ContinuousOn (fun t ↦ feasibilityLagrangian w t (xBar t) (uBar t)) (Icc 0 T) := by
      have hx_c := continuousOn_covidTraj p hT.le x₀ uBar huBar.1
      have hc (i : Fin 7) := (EuclideanSpace.proj i).continuous.comp_continuousOn hx_c
      have hfun : (fun t ↦ feasibilityLagrangian w t (xBar t) (uBar t)) =
          fun t ↦ (w.lam 0 * xBar t 1 + w.lam 1 * xBar t 2 + w.lam 2 * xBar t 3 +
            w.lam 3 * xBar t 4 + (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (p.uMax / 2) ^ 2) *
            Real.exp (-w.sigma * t) := funext fun t ↦ feasibilityLagrangian_apply _ _ _ _
      rw [hfun]
      exact (((((continuousOn_const.mul (hc 1)).add (continuousOn_const.mul (hc 2))).add
        (continuousOn_const.mul (hc 3))).add (continuousOn_const.mul (hc 4))).add
        continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
    exact hcont.intervalIntegrable_of_Icc hT.le
  have hseq_ii : IntervalIntegrable
      (fun t ↦ feasibilityLagrangian w t (xSeq n t) (uSeq n t)) volume 0 T := by
    have hfun : (fun t ↦ feasibilityLagrangian w t (xSeq n t) (uSeq n t)) =
        fun t ↦ ((stDiff t + oscWave (c n) t • φ_osc t) +
          (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t)) +
          feasibilityLagrangian w t (xBar t) (uBar t) :=
      funext fun t ↦ by linarith [hpt t]
    rw [hfun]; exact ((hst_ii.add hosc_ii).add hgap_ii).add hbar_ii
  have hint_eq : feasibilityObj p w hT.le x₀ (uSeq n) (huSeq n).1 - L =
      (∫ t in (0 : ℝ)..T, stDiff t) + ∫ t in (0 : ℝ)..T, oscWave (c n) t • φ_osc t := by
    dsimp only [L, gap]
    rw [feasibilityObj_apply, feasibilityObj_apply]
    have h1 := intervalIntegral.integral_sub (hseq_ii.sub hbar_ii) hgap_ii
    have h2 := intervalIntegral.integral_sub hseq_ii hbar_ii
    have h3 := intervalIntegral.integral_add hst_ii hosc_ii
    have h4 : (∫ t in (0 : ℝ)..T,
          (feasibilityLagrangian w t (xSeq n t) (uSeq n t) -
            feasibilityLagrangian w t (xBar t) (uBar t) -
            (1 / 8 : ℝ) * Bsum * p.uMax ^ 2 * Real.exp (-w.sigma * t))) =
        ∫ t in (0 : ℝ)..T, (stDiff t + oscWave (c n) t • φ_osc t) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt t
    dsimp only [xSeq, xBar] at h1 h2 h4 ⊢
    linarith
  have hst_int_le : |∫ t in (0 : ℝ)..T, stDiff t| ≤ ε / 3 := by
    have hbd_st : ∀ t ∈ Ioc 0 T, ‖stDiff t‖ ≤
        (ε / (3 * Lam)) * ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) *
          Real.exp (|w.sigma| * T)) := fun t ht ↦ by
      have htIcc := Ioc_subset_Icc_self ht
      have hdist : ‖xSeq n t - xBar t‖ ≤ ε / (3 * Lam) := by
        have hd := (hN₁ n hn₁ t htIcc).le
        rwa [dist_eq_norm, norm_sub_rev] at hd
      have hcoord (j : Fin 7) : |xSeq n t j - xBar t j| ≤ ε / (3 * Lam) := by
        have hj : |xSeq n t j - xBar t j| ≤ ‖xSeq n t - xBar t‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (xSeq n t - xBar t) j
        exact hj.trans hdist
      have hexp : Real.exp (-w.sigma * t) ≤ Real.exp (|w.sigma| * T) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs w.sigma) htIcc.1).trans
          (mul_le_mul_of_nonneg_left htIcc.2 (abs_nonneg w.sigma)))
      have hk (k : Fin 4) (j : Fin 7) :
          |w.lam k * (xSeq n t j - xBar t j)| ≤ w.lam k * (ε / (3 * Lam)) := by
        rw [abs_mul, abs_of_nonneg (w.hlam k)]
        exact mul_le_mul_of_nonneg_left (hcoord j) (w.hlam k)
      have hsum_lam : |w.lam 0 * (xSeq n t 1 - xBar t 1) + w.lam 1 * (xSeq n t 2 - xBar t 2) +
          w.lam 2 * (xSeq n t 3 - xBar t 3) + w.lam 3 * (xSeq n t 4 - xBar t 4)| ≤
          (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) * (ε / (3 * Lam)) := by
        have htri := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (hk 0 1) (hk 1 2))) (hk 2 3))) (hk 3 4)))
        have hpos_eps : 0 ≤ ε / (3 * Lam) := by positivity
        linarith
      rw [Real.norm_eq_abs]; dsimp only [stDiff]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1 := by
        linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
      have hpos_eps : 0 ≤ ε / (3 * Lam) := by positivity
      exact (mul_le_mul hsum_lam hexp (Real.exp_nonneg _) (mul_nonneg hlam_nn hpos_eps)).trans_eq
        (by ring)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hT.le
      (Eventually.of_forall hbd_st) intervalIntegrable_const
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
    have hprod : T * ((ε / (3 * Lam)) * ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) *
        Real.exp (|w.sigma| * T))) = ε / 3 := by
      have hLam_eq : (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) *
          Real.exp (|w.sigma| * T) * T = Lam := rfl
      calc T * ((ε / (3 * Lam)) * ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) *
            Real.exp (|w.sigma| * T)))
        _ = (ε / (3 * Lam)) * (((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 + 1) *
            Real.exp (|w.sigma| * T)) * T) := by ring
        _ = (ε / (3 * Lam)) * Lam := by rw [hLam_eq]
        _ = ε / 3 := by field_simp [hLam_pos.ne']
    linarith
  have hosc_le : |∫ t in (0 : ℝ)..T, oscWave (c n) t • φ_osc t| ≤ ε / 3 := by
    simpa [Real.norm_eq_abs] using hN₂ n hn₂ T ⟨hT.le, le_rfl⟩
  rw [Real.dist_eq, hint_eq]
  have habs := abs_add_le (∫ t in (0 : ℝ)..T, stDiff t)
    (∫ t in (0 : ℝ)..T, oscWave (c n) t • φ_osc t)
  linarith

end WeakUSCCounterexample

/-! ### 3. Counterexample to the `max {ω₁*, u_max}` clipping formula -/

section ClippingCounterexample

/-- Strictly positive epidemiological parameter instance (`N = 1`, `uMax = 1 / 4`, all `ζ = 1`,
all `τ = 1 / 100`) used to refute the feasibility clipping formula. -/
noncomputable def feasCounterParams : CovidParams :=
  ⟨1, by norm_num, 1, by norm_num, 1, by norm_num, 1, by norm_num,
    1 / 100, by norm_num, 1 / 100, by norm_num, 1 / 100, by norm_num,
    1 / 100, by norm_num, 1 / 100, by norm_num, 1 / 100, by norm_num,
    1 / 100, by norm_num, 1 / 100, by norm_num, 1 / 100, by norm_num,
    1 / 4, by norm_num, by norm_num⟩

/-- Strictly positive initial state `(1/2, 1/10, 1/5, 1/20, 1/20, 1/20, 1/20)` on the unit mass
simplex for `feasCounterParams`. -/
noncomputable def feasCounterInitialState : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![1 / 2, 1 / 10, 1 / 5, 1 / 20, 1 / 20, 1 / 20, 1 / 20]

lemma feasCounterInitialState_mem_massSimplex :
    feasCounterInitialState ∈ ODE.massSimplex (Fin 7) feasCounterParams.N := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [feasCounterInitialState], ?_⟩
  rw [Fin.sum_univ_seven]
  change (1 / 2 : ℝ) + 1 / 10 + 1 / 5 + 1 / 20 + 1 / 20 + 1 / 20 + 1 / 20 = 1
  norm_num

/-- Strictly positive feasibility weights (`λ = (10⁷, 1, 1, 1)`, `b = (1, 10⁸, ..., 10⁸)`,
`σ = 1 / 10`) used to refute the feasibility clipping formula. -/
noncomputable def feasCounterWeights : FeasibilityWeights where
  lam := ![10 ^ 7, 1, 1, 1]
  hlam i := by fin_cases i <;> norm_num
  b := ![1, 10 ^ 8, 10 ^ 8, 10 ^ 8, 10 ^ 8, 10 ^ 8, 10 ^ 8, 10 ^ 8, 10 ^ 8]
  hb i := by fin_cases i <;> norm_num
  sigma := 1 / 10

/-- Positive time horizon `T = 10⁻⁵` for the clipping counterexample. -/
noncomputable def feasCounterHorizon : ℝ := 1 / 100000

lemma feasCounterHorizon_pos : 0 < feasCounterHorizon := by
  change (0 : ℝ) < 1 / 100000; norm_num

private lemma feasCounter_field_bound :
    covidDriftBound feasCounterParams * feasCounterParams.N +
      covidControlOpBound feasCounterParams * feasCounterParams.uMax ≤ 100 := by
  change 3 * ((1 + 1 + 1) + (1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 +
    1 / 100 + 1 / 100 + 1 / 100)) * 1 +
    (27 * ((1 + 1 + 1) + (1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 +
      1 / 100 + 1 / 100 + 1 / 100)) * 1) * (1 / 4) ≤ 100
  norm_num

private lemma feasCounter_exp_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) feasCounterHorizon) :
    (99 / 100 : ℝ) ≤ Real.exp (-(feasCounterWeights.sigma) * t) ∧
      Real.exp (-(feasCounterWeights.sigma) * t) ≤ 1 := by
  have hσ : feasCounterWeights.sigma = 1 / 10 := rfl
  have hT : feasCounterHorizon = 1 / 100000 := rfl
  rw [hσ]; rw [hT] at ht
  refine ⟨?_, Real.exp_le_one_iff.mpr (by linarith [ht.1])⟩
  have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ) * t)
  linarith [ht.2]

private lemma feasCounter_norm_x_sub_le {u : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl feasCounterParams.uMax feasCounterHorizon u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) feasCounterHorizon) :
    ‖covidTraj feasCounterParams feasCounterHorizon_pos.le feasCounterInitialState u hu.1 t -
        feasCounterInitialState‖ ≤ 1 / 1000 := by
  set p := feasCounterParams; set T := feasCounterHorizon; set x₀ := feasCounterInitialState
  have hT := feasCounterHorizon_pos.le
  have hx₀ := feasCounterInitialState_mem_massSimplex
  rw [covidTraj_eq_add_intervalIntegral p hT hx₀ hu t ht, add_sub_cancel_left]
  have hF_bd : covidDriftBound p * p.N + covidControlOpBound p * p.uMax ≤ 100 :=
    feasCounter_field_bound
  have hnorm : ‖∫ s in (0 : ℝ)..t,
      covidField p (covidTraj p hT feasCounterInitialState u hu.1 s) (u s)‖ ≤
      ∫ _ in (0 : ℝ)..t, (100 : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ intervalIntegrable_const
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := norm_covidField_le_linear (covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT) (u s)
    have h2 := norm_le_of_mem_controlBox p.huMax0 (hsu hsT)
    have h3 := mul_le_mul_of_nonneg_left h2 (covidControlOpBound_nonneg p)
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
  have hT_eq : T = 1 / 100000 := rfl
  have htle : t ≤ 1 / 100000 := hT_eq ▸ ht.2
  linarith

private lemma feasCounter_norm_alpha_le {u : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl feasCounterParams.uMax feasCounterHorizon u) :
    ∀ t ∈ Icc (0 : ℝ) feasCounterHorizon,
      ‖feasibilityAdjointTraj feasCounterParams feasCounterWeights feasCounterHorizon_pos.le
        feasCounterInitialState_mem_massSimplex hu t‖ ≤ 101 := by
  set p := feasCounterParams; set w := feasCounterWeights; set T := feasCounterHorizon
  set hT := feasCounterHorizon_pos.le; set hx₀ := feasCounterInitialState_mem_massSimplex
  set α := feasibilityAdjointTraj p w hT hx₀ hu
  have hα_cont := continuousOn_feasibilityAdjointTraj p w hT hx₀ hu
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, hT⟩ hα_cont.norm
  set M : ℝ := ‖α t₀‖
  have hjac : covidJacBound p ≤ 37 := by
    change 12 * (1 + 1 + 1) + 3 * (1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 +
      1 / 100 + 1 / 100 + 1 / 100) ≤ 37
    norm_num
  have hg_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖feasibilityStateGrad w s‖ ≤ 10 ^ 7 + 3 := fun s hs ↦ by
    have hexp := (feasCounter_exp_bounds hs).2
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_seven]
    simp only [feasibilityStateGrad_apply_0, feasibilityStateGrad_apply_1,
      feasibilityStateGrad_apply_2, feasibilityStateGrad_apply_3, feasibilityStateGrad_apply_4,
      feasibilityStateGrad_apply_5, feasibilityStateGrad_apply_6, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero]
    have hlam0 : w.lam 0 = 10 ^ 7 := rfl
    have hlam1 : w.lam 1 = 1 := rfl
    have hlam2 : w.lam 2 = 1 := rfl
    have hlam3 : w.lam 3 = 1 := rfl
    rw [hlam0, hlam1, hlam2, hlam3]
    have he2 : (Real.exp (-w.sigma * s)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-w.sigma * s)]
    nlinarith
  have hM_le : M ≤ T * (37 * M + (10 ^ 7 + 3)) := by
    have heq := feasibilityAdjointTraj_eq_integral p w hT hx₀ hu t₀ ht₀
    have hnorm : ‖α t₀‖ ≤ ∫ _ in t₀..T, (37 * M + (10 ^ 7 + 3)) := by
      change ‖feasibilityAdjointTraj p w hT hx₀ hu t₀‖ ≤ _
      rw [heq]
      refine intervalIntegral.norm_integral_le_of_norm_le ht₀.2 ?_ intervalIntegrable_const
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hs
      have hsT : s ∈ Icc 0 T := ⟨ht₀.1.trans hs.1.le, hs.2⟩
      have hadj_op : ‖(covidStateJacobian p (covidTraj p hT feasCounterInitialState u hu.1 s)
          (u s)).adjoint‖ ≤ 37 := by
        rw [LinearIsometryEquiv.norm_map]
        exact (opNorm_covidStateJacobian_le_on_boxCube
          (covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT) (hsu hsT)).trans hjac
      have hαs : ‖α s‖ ≤ M := hmax hsT
      have h1 := ((covidStateJacobian p (covidTraj p hT feasCounterInitialState u hu.1 s)
        (u s)).adjoint.le_opNorm (α s)).trans (mul_le_mul hadj_op hαs (norm_nonneg _) (by norm_num))
      exact (norm_add_le _ _).trans (add_le_add h1 (hg_bd s hsT))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hnorm
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hTt : (T - t₀) * (37 * M + (10 ^ 7 + 3)) ≤ T * (37 * M + (10 ^ 7 + 3)) :=
      mul_le_mul_of_nonneg_right (by linarith [ht₀.1]) (by linarith)
    exact hnorm.trans hTt
  have hM101 : M ≤ 101 := by
    have hT_eq : T = 1 / 100000 := rfl
    rw [hT_eq] at hM_le; linarith
  exact fun t ht ↦ (hmax ht).trans hM101

private lemma feasCounter_deriv_lower_bound
    {α₀ α₁ α₂ x₀' F e da0 da1 dx0 dF : ℝ}
    (hα0 : |α₀| ≤ 101) (hα1 : |α₁| ≤ 101) (hα2 : |α₂| ≤ 101)
    (hx0 : (49 / 100 : ℝ) ≤ x₀' ∧ x₀' ≤ 51 / 100)
    (hF : (29 / 100 : ℝ) ≤ F ∧ F ≤ 31 / 100)
    (he : (99 / 100 : ℝ) ≤ e ∧ e ≤ 1)
    (hda0 : |da0| ≤ 200) (hda1 : da1 ≤ -(98 * 10 ^ 5 : ℝ))
    (hdx0 : |dx0| ≤ 100) (hdF : |dF| ≤ 300) :
    let _ := hα2
    (10 ^ 6 : ℝ) ≤ ((da0 - da1) * x₀' + (α₀ - α₁) * dx0) * F + (α₀ - α₁) * x₀' * dF +
      (1 / 8 : ℝ) * (e * -(1 / 10 : ℝ)) := by
  intro _
  have hα0' := abs_le.mp hα0
  have hα1' := abs_le.mp hα1
  have hda_diff : (97 * 10 ^ 5 : ℝ) ≤ da0 - da1 := by linarith [(abs_le.mp hda0).1]
  have hprod_lo : (14 / 100 : ℝ) ≤ x₀' * F := by
    exact (mul_le_mul hx0.1 hF.1 (by norm_num) (by linarith [hx0.1])).trans' (by norm_num)
  have hmain : (13 * 10 ^ 5 : ℝ) ≤ (da0 - da1) * x₀' * F := by
    rw [mul_assoc]
    exact (mul_le_mul hda_diff hprod_lo (by norm_num) (by linarith)).trans' (by norm_num)
  have h1 : |α₀ - α₁| ≤ 202 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2F : |F| ≤ 31 / 100 := abs_le.mpr ⟨by linarith [hF.1], hF.2⟩
  have h2x : |x₀'| ≤ 51 / 100 := abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
  have herr1 : |(α₀ - α₁) * dx0 * F| ≤ 10 ^ 4 := by
    rw [abs_mul, abs_mul]
    have h12 := mul_le_mul h1 hdx0 (abs_nonneg _) (by norm_num)
    exact (mul_le_mul h12 h2F (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have herr2 : |(α₀ - α₁) * x₀' * dF| ≤ 4 * 10 ^ 4 := by
    rw [abs_mul, abs_mul]
    have h12 := mul_le_mul h1 h2x (abs_nonneg _) (by norm_num)
    exact (mul_le_mul h12 hdF (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have herr1_lo := (abs_le.mp herr1).1
  have herr2_lo := (abs_le.mp herr2).1
  have hsplit : ((da0 - da1) * x₀' + (α₀ - α₁) * dx0) * F =
      (da0 - da1) * x₀' * F + (α₀ - α₁) * dx0 * F := by ring
  rw [hsplit]
  linarith [he.2]

/-- **Counterexample to the paper's `max {ω₁*, u_max}` clipping formula**: on the strictly positive
parameter instance `feasCounterParams`, strictly positive initial state `feasCounterInitialState`,
strictly positive weights `feasCounterWeights`, and horizon `feasCounterHorizon = 10⁻⁵`:
1. `feasibilityObj` attains its global maximum at an admissible bang-bang control `uStar`,
2. on a nonempty initial interval `[0, t₀] ⊆ [0, T]` (`0 < t₀ < T`), the switching ratio satisfies
   `u_max < ω₁*(t)` (so `if ω₁*(t) < u_max then u_max else ω₁*(t)` strictly exceeds `u_max`,
   violating `[0, u_max]` admissibility), and
3. `uStar` does NOT satisfy the claimed almost-everywhere formula
   `u₁*(t) = if ω₁*(t) < u_max then u_max else ω₁*(t)` on `[0, T]`. -/
theorem characTheoContr3_counterexample :
    let p := feasCounterParams
    let w := feasCounterWeights
    let x₀ := feasCounterInitialState
    let T := feasCounterHorizon
    let hT := feasCounterHorizon_pos.le
    let hx₀ := feasCounterInitialState_mem_massSimplex
    0 < p.N ∧ 0 < p.uMax ∧ (∀ i : Fin 7, 0 < x₀ i) ∧ (∀ i : Fin 4, 0 < w.lam i) ∧
      (∀ i : Fin 9, 0 < w.b i) ∧ 0 < w.sigma ∧ 0 < T ∧
      ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl p.uMax T uStar),
        (∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
          feasibilityObj p w hT x₀ u hu.1 ≤ feasibilityObj p w hT x₀ uStar huStar.1) ∧
        (∃ t₀ ∈ Ioo (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) t₀,
          p.uMax < feasibilityOmega p w (covidTraj p hT x₀ uStar huStar.1 t)
            (feasibilityAdjointTraj p w hT hx₀ huStar t) 0) ∧
        ¬ (∀ᵐ t ∂volume.restrict (Icc 0 T),
          let ω₀ := feasibilityOmega p w (covidTraj p hT x₀ uStar huStar.1 t)
            (feasibilityAdjointTraj p w hT hx₀ huStar t) 0
          uStar t 0 = if ω₀ < p.uMax then p.uMax else ω₀) := by
  intro p w x₀ T hT hx₀
  have hpos_data : 0 < p.N ∧ 0 < p.uMax ∧ (∀ i : Fin 7, 0 < x₀ i) ∧ (∀ i : Fin 4, 0 < w.lam i) ∧
      (∀ i : Fin 9, 0 < w.b i) ∧ 0 < w.sigma ∧ 0 < T :=
    ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1 / 4; norm_num,
      fun i ↦ by fin_cases i <;> simp [x₀, feasCounterInitialState],
      fun i ↦ by fin_cases i <;> simp [w, feasCounterWeights],
      fun i ↦ w.hb i, by change (0 : ℝ) < 1 / 10; norm_num, feasCounterHorizon_pos⟩
  obtain ⟨uRel, huRel, hmaxRel⟩ := exists_optimal_feasibilityRelaxedControl p w hT x₀
  set xStar := covidTraj p hT x₀ uRel huRel.1
  set αStar := feasibilityAdjointTraj p w hT hx₀ huRel
  have hsw := charac_feasibilityRelaxedControl p w hT hx₀ huRel hmaxRel
  have hα_bd := feasCounter_norm_alpha_le huRel
  have hα_coord (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 7) : |αStar t i| ≤ 101 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (αStar t) i).trans (hα_bd t ht)
  have hx_coord (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 7) : |xStar t i - x₀ i| ≤ 1 / 1000 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (xStar t - x₀) i).trans
      (feasCounter_norm_x_sub_le huRel ht)
  have hx0_bounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      (49 / 100 : ℝ) ≤ xStar t 0 ∧ xStar t 0 ≤ 51 / 100 := by
    have h := abs_le.mp (hx_coord t ht 0)
    have hx0 : x₀ 0 = 1 / 2 := rfl
    rw [hx0] at h
    constructor <;> linarith
  have hF_bounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      (29 / 100 : ℝ) ≤ covidForce p (xStar t) ∧ covidForce p (xStar t) ≤ 31 / 100 := by
    have h2 := abs_le.mp (hx_coord t ht 2)
    have h3 := abs_le.mp (hx_coord t ht 3)
    have h4 := abs_le.mp (hx_coord t ht 4)
    have hx2 : x₀ 2 = 1 / 5 := rfl; have hx3 : x₀ 3 = 1 / 20 := rfl; have hx4 : x₀ 4 = 1 / 20 := rfl
    rw [covidForce_apply]
    change (29 / 100 : ℝ) ≤ 1 * xStar t 2 + 1 * xStar t 3 + 1 * xStar t 4 ∧
      1 * xStar t 2 + 1 * xStar t 3 + 1 * xStar t 4 ≤ 31 / 100
    rw [hx2] at h2; rw [hx3] at h3; rw [hx4] at h4
    constructor <;> linarith
  have hcol_norm_le (t : ℝ) (ht : t ∈ Icc 0 T) (k : Fin 9) :
      ‖covidControlCol p (xStar t) k‖ ≤ 10 := by
    have h1 := norm_covidControlCol_le_on_boxCube (covidTraj_mem_boxCube p hT hx₀ huRel.1 t ht) k
    have h2 : 3 * (covidZetaSum p + covidTauSum p) * p.N ≤ 10 := by
      change 3 * ((1 + 1 + 1) + (1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 100 +
        1 / 100 + 1 / 100 + 1 / 100)) * 1 ≤ 10
      norm_num
    linarith
  have huk_full : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9, k ≠ 0 → uRel t k = p.uMax := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsw] with t ht hswt k hk
    refine (hswt k).1 ?_
    have hinner : |⟪αStar t, covidControlCol p (xStar t) k⟫| ≤ 1010 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hα_bd t ht) (hcol_norm_le t ht k) (norm_nonneg _) (by norm_num)).trans
          (by norm_num))
    have hbk : w.b k = 10 ^ 8 := by fin_cases k <;> simp_all [w, feasCounterWeights]
    have huM : p.uMax = 1 / 4 := rfl
    have hexp : (99 / 100 : ℝ) ≤ Real.exp (-w.sigma * t) := (feasCounter_exp_bounds ht).1
    have hinner_lo : -1010 ≤ ⟪αStar t, covidControlCol p (xStar t) k⟫ := (abs_le.mp hinner).1
    have hterm_lo : (10 ^ 7 : ℝ) ≤ (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t) := by
      rw [hbk, huM]; linarith
    change 0 < ⟪αStar t, covidControlCol p (xStar t) k⟫ +
      (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t)
    linarith
  let g : ℝ → ℝ := fun t ↦
    ⟪αStar t, covidControlCol p (xStar t) 0⟫ + (1 / 8 : ℝ) * Real.exp (-w.sigma * t)
  have hg_eq (t : ℝ) :
      g t = (αStar t 0 - αStar t 1) * xStar t 0 * covidForce p (xStar t) +
        (1 / 8 : ℝ) * Real.exp (-w.sigma * t) := by
    dsimp only [g]; rw [inner_covidControlCol_0]
    have hN : p.N = 1 := rfl
    rw [hN]; ring
  have hα_ac : AbsolutelyContinuousOnInterval αStar 0 T := by
    dsimp only [αStar]; rw [feasibilityAdjointTraj_def]
    exact (isCaratheodoryLipschitzOn_covidAdjoint p hT hx₀ huRel
      (integrableOn_feasibilityStateGrad w T)).absolutelyContinuousOnInterval_backwardSol 0
  have hx_ac : AbsolutelyContinuousOnInterval xStar 0 T :=
    absolutelyContinuousOnInterval_covidTraj p hT x₀ uRel huRel.1
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := by
    let Φ : (EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7)) × ℝ → ℝ := fun q ↦
      ((q.1.1 0 - q.1.1 1) * q.1.2 0 * covidForce p q.1.2) +
        (1 / 8 : ℝ) * Real.exp (-w.sigma * q.2)
    have hΦ_cd : ContDiff ℝ 1 Φ := by
      let pα (i : Fin 7) :
          (EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7)) × ℝ →L[ℝ] ℝ :=
        (EuclideanSpace.proj i).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
      let px (i : Fin 7) :
          (EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7)) × ℝ →L[ℝ] ℝ :=
        (EuclideanSpace.proj i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
      let pt : (EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7)) × ℝ →L[ℝ] ℝ :=
        ContinuousLinearMap.snd ℝ _ _
      have hfun : Φ = fun q ↦
          ((pα 0 q - pα 1 q) * px 0 q *
            (p.zetaIaS * px 2 q + p.zetaIsS * px 3 q + p.zetaHS * px 4 q)) +
            (1 / 8 : ℝ) * Real.exp (-w.sigma * pt q) := by
        ext q; simp [Φ, covidForce_apply, pα, px, pt]
      rw [hfun]
      exact ((((pα 0).contDiff.sub (pα 1).contDiff).mul (px 0).contDiff).mul
        (((contDiff_const.mul (px 2).contDiff).add (contDiff_const.mul (px 3).contDiff)).add
          (contDiff_const.mul (px 4).contDiff))).add
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul pt.contDiff)))
    have hγ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ((αStar t, xStar t), t)) 0 T :=
      (hα_ac.prodMk hx_ac).prodMk (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
    have hcomp := hγ_ac.comp_of_contDiffAt (φ := Φ) fun _ _ ↦ hΦ_cd.contDiffAt
    exact hcomp.congr (fun t _ ↦ by rw [hg_eq t]; rfl)
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have h := hg_ac.continuousOn'; rwa [uIcc_of_le hT] at h
  have hg_deriv_pos : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∃ g' : ℝ, HasDerivAt g g' t ∧ (10 ^ 6 : ℝ) ≤ g' := by
    have hdα01 : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ αStar s 0)
          ((αStar t 0 - αStar t 1) / p.N *
            (1 - uRel t 0 + uRel t 1 - uRel t 2 - uRel t 3 - uRel t 4) *
            covidForce p (xStar t)) t ∧
        HasDerivAt (fun s ↦ αStar s 1)
          ((αStar t 1 - αStar t 2) * (1 - uRel t 5) * p.tauEIa -
            w.lam 0 * Real.exp (-w.sigma * t)) t := by
      filter_upwards [ae_hasDerivAt_feasibilityAdjointTraj_coords p w hT hx₀ huRel] with t ht
      exact ⟨ht.1, ht.2.1⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, huRel.2, hdα01,
      ae_hasDerivAt_covidTraj p hT hx₀ huRel] with t ht htu ⟨hα0_d, hα1_d⟩ hxt
    have hx_d (i : Fin 7) : HasDerivAt (fun s ↦ xStar s i) (covidField p (xStar t) (uRel t) i) t :=
      by simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hxt
    have hF_d : HasDerivAt (fun s ↦ covidForce p (xStar s))
        (p.zetaIaS * covidField p (xStar t) (uRel t) 2 +
          p.zetaIsS * covidField p (xStar t) (uRel t) 3 +
          p.zetaHS * covidField p (xStar t) (uRel t) 4) t := by
      have hfun : (fun s ↦ covidForce p (xStar s)) =
          fun s ↦ p.zetaIaS * xStar s 2 + p.zetaIsS * xStar s 3 + p.zetaHS * xStar s 4 :=
        funext fun s ↦ covidForce_apply p (xStar s)
      rw [hfun]
      exact (((hx_d 2).const_mul p.zetaIaS).add ((hx_d 3).const_mul p.zetaIsS)).add
        ((hx_d 4).const_mul p.zetaHS)
    have hexp_d : HasDerivAt (fun s ↦ (1 / 8 : ℝ) * Real.exp (-w.sigma * s))
        ((1 / 8 : ℝ) * (Real.exp (-w.sigma * t) * (-w.sigma))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -w.sigma * s) (-w.sigma) t := by
        simpa using (hasDerivAt_id' t).const_mul (-w.sigma)
      exact (h1.exp).const_mul (1 / 8 : ℝ)
    set da0 := (αStar t 0 - αStar t 1) / p.N *
      (1 - uRel t 0 + uRel t 1 - uRel t 2 - uRel t 3 - uRel t 4) * covidForce p (xStar t)
    set da1 := (αStar t 1 - αStar t 2) * (1 - uRel t 5) * p.tauEIa -
      w.lam 0 * Real.exp (-w.sigma * t)
    set dF := p.zetaIaS * covidField p (xStar t) (uRel t) 2 +
      p.zetaIsS * covidField p (xStar t) (uRel t) 3 +
      p.zetaHS * covidField p (xStar t) (uRel t) 4
    set dx0 := covidField p (xStar t) (uRel t) 0
    have hprod_d : HasDerivAt
        (fun s ↦ (αStar s 0 - αStar s 1) * xStar s 0 * covidForce p (xStar s) +
          (1 / 8 : ℝ) * Real.exp (-w.sigma * s))
        (((da0 - da1) * xStar t 0 + (αStar t 0 - αStar t 1) * dx0) * covidForce p (xStar t) +
          (αStar t 0 - αStar t 1) * xStar t 0 * dF +
          (1 / 8 : ℝ) * (Real.exp (-w.sigma * t) * (-w.sigma))) t :=
      (((hα0_d.sub hα1_d).mul (hx_d 0)).mul hF_d).add hexp_d
    have hgd : HasDerivAt g
        (((da0 - da1) * xStar t 0 + (αStar t 0 - αStar t 1) * dx0) * covidForce p (xStar t) +
          (αStar t 0 - αStar t 1) * xStar t 0 * dF +
          (1 / 8 : ℝ) * (Real.exp (-w.sigma * t) * (-w.sigma))) t := by
      rwa [funext hg_eq]
    refine ⟨_, hgd, ?_⟩
    have hα0 := abs_le.mp (hα_coord t ht 0)
    have hα1 := abs_le.mp (hα_coord t ht 1)
    have hα2 := abs_le.mp (hα_coord t ht 2)
    have hcoeff_bd : |1 - uRel t 0 + uRel t 1 - uRel t 2 - uRel t 3 - uRel t 4| ≤ 2 := by
      have huM : p.uMax = 1 / 4 := rfl
      rw [abs_le]; constructor <;>
        linarith [(htu 0).1, (htu 0).2, (htu 1).1, (htu 1).2, (htu 2).1, (htu 2).2,
          (htu 3).1, (htu 3).2, (htu 4).1, (htu 4).2, huM]
    have hda0_abs : |da0| ≤ 200 := by
      have hN : p.N = 1 := rfl
      dsimp only [da0]; rw [hN, div_one, abs_mul, abs_mul]
      have h1 : |αStar t 0 - αStar t 1| ≤ 202 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |covidForce p (xStar t)| ≤ 31 / 100 :=
        abs_le.mpr ⟨by linarith [(hF_bounds t ht).1], (hF_bounds t ht).2⟩
      have h3 := mul_le_mul h1 hcoeff_bd (abs_nonneg _) (by norm_num)
      exact (mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hda1_le : da1 ≤ -(98 * 10 ^ 5 : ℝ) := by
      have htau : p.tauEIa = 1 / 100 := rfl
      have hlam0 : w.lam 0 = 10 ^ 7 := rfl
      have hu5 : 0 ≤ 1 - uRel t 5 ∧ 1 - uRel t 5 ≤ 1 := by
        have huM : p.uMax = 1 / 4 := rfl
        exact ⟨by linarith [(htu 5).2, huM], by linarith [(htu 5).1]⟩
      have hterm : |(αStar t 1 - αStar t 2) * (1 - uRel t 5) * p.tauEIa| ≤ 3 := by
        rw [htau, abs_mul, abs_mul, abs_of_nonneg hu5.1,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
        have h1 : |αStar t 1 - αStar t 2| ≤ 202 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h1u := mul_le_mul h1 hu5.2 hu5.1 (by norm_num)
        exact (mul_le_mul_of_nonneg_right h1u (by norm_num)).trans (by norm_num)
      have hterm_le := (abs_le.mp hterm).2
      have hexp_lo := (feasCounter_exp_bounds ht).1
      dsimp only [da1]; rw [hlam0]; linarith
    have hfield_le : ‖covidField p (xStar t) (uRel t)‖ ≤ 100 := by
      have h1 := norm_covidField_le_linear (covidTraj_mem_boxCube p hT hx₀ huRel.1 t ht) (uRel t)
      have h2 := norm_le_of_mem_controlBox p.huMax0 htu
      have h3 := mul_le_mul_of_nonneg_left h2 (covidControlOpBound_nonneg p)
      have h4 : covidDriftBound p * p.N + covidControlOpBound p * p.uMax ≤ 100 :=
        feasCounter_field_bound
      linarith
    have hf_coord (i : Fin 7) : |covidField p (xStar t) (uRel t) i| ≤ 100 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (covidField p (xStar t) (uRel t)) i).trans hfield_le
    have hdF_abs : |dF| ≤ 300 := by
      have hz1 : p.zetaIaS = 1 := rfl; have hz2 : p.zetaIsS = 1 := rfl
      have hz3 : p.zetaHS = 1 := rfl
      dsimp only [dF]; rw [hz1, hz2, hz3, one_mul, one_mul, one_mul]
      exact ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hf_coord 2) (hf_coord 3))) (hf_coord 4))).trans
        (by norm_num)
    have hσ_eq : w.sigma = 1 / 10 := rfl
    rw [hσ_eq]
    exact feasCounter_deriv_lower_bound (hα_coord t ht 0) (hα_coord t ht 1) (hα_coord t ht 2)
      (hx0_bounds t ht) (hF_bounds t ht) (feasCounter_exp_bounds ht)
      hda0_abs hda1_le (hf_coord 0) hdF_abs
  have hg_sub_ge : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
      (10 ^ 6 : ℝ) * (t₂ - t₁) ≤ g t₂ - g t₁ := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have hsub : uIcc t₁ t₂ ⊆ uIcc 0 T := by
      rw [uIcc_of_le h12, uIcc_of_le hT]; exact Icc_subset_Icc ht₁.1 ht₂.2
    have hac := hg_ac.mono hsub
    have hderiv_ae : ∀ᵐ t, t ∈ uIoc t₁ t₂ → HasDerivAt g (deriv g t) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_deriv_pos] with t ht ht12
      rw [uIoc_of_le h12] at ht12
      obtain ⟨g', hgd, _⟩ := ht ⟨ht₁.1.trans ht12.1.le, ht12.2.trans ht₂.2⟩
      rwa [hgd.deriv]
    have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hderiv_ae
    have hii := hac.intervalIntegrable_of_ae_hasDerivAt hderiv_ae
    have hmono : ∫ _ in t₁..t₂, (10 ^ 6 : ℝ) ≤ ∫ t in t₁..t₂, deriv g t := by
      refine intervalIntegral.integral_mono_ae_restrict h12 intervalIntegrable_const hii ?_
      change ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), (10 ^ 6 : ℝ) ≤ deriv g t
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_deriv_pos] with t ht ht12
      obtain ⟨g', hgd, hge⟩ := ht ⟨ht₁.1.trans ht12.1, ht12.2.trans ht₂.2⟩
      rwa [hgd.deriv]
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hg_0_neg : g 0 < -(8 : ℝ) := by
    have hle := hg_sub_ge 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
    have hαT : αStar T = 0 := feasibilityAdjointTraj_terminal p w hT hx₀ huRel
    have hgT_le : g T ≤ 1 / 8 := by
      rw [hg_eq T, hαT]; simp only [PiLp.zero_apply, sub_zero, zero_mul, zero_add]
      have hexp := (feasCounter_exp_bounds ⟨hT, le_rfl⟩).2
      linarith
    have h10 : (10 : ℝ) ≤ g T - g 0 := by
      have hT_val : (10 ^ 6 : ℝ) * (T - 0) = 10 := by
        change (10 ^ 6 : ℝ) * (1 / 100000 - 0) = 10; norm_num
      linarith
    linarith
  have hg_strict : StrictMonoOn g (Icc 0 T) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have h := hg_sub_ge t₁ ht₁ t₂ ht₂ h12.le; linarith
  have hzero_subsing : {t ∈ Icc 0 T | g t = 0}.Subsingleton := fun t₁ h₁ t₂ h₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact absurd (hg_strict h₁.1 h₂.1 hlt) (by rw [h₁.2, h₂.2]; exact lt_irrefl 0)
    · exact heq
    · exact absurd (hg_strict h₂.1 h₁.1 hgt) (by rw [h₁.2, h₂.2]; exact lt_irrefl 0)
  have hzero_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnull : volume {t ∈ Icc 0 T | g t = 0} = 0 := hzero_subsing.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    push Not at ht; exact ht
  have hbb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9, uRel t k = 0 ∨ uRel t k = p.uMax := by
    filter_upwards [hsw, huk_full, hzero_ae] with t hswt hfull hne k
    by_cases hk : k = 0
    · subst hk
      have hsw0 : ⟪αStar t, covidControlCol p (xStar t) 0⟫ +
          (1 / 2 : ℝ) * w.b 0 * p.uMax * Real.exp (-w.sigma * t) = g t := by
        have hb0 : w.b 0 = 1 := rfl; have huM : p.uMax = 1 / 4 := rfl
        dsimp only [g]; rw [hb0, huM]; ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ((hswt 0).2 (hsw0.trans_lt hlt))
      · exact Or.inr ((hswt 0).1 (hsw0 ▸ hgt))
    · exact Or.inr (hfull k hk)
  have hmaxObj := isMax_feasibilityObj_of_bangBang_relaxed p w hT x₀ huRel hmaxRel hbb
  have hg_cont0 : ContinuousWithinAt g (Icc 0 T) 0 := hg_cont 0 ⟨le_rfl, hT⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp hg_cont0 1 one_pos
  set t₀ : ℝ := min (δ / 2) (T / 2)
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) T :=
    ⟨lt_min (half_pos hδ_pos) (half_pos feasCounterHorizon_pos),
      (min_le_right _ _).trans_lt (half_lt_self feasCounterHorizon_pos)⟩
  have hg_neg_on : ∀ t ∈ Icc (0 : ℝ) t₀, g t < -(1 : ℝ) := fun t ht ↦ by
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans ht₀_mem.2.le⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hd := hδ_lt htT hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hω_gt : ∀ t ∈ Icc (0 : ℝ) t₀,
      p.uMax < feasibilityOmega p w (xStar t) (αStar t) 0 := fun t ht ↦ by
    have hgt := hg_neg_on t ht
    have hb0 : w.b 0 = 1 := rfl
    have huM : p.uMax = 1 / 4 := rfl
    have hexp := (feasCounter_exp_bounds ⟨ht.1, ht.2.trans ht₀_mem.2.le⟩).1
    rw [feasibilityOmega_apply, hb0, div_one, huM]
    dsimp only [g] at hgt
    linarith
  refine ⟨hpos_data.1, hpos_data.2.1, hpos_data.2.2.1, hpos_data.2.2.2.1, hpos_data.2.2.2.2.1,
    hpos_data.2.2.2.2.2.1, hpos_data.2.2.2.2.2.2,
    uRel, huRel, hmaxObj, ⟨t₀, ht₀_mem, hω_gt⟩, ?_⟩
  intro hpaper
  have hsub_ae : ∀ᵐ t ∂volume.restrict (Icc 0 t₀),
      uRel t 0 = 0 ∧ p.uMax < feasibilityOmega p w (xStar t) (αStar t) 0 ∧
      uRel t 0 = if feasibilityOmega p w (xStar t) (αStar t) 0 < p.uMax then p.uMax
        else feasibilityOmega p w (xStar t) (αStar t) 0 := by
    have hsub_set : Icc (0 : ℝ) t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀_mem.2.le
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub_set hsw,
      ae_restrict_of_ae_restrict_of_subset hsub_set hpaper] with t ht hswt hpt
    have hsw0 : ⟪αStar t, covidControlCol p (xStar t) 0⟫ +
        (1 / 2 : ℝ) * w.b 0 * p.uMax * Real.exp (-w.sigma * t) < 0 := by
      have hb0 : w.b 0 = 1 := rfl; have huM : p.uMax = 1 / 4 := rfl
      have hgt := hg_neg_on t ht
      dsimp only [g] at hgt; rw [hb0, huM]; linarith
    exact ⟨(hswt 0).2 hsw0, hω_gt t ht, hpt⟩
  have hfalse_ae : ∀ᵐ t : ℝ, t ∉ Icc (0 : ℝ) t₀ := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hsub_ae] with t ⟨hu0, hω, heq⟩
    have hite : (if feasibilityOmega p w (xStar t) (αStar t) 0 < p.uMax then p.uMax
        else feasibilityOmega p w (xStar t) (αStar t) 0) =
        feasibilityOmega p w (xStar t) (αStar t) 0 :=
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hω.le)
    rw [hite] at heq
    have huM : (0 : ℝ) < p.uMax := hpos_data.2.1
    linarith
  have hvol_zero : volume (Icc (0 : ℝ) t₀) = 0 := by
    have h := ae_iff.mp hfalse_ae
    rwa [show {t : ℝ | ¬ t ∉ Icc (0 : ℝ) t₀} = Icc 0 t₀ from Set.ext fun _ ↦ Classical.not_not]
      at h
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hvol_zero
  linarith [ht₀_mem.1]

end ClippingCounterexample
end Papers.arxiv_2505_18209
end
