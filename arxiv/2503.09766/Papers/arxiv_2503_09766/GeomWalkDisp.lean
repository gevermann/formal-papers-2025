/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.Defs
public import Papers.arxiv_2503_09766.EulerBetaLimits
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Geometric Lifetime Laws and Single-Particle Walk Displacement Tails

This module proves the geometric lifetime tail and memoryless identities, nearest-neighbor
trajectory properties of the simple symmetric random walk on `ℤ`, and Lemma 2.4
(`\label{lem:dist_d}`, citing Lebensztayn–Machado–Popov 2005, Lemma 2.1) for the rightward,
leftward, and maximal displacements of single particles with geometric lifetimes
(`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Series and geometric lifetime laws**:
  - `ennreal_tsum_zero_add`, `geomLifetimeMeasure_eq_map`,
    `isProbabilityMeasure_geomLifetimeMeasure`, `geomLifetimeMeasure_one`,
    `geomLifetimeMeasure_Ici_natCast`, `geomLifetimeMeasure_singleton_natCast`,
    `geomLifetimeMeasure_zero_singleton`, `geomLifetimeMeasure_top_singleton`,
    `geomLifetimeMeasure_memoryless`, `geomLifetimeMeasure_Ici_le_of_le`.
- **Simple symmetric random walk trajectories and displacement sets**:
  - `walkLaw_map_add`, `walkLaw_map_neg`, `IsNearestNeighborWalk`, `isNearestNeighborWalk_iff`,
    `measurableSet_isNearestNeighborWalk`, `ae_isNearestNeighborWalk`, `hasLaw_walkLaw_ae_nn`,
    `frogRightDisp_congr_of_start_at`, `rightDispTailSet`, `rightDispTailSet_def`,
    `measurableSet_rightDispTailSet`, `mem_rightDispTailSet_iff`, `maxDisp_le_lifetime_of_nn`.
- **Single-particle displacement tails (Lemma 2.4)**:
  - `singleWalk_rightDisp_tail`, `singleWalk_leftDisp_tail`,
    `singleWalk_maxDisp_tail_le_two_mul`, `singleWalk_maxDisp_tail_le_pow`,
    `lintegral_geomLifetimeMeasure_rightDisp`.

## Source correspondence

- Geometric lifetime specification (`beta-ressubmissao_SPA-02Out.tex`, lines 135–139):
  `geomLifetimeMeasure_Ici_natCast`, `geomLifetimeMeasure_zero_singleton`,
  `geomLifetimeMeasure_top_singleton`, `geomLifetimeMeasure_memoryless`.
- Lemma 2.4 (`\label{lem:dist_d}`, lines 370–372):
  `singleWalk_rightDisp_tail`, `singleWalk_leftDisp_tail`, `singleWalk_maxDisp_tail_le_two_mul`,
  `singleWalk_maxDisp_tail_le_pow`, `lintegral_geomLifetimeMeasure_rightDisp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Series helper and geometric lifetime tail and memoryless property -/

/-- Splits a `ℕ`-indexed `ℝ≥0∞`-series into its `0`-th term and shifted tail. -/
theorem ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' m : ℕ, f (m + 1) := by
  let e : Unit ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun _ ↦ 0) (· + 1)
      invFun := fun | 0 => Sum.inl () | n + 1 => Sum.inr n
      left_inv := fun | Sum.inl () => rfl | Sum.inr _ => rfl
      right_inv := fun | 0 => rfl | _ + 1 => rfl }
  rw [← e.tsum_eq f, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    tsum_fintype]
  simp [e]

private noncomputable def failureParam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : unitInterval :=
  ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩

private lemma failureParam_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    failureParam hp0 hp1 ≠ 0 := by
  intro h
  have hval : (failureParam hp0 hp1 : ℝ) = 0 := congrArg Subtype.val h
  simp only [failureParam] at hval
  change (1 - p : ℝ) = 0 at hval
  linarith

/-- For `p ∈ (0, 1)`, `geomLifetimeMeasure p` is the pushforward along `Nat.cast` of the
geometric distribution with failure parameter `1 - p`. -/
theorem geomLifetimeMeasure_eq_map {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomLifetimeMeasure p =
      (ProbabilityTheory.geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩).map Nat.cast := by
  rw [geomLifetimeMeasure_def]; split_ifs with h1 h2
  · rfl
  · exact absurd ⟨hp0, hp1⟩ h1
  · exact absurd ⟨hp0, hp1⟩ h1

/-- `geomLifetimeMeasure p` is a probability measure on `ℕ∞` for every `p : ℝ`. -/
instance isProbabilityMeasure_geomLifetimeMeasure (p : ℝ) :
    IsProbabilityMeasure (geomLifetimeMeasure p) := by
  rw [geomLifetimeMeasure_def]; split_ifs with h1 h2
  · exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · infer_instance
  · infer_instance

/-- At `p = 1`, `geomLifetimeMeasure 1` is the Dirac mass at `⊤`. -/
@[simp]
theorem geomLifetimeMeasure_one : geomLifetimeMeasure 1 = Measure.dirac ⊤ := by
  rw [geomLifetimeMeasure_def]; split_ifs with h1 h2
  · linarith [h1.1, h1.2]
  · rfl
  · exact absurd rfl h2

/-- For `p ∈ (0, 1)` and `k : ℕ`, `geomLifetimeMeasure p {l | k ≤ l} = ENNReal.ofReal (p ^ k)`. -/
theorem geomLifetimeMeasure_Ici_natCast {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    geomLifetimeMeasure p {l : ℕ∞ | (k : ℕ∞) ≤ l} = ENNReal.ofReal (p ^ k) := by
  rw [geomLifetimeMeasure_eq_map hp0 hp1,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show (Nat.cast : ℕ → ℕ∞) ⁻¹' {l : ℕ∞ | (k : ℕ∞) ≤ l} = {n : ℕ | k ≤ n} by ext n; simp]
  have hreal := TauCeti.Probability.geometricMeasure_real_Ici (failureParam_ne_zero hp0 hp1) k
  have hbase : 1 - (failureParam hp0 hp1 : ℝ) = p := by simp only [failureParam]; ring
  rw [hbase] at hreal; rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((ProbabilityTheory.geometricMeasure (failureParam hp0 hp1)).real _) = _
  rw [hreal]

/-- For `p ∈ (0, 1)` and `k : ℕ`,
`geomLifetimeMeasure p {↑k} = ENNReal.ofReal ((1 - p) * p ^ k)`. -/
theorem geomLifetimeMeasure_singleton_natCast {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    geomLifetimeMeasure p {(k : ℕ∞)} = ENNReal.ofReal ((1 - p) * p ^ k) := by
  rw [geomLifetimeMeasure_eq_map hp0 hp1,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    show (Nat.cast : ℕ → ℕ∞) ⁻¹' {(k : ℕ∞)} = {k} by ext n; simp]
  change ProbabilityTheory.geometricMeasure (failureParam hp0 hp1) {k} = _
  rw [ProbabilityTheory.geometricMeasure_singleton (failureParam_ne_zero hp0 hp1) k]
  congr 1; simp only [failureParam]; ring

/-- For `p ∈ (0, 1)`, `geomLifetimeMeasure p {0} = ENNReal.ofReal (1 - p)`. -/
theorem geomLifetimeMeasure_zero_singleton {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomLifetimeMeasure p {0} = ENNReal.ofReal (1 - p) := by
  simpa using geomLifetimeMeasure_singleton_natCast hp0 hp1 0

/-- For `p ∈ (0, 1)`, `geomLifetimeMeasure p {⊤} = 0`. -/
theorem geomLifetimeMeasure_top_singleton {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomLifetimeMeasure p {⊤} = 0 := by
  rw [geomLifetimeMeasure_eq_map hp0 hp1,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    show (Nat.cast : ℕ → ℕ∞) ⁻¹' {⊤} = ∅ by ext n; simp, measure_empty]

/-- Memoryless property of `geomLifetimeMeasure p` for `p ∈ (0, 1)`:
`P(L ≥ m + k) = p ^ m * P(L ≥ k)`. -/
theorem geomLifetimeMeasure_memoryless {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m k : ℕ) :
    geomLifetimeMeasure p {l : ℕ∞ | ((m + k : ℕ) : ℕ∞) ≤ l} =
      ENNReal.ofReal (p ^ m) * geomLifetimeMeasure p {l : ℕ∞ | (k : ℕ∞) ≤ l} := by
  rw [geomLifetimeMeasure_Ici_natCast hp0 hp1 (m + k), geomLifetimeMeasure_Ici_natCast hp0 hp1 k,
    pow_add, ENNReal.ofReal_mul (pow_nonneg hp0.le m)]

/-- Monotonicity upper bound on tail probabilities of `geomLifetimeMeasure p` when
`0 ≤ p ≤ a < 1`. -/
theorem geomLifetimeMeasure_Ici_le_of_le {p a : ℝ} (hp0 : 0 ≤ p) (hpa : p ≤ a) (ha1 : a < 1)
    (k : ℕ) :
    geomLifetimeMeasure p {l : ℕ∞ | (k : ℕ∞) ≤ l} ≤ ENNReal.ofReal (a ^ k) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · rw [geomLifetimeMeasure_def]; split_ifs with h1 h2
    · linarith [h1.1]
    · norm_num at h2
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [show ¬ ((k : ℕ∞) ≤ (0 : ℕ∞)) by simp [hk0]]
  · rw [geomLifetimeMeasure_Ici_natCast hp_pos (hpa.trans_lt ha1) k]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp_pos.le hpa k)

/-! ### Simple symmetric random walk displacement tails (Lemma 2.4) -/

private noncomputable abbrev walkKernel : Kernel ℤ ℤ :=
  TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable abbrev walkLaw (z : ℤ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac z) walkKernel

private lemma walkKernel_apply_add_one (x : ℤ) : walkKernel x {x + 1} = ENNReal.ofReal (1 / 2) :=
  TauCeti.Probability.integerWalk_apply_add_one _ x

private lemma walkKernel_apply_sub_one (x : ℤ) : walkKernel x {x - 1} = ENNReal.ofReal (1 / 2) := by
  rw [walkKernel, TauCeti.Probability.integerWalk_apply_sub_one]; norm_num

private lemma walkKernel_apply_ne {x y : ℤ} (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) :
    walkKernel x {y} = 0 := by
  have hunion : walkKernel x ({x + 1} ∪ {x - 1}) = 1 := by
    rw [measure_union (Set.disjoint_singleton.mpr (by omega)) MeasurableSet.of_discrete,
      walkKernel_apply_add_one, walkKernel_apply_sub_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact measure_mono_null (fun z hz ↦ by rw [Set.mem_singleton_iff] at hz; subst hz; simp [h1, h2])
    ((prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr hunion)

private lemma walkKernel_map_add (x c : ℤ) :
    (walkKernel x).map (fun y ↦ y + c) = walkKernel (x + c) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show (fun z : ℤ ↦ z + c) ⁻¹' {y} = {y - c} by ext z; simp; omega]
  rcases eq_or_ne y (x + c + 1) with rfl | h1
  · rw [show x + c + 1 - c = x + 1 by ring, walkKernel_apply_add_one, walkKernel_apply_add_one]
  · rcases eq_or_ne y (x + c - 1) with rfl | h2
    · rw [show x + c - 1 - c = x - 1 by ring, walkKernel_apply_sub_one, walkKernel_apply_sub_one]
    · rw [walkKernel_apply_ne (by omega) (by omega), walkKernel_apply_ne h1 h2]

private lemma walkKernel_map_neg (x : ℤ) :
    (walkKernel x).map (fun y ↦ -y) = walkKernel (-x) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show (fun z : ℤ ↦ -z) ⁻¹' {y} = {-y} by ext z; simp]
  rcases eq_or_ne y (-x + 1) with rfl | h1
  · rw [show -(-x + 1) = x - 1 by ring, walkKernel_apply_sub_one, walkKernel_apply_add_one]
  · rcases eq_or_ne y (-x - 1) with rfl | h2
    · rw [show -(-x - 1) = x + 1 by ring, walkKernel_apply_add_one, walkKernel_apply_sub_one]
    · rw [walkKernel_apply_ne (by omega) (by omega), walkKernel_apply_ne h1 h2]

/-- Translation invariance of the simple symmetric random walk law on `ℕ → ℤ`. -/
theorem walkLaw_map_add (z c : ℤ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)).map
      (fun w n ↦ w n + c) =
    TauCeti.Probability.markovChainLaw (Measure.dirac (z + c))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [Measure.markovChainLaw_map_comp _ _ walkKernel Measurable.of_discrete
    (fun x ↦ walkKernel_map_add x c), Measure.map_dirac]

/-- Reflection invariance of the simple symmetric random walk law on `ℕ → ℤ`. -/
theorem walkLaw_map_neg (z : ℤ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)).map
      (fun w n ↦ -w n) =
    TauCeti.Probability.markovChainLaw (Measure.dirac (-z))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [Measure.markovChainLaw_map_comp _ _ walkKernel Measurable.of_discrete
    (fun x ↦ walkKernel_map_neg x), Measure.map_dirac]

/-- A trajectory `w : ℕ → ℤ` is a nearest-neighbor walk starting at `0` if `w 0 = 0` and
every step changes position by `+1` or `-1`. -/
def IsNearestNeighborWalk (w : ℕ → ℤ) : Prop :=
  w 0 = 0 ∧ ∀ j : ℕ, w (j + 1) = w j + 1 ∨ w (j + 1) = w j - 1

/-- Characterization of `IsNearestNeighborWalk` via initial value `0` and unit steps. -/
theorem isNearestNeighborWalk_iff (w : ℕ → ℤ) :
    IsNearestNeighborWalk w ↔
      w 0 = 0 ∧ ∀ j : ℕ, w (j + 1) = w j + 1 ∨ w (j + 1) = w j - 1 :=
  Iff.rfl

/-- The set of nearest-neighbor walk trajectories starting at `0` is measurable in `ℕ → ℤ`. -/
theorem measurableSet_isNearestNeighborWalk :
    MeasurableSet {w : ℕ → ℤ | IsNearestNeighborWalk w} := by
  rw [show {w : ℕ → ℤ | IsNearestNeighborWalk w} = {w | w 0 = 0} ∩
      ⋂ j : ℕ, (fun w : ℕ → ℤ ↦ (w j, w (j + 1))) ⁻¹'
        {q : ℤ × ℤ | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1} by ext w; simp [IsNearestNeighborWalk]]
  exact (measurable_pi_apply 0 (measurableSet_singleton 0)).inter (MeasurableSet.iInter fun j ↦
    ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1))) MeasurableSet.of_discrete)

/-- Almost every trajectory under the simple symmetric random walk law starting at `0` is a
nearest-neighbor walk. -/
theorem ae_isNearestNeighborWalk :
    ∀ᵐ w ∂TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩),
      IsNearestNeighborWalk w := by
  change ∀ᵐ w ∂walkLaw 0, IsNearestNeighborWalk w
  simp only [IsNearestNeighborWalk, eventually_and, ae_all_iff]
  refine ⟨TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel 0, fun j ↦ ?_⟩
  have hpair := ProbabilityTheory.HasLaw.pair_succ_markovChainLaw
    (Measure.dirac (0 : ℤ)) walkKernel (X := fun n (w : ℕ → ℤ) ↦ w n)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ j
  have hzero : walkLaw 0 ((fun w : ℕ → ℤ ↦ (w j, w (j + 1))) ⁻¹'
      {q : ℤ × ℤ | q.2 ≠ q.1 + 1 ∧ q.2 ≠ q.1 - 1}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, hpair.map_eq,
      Measure.compProd_apply MeasurableSet.of_discrete]
    have hzero_fn : ∀ x : ℤ, walkKernel x (Prod.mk x ⁻¹'
        {q : ℤ × ℤ | q.2 ≠ q.1 + 1 ∧ q.2 ≠ q.1 - 1}) = 0 := by
      intro x
      rw [← Set.biUnion_of_singleton (Prod.mk x ⁻¹' {q : ℤ × ℤ | q.2 ≠ q.1 + 1 ∧ q.2 ≠ q.1 - 1}),
        measure_biUnion_null_iff (Set.to_countable _)]
      intro y hy; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
      exact walkKernel_apply_ne hy.1 hy.2
    simp_rw [hzero_fn, lintegral_zero]
  rw [ae_iff]; convert hzero using 2; ext w; simp [not_or]

private def walkRightEvent (k n : ℕ) : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | ∃ t ≤ k, (n : ℤ) ≤ w t - w 0}

private def firstHitOne (τ : ℕ) : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | (∀ s < τ, w s ≠ 1) ∧ w τ = 1}

private lemma measurableSet_walkRightEvent (k n : ℕ) : MeasurableSet (walkRightEvent k n) := by
  rw [show walkRightEvent k n = ⋃ t ∈ Finset.Iic k, {w : ℕ → ℤ | (n : ℤ) ≤ w t - w 0} by
    ext w; simp [walkRightEvent]]
  exact Finset.measurableSet_biUnion _ fun t _ ↦
    measurableSet_le measurable_const ((measurable_pi_apply t).sub (measurable_pi_apply 0))

private lemma measurableSet_firstHitOne (τ : ℕ) : MeasurableSet (firstHitOne τ) := by
  rw [show firstHitOne τ =
      (⋂ s ∈ Finset.range τ, {w : ℕ → ℤ | w s ≠ 1}) ∩ {w : ℕ → ℤ | w τ = 1} by
    ext w; simp [firstHitOne]]
  exact (Finset.measurableSet_biInter _ fun s _ ↦
    (measurable_pi_apply s (measurableSet_singleton 1)).compl).inter
    (measurable_pi_apply τ (measurableSet_singleton 1))

private lemma walkRightEvent_zero_right (k : ℕ) : walkRightEvent k 0 = Set.univ := by
  ext w; simp only [walkRightEvent, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨0, Nat.zero_le k, by simp⟩

private lemma walkRightEvent_succ_iff_of_nn {w : ℕ → ℤ} (hw : IsNearestNeighborWalk w) (k n : ℕ) :
    w ∈ walkRightEvent k (n + 1) ↔
      ∃ τ ≤ k, w ∈ firstHitOne τ ∧
        (TauCeti.Probability.shift ℤ)^[τ] w ∈ walkRightEvent (k - τ) n := by
  classical
  constructor
  · rintro ⟨t, htk, ht⟩; rw [hw.1, sub_zero] at ht
    have ht1 : ∃ s : ℕ, (1 : ℤ) ≤ w s := ⟨t, by omega⟩; let τ := Nat.find ht1
    have hτ_le_t : τ ≤ t := Nat.find_min' ht1 (by omega)
    have hτ_ge1 : (1 : ℤ) ≤ w τ := Nat.find_spec ht1
    have hτ_ne0 : τ ≠ 0 := fun h0 ↦ by rw [h0, hw.1] at hτ_ge1; omega
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hτ_ne0
    have hm_lt1 : w m < 1 := not_le.mp (Nat.find_min ht1 (by omega))
    have hstep : w τ = w m + 1 ∨ w τ = w m - 1 := by simpa [hm_eq] using hw.2 m
    have hwτ : w τ = 1 := by omega
    refine ⟨τ, hτ_le_t.trans htk, ⟨fun s hs ↦ ?_, hwτ⟩, t - τ, by omega, ?_⟩
    · have := not_le.mp (Nat.find_min ht1 hs); omega
    · simp only [TauCeti.Probability.shift_iterate_apply, zero_add, hwτ]
      rw [Nat.sub_add_cancel hτ_le_t]; omega
  · rintro ⟨τ, hτk, ⟨_, hwτ⟩, r, hrk, hr⟩
    simp only [TauCeti.Probability.shift_iterate_apply, zero_add, hwτ] at hr
    refine ⟨τ + r, by omega, ?_⟩; rw [Nat.add_comm r τ] at hr; rw [hw.1, sub_zero]; omega

private lemma walkLaw_prefix_inter_shift (τ : ℕ) (A : Set (Fin (τ + 1) → ℤ)) (c : ℤ)
    (hlast : ∀ u ∈ A, u (Fin.last τ) = c) (k n : ℕ) :
    walkLaw 0 (((fun (w : ℕ → ℤ) (i : Fin (τ + 1)) ↦ w i.1) ⁻¹' A) ∩
        (TauCeti.Probability.shift ℤ)^[τ] ⁻¹' walkRightEvent k n) =
      walkLaw 0 ((fun (w : ℕ → ℤ) (i : Fin (τ + 1)) ↦ w i.1) ⁻¹' A) *
        walkLaw 0 (walkRightEvent k n) := by
  let E := (fun (w : ℕ → ℤ) (i : Fin (τ + 1)) ↦ w i.1) ⁻¹' A
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hE : MeasurableSet E := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hA
  rw [Set.inter_comm, ← Measure.restrict_apply' hE,
    ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate τ)
      (measurableSet_walkRightEvent k n),
    walkLaw, Measure.markovChainLaw_restrict_map_shift_iterate _ _ τ hA]
  have hinit :
      ((TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) walkKernel).restrict E).map
        (fun w : ℕ → ℤ ↦ w τ) = walkLaw 0 E • Measure.dirac c := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply τ) (measurableSet_singleton y),
      Measure.restrict_apply' hE, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hy : y = c
    · subst hy; rw [show (fun w : ℕ → ℤ ↦ w τ) ⁻¹' {y} ∩ E = E by
        ext w; exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hlast _ hw, hw⟩⟩]; simp [walkLaw]
    · rw [show (fun w : ℕ → ℤ ↦ w τ) ⁻¹' {y} ∩ E = ∅ by
        ext w; exact ⟨fun ⟨hwy, hw⟩ ↦ hy (hwy.symm.trans (hlast _ hw)), False.elim⟩]; simp [hy]
  rw [hinit, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_walkRightEvent k n) (Kernel.aemeasurable _),
    lintegral_smul_measure, lintegral_dirac, Kernel.markovChainKernel_apply, smul_eq_mul]
  change walkLaw 0 E * walkLaw c (walkRightEvent k n) = _
  simp only [walkLaw]
  conv_lhs => rw [show c = 0 + c from (zero_add c).symm, ← walkLaw_map_add 0 c]
  rw [Measure.map_apply (by fun_prop) (measurableSet_walkRightEvent k n),
    show ((fun (w : ℕ → ℤ) (m : ℕ) ↦ w m + c) ⁻¹' walkRightEvent k n) = walkRightEvent k n by
      ext w; simp [walkRightEvent]]

private lemma walkLaw_firstHitOne_inter_shift (τ k n : ℕ) :
    walkLaw 0 (firstHitOne τ ∩ (TauCeti.Probability.shift ℤ)^[τ] ⁻¹' walkRightEvent k n) =
      walkLaw 0 (firstHitOne τ) * walkLaw 0 (walkRightEvent k n) := by
  let A : Set (Fin (τ + 1) → ℤ) :=
    {u | (∀ s : Fin τ, u s.castSucc ≠ 1) ∧ u (Fin.last τ) = 1}
  have hpre : (fun (w : ℕ → ℤ) (i : Fin (τ + 1)) ↦ w i.1) ⁻¹' A = firstHitOne τ := by
    ext w; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, firstHitOne, Fin.val_castSucc,
      Fin.val_last, and_congr_left_iff]
    exact fun _ ↦ ⟨fun h s hs ↦ h ⟨s, hs⟩, fun h s ↦ h s.1 s.2⟩
  rw [← hpre]; exact walkLaw_prefix_inter_shift τ A 1 (fun _ hu ↦ hu.2) k n

private lemma walkLaw_walkRightEvent_succ (k n : ℕ) :
    walkLaw 0 (walkRightEvent k (n + 1)) =
      ∑ τ ∈ Finset.range (k + 1),
        walkLaw 0 (firstHitOne τ) * walkLaw 0 (walkRightEvent (k - τ) n) := by
  have hae : walkRightEvent k (n + 1) =ᵐ[walkLaw 0]
      ⋃ τ ∈ Finset.range (k + 1),
        (firstHitOne τ ∩ (TauCeti.Probability.shift ℤ)^[τ] ⁻¹' walkRightEvent (k - τ) n) := by
    filter_upwards [ae_isNearestNeighborWalk] with w hw
    simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop,
      Set.mem_inter_iff, Set.mem_preimage]
    exact walkRightEvent_succ_iff_of_nn hw k n
  rw [measure_congr hae, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun τ _ ↦ walkLaw_firstHitOne_inter_shift τ (k - τ) n
  · intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hwj.1.1 i hlt hwi.1.2
    · exact hij rfl
    · exact hwi.1.1 j hgt hwj.1.2
  · intro τ _; exact (measurableSet_firstHitOne τ).inter
      ((measurableSet_walkRightEvent (k - τ) n).preimage
        (TauCeti.Probability.measurable_shift_iterate τ))

private lemma walkLaw_walkRightEvent_zero_one : walkLaw 0 (walkRightEvent 0 1) = 0 := by
  rw [measure_congr (s := walkRightEvent 0 1) (t := ∅)
    (ae_isNearestNeighborWalk.mono fun w _ ↦ by simp [walkRightEvent]), measure_empty]

private lemma walkLaw_walkRightEvent_succ_one (m : ℕ) :
    walkLaw 0 (walkRightEvent (m + 1) 1) =
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) * walkLaw 0 (walkRightEvent m 2) := by
  have h1 : walkLaw 0 {w : ℕ → ℤ | w 1 = 1} = ENNReal.ofReal (1 / 2) := by
    rw [walkLaw, Measure.markovChainLaw_setOf_apply_eq_comp _ _ 1 1, pow_one,
      Measure.dirac_bind (Kernel.measurable _)]; exact walkKernel_apply_add_one 0
  have hm1 : walkLaw 0 {w : ℕ → ℤ | w 1 = -1} = ENNReal.ofReal (1 / 2) := by
    rw [walkLaw, Measure.markovChainLaw_setOf_apply_eq_comp _ _ 1 (-1), pow_one,
      Measure.dirac_bind (Kernel.measurable _)]; exact walkKernel_apply_sub_one 0
  have hae : walkRightEvent (m + 1) 1 =ᵐ[walkLaw 0]
      {w : ℕ → ℤ | w 1 = 1} ∪
        ({w : ℕ → ℤ | w 1 = -1} ∩ (TauCeti.Probability.shift ℤ)^[1] ⁻¹' walkRightEvent m 2) := by
    filter_upwards [ae_isNearestNeighborWalk] with w hw
    simp only [walkRightEvent, Nat.cast_one, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff, Set.mem_preimage, TauCeti.Probability.shift_iterate_apply, Nat.zero_add]
    have hstep0 := hw.2 0; rw [hw.1, zero_add, zero_sub] at hstep0
    constructor
    · rintro ⟨t, htm, ht⟩; rw [hw.1, sub_zero] at ht
      rcases hstep0 with hw1 | hwm1
      · exact Or.inl hw1
      · refine Or.inr ⟨hwm1, t - 1, by omega, ?_⟩
        have ht0 : t ≠ 0 := fun h0 ↦ by subst h0; rw [hw.1] at ht; omega
        rw [show t - 1 + 1 = t by omega, hwm1]; omega
    · rintro (hw1 | ⟨hwm1, r, hrm, hr⟩)
      · exact ⟨1, Nat.le_add_left 1 m, by rw [hw.1, hw1]; norm_num⟩
      · refine ⟨r + 1, by omega, ?_⟩; rw [hw.1]; omega
  have hdisj : Disjoint {w : ℕ → ℤ | w 1 = 1}
      ({w : ℕ → ℤ | w 1 = -1} ∩ (TauCeti.Probability.shift ℤ)^[1] ⁻¹' walkRightEvent m 2) := by
    rw [Set.disjoint_left]; intro w hw1 ⟨hwm1, _⟩
    change w 1 = 1 at hw1; change w 1 = -1 at hwm1; omega
  rw [measure_congr hae, measure_union hdisj
    ((measurable_pi_apply 1 (measurableSet_singleton (-1))).inter
      ((measurableSet_walkRightEvent m 2).preimage
        (TauCeti.Probability.measurable_shift_iterate 1))), h1]
  congr 1
  exact (walkLaw_prefix_inter_shift 1 {u : Fin 2 → ℤ | u 1 = -1} (-1) (fun _ hu ↦ hu) m 2).trans
    (congrArg (· * walkLaw 0 (walkRightEvent m 2)) hm1)

private lemma enat_le_iff (a b : ℕ∞) :
    a ≤ b ↔ ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b := by
  cases a with
  | top => cases b with
      | top => simp
      | coe b =>
          simp only [top_le_iff, ENat.natCast_ne_top, le_top, ENat.natCast_le_natCast,
            forall_true_left, false_iff, not_forall, not_le]
          exact ⟨b + 1, Nat.lt_succ_self b⟩
  | coe a => cases b with
      | top => simp
      | coe b =>
          simp only [ENat.natCast_le_natCast]
          exact ⟨fun h k hk ↦ hk.trans h, fun h ↦ h a le_rfl⟩

/-- Congruence of `frogRightDisp` at `(z, i)` when the lifetime and walk at `(z, i)` agree and
start at `z`. -/
theorem frogRightDisp_congr_of_start_at {L₁ L₂ : ℤ → ℕ → ℕ∞} {S₁ S₂ : ℤ → ℕ → ℕ → ℤ}
    {z : ℤ} {i : ℕ} (hS0 : S₁ z i 0 = z) (hL : L₁ z i = L₂ z i) (hS : S₁ z i = S₂ z i) :
    frogRightDisp L₁ S₁ z i = frogRightDisp L₂ S₂ z i := by
  have hle : ∀ (La Lb : ℤ → ℕ → ℕ∞) (Sa Sb : ℤ → ℕ → ℕ → ℤ),
      Sa z i 0 = z → Sb z i 0 = z → La z i = Lb z i → Sa z i = Sb z i →
      frogRightDisp La Sa z i ≤ frogRightDisp Lb Sb z i := by
    intro La Lb Sa Sb h0a h0b hLab hSab
    rw [enat_le_iff]; intro k hk; rw [le_frogRightDisp_iff h0b k]
    obtain ⟨t, htl, htk⟩ := (le_frogRightDisp_iff h0a k).mp hk; exact ⟨t, hLab ▸ htl, hSab ▸ htk⟩
  have hS0' : S₂ z i 0 = z := by rw [← hS, hS0]
  exact le_antisymm (hle L₁ L₂ S₁ S₂ hS0 hS0' hL hS) (hle L₂ L₁ S₂ S₁ hS0' hS0 hL.symm hS.symm)

/-- Joint lifetime-trajectory event `{(l, w) | w 0 = z ∧ ∃ t ≤ l, w t - z ≥ n}` for
rightward displacement at least `n` starting from `z`. -/
def rightDispTailSet (z : ℤ) (n : ℕ) : Set (ℕ∞ × (ℕ → ℤ)) :=
  {pair | pair.2 0 = z ∧ ∃ t : ℕ, (t : ℕ∞) ≤ pair.1 ∧ (n : ℤ) ≤ pair.2 t - z}

/-- Definitional unfolding of `rightDispTailSet`. -/
theorem rightDispTailSet_def (z : ℤ) (n : ℕ) :
    rightDispTailSet z n =
      {pair : ℕ∞ × (ℕ → ℤ) |
        pair.2 0 = z ∧ ∃ t : ℕ, (t : ℕ∞) ≤ pair.1 ∧ (n : ℤ) ≤ pair.2 t - z} := by
  rw [rightDispTailSet]

/-- Measurability of `rightDispTailSet z n` in `ℕ∞ × (ℕ → ℤ)`. -/
theorem measurableSet_rightDispTailSet (z : ℤ) (n : ℕ) :
    MeasurableSet (rightDispTailSet z n) := by
  rw [show rightDispTailSet z n = ((fun pair : ℕ∞ × (ℕ → ℤ) ↦ pair.2 0) ⁻¹' {z}) ∩
      ⋃ t : ℕ, ({l : ℕ∞ | (t : ℕ∞) ≤ l} ×ˢ ((fun w : ℕ → ℤ ↦ w t - z) ⁻¹' Set.Ici (n : ℤ))) by
    ext ⟨l, w⟩; simp [rightDispTailSet]]
  exact (((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton z)).inter
    (MeasurableSet.iUnion fun t ↦ MeasurableSet.of_discrete.prod
      (((measurable_pi_apply t).sub measurable_const) measurableSet_Ici))

/-- Membership in `rightDispTailSet z n` for trajectories starting at `z` is equivalent to
`n ≤ frogRightDisp`. -/
theorem mem_rightDispTailSet_iff {l : ℕ∞} {w : ℕ → ℤ} {z : ℤ} (hw0 : w 0 = z)
    (i n : ℕ) :
    (l, w) ∈ rightDispTailSet z n ↔
      (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i := by
  simp only [rightDispTailSet, Set.mem_ofPred_eq, hw0, true_and]
  exact (le_frogRightDisp_iff (L := fun _ _ ↦ l)
    (S := fun _ _ ↦ w) (z := z) (i := i) hw0 n).symm

private noncomputable def geomRightTailProb (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ((geomLifetimeMeasure p).prod (walkLaw 0)) (rightDispTailSet 0 n)

private lemma geomRightTailProb_eq_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    geomRightTailProb p n =
      ∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k) * walkLaw 0 (walkRightEvent k n) := by
  rw [geomRightTailProb, Measure.prod_apply (measurableSet_rightDispTailSet 0 n),
    geomLifetimeMeasure_eq_map hp0 hp1,
    lintegral_map (measurable_measure_prodMk_left (measurableSet_rightDispTailSet 0 n))
      Measurable.of_discrete]
  change (∫⁻ k : ℕ, walkLaw 0 (Prod.mk (k : ℕ∞) ⁻¹' rightDispTailSet 0 n)
    ∂ProbabilityTheory.geometricMeasure (failureParam hp0 hp1)) = _
  rw [ProbabilityTheory.geometricMeasure_eq (failureParam_ne_zero hp0 hp1), lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hcoef :
      ENNReal.ofReal ((1 - (failureParam hp0 hp1 : ℝ)) ^ k * (failureParam hp0 hp1 : ℝ)) =
        ENNReal.ofReal ((1 - p) * p ^ k) := by
    congr 1; simp only [failureParam]; ring
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hcoef]
  refine congrArg (ENNReal.ofReal ((1 - p) * p ^ k) * ·) ?_
  exact measure_congr ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel 0).mono
    fun w hw0 ↦ by simp [rightDispTailSet, walkRightEvent, hw0])

private lemma tsum_geom_cauchy {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) (a b : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k) *
        (∑ τ ∈ Finset.range (k + 1), a τ * b (k - τ))) =
      (∑' τ : ℕ, ENNReal.ofReal (p ^ τ) * a τ) *
        (∑' m : ℕ, ENNReal.ofReal ((1 - p) * p ^ m) * b m) := by
  rw [ENNReal.tsum_mul_right.symm]
  have hprod : (∑' τ : ℕ, (ENNReal.ofReal (p ^ τ) * a τ) *
        ∑' m : ℕ, ENNReal.ofReal ((1 - p) * p ^ m) * b m) =
      ∑' q : ℕ × ℕ, (ENNReal.ofReal (p ^ q.1) * a q.1) *
        (ENNReal.ofReal ((1 - p) * p ^ q.2) * b q.2) := by
    rw [tsum_prod (f := fun τ m ↦ (ENNReal.ofReal (p ^ τ) * a τ) *
      (ENNReal.ofReal ((1 - p) * p ^ m) * b m))]
    exact tsum_congr fun τ ↦ ENNReal.tsum_mul_left.symm
  let e : ℕ × ℕ ≃ ({s : ℕ × ℕ | s.2 ≤ s.1} : Set (ℕ × ℕ)) :=
    { toFun := fun q ↦ ⟨(q.1 + q.2, q.1), Nat.le_add_right q.1 q.2⟩
      invFun := fun s ↦ (s.1.2, s.1.1 - s.1.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext (Nat.add_sub_of_le h) rfl) }
  have hlhs : (∑' s : ({s : ℕ × ℕ | s.2 ≤ s.1} : Set (ℕ × ℕ)),
        ENNReal.ofReal ((1 - p) * p ^ s.1.1) * (a s.1.2 * b (s.1.1 - s.1.2))) =
      ∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k) *
        (∑ τ ∈ Finset.range (k + 1), a τ * b (k - τ)) := by
    let f : ℕ × ℕ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((1 - p) * p ^ q.1) * (a q.2 * b (q.1 - q.2))
    rw [tsum_subtype {s : ℕ × ℕ | s.2 ≤ s.1} f,
      tsum_prod (f := fun k τ : ℕ ↦ {s : ℕ × ℕ | s.2 ≤ s.1}.indicator f (k, τ))]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun τ hτ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_range, not_lt] at hτ ⊢
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτk : τ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
    simp [f, Set.indicator_of_mem (show (k, τ) ∈ {s : ℕ × ℕ | s.2 ≤ s.1} from hτk)]
  rw [← hlhs, ← e.tsum_eq (fun s : ({s : ℕ × ℕ | s.2 ≤ s.1} : Set (ℕ × ℕ)) ↦
    ENNReal.ofReal ((1 - p) * p ^ s.1.1) * (a s.1.2 * b (s.1.1 - s.1.2))), hprod]
  refine tsum_congr fun ⟨τ, m⟩ ↦ ?_
  have hw : ENNReal.ofReal ((1 - p) * p ^ (τ + m)) =
      ENNReal.ofReal (p ^ τ) * ENNReal.ofReal ((1 - p) * p ^ m) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hp0.le τ)]; congr 1; rw [pow_add]; ring
  simp only [e, Equiv.coe_fn_mk, Nat.add_sub_cancel_left, hw]; ring

private lemma geom_tsum_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k)) = 1 := by
  have h1 := ProbabilityTheory.hasSum_one_geometricMeasure (failureParam_ne_zero hp0 hp1)
  rw [show (fun k : ℕ ↦ ENNReal.ofReal ((1 - p) * p ^ k)) =
      fun k : ℕ ↦ ENNReal.ofReal ((1 - (failureParam hp0 hp1 : ℝ)) ^ k *
        (failureParam hp0 hp1 : ℝ)) by ext k; congr 1; simp only [failureParam]; ring,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ ProbabilityTheory.geometricMeasure_nonneg (failureParam hp0 hp1) k) h1.summable,
    h1.tsum_eq, ENNReal.ofReal_one]

private lemma geomRightTailProb_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomRightTailProb p 0 = 1 := by
  rw [geomRightTailProb_eq_tsum hp0 hp1 0,
    show (∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k) * walkLaw 0 (walkRightEvent k 0)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 - p) * p ^ k) by
    exact tsum_congr fun k ↦ by rw [walkRightEvent_zero_right, measure_univ, mul_one]]
  exact geom_tsum_one hp0 hp1

private lemma geomRightTailProb_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    geomRightTailProb p (n + 1) = geomRightTailProb p 1 * geomRightTailProb p n := by
  have haux : ∀ m : ℕ, geomRightTailProb p (m + 1) =
      (∑' τ : ℕ, ENNReal.ofReal (p ^ τ) * walkLaw 0 (firstHitOne τ)) * geomRightTailProb p m := by
    intro m; rw [geomRightTailProb_eq_tsum hp0 hp1 (m + 1), geomRightTailProb_eq_tsum hp0 hp1 m,
      ← tsum_geom_cauchy hp0 hp1]
    exact tsum_congr fun k ↦ by rw [walkLaw_walkRightEvent_succ]
  rw [haux n, haux 0, geomRightTailProb_zero hp0 hp1, mul_one]

private lemma geomRightTailProb_one_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomRightTailProb p 1 = ENNReal.ofReal (frogRightTailBase p) := by
  have hquad_enn : geomRightTailProb p 1 =
      ENNReal.ofReal (p / 2) +
        ENNReal.ofReal (p / 2) * (geomRightTailProb p 1 * geomRightTailProb p 1) := by
    conv_lhs => rw [geomRightTailProb_eq_tsum hp0 hp1 1]
    rw [ennreal_tsum_zero_add, walkLaw_walkRightEvent_zero_one, mul_zero, zero_add]
    have hshift_sum :
        (∑' m : ℕ, ENNReal.ofReal ((1 - p) * p ^ (m + 1)) * walkLaw 0 (walkRightEvent (m + 1) 1)) =
        ENNReal.ofReal (p / 2) * (∑' m : ℕ, ENNReal.ofReal ((1 - p) * p ^ m)) +
          ENNReal.ofReal (p / 2) *
            (∑' m : ℕ, ENNReal.ofReal ((1 - p) * p ^ m) * walkLaw 0 (walkRightEvent m 2)) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun m ↦ ?_
      rw [walkLaw_walkRightEvent_succ_one,
        show ENNReal.ofReal ((1 - p) * p ^ (m + 1)) =
          ENNReal.ofReal p * ENNReal.ofReal ((1 - p) * p ^ m) by
          rw [← ENNReal.ofReal_mul hp0.le]; congr 1; ring,
        show ENNReal.ofReal (p / 2) = ENNReal.ofReal p * ENNReal.ofReal (1 / 2) by
          rw [← ENNReal.ofReal_mul hp0.le]; congr 1; ring, mul_add]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hshift_sum, geom_tsum_one hp0 hp1, mul_one, ← geomRightTailProb_eq_tsum hp0 hp1 2,
      geomRightTailProb_succ hp0 hp1 1]
  have hle1 : geomRightTailProb p 1 ≤ 1 := prob_le_one
  have hne_top : geomRightTailProb p 1 ≠ ⊤ := (hle1.trans_lt ENNReal.one_lt_top).ne
  set r : ℝ := (geomRightTailProb p 1).toReal
  have hquad_real : (p / 2) * (1 + r ^ 2) = r := by
    have hto := congrArg ENNReal.toReal hquad_enn
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hne_top hne_top)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
    change r = p / 2 + p / 2 * (r * r) at hto; linarith [show r * r = r ^ 2 by ring]
  rw [← ENNReal.ofReal_toReal hne_top]
  exact congrArg ENNReal.ofReal (eq_frogRightTailBase_of_quadratic hp0 hp1 ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)) hquad_real)

private lemma geomRightTailProb_eq_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    geomRightTailProb p n = ENNReal.ofReal (frogRightTailBase p ^ n) := by
  induction n with
  | zero => rw [geomRightTailProb_zero hp0 hp1, pow_zero, ENNReal.ofReal_one]
  | succ n ih =>
      rw [geomRightTailProb_succ hp0 hp1 n, geomRightTailProb_one_eq hp0 hp1, ih,
        ← ENNReal.ofReal_mul (frogRightTailBase_nonneg hp0.le hp1.le), pow_succ']

/-- Any random sequence with the law of a simple symmetric random walk starting at `0` is
almost surely a nearest-neighbor walk. -/
theorem hasLaw_walkLaw_ae_nn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S₀ : Ω → ℕ → ℤ}
    (hS : HasLaw S₀ (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P) :
    ∀ᵐ ω ∂P, IsNearestNeighborWalk (S₀ ω) := by
  have hS' : HasLaw S₀ (walkLaw 0) P := hS
  change P (S₀ ⁻¹' {w | IsNearestNeighborWalk w}ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hS'.aemeasurable
    measurableSet_isNearestNeighborWalk.compl, hS'.map_eq]
  exact ae_iff.mp ae_isNearestNeighborWalk

/-- Lemma 2.4 (single-particle rightward tail): for an independent geometric lifetime `L₀` with
parameter `p ∈ (0, 1)` and simple symmetric random walk `S₀` starting at `0`,
`P(D^→ ≥ n) = ((1 - √(1 - p^2)) / p)^n`. -/
theorem singleWalk_rightDisp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₀ : Ω → ℕ∞} {S₀ : Ω → ℕ → ℤ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hL : HasLaw L₀ (geomLifetimeMeasure p) P)
    (hS : HasLaw S₀ (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P)
    (hindep : IndepFun L₀ S₀ P) (n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} =
      ENNReal.ofReal (frogRightTailBase p ^ n) := by
  have hS' : HasLaw S₀ (walkLaw 0) P := hS
  have hjoint : P.map (fun ω ↦ (L₀ ω, S₀ ω)) = (geomLifetimeMeasure p).prod (walkLaw 0) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hS'.aemeasurable).mp hindep,
      hL.map_eq, hS'.map_eq]
  have hae_set : {ω | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} =ᵐ[P]
      (fun ω ↦ (L₀ ω, S₀ ω)) ⁻¹' rightDispTailSet 0 n := by
    filter_upwards [hasLaw_walkLaw_ae_nn hS] with ω hw
    exact (mem_rightDispTailSet_iff hw.1 0 n).symm
  rw [measure_congr hae_set, ← Measure.map_apply_of_aemeasurable
    (hL.aemeasurable.prodMk hS'.aemeasurable) (measurableSet_rightDispTailSet 0 n), hjoint]
  exact geomRightTailProb_eq_pow hp0 hp1 n

/-- Lemma 2.4 (single-particle leftward tail): by reflection symmetry of the simple symmetric
random walk, `P(D^← ≥ n) = ((1 - √(1 - p^2)) / p)^n`. -/
theorem singleWalk_leftDisp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₀ : Ω → ℕ∞} {S₀ : Ω → ℕ → ℤ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hL : HasLaw L₀ (geomLifetimeMeasure p) P)
    (hS : HasLaw S₀ (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P)
    (hindep : IndepFun L₀ S₀ P) (n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogLeftDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} =
      ENNReal.ofReal (frogRightTailBase p ^ n) := by
  have hS' : HasLaw S₀ (walkLaw 0) P := hS
  let negS : Ω → ℕ → ℤ := fun ω m ↦ -S₀ ω m
  have hneg_meas : Measurable (fun w : ℕ → ℤ ↦ fun m ↦ -w m) := by fun_prop
  have hnegS : HasLaw negS (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P := by
    refine ⟨hneg_meas.comp_aemeasurable hS'.aemeasurable, ?_⟩
    change P.map ((fun w : ℕ → ℤ ↦ fun m ↦ -w m) ∘ S₀) = walkLaw 0
    rw [← AEMeasurable.map_map_of_aemeasurable hneg_meas.aemeasurable hS'.aemeasurable, hS'.map_eq]
    simpa only [neg_zero] using walkLaw_map_neg 0
  have hae_eq : {ω | (n : ℕ∞) ≤ frogLeftDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} =ᵐ[P]
      {ω | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ negS ω) 0 0} := by
    filter_upwards [hasLaw_walkLaw_ae_nn hS] with ω hw
    rw [le_frogLeftDisp_iff hw.1 n, le_frogRightDisp_iff (by simp [negS, hw.1]) n]; simp [negS]
  rw [measure_congr hae_eq]
  exact singleWalk_rightDisp_tail hp0 hp1 hL hnegS (hindep.comp measurable_id hneg_meas) n

/-- Single-particle maximal displacement union bound
`P(D^* ≥ n) ≤ 2 * (frogRightTailBase p)^n`. -/
theorem singleWalk_maxDisp_tail_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₀ : Ω → ℕ∞} {S₀ : Ω → ℕ → ℤ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hL : HasLaw L₀ (geomLifetimeMeasure p) P)
    (hS : HasLaw S₀ (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P)
    (hindep : IndepFun L₀ S₀ P) (n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogMaxDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} ≤
      ENNReal.ofReal (2 * frogRightTailBase p ^ n) := by
  have hnonneg : 0 ≤ frogRightTailBase p ^ n :=
    pow_nonneg (frogRightTailBase_nonneg hp0.le hp1.le) n
  have hsub : {ω | (n : ℕ∞) ≤ frogMaxDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} ⊆
      {ω | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} ∪
      {ω | (n : ℕ∞) ≤ frogLeftDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} :=
    fun _ hω ↦ (le_frogMaxDisp_iff _ _ 0 0 n).mp hω
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [singleWalk_rightDisp_tail hp0 hp1 hL hS hindep n,
    singleWalk_leftDisp_tail hp0 hp1 hL hS hindep n, ← ENNReal.ofReal_add hnonneg hnonneg]
  ring_nf

/-- Along any nearest-neighbor trajectory starting at `z`, the maximal displacement cannot
exceed the particle's lifetime. -/
theorem maxDisp_le_lifetime_of_nn {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {z : ℤ} {i n : ℕ} (hw : IsNearestNeighborWalk (fun m ↦ S z i m - z))
    (hmax : (n : ℕ∞) ≤ frogMaxDisp L S z i) :
    (n : ℕ∞) ≤ L z i := by
  have hbound : ∀ t : ℕ, |S z i t - z| ≤ (t : ℤ) := by
    intro t; induction t with
    | zero => simp [hw.1]
    | succ t ih =>
        rcases hw.2 t with h1 | h2
        · dsimp only at h1; rw [h1]; have := abs_add_le (S z i t - z) 1; simp at this; omega
        · dsimp only at h2; rw [h2]; have := abs_sub_le (S z i t - z) 0 1; simp at this; omega
  have h0 : S z i 0 = z := sub_eq_zero.mp hw.1
  rcases (le_frogMaxDisp_iff L S z i n).mp hmax with hr | hl
  · obtain ⟨t, htl, ht⟩ := (le_frogRightDisp_iff h0 n).mp hr
    have := hbound t; have := le_abs_self (S z i t - z)
    exact (ENat.natCast_le_natCast.mpr (by omega)).trans htl
  · obtain ⟨t, htl, ht⟩ := (le_frogLeftDisp_iff h0 n).mp hl
    have := hbound t; have := neg_le_abs (S z i t - z)
    exact (ENat.natCast_le_natCast.mpr (by omega)).trans htl

/-- Single-particle maximal displacement geometric bound `P(D^* ≥ n) ≤ p ^ n` for `p ∈ (0, 1)`. -/
theorem singleWalk_maxDisp_tail_le_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L₀ : Ω → ℕ∞} {S₀ : Ω → ℕ → ℤ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hL : HasLaw L₀ (geomLifetimeMeasure p) P)
    (hS : HasLaw S₀ (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P)
    (n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogMaxDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} ≤
      ENNReal.ofReal (p ^ n) := by
  have hsub_ae : {ω | (n : ℕ∞) ≤ frogMaxDisp (fun _ _ ↦ L₀ ω) (fun _ _ ↦ S₀ ω) 0 0} ≤ᵐ[P]
      {ω | (n : ℕ∞) ≤ L₀ ω} := by
    filter_upwards [hasLaw_walkLaw_ae_nn hS] with ω hw hmax
    exact maxDisp_le_lifetime_of_nn (by simpa using hw) hmax
  calc
    _ ≤ P {ω | (n : ℕ∞) ≤ L₀ ω} := measure_mono_ae hsub_ae
    _ = geomLifetimeMeasure p {l : ℕ∞ | (n : ℕ∞) ≤ l} := by
        rw [← hL.map_eq,
          Measure.map_apply_of_aemeasurable hL.aemeasurable MeasurableSet.of_discrete]; rfl
    _ = ENNReal.ofReal (p ^ n) := geomLifetimeMeasure_Ici_natCast hp0 hp1 n

/-! ### Conditional lifetime integral for rightward displacement -/

private lemma geomRightTailProb_eq_one_at_one (n : ℕ) :
    geomRightTailProb 1 n = ENNReal.ofReal (frogRightTailBase 1 ^ n) := by
  rw [frogRightTailBase_one, one_pow, ENNReal.ofReal_one]
  refine le_antisymm prob_le_one ?_
  have hlim : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (frogRightTailBase (1 - 1 / ((k : ℝ) + 2)) ^ n))
      atTop (nhds 1) := by
    have hp_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hmem : ∀ᶠ k : ℕ in atTop, (1 : ℝ) - 1 / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards with k; have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have := (div_le_one hk).mpr (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
      constructor <;> linarith [div_pos zero_lt_one hk]
    have hcont : ContinuousWithinAt (fun p : ℝ ↦ ENNReal.ofReal (frogRightTailBase p ^ n))
        (Set.Icc 0 1) 1 := ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousOn_frogRightTailBase.continuousWithinAt ⟨zero_le_one, le_rfl⟩).pow n)
    have h1 : ENNReal.ofReal (frogRightTailBase 1 ^ n) = 1 := by
      rw [frogRightTailBase_one, one_pow, ENNReal.ofReal_one]
    rw [← h1]
    exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim hmem)
  refine le_of_tendsto' hlim fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk0 : (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2) := by
    linarith [(div_lt_one hk).mpr (by linarith : (1 : ℝ) < (k : ℝ) + 2)]
  have hk1 : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hk]
  rw [← geomRightTailProb_eq_pow hk0 hk1 n, geomRightTailProb, geomRightTailProb,
    Measure.prod_apply (measurableSet_rightDispTailSet 0 n),
    Measure.prod_apply (measurableSet_rightDispTailSet 0 n),
    geomLifetimeMeasure_eq_map hk0 hk1,
    lintegral_map (measurable_measure_prodMk_left (measurableSet_rightDispTailSet 0 n))
      Measurable.of_discrete, geomLifetimeMeasure_one, lintegral_dirac]
  refine (lintegral_mono fun m : ℕ ↦ measure_mono
    (s := Prod.mk ((m : ℕ) : ℕ∞) ⁻¹' rightDispTailSet 0 n)
    (t := Prod.mk (⊤ : ℕ∞) ⁻¹' rightDispTailSet 0 n)
    fun w ⟨hw0, t, htm, htn⟩ ↦ ⟨hw0, t, le_top, htn⟩).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Integrating the single-walk rightward displacement tail probability against
`geomLifetimeMeasure p` for `p ∈ (0, 1]` yields `((1 - √(1 - p^2)) / p)^n`. -/
theorem lintegral_geomLifetimeMeasure_rightDisp {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (z : ℤ) (i n : ℕ) :
    (∫⁻ l,
      (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩))
        {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i}
      ∂geomLifetimeMeasure p) = ENNReal.ofReal (frogRightTailBase p ^ n) := by
  change (∫⁻ l, walkLaw z {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i}
    ∂geomLifetimeMeasure p) = ENNReal.ofReal (frogRightTailBase p ^ n)
  have hint :
      (∫⁻ l, walkLaw z {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i}
        ∂geomLifetimeMeasure p) =
      ∫⁻ l, walkLaw 0 (Prod.mk l ⁻¹' rightDispTailSet 0 n) ∂geomLifetimeMeasure p := by
    refine lintegral_congr fun l ↦ ?_
    have h1 : walkLaw z {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i} =
        walkLaw z (Prod.mk l ⁻¹' rightDispTailSet z n) :=
      measure_congr
        ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel z).mono
          fun w hw0 ↦ (mem_rightDispTailSet_iff (l := l) hw0 i n).symm)
    have hz_eq : walkLaw z = (walkLaw 0).map (fun w n ↦ w n + z) := by
      simp only [walkLaw]; rw [walkLaw_map_add 0 z, zero_add]
    have hmeas_add : Measurable fun (w : ℕ → ℤ) (m : ℕ) ↦ w m + z :=
      measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply m).add measurable_const
    rw [h1, hz_eq, Measure.map_apply hmeas_add
      ((measurableSet_rightDispTailSet z n).preimage (by fun_prop : Measurable (Prod.mk l)))]
    exact measure_congr ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel 0).mono
      fun w hw0 ↦ by simp [rightDispTailSet, hw0])
  rw [hint, ← Measure.prod_apply (measurableSet_rightDispTailSet 0 n)]
  change geomRightTailProb p n = _
  rcases hp.2.eq_or_lt with rfl | hp1
  · exact geomRightTailProb_eq_one_at_one n
  · exact geomRightTailProb_eq_pow hp.1 hp1 n

end Papers.arxiv_2503_09766
