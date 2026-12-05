module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2505_05099.Defs
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Age-of-Information Markov Chain and Inter-Selection Return-Time Distribution

Formalization of the shifted geometric load-metric distribution, the `(m' + 1)`-state
Age-of-Information (AoI) Markov chain, its unichain structure and stationary distribution, and the
inter-selection return-time law and moments from arXiv:2505.05099v1 (*Balancing Client
Participation in Federated Learning Using AoI*, Alireza Javani and Zhiying Wang), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05099.shiftedGeomMeasure_mean`,
  `Papers.arxiv_2505_05099.shiftedGeomMeasure_var_of_unitInterval`,
  `Papers.arxiv_2505_05099.shiftedGeomMeasure_var`: probability mass, mean, and variance of the
  shifted geometric load distribution.
- `Papers.arxiv_2505_05099.aoiTransitionMatrix_isStochasticMatrix`,
  `Papers.arxiv_2505_05099.aoiTransitionMatrix_isUnichain`,
  `Papers.arxiv_2505_05099.isStrictMonoMarkovPolicy_last_pos`,
  `Papers.arxiv_2505_05099.isStrictMonoMarkovPolicy_isUnichain`,
  `Papers.arxiv_2505_05099.pos_last_of_isUnichain_stationary_pos`: row-stochasticity, unichain
  structure, strict-monotone policy unichain property, and positivity of `p m'`.
- `Papers.arxiv_2505_05099.aoiStationaryDist_isProbDist`,
  `Papers.arxiv_2505_05099.aoiStationaryDist_isStationaryMeasure`,
  `Papers.arxiv_2505_05099.aoiStationaryDist_eq_unichain_stationary`,
  `Papers.arxiv_2505_05099.aoiAvgSelectionProb_mem_Icc`,
  `Papers.arxiv_2505_05099.aoiAvgSelectionProb_eq_stationary_zero`: unique stationary law and
  steady-state selection probability bounds and identity `p_avg = π_0`.
- `Papers.arxiv_2505_05099.aoiReturnTimePMF`, `Papers.arxiv_2505_05099.aoiReturnTimeMeasure`,
  `Papers.arxiv_2505_05099.aoiReturnTime_mean_eq_aoiNormConst`,
  `Papers.arxiv_2505_05099.aoiReturnTime_secondMoment_eq`,
  `Papers.arxiv_2505_05099.aoiReturnTime_variance_eq`: return-time law and moments on `ℕ`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Monotonically increasing Markov selection policy (Policy 3, `main.tex:233`).
- AoI Markov chain (Figure 1, `main.tex:238-265`), stationary equations
  (`main.tex:325-332`), and steady-state selection probability (`main.tex:228, 820`).
- Shifted geometric load distribution (`main.tex:305-314`).
- Inter-selection return-time distribution and moments (`main.tex:316-360`).
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Shifted Geometric Load Distribution -/

section GeometricLoad

/-- The shifted geometric measure `shiftedGeomMeasure r` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_shiftedGeomMeasure (r : unitInterval) :
    IsProbabilityMeasure (shiftedGeomMeasure r) := by
  rw [shiftedGeomMeasure_def]; infer_instance

/-- The shifted geometric measure `shiftedGeomMeasure r` assigns zero mass to `0`. -/
@[simp]
theorem shiftedGeomMeasure_zero_apply (r : unitInterval) : shiftedGeomMeasure r {0} = 0 := by
  rw [shiftedGeomMeasure_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton 0)]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ := by ext k; simp
  rw [hpre, measure_empty]

/-- Point mass of `shiftedGeomMeasure r` at `x ≥ 1` for `r ≠ 0`: `r * (1 - r) ^ (x - 1)`. -/
theorem shiftedGeomMeasure_singleton {r : unitInterval} (hr : r ≠ 0) {x : ℕ} (hx : 1 ≤ x) :
    shiftedGeomMeasure r {x} = ENNReal.ofReal ((r : ℝ) * (1 - (r : ℝ)) ^ (x - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [shiftedGeomMeasure_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton (k + 1))]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {k + 1}) = {k} := by ext j; simp
  rw [hpre, geometricMeasure_singleton hr k, Nat.add_sub_cancel]; ring_nf

/-- Real-valued probability mass of `shiftedGeomMeasure r` at `x ≥ 1` for `r ≠ 0`. -/
theorem shiftedGeomMeasure_real_singleton {r : unitInterval} (hr : r ≠ 0) {x : ℕ} (hx : 1 ≤ x) :
    (shiftedGeomMeasure r).real {x} = (r : ℝ) * (1 - (r : ℝ)) ^ (x - 1) := by
  rw [Measure.real_def, shiftedGeomMeasure_singleton hr hx, ENNReal.toReal_ofReal]
  exact mul_nonneg r.2.1 (pow_nonneg (sub_nonneg.mpr r.2.2) _)

private lemma unitInterval_ne_zero_of_div {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {r : unitInterval} (hr : (r : ℝ) = (m : ℝ) / n) : r ≠ 0 := by
  have hn : 0 < n := hm.trans_le hmn
  intro h0; have hcoe : (r : ℝ) = 0 := by simp [h0]
  linarith [div_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]

/-- Real-valued probability mass of `shiftedGeomMeasure r` when `0 < m ≤ n` and
`(r : ℝ) = m / n`. -/
theorem shiftedGeomMeasure_real_singleton_of_eq {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (r : unitInterval) (hr : (r : ℝ) = (m : ℝ) / n) {x : ℕ} (hx : 1 ≤ x) :
    (shiftedGeomMeasure r).real {x} = ((m : ℝ) / n) * (1 - (m : ℝ) / n) ^ (x - 1) := by
  rw [shiftedGeomMeasure_real_singleton (unitInterval_ne_zero_of_div hm hmn hr) hx, hr]

/-- The real cast `fun x : ℕ ↦ (x : ℝ)` is integrable under `shiftedGeomMeasure r`. -/
theorem integrable_cast_shiftedGeomMeasure (r : unitInterval) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (shiftedGeomMeasure r) := by
  rw [shiftedGeomMeasure_def]
  refine (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_
  have hcast : ((fun x : ℕ ↦ (x : ℝ)) ∘ (· + 1 : ℕ → ℕ)) = fun x : ℕ ↦ (x : ℝ) + 1 := by
    ext x; simp [Nat.cast_add]
  rw [hcast]; exact integrable_cast_geometricMeasure.add (integrable_const 1)

/-- Mean of `shiftedGeomMeasure r` for `r ≠ 0`: `1 / r`. -/
theorem shiftedGeomMeasure_mean_of_ne_zero {r : unitInterval} (hr : r ≠ 0) :
    ∫ x : ℕ, (x : ℝ) ∂shiftedGeomMeasure r = 1 / (r : ℝ) := by
  have hr_coe : (r : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hr
  have hmap_geom : ∫ x : ℕ, (x : ℝ) ∂geometricMeasure r = (1 - (r : ℝ)) / (r : ℝ) :=
    (integral_map (μ := geometricMeasure r) (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ ↦ x)
      Measurable.of_discrete.aemeasurable aestronglyMeasurable_id).symm.trans
      (integral_id_map_cast_geometricMeasure (p := r))
  rw [shiftedGeomMeasure_def,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [Nat.cast_add, Nat.cast_one]
  rw [integral_add integrable_cast_geometricMeasure (integrable_const 1), hmap_geom,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp [hr_coe]; ring

/-- Mean `(n : ℝ) / m` of `shiftedGeomMeasure r` when `0 < m ≤ n` and `(r : ℝ) = m / n`. -/
theorem shiftedGeomMeasure_mean {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (r : unitInterval)
    (hr : (r : ℝ) = (m : ℝ) / n) :
    ∫ x : ℕ, (x : ℝ) ∂shiftedGeomMeasure r = (n : ℝ) / m := by
  have hn : 0 < n := hm.trans_le hmn
  rw [shiftedGeomMeasure_mean_of_ne_zero (unitInterval_ne_zero_of_div hm hmn hr), hr]
  field_simp [hm.ne', hn.ne']

/-- Variance `(1 - r) / r ^ 2` of `shiftedGeomMeasure r` for nonzero `r : unitInterval`. -/
theorem shiftedGeomMeasure_var_of_unitInterval {r : unitInterval} (hr : r ≠ 0) :
    Var[fun x : ℕ ↦ (x : ℝ); shiftedGeomMeasure r] = (1 - (r : ℝ)) / (r : ℝ) ^ 2 := by
  rw [shiftedGeomMeasure_def,
    variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hcast : ((Nat.cast : ℕ → ℝ) ∘ (· + 1 : ℕ → ℕ)) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k; simp [Nat.cast_add]
  rw [hcast, variance_add_const Measurable.of_discrete.aestronglyMeasurable 1,
    ← variance_id_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable,
    geometricMeasure_eq_negativeBinomialMeasure_one r hr,
    variance_id_map_cast_negativeBinomialMeasure zero_le_one
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr)) r.2.2, one_mul]

/-- Variance `(n * (n - m)) / m ^ 2` of `shiftedGeomMeasure r` when `0 < m ≤ n` and
`(r : ℝ) = m / n`. -/
theorem shiftedGeomMeasure_var {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (r : unitInterval)
    (hr : (r : ℝ) = (m : ℝ) / n) :
    Var[fun x : ℕ ↦ (x : ℝ); shiftedGeomMeasure r] =
      (n : ℝ) * ((n : ℝ) - m) / (m : ℝ) ^ 2 := by
  have hn : 0 < n := hm.trans_le hmn
  rw [shiftedGeomMeasure_var_of_unitInterval (unitInterval_ne_zero_of_div hm hmn hr), hr]
  field_simp [hm.ne', hn.ne']

end GeometricLoad

/-! ### AoI Markov Chain Stochasticity, Unichain Property, and Stationary Distribution -/

section AoIMarkovChain

/-- Every entry of `aoiTransitionMatrix m' p` is nonnegative when `p a ∈ [0, 1]`. -/
theorem aoiTransitionMatrix_nonneg (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (i j : Fin (m' + 1)) :
    0 ≤ aoiTransitionMatrix m' p i j := by
  rw [aoiTransitionMatrix_apply]
  refine add_nonneg (by split_ifs; exacts [(hp i).1, le_rfl])
    (by split_ifs; exacts [sub_nonneg.mpr (hp i).2, le_rfl])

/-- The AoI transition matrix `aoiTransitionMatrix m' p` is row-stochastic whenever
`∀ a, p a ∈ [0, 1]`. -/
theorem aoiTransitionMatrix_isStochasticMatrix (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) :
    IsStochasticMatrix (aoiTransitionMatrix m' p) := by
  refine ⟨aoiTransitionMatrix_nonneg m' hp, fun i ↦ ?_⟩
  simp_rw [aoiTransitionMatrix_apply]; rw [Finset.sum_add_distrib]
  have hsum1 : ∑ j : Fin (m' + 1), (if j.val = 0 then p i else 0) = p i := by simp
  let target : Fin (m' + 1) := ⟨min (i.val + 1) m', by omega⟩
  have hsum2 : ∑ j : Fin (m' + 1),
      (if (i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')
        then 1 - p i else 0) = 1 - p i := by
    have hiff (j : Fin (m' + 1)) :
        ((i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')) ↔ j = target := by
      have := i.isLt; rw [Fin.ext_iff]; dsimp only [target]; omega
    simp [hiff]
  rw [hsum1, hsum2]; ring

private lemma matrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i j : S) : 0 ≤ (P ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih i x) (hP x j)

/-- Every state `i : Fin (m' + 1)` reaches state `0` in `k` steps with `1 ≤ k ≤ m' - i.val + 1`
when `∀ a, p a ∈ [0, 1]` and `0 < p m'`. -/
theorem aoiTransitionMatrix_pow_pos_zero (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∀ (d : ℕ) (i : Fin (m' + 1)), m' - i.val = d →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ d + 1 ∧ 0 < ((aoiTransitionMatrix m' p) ^ k) i 0 := by
  have h_one_step {i : Fin (m' + 1)} (hpi : 0 < p i) :
      0 < ((aoiTransitionMatrix m' p) ^ 1) i 0 := by
    rw [pow_one, aoiTransitionMatrix_apply]
    have h0 : (if (0 : Fin (m' + 1)).val = 0 then p i else 0) = p i := by simp
    rw [h0]; refine add_pos_of_pos_of_nonneg hpi ?_
    split_ifs; exacts [sub_nonneg.mpr (hp i).2, le_rfl]
  intro d
  induction d with
  | zero =>
    intro i hd
    have him : i = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
    exact ⟨1, le_rfl, le_rfl, h_one_step (him ▸ hp_pos)⟩
  | succ d ih =>
    intro i hd
    have hi_lt : i.val < m' := by omega
    by_cases hpi : 0 < p i
    · exact ⟨1, le_rfl, by omega, h_one_step hpi⟩
    · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i).1
      let next : Fin (m' + 1) := ⟨i.val + 1, by omega⟩
      obtain ⟨k', hk1, hk_le, hk_pos⟩ := ih next (by dsimp only [next]; omega)
      refine ⟨1 + k', by omega, by omega, ?_⟩
      rw [pow_add, pow_one, Matrix.mul_apply]
      have hstep : 0 < aoiTransitionMatrix m' p i next := by
        rw [aoiTransitionMatrix_apply]
        have hne0 : next.val ≠ 0 := by dsimp only [next]; omega
        have hcond : (i.val < m' ∧ next.val = i.val + 1) ∨ (i.val = m' ∧ next.val = m') :=
          Or.inl ⟨hi_lt, rfl⟩
        simp only [hne0, ↓reduceIte, hcond, hpi0]; norm_num
      exact lt_of_lt_of_le (mul_pos hstep hk_pos)
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg (aoiTransitionMatrix_nonneg m' hp i x)
          (matrix_pow_nonneg (aoiTransitionMatrix_nonneg m' hp) k' x 0)) (Finset.mem_univ next))

/-- The AoI transition matrix `aoiTransitionMatrix m' p` is unichain whenever `∀ a, p a ∈ [0, 1]`
and `0 < p m'`. -/
theorem aoiTransitionMatrix_isUnichain (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    (aoiTransitionMatrix m' p).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos (aoiTransitionMatrix_isStochasticMatrix m' hp)]
  refine ⟨0, fun i ↦ ?_⟩
  obtain ⟨k, _, _, hk⟩ := aoiTransitionMatrix_pow_pos_zero m' hp hp_pos (m' - i.val) i rfl
  exact ⟨k, hk⟩

/-- Every strictly increasing Markov selection policy on `Fin (m' + 1)` with `1 ≤ m'` assigns
strictly positive selection probability to the terminal age state `m'`. -/
theorem isStrictMonoMarkovPolicy_last_pos {m' : ℕ} (hm' : 1 ≤ m') {p : Fin (m' + 1) → ℝ}
    (hpol : IsStrictMonoMarkovPolicy m' p) : 0 < p ⟨m', Nat.lt_succ_self m'⟩ := by
  rw [isStrictMonoMarkovPolicy_iff] at hpol
  exact lt_of_le_of_lt (hpol.1 0).1 (hpol.2 (Fin.lt_def.mpr hm'))

/-- Every strictly increasing Markov selection policy on `Fin (m' + 1)` with `1 ≤ m'` induces a
unichain AoI transition matrix. -/
theorem isStrictMonoMarkovPolicy_isUnichain {m' : ℕ} (hm' : 1 ≤ m') {p : Fin (m' + 1) → ℝ}
    (hpol : IsStrictMonoMarkovPolicy m' p) : (aoiTransitionMatrix m' p).IsUnichain :=
  aoiTransitionMatrix_isUnichain m' (isStrictMonoMarkovPolicy_iff.mp hpol).1
    (isStrictMonoMarkovPolicy_last_pos hm' hpol)

/-- If `1 ≤ m'`, `p` takes values in `[0, 1]`, `aoiTransitionMatrix m' p` is unichain, and its
unique stationary distribution assigns strictly positive mass to state `0`, then `0 < p m'`. -/
theorem pos_last_of_isUnichain_stationary_pos {m' : ℕ} (hm' : 1 ≤ m') {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (huni : (aoiTransitionMatrix m' p).IsUnichain)
    (hpos : 0 < huni.stationary 0) : 0 < p ⟨m', Nat.lt_succ_self m'⟩ := by
  let last : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
  by_contra hnot
  have hp0 : p last = 0 := le_antisymm (not_lt.mp hnot) (hp last).1
  let δ : Fin (m' + 1) → ℝ := fun a ↦ if a = last then 1 else 0
  have hδ_prob : IsProbDist δ := isProbDist_ite_eq last
  have hδ_stat : IsStationaryMeasure (aoiTransitionMatrix m' p) δ := by
    rw [isStationaryMeasure_iff]; ext j
    simp only [Matrix.vecMul, dotProduct, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, aoiTransitionMatrix_apply, hp0, ite_self, zero_add, sub_zero]
    have hiff : ((last.val < m' ∧ j.val = last.val + 1) ∨ (last.val = m' ∧ j.val = m')) ↔
        j = last := by rw [Fin.ext_iff]; dsimp only [last]; omega
    simp [hiff]
  have hδ_eq : δ = huni.stationary := huni.eq_stationary hδ_prob hδ_stat
  have h0_ne : (0 : Fin (m' + 1)) ≠ last := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero, last] at hv; omega
  have hstat0 : huni.stationary 0 = 0 := by rw [← hδ_eq]; simp [δ, h0_ne]
  linarith

/-- Every factor in `aoiSurvival` is nonnegative when `∀ a, p a ∈ [0, 1]`. -/
theorem aoiSurvival_nonneg (m' : ℕ) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (k : ℕ) : 0 ≤ aoiSurvival m' p k := by
  rw [aoiSurvival_def]; refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs; exacts [sub_nonneg.mpr (hp j).2, zero_le_one]

/-- Every survival probability `aoiSurvival m' p k` is at most `1` when `∀ a, p a ∈ [0, 1]`. -/
theorem aoiSurvival_le_one (m' : ℕ) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (k : ℕ) : aoiSurvival m' p k ≤ 1 := by
  rw [aoiSurvival_def]
  have h0 (j : Fin (m' + 1)) : 0 ≤ (if j.val < k then 1 - p j else 1) := by
    split_ifs; exacts [sub_nonneg.mpr (hp j).2, zero_le_one]
  have h1 (j : Fin (m' + 1)) : (if j.val < k then 1 - p j else 1) ≤ 1 := by
    split_ifs; exacts [sub_le_self 1 (hp j).1, le_rfl]
  induction (Finset.univ : Finset (Fin (m' + 1))) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (h1 a) ih (Finset.prod_nonneg fun j _ ↦ h0 j) zero_le_one).trans_eq
      (one_mul 1)

/-- Product over `Fin k` formula for `aoiSurvival m' p k` when `k ≤ m' + 1`. -/
theorem aoiSurvival_eq_prod_fin (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    ∀ {k : ℕ} (hk : k ≤ m' + 1),
      aoiSurvival m' p k = ∏ j : Fin k, (1 - p ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
  intro k hk; induction k with
  | zero => simp [aoiSurvival_zero]
  | succ k ih =>
    have hk_le : k ≤ m' := by omega
    rw [aoiSurvival_succ m' p hk_le, ih (Nat.le_succ_of_le hk_le), Fin.prod_univ_castSucc]
    congr 1

private lemma aoiNormConst_eq_sum_range (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiNormConst m' p = (∑ j ∈ Finset.range m', aoiSurvival m' p j) +
      (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' := by
  rw [aoiNormConst_def, Fin.sum_univ_castSucc]
  have hlast : aoiStationaryUnnorm m' p (Fin.last m') =
      (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' := by
    rw [aoiStationaryUnnorm_def]; simp [Fin.last]
  have hinit : ∑ i : Fin m', aoiStationaryUnnorm m' p i.castSucc =
      ∑ j ∈ Finset.range m', aoiSurvival m' p j := by
    have hcongr : ∑ i : Fin m', aoiStationaryUnnorm m' p i.castSucc =
        ∑ i : Fin m', aoiSurvival m' p i.val :=
      Finset.sum_congr rfl fun i _ ↦ by rw [aoiStationaryUnnorm_def]; simp [i.isLt]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ aoiSurvival m' p k) m']
  rw [hinit, hlast]

/-- The normalization constant `aoiNormConst m' p` is strictly positive when `∀ a, p a ∈ [0, 1]`
and `0 < p m'`. -/
theorem aoiNormConst_pos (m' : ℕ) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) : 0 < aoiNormConst m' p := by
  rw [aoiNormConst_def]
  have hnonneg : ∀ a : Fin (m' + 1), 0 ≤ aoiStationaryUnnorm m' p a := fun a ↦ by
    rw [aoiStationaryUnnorm_def]; split_ifs
    · exact aoiSurvival_nonneg m' hp a.val
    · exact mul_nonneg (one_div_nonneg.mpr hp_pos.le) (aoiSurvival_nonneg m' hp m')
  have h0_pos : 0 < aoiStationaryUnnorm m' p 0 := by
    rw [aoiStationaryUnnorm_def]
    by_cases hm' : 0 < m'
    · simp [hm', aoiSurvival_zero]
    · have hm0 : m' = 0 := Nat.eq_zero_of_not_pos hm'
      subst hm0
      have hlast0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      simpa [aoiSurvival_zero, hlast0] using hp_pos
  exact lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun a _ ↦ hnonneg a) (Finset.mem_univ 0))

/-- Closed-form expansion of `aoiNormConst m' p` for `1 ≤ m'` in terms of survival probabilities
up to `m'`. -/
theorem aoiNormConst_eq {m' : ℕ} (hm' : 1 ≤ m') (p : Fin (m' + 1) → ℝ) :
    aoiNormConst m' p = 1 + ∑ i ∈ Finset.range (m' - 1), aoiSurvival m' p (i + 1) +
      (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' := by
  rw [aoiNormConst_eq_sum_range]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm'
  rw [Finset.sum_range_succ', aoiSurvival_zero, Nat.add_sub_cancel, add_comm _ 1]

/-- Product-form expansion of `aoiNormConst m' p` for `1 ≤ m'` over `1 - p_j`. -/
theorem aoiNormConst_eq_prod {m' : ℕ} (hm' : 1 ≤ m') (p : Fin (m' + 1) → ℝ) :
    aoiNormConst m' p =
      1 + ∑ i : Fin (m' - 1), (∏ j : Fin (i.val + 1), (1 - p ⟨j.val, by omega⟩)) +
        (1 / p ⟨m', Nat.lt_succ_self m'⟩) *
          (∏ j : Fin m', (1 - p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
  rw [aoiNormConst_eq hm' p,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ aoiSurvival m' p (k + 1)) (m' - 1)]
  have h1 : ∑ i : Fin (m' - 1), aoiSurvival m' p (i.val + 1) =
      ∑ i : Fin (m' - 1), ∏ j : Fin (i.val + 1), (1 - p ⟨j.val, by omega⟩) :=
    Finset.sum_congr rfl fun i _ ↦ aoiSurvival_eq_prod_fin m' p (by omega)
  rw [h1, aoiSurvival_eq_prod_fin m' p (Nat.le_succ m')]

/-- Formula for `aoiStationaryDist m' p 0 = 1 / aoiNormConst m' p` when `1 ≤ m'`. -/
theorem aoiStationaryDist_zero_eq {m' : ℕ} (hm' : 1 ≤ m') (p : Fin (m' + 1) → ℝ) :
    aoiStationaryDist m' p 0 = 1 / aoiNormConst m' p := by
  rw [aoiStationaryDist_def, aoiStationaryUnnorm_def]
  simp [show (0 : ℕ) < m' by omega, aoiSurvival_zero]

/-- Formula for `aoiStationaryDist m' p a` when `a.val < m'`. -/
theorem aoiStationaryDist_lt_eq (m' : ℕ) (p : Fin (m' + 1) → ℝ) {a : Fin (m' + 1)}
    (ha : a.val < m') :
    aoiStationaryDist m' p a = aoiSurvival m' p a.val / aoiNormConst m' p := by
  rw [aoiStationaryDist_def, aoiStationaryUnnorm_def]; simp [ha]

/-- Formula for `aoiStationaryDist m' p m'`. -/
theorem aoiStationaryDist_last_eq (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiStationaryDist m' p ⟨m', Nat.lt_succ_self m'⟩ =
      (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' / aoiNormConst m' p := by
  rw [aoiStationaryDist_def, aoiStationaryUnnorm_def]; simp

/-- `aoiStationaryDist m' p` is a probability distribution on `Fin (m' + 1)`. -/
theorem aoiStationaryDist_isProbDist (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    IsProbDist (aoiStationaryDist m' p) := by
  have hZ_pos : 0 < aoiNormConst m' p := aoiNormConst_pos m' hp hp_pos
  rw [isProbDist_iff]; refine ⟨fun a ↦ ?_, ?_⟩
  · rw [aoiStationaryDist_def]; refine div_nonneg ?_ hZ_pos.le
    rw [aoiStationaryUnnorm_def]; split_ifs
    · exact aoiSurvival_nonneg m' hp a.val
    · exact mul_nonneg (one_div_nonneg.mpr hp_pos.le) (aoiSurvival_nonneg m' hp m')
  · simp_rw [aoiStationaryDist_def]
    rw [← Finset.sum_div, ← aoiNormConst_def, div_self hZ_pos.ne']

private lemma aoiStationaryUnnorm_mul_probs_sum (m' : ℕ)
    {p : Fin (m' + 1) → ℝ} (hp_ne : p ⟨m', Nat.lt_succ_self m'⟩ ≠ 0) :
    ∑ i : Fin (m' + 1), aoiStationaryUnnorm m' p i * p i = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : aoiStationaryUnnorm m' p (Fin.last m') * p (Fin.last m') =
      aoiSurvival m' p m' := by
    rw [aoiStationaryUnnorm_def]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
    change (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' *
      p ⟨m', Nat.lt_succ_self m'⟩ = aoiSurvival m' p m'
    field_simp [hp_ne]
  have hinit : ∑ i : Fin m', aoiStationaryUnnorm m' p i.castSucc * p i.castSucc =
      1 - aoiSurvival m' p m' := by
    have htele : ∀ i : Fin m', aoiStationaryUnnorm m' p i.castSucc * p i.castSucc =
        aoiSurvival m' p i.val - aoiSurvival m' p (i.val + 1) := fun i ↦ by
      rw [aoiStationaryUnnorm_def]; simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]
      rw [aoiSurvival_succ m' p (Nat.le_of_lt i.isLt)]
      have hfin : (⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩ : Fin (m' + 1)) =
          i.castSucc := Fin.ext rfl
      rw [hfin]; ring
    simp_rw [htele,
      Fin.sum_univ_eq_sum_range (fun k ↦ aoiSurvival m' p k - aoiSurvival m' p (k + 1)) m',
      Finset.sum_range_sub' (fun k ↦ aoiSurvival m' p k) m', aoiSurvival_zero]
  rw [hinit, hlast]; ring

/-- `aoiStationaryDist m' p` is a stationary distribution for `aoiTransitionMatrix m' p`. -/
theorem aoiStationaryDist_isStationaryMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    IsStationaryMeasure (aoiTransitionMatrix m' p) (aoiStationaryDist m' p) := by
  rw [isStationaryMeasure_iff]; ext j
  simp only [Matrix.vecMul, dotProduct, aoiStationaryDist_def, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  by_cases hm'0 : m' = 0
  · subst hm'0
    have hj0_eq : j = 0 := Fin.eq_zero j; subst hj0_eq
    have hsum0 : ∑ i : Fin 1, aoiStationaryUnnorm 0 p i * aoiTransitionMatrix 0 p i 0 =
        aoiStationaryUnnorm 0 p 0 * aoiTransitionMatrix 0 p 0 0 := Fin.sum_univ_one _
    rw [hsum0, aoiTransitionMatrix_apply]
    simp only [Fin.val_zero, lt_self_iff_false, false_and, true_and, or_true, ↓reduceIte]; ring
  · have hm' : 1 ≤ m' := Nat.pos_of_ne_zero hm'0
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      have hcol0 : ∀ i : Fin (m' + 1), aoiTransitionMatrix m' p i 0 = p i := fun i ↦ by
        rw [aoiTransitionMatrix_apply]
        have h1 : (if (0 : Fin (m' + 1)).val = 0 then p i else 0) = p i := by simp
        have h2 : (if (i.val < m' ∧ (0 : Fin (m' + 1)).val = i.val + 1) ∨
            (i.val = m' ∧ (0 : Fin (m' + 1)).val = m') then 1 - p i else 0) = 0 := by
          rw [ite_eq_right_iff]; intro h; simp only [Fin.val_zero] at h; omega
        rw [h1, h2, add_zero]
      simp_rw [hcol0]
      rw [aoiStationaryUnnorm_mul_probs_sum m' hp_pos.ne', aoiStationaryUnnorm_def]
      simp [show (0 : ℕ) < m' by omega, aoiSurvival_zero]
    · by_cases hjm : j.val < m'
      · let prev : Fin (m' + 1) := ⟨j.val - 1, by omega⟩
        have hcol : ∀ i : Fin (m' + 1),
            aoiStationaryUnnorm m' p i * aoiTransitionMatrix m' p i j =
              if i = prev then aoiStationaryUnnorm m' p prev * (1 - p prev) else 0 := fun i ↦ by
          rw [aoiTransitionMatrix_apply]
          have h1 : (if j.val = 0 then p i else 0) = 0 := by simp [hj0]
          have hcond : ((i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')) ↔
              i = prev := by rw [Fin.ext_iff]; dsimp only [prev]; omega
          rw [h1, zero_add]
          by_cases hi : i = prev
          · subst hi; simp [hcond]
          · simp [hcond, hi]
        simp_rw [hcol]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hprev_lt : prev.val < m' := by dsimp only [prev]; omega
        rw [aoiStationaryUnnorm_def, aoiStationaryUnnorm_def]
        simp only [hprev_lt, hjm, ↓reduceIte]
        rw [show j.val = prev.val + 1 by dsimp only [prev]; omega,
          aoiSurvival_succ m' p (Nat.le_of_lt hprev_lt)]
      · let prev : Fin (m' + 1) := ⟨m' - 1, by omega⟩
        let last : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
        have hne_pl : prev ≠ last := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [prev, last] at hv; omega
        have hcol : ∀ i : Fin (m' + 1),
            aoiStationaryUnnorm m' p i * aoiTransitionMatrix m' p i j =
              (if i = prev then aoiStationaryUnnorm m' p prev * (1 - p prev) else 0) +
                (if i = last then aoiStationaryUnnorm m' p last * (1 - p last) else 0) :=
          fun i ↦ by
          rw [aoiTransitionMatrix_apply]
          have h1 : (if j.val = 0 then p i else 0) = 0 := by simp [hj0]
          have hcond : ((i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')) ↔
              (i = prev ∨ i = last) := by
            have := j.isLt; rw [Fin.ext_iff, Fin.ext_iff]; dsimp only [prev, last]; omega
          rw [h1, zero_add]
          by_cases hip : i = prev
          · subst hip; simp [hcond, hne_pl]
          · by_cases hil : i = last
            · subst hil; simp [hcond, hip]
            · simp [hcond, hip, hil]
        simp_rw [hcol, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hprev_lt : prev.val < m' := by dsimp only [prev]; omega
        have hlast_not : ¬ last.val < m' := by dsimp only [last]; omega
        rw [aoiStationaryUnnorm_def, aoiStationaryUnnorm_def, aoiStationaryUnnorm_def]
        simp only [hprev_lt, hlast_not, hjm, ↓reduceIte]
        have hsurv : aoiSurvival m' p prev.val * (1 - p prev) = aoiSurvival m' p m' := by
          rw [← aoiSurvival_succ m' p (Nat.le_of_lt hprev_lt)]
          congr 1; dsimp only [prev]; omega
        rw [hsurv]; have hp_last : p last ≠ 0 := hp_pos.ne'
        field_simp [hp_last]; ring

/-- `aoiStationaryDist m' p` equals `huni.stationary` for any unichain witness `huni` of
`aoiTransitionMatrix m' p`. -/
theorem aoiStationaryDist_eq_stationary (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩)
    (huni : (aoiTransitionMatrix m' p).IsUnichain) :
    aoiStationaryDist m' p = huni.stationary :=
  huni.eq_stationary (aoiStationaryDist_isProbDist m' hp hp_pos)
    (aoiStationaryDist_isStationaryMeasure m' hp hp_pos)

/-- `aoiStationaryDist m' p` equals the unique unichain stationary distribution
`(aoiTransitionMatrix_isUnichain m' hp hp_pos).stationary`. -/
theorem aoiStationaryDist_eq_unichain_stationary (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    aoiStationaryDist m' p = (aoiTransitionMatrix_isUnichain m' hp hp_pos).stationary :=
  aoiStationaryDist_eq_stationary m' hp hp_pos (aoiTransitionMatrix_isUnichain m' hp hp_pos)

/-- The average selection probability `aoiAvgSelectionProb m' p π` lies in `[0, 1]` whenever
`p` takes values in `[0, 1]` and `π` is a probability distribution on `Fin (m' + 1)`. -/
theorem aoiAvgSelectionProb_mem_Icc {m' : ℕ} {p π : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hπ : IsProbDist π) :
    aoiAvgSelectionProb m' p π ∈ Set.Icc 0 1 := by
  rw [aoiAvgSelectionProb_def]; rw [isProbDist_iff] at hπ
  refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.1 a) (hp a).1, ?_⟩
  exact (Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hπ.1 a) (hp a).2).trans_eq hπ.2

/-- Steady-state average selection probability identity `p_avg = π_0` for `1 ≤ m'`. -/
theorem aoiAvgSelectionProb_eq_stationary_zero {m' : ℕ} (hm' : 1 ≤ m')
    {p : Fin (m' + 1) → ℝ} (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    aoiAvgSelectionProb m' p (aoiStationaryDist m' p) = aoiStationaryDist m' p 0 := by
  rw [aoiAvgSelectionProb_def, aoiStationaryDist_zero_eq hm' p]
  simp_rw [aoiStationaryDist_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div, aoiStationaryUnnorm_mul_probs_sum m' hp_pos.ne']

end AoIMarkovChain

/-! ### Inter-Selection Return-Time Distribution and Moments -/

section ReturnTimeDistribution

/-- Every return-time probability mass `aoiReturnTimeMass m' p k` is nonnegative when
`∀ a, p a ∈ [0, 1]`. -/
theorem aoiReturnTimeMass_nonneg (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (k : ℕ) : 0 ≤ aoiReturnTimeMass m' p k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [aoiReturnTimeMass_succ]; split_ifs with hk
    · exact mul_nonneg (aoiSurvival_nonneg m' hp k) (hp _).1
    · exact mul_nonneg
        (mul_nonneg (aoiSurvival_nonneg m' hp m') (pow_nonneg (sub_nonneg.mpr (hp _).2) _))
        (hp _).1

/-- Prefix sum of `aoiReturnTimeMass` up to `m'` equals `1 - aoiSurvival m' p m'`. -/
theorem aoiReturnTimeMass_prefix_sum (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    ∑ j ∈ Finset.range m', aoiReturnTimeMass m' p (j + 1) = 1 - aoiSurvival m' p m' := by
  have hterm : ∀ j ∈ Finset.range m',
      aoiReturnTimeMass m' p (j + 1) = aoiSurvival m' p j - aoiSurvival m' p (j + 1) := by
    intro j hj; have hj_lt : j < m' := Finset.mem_range.mp hj
    rw [aoiReturnTimeMass_succ]; simp only [hj_lt, ↓reduceDIte]
    rw [aoiSurvival_succ m' p hj_lt.le]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k ↦ aoiSurvival m' p k) m',
    aoiSurvival_zero]

/-- `aoiReturnTimeMass m' p` has total sum `1` over `ℕ` when `∀ a, p a ∈ [0, 1]` and
`0 < p m'`. -/
theorem hasSum_aoiReturnTimeMass (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    HasSum (aoiReturnTimeMass m' p) 1 := by
  rw [← hasSum_nat_add_iff' (m' + 1)]
  have hprefix : ∑ i ∈ Finset.range (m' + 1), aoiReturnTimeMass m' p i =
      1 - aoiSurvival m' p m' := by
    rw [Finset.sum_range_succ', aoiReturnTimeMass_zero, add_zero, aoiReturnTimeMass_prefix_sum]
  rw [hprefix, sub_sub_cancel]
  have htail : (fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1))) =
      fun t : ℕ ↦ (aoiSurvival m' p m' * p ⟨m', Nat.lt_succ_self m'⟩) *
        (1 - p ⟨m', Nat.lt_succ_self m'⟩) ^ t := by
    ext t; have hge : ¬ (t + m' < m') := by omega
    rw [show t + (m' + 1) = (t + m') + 1 by omega, aoiReturnTimeMass_succ]
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; ring
  rw [htail]
  have hgeom :=
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr (hp _).2) (sub_lt_self 1 hp_pos)).mul_left
      (aoiSurvival m' p m' * p ⟨m', Nat.lt_succ_self m'⟩)
  have hval : (aoiSurvival m' p m' * p ⟨m', Nat.lt_succ_self m'⟩) *
      (1 - (1 - p ⟨m', Nat.lt_succ_self m'⟩))⁻¹ = aoiSurvival m' p m' := by
    have hp_ne : p ⟨m', Nat.lt_succ_self m'⟩ ≠ 0 := hp_pos.ne'; field_simp [hp_ne]; ring
  rwa [hval] at hgeom

/-- Probability mass function `PMF ℕ` of the AoI inter-selection return time `X ≥ 1`. -/
noncomputable def aoiReturnTimePMF (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (aoiReturnTimeMass m' p k), by
    let f : ℕ → ℝ≥0 := fun k ↦ ⟨aoiReturnTimeMass m' p k, aoiReturnTimeMass_nonneg m' hp k⟩
    have hf_ennreal : HasSum (fun k ↦ (f k : ℝ≥0∞)) 1 :=
      ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp (hasSum_aoiReturnTimeMass m' hp hp_pos))
    exact hf_ennreal.congr_fun fun k ↦
      ENNReal.ofReal_eq_coe_nnreal (aoiReturnTimeMass_nonneg m' hp k)⟩

/-- Unapplied coercion equality for `aoiReturnTimePMF`. -/
theorem aoiReturnTimePMF_def (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    (aoiReturnTimePMF m' hp hp_pos : ℕ → ℝ≥0∞) =
      fun k ↦ ENNReal.ofReal (aoiReturnTimeMass m' p k) := by rfl

/-- Evaluation of `aoiReturnTimePMF` at `k : ℕ`. -/
@[simp]
theorem aoiReturnTimePMF_apply (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) (k : ℕ) :
    aoiReturnTimePMF m' hp hp_pos k = ENNReal.ofReal (aoiReturnTimeMass m' p k) := by rfl

/-- Probability measure on `ℕ` associated with `aoiReturnTimePMF`. -/
noncomputable def aoiReturnTimeMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) : Measure ℕ :=
  (aoiReturnTimePMF m' hp hp_pos).toMeasure

/-- Definitional equality for `aoiReturnTimeMeasure`. -/
theorem aoiReturnTimeMeasure_def (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    aoiReturnTimeMeasure m' hp hp_pos = (aoiReturnTimePMF m' hp hp_pos).toMeasure := by rfl

/-- `aoiReturnTimeMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_aoiReturnTimeMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    IsProbabilityMeasure (aoiReturnTimeMeasure m' hp hp_pos) := by
  rw [aoiReturnTimeMeasure_def]; infer_instance

/-- Singleton measure of `{k}` under `aoiReturnTimeMeasure`. -/
@[simp]
theorem aoiReturnTimeMeasure_singleton (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) (k : ℕ) :
    aoiReturnTimeMeasure m' hp hp_pos {k} = ENNReal.ofReal (aoiReturnTimeMass m' p k) := by
  rw [aoiReturnTimeMeasure_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k),
    aoiReturnTimePMF_apply]

/-- Real-valued singleton measure of `{k}` under `aoiReturnTimeMeasure`. -/
@[simp]
theorem aoiReturnTimeMeasure_real_singleton (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) (k : ℕ) :
    (aoiReturnTimeMeasure m' hp hp_pos).real {k} = aoiReturnTimeMass m' p k := by
  rw [Measure.real_def, aoiReturnTimeMeasure_singleton,
    ENNReal.toReal_ofReal (aoiReturnTimeMass_nonneg m' hp k)]

private lemma hasSum_tail_cast_mul (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    HasSum (fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ))
      (aoiSurvival m' p m' * ((m' : ℝ) + 1 / p ⟨m', Nat.lt_succ_self m'⟩)) := by
  let pEnd : ℝ := p ⟨m', Nat.lt_succ_self m'⟩
  let q : ℝ := aoiSurvival m' p m'
  let r : ℝ := 1 - pEnd
  have hr_abs : |r| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hp _).2)]; exact sub_lt_self 1 hp_pos
  have hlin := ((hasSum_geometric_of_abs_lt_one hr_abs).mul_left (((m' : ℝ) + 1) * q * pEnd)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr_abs).mul_left (q * pEnd))
  have hfun : (fun t : ℕ ↦ ((m' : ℝ) + 1) * q * pEnd * r ^ t + q * pEnd * ((t : ℝ) * r ^ t)) =
      fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ) := by
    ext t; have hge : ¬ (t + m' < m') := by omega
    rw [show t + (m' + 1) = (t + m') + 1 by omega, aoiReturnTimeMass_succ]
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; push_cast; dsimp only [pEnd, q, r]; ring
  rw [hfun] at hlin
  have hval : ((m' : ℝ) + 1) * q * pEnd * (1 - r)⁻¹ + q * pEnd * (r / (1 - r) ^ 2) =
      q * ((m' : ℝ) + 1 / pEnd) := by
    have hp_ne : pEnd ≠ 0 := hp_pos.ne'
    have h1r : 1 - r = pEnd := by dsimp only [r]; ring
    rw [h1r]; dsimp only [r]; field_simp [hp_ne]; ring
  rwa [hval] at hlin

private lemma hasSum_tail_sq_mul (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    HasSum (fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ) ^ 2)
      (aoiSurvival m' p m' * ((m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) *
        (1 / p ⟨m', Nat.lt_succ_self m'⟩) + 2 * (1 / p ⟨m', Nat.lt_succ_self m'⟩) ^ 2)) := by
  let pEnd : ℝ := p ⟨m', Nat.lt_succ_self m'⟩
  let q : ℝ := aoiSurvival m' p m'
  let r : ℝ := 1 - pEnd
  have hr_abs : |r| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hp _).2)]; exact sub_lt_self 1 hp_pos
  have hcomb := (((hasSum_geometric_of_abs_lt_one hr_abs).mul_left
    (((m' : ℝ) + 1) ^ 2 * q * pEnd)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr_abs).mul_left
      (2 * ((m' : ℝ) + 1) * q * pEnd))).add
    ((hasSum_sq_mul_geometric_of_norm_lt_one hr_abs).mul_left (q * pEnd))
  have hfun : (fun t : ℕ ↦ (((m' : ℝ) + 1) ^ 2 * q * pEnd * r ^ t +
      2 * ((m' : ℝ) + 1) * q * pEnd * ((t : ℝ) * r ^ t)) +
      q * pEnd * ((t : ℝ) ^ 2 * r ^ t)) =
      fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ) ^ 2 := by
    ext t; have hge : ¬ (t + m' < m') := by omega
    rw [show t + (m' + 1) = (t + m') + 1 by omega, aoiReturnTimeMass_succ]
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; push_cast; dsimp only [pEnd, q, r]; ring
  rw [hfun] at hcomb
  have hval : (((m' : ℝ) + 1) ^ 2 * q * pEnd * (1 - r)⁻¹ +
      2 * ((m' : ℝ) + 1) * q * pEnd * (r / (1 - r) ^ 2)) +
      q * pEnd * (r * (1 + r) / (1 - r) ^ 3) =
      q * ((m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) * (1 / pEnd) + 2 * (1 / pEnd) ^ 2) := by
    have hp_ne : pEnd ≠ 0 := hp_pos.ne'
    have h1r : 1 - r = pEnd := by dsimp only [r]; ring
    rw [h1r]; dsimp only [r]; field_simp [hp_ne]; ring
  rwa [hval] at hcomb

private lemma integrable_of_summable_mass_mul {f : ℕ → ℝ} (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩)
    (hsum : Summable (fun k : ℕ ↦ aoiReturnTimeMass m' p k * ‖f k‖)) :
    Integrable f (aoiReturnTimeMeasure m' hp hp_pos) := by
  have : IsProbabilityMeasure (aoiReturnTimeMeasure m' hp hp_pos) :=
    isProbabilityMeasure_aoiReturnTimeMeasure m' hp hp_pos
  have hm : aoiReturnTimeMeasure m' hp hp_pos =
      Measure.sum (fun k : ℕ ↦ aoiReturnTimeMeasure m' hp hp_pos {k} • Measure.dirac k) :=
    (Measure.sum_smul_dirac (aoiReturnTimeMeasure m' hp hp_pos)).symm
  rw [hm]; refine integrable_sum_dirac (fun k ↦ measure_ne_top _ _) ?_
  simpa only [Measure.real_def, aoiReturnTimeMeasure_singleton,
    ENNReal.toReal_ofReal (aoiReturnTimeMass_nonneg m' hp _)] using hsum

/-- The real cast `fun x : ℕ ↦ (x : ℝ)` is integrable under `aoiReturnTimeMeasure`. -/
theorem integrable_cast_aoiReturnTimeMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (aoiReturnTimeMeasure m' hp hp_pos) := by
  refine integrable_of_summable_mass_mul m' hp hp_pos ?_
  rw [← summable_nat_add_iff (m' + 1)]
  have hcongr :
      (fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ‖((t + (m' + 1) : ℕ) : ℝ)‖) =
        fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ) := by
    ext t; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [hcongr]; exact (hasSum_tail_cast_mul m' hp hp_pos).summable

/-- The squared real cast `fun x : ℕ ↦ (x : ℝ) ^ 2` is integrable under `aoiReturnTimeMeasure`. -/
theorem integrable_sq_cast_aoiReturnTimeMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (aoiReturnTimeMeasure m' hp hp_pos) := by
  refine integrable_of_summable_mass_mul m' hp hp_pos ?_
  rw [← summable_nat_add_iff (m' + 1)]
  have hcongr :
      (fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ‖((t + (m' + 1) : ℕ) : ℝ) ^ 2‖) =
        fun t : ℕ ↦ aoiReturnTimeMass m' p (t + (m' + 1)) * ((t + (m' + 1) : ℕ) : ℝ) ^ 2 := by
    ext t; rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [hcongr]; exact (hasSum_tail_sq_mul m' hp hp_pos).summable

/-- `fun x : ℕ ↦ (x : ℝ)` belongs to `L^2(aoiReturnTimeMeasure)`. -/
theorem memLp_two_cast_aoiReturnTimeMeasure (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    MemLp (fun x : ℕ ↦ (x : ℝ)) 2 (aoiReturnTimeMeasure m' hp hp_pos) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_sq_cast_aoiReturnTimeMeasure m' hp hp_pos)

/-- Tail decomposition of the first moment of `aoiReturnTimeMeasure` in terms of
`aoiReturnTimeMass` and `aoiSurvival m' p m'`. -/
theorem aoiReturnTime_mean_tail_form (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hp hp_pos =
      (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * aoiReturnTimeMass m' p (j + 1)) +
        aoiSurvival m' p m' * ((m' : ℝ) + 1 / p ⟨m', Nat.lt_succ_self m'⟩) := by
  rw [integral_countable (integrable_cast_aoiReturnTimeMeasure m' hp hp_pos)]
  have hterm : (fun x : ℕ ↦ (aoiReturnTimeMeasure m' hp hp_pos).real {x} • (x : ℝ)) =
      fun x : ℕ ↦ aoiReturnTimeMass m' p x * (x : ℝ) := by
    ext x; rw [smul_eq_mul, aoiReturnTimeMeasure_real_singleton]
  rw [hterm]
  have htail := hasSum_tail_cast_mul m' hp hp_pos
  rw [← add_sub_cancel_right (aoiSurvival m' p m' * ((m' : ℝ) + 1 / p ⟨m', Nat.lt_succ_self m'⟩))
    (∑ i ∈ Finset.range (m' + 1), aoiReturnTimeMass m' p i * (i : ℝ))] at htail
  have hfull := (hasSum_nat_add_iff' (m' + 1)).mp htail
  rw [hfull.tsum_eq, Finset.sum_range_succ', aoiReturnTimeMass_zero, Nat.cast_zero, mul_zero,
    add_zero]
  have hswap : ∑ j ∈ Finset.range m', aoiReturnTimeMass m' p (j + 1) * ((j + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * aoiReturnTimeMass m' p (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hswap]; ring

/-- Mean return-time identity `E[X] = aoiNormConst m' p`. -/
theorem aoiReturnTime_mean_eq_aoiNormConst (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hp hp_pos = aoiNormConst m' p := by
  rw [aoiReturnTime_mean_tail_form m' hp hp_pos, aoiNormConst_eq_sum_range]
  have hprefix : ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * aoiReturnTimeMass m' p (j + 1) =
      (∑ j ∈ Finset.range m', aoiSurvival m' p j) - (m' : ℝ) * aoiSurvival m' p m' := by
    have hsplit : ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * aoiReturnTimeMass m' p (j + 1) =
        ∑ j ∈ Finset.range m',
          ((j : ℝ) * aoiSurvival m' p j - ((j + 1 : ℕ) : ℝ) * aoiSurvival m' p (j + 1) +
            aoiSurvival m' p j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_lt : j < m' := Finset.mem_range.mp hj
        rw [aoiReturnTimeMass_succ]; simp only [hj_lt, ↓reduceDIte]
        rw [aoiSurvival_succ m' p hj_lt.le]; push_cast; ring
    rw [hsplit, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k ↦ (k : ℝ) * aoiSurvival m' p k) m']
    simp only [Nat.cast_zero, zero_mul]; ring
  rw [hprefix]; ring

/-- For `1 ≤ m'`, the mean inter-selection return time equals `1 / π_0`. -/
theorem aoiReturnTime_mean_eq_inv_stationary_zero {m' : ℕ} (hm' : 1 ≤ m')
    {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hp hp_pos = 1 / aoiStationaryDist m' p 0 := by
  rw [aoiReturnTime_mean_eq_aoiNormConst m' hp hp_pos, aoiStationaryDist_zero_eq hm' p,
    one_div_one_div]

/-- Tail decomposition of the second moment `E[X^2]` of `aoiReturnTimeMeasure`. -/
theorem aoiReturnTime_secondMoment_tail_form (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∫ x : ℕ, (x : ℝ) ^ 2 ∂aoiReturnTimeMeasure m' hp hp_pos =
      (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * aoiReturnTimeMass m' p (j + 1)) +
        aoiSurvival m' p m' * ((m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) *
          (1 / p ⟨m', Nat.lt_succ_self m'⟩) + 2 * (1 / p ⟨m', Nat.lt_succ_self m'⟩) ^ 2) := by
  rw [integral_countable (integrable_sq_cast_aoiReturnTimeMeasure m' hp hp_pos)]
  have hterm : (fun x : ℕ ↦ (aoiReturnTimeMeasure m' hp hp_pos).real {x} • (x : ℝ) ^ 2) =
      fun x : ℕ ↦ aoiReturnTimeMass m' p x * (x : ℝ) ^ 2 := by
    ext x; rw [smul_eq_mul, aoiReturnTimeMeasure_real_singleton]
  rw [hterm]
  have htail := hasSum_tail_sq_mul m' hp hp_pos
  rw [← add_sub_cancel_right
    (aoiSurvival m' p m' * ((m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) *
      (1 / p ⟨m', Nat.lt_succ_self m'⟩) + 2 * (1 / p ⟨m', Nat.lt_succ_self m'⟩) ^ 2))
    (∑ i ∈ Finset.range (m' + 1), aoiReturnTimeMass m' p i * (i : ℝ) ^ 2)] at htail
  have hfull := (hasSum_nat_add_iff' (m' + 1)).mp htail
  rw [hfull.tsum_eq, Finset.sum_range_succ']
  simp only [aoiReturnTimeMass_zero, zero_mul, add_zero]
  have hswap : ∑ j ∈ Finset.range m', aoiReturnTimeMass m' p (j + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 =
      ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * aoiReturnTimeMass m' p (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hswap]; ring

/-- Closed-form second moment `E[X^2]` of `aoiReturnTimeMeasure` in terms of `aoiSurvival` and
`1 / p m'`. -/
theorem aoiReturnTime_secondMoment_eq (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    ∫ x : ℕ, (x : ℝ) ^ 2 ∂aoiReturnTimeMeasure m' hp hp_pos =
      (∑ j ∈ Finset.range m', (2 * (j : ℝ) + 1) * aoiSurvival m' p j) +
        ((2 * (m' : ℝ) - 1) * (1 / p ⟨m', Nat.lt_succ_self m'⟩) +
          2 * (1 / p ⟨m', Nat.lt_succ_self m'⟩) ^ 2) * aoiSurvival m' p m' := by
  rw [aoiReturnTime_secondMoment_tail_form m' hp hp_pos]
  have hprefix : ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * aoiReturnTimeMass m' p (j + 1) =
      (∑ j ∈ Finset.range m', (2 * (j : ℝ) + 1) * aoiSurvival m' p j) -
        (m' : ℝ) ^ 2 * aoiSurvival m' p m' := by
    have hsplit : ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * aoiReturnTimeMass m' p (j + 1) =
        ∑ j ∈ Finset.range m',
          ((j : ℝ) ^ 2 * aoiSurvival m' p j - ((j + 1 : ℕ) : ℝ) ^ 2 * aoiSurvival m' p (j + 1) +
            (2 * (j : ℝ) + 1) * aoiSurvival m' p j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_lt : j < m' := Finset.mem_range.mp hj
        rw [aoiReturnTimeMass_succ]; simp only [hj_lt, ↓reduceDIte]
        rw [aoiSurvival_succ m' p hj_lt.le]; push_cast; ring
    rw [hsplit, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k ↦ (k : ℝ) ^ 2 * aoiSurvival m' p k) m']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    ring
  rw [hprefix]; ring

/-- Closed-form variance `Var[X]` of `aoiReturnTimeMeasure` in terms of `aoiSurvival`,
`1 / p m'`, and `aoiNormConst`. -/
theorem aoiReturnTime_variance_eq (m' : ℕ) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩) :
    Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos] =
      (∑ j ∈ Finset.range m', (2 * (j : ℝ) + 1) * aoiSurvival m' p j) +
        ((2 * (m' : ℝ) - 1) * (1 / p ⟨m', Nat.lt_succ_self m'⟩) +
          2 * (1 / p ⟨m', Nat.lt_succ_self m'⟩) ^ 2) * aoiSurvival m' p m' -
        (aoiNormConst m' p) ^ 2 := by
  have hprob : IsProbabilityMeasure (aoiReturnTimeMeasure m' hp hp_pos) :=
    isProbabilityMeasure_aoiReturnTimeMeasure m' hp hp_pos
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_cast_aoiReturnTimeMeasure m' hp hp_pos)]
  simp only [Pi.pow_apply]
  rw [aoiReturnTime_secondMoment_eq m' hp hp_pos, aoiReturnTime_mean_eq_aoiNormConst m' hp hp_pos]

end ReturnTimeDistribution

end Papers.arxiv_2505_05099
