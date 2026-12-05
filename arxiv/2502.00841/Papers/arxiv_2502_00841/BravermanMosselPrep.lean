module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Kernel.IndepFun
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic and Combinatorial Foundations for Braverman–Mossel (`theo:log`)

This module provides the model-invariance, Hoeffding concentration, local-move cut-crossing,
window-sorting, and Lehmer-code inversion-sum machinery used to prove Theorem 2 (`theo:log`) and
Theorem 1 (`theorem:mainbraverman`) unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2502_00841.QueryMatrix.restrict`: restriction of a query matrix along an
  embedding `Fin m ↪ Fin n`.
- `Papers.arxiv_2502_00841.UpperPair`: upper-triangular index pairs
  `{p : Fin n × Fin n // p.1 < p.2}`.
- `Papers.arxiv_2502_00841.crossLeft` / `crossRight`: elements crossing cut `k` in a permutation.
- `Papers.arxiv_2502_00841.listInvPairs`: inverted upper-triangular pairs of a list.
- `Papers.arxiv_2502_00841.orderings`: all duplicate-free lists enumerating a finite set `W`.

## Main results

- `Papers.arxiv_2502_00841.IsNoisyPredictionModel.relabel` and `.restrict_one`: invariance of
  the noisy prediction model under permutation relabeling and monotone subset restriction.
- `Papers.arxiv_2502_00841.hoeffding_query_sum_le`: Hoeffding concentration for sums of
  independent pairwise prediction queries.
- `Papers.arxiv_2502_00841.sum_diff_interval_le_cross`: symmetric-difference comparison between
  value intervals and position intervals via boundary cut-crossing counts.
- `Papers.arxiv_2502_00841.sum_listInvPairs_le_zero_of_isSOptimal`: window-sorting optimality
  inequality for `s`-optimal permutations.
- `Papers.arxiv_2502_00841.sum_rpow_card_listInvPairs_le`: sub-exponential generating-function
  bound over all orderings of `W` via Lehmer-code injectivity.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Query Matrix Restriction and Model Invariance -/

/-- Restrict a query matrix on `Fin n` to a subset of size `m` via an injective map
`e : Fin m ↪ Fin n`. -/
def QueryMatrix.restrict {n m : ℕ} (e : Fin m ↪ Fin n) (q : QueryMatrix n) : QueryMatrix m where
  val i j := q.val (e i) (e j)
  antisymm i j := q.antisymm (e i) (e j)
  pm_one i j hij := q.pm_one (e i) (e j) (fun h ↦ hij (e.injective h))

@[simp]
theorem QueryMatrix.restrict_val {n m : ℕ} (e : Fin m ↪ Fin n) (q : QueryMatrix n)
    (i j : Fin m) : (q.restrict e).val i j = q.val (e i) (e j) := by
  rfl

/-- Upper-triangular pair type `{p : Fin n × Fin n // p.1 < p.2}`. -/
abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Helper: independence of transformed upper-triangular query entries under any injective
`e : Fin m ↪ Fin n`. -/
private theorem iIndepFun_query_reindexed {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} {q : Ω → QueryMatrix n}
    (hindep : iIndepFun (fun p : UpperPair n ↦ fun ω ↦ (q ω).val p.1.1 p.1.2) μ)
    (e : Fin m ↪ Fin n) :
    iIndepFun (fun p : UpperPair m ↦ fun ω ↦ (q ω).val (e p.1.1) (e p.1.2)) μ := by
  let φ : UpperPair m → UpperPair n := fun p ↦
    if h : e p.1.1 < e p.1.2 then ⟨(e p.1.1, e p.1.2), h⟩
    else ⟨(e p.1.2, e p.1.1),
      lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ p.2.ne (e.injective heq).symm)⟩
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [φ] at hval
    split_ifs at hval with h₁ h₂ h₂
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hval
      exact Subtype.ext (Prod.ext (e.injective ha) (e.injective hb))
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hval
      have h1 : p₁.1.1 = p₂.1.2 := e.injective ha
      have h2 : p₁.1.2 = p₂.1.1 := e.injective hb
      exact absurd (h1 ▸ p₁.2) (not_lt.mpr (le_of_lt (h2 ▸ p₂.2)))
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hval
      have h1 : p₁.1.2 = p₂.1.1 := e.injective ha
      have h2 : p₁.1.1 = p₂.1.2 := e.injective hb
      exact absurd (h2 ▸ p₁.2) (not_lt.mpr (le_of_lt (h1 ▸ p₂.2)))
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hval
      exact Subtype.ext (Prod.ext (e.injective hb) (e.injective ha))
  have hpre := hindep.precomp hφ_inj
  let g : UpperPair m → ℤ → ℤ := fun p z ↦ if e p.1.1 < e p.1.2 then z else -z
  have hg : ∀ p, Measurable (g p) := fun p ↦ by
    dsimp only [g]
    split_ifs
    · exact measurable_id
    · exact measurable_neg
  have hcomp := Kernel.iIndepFun.comp hpre g hg
  have heq_fun : (fun p : UpperPair m ↦ g p ∘ (fun ω ↦ (q ω).val (φ p).1.1 (φ p).1.2)) =
      (fun p : UpperPair m ↦ fun ω ↦ (q ω).val (e p.1.1) (e p.1.2)) := by
    funext p ω
    dsimp only [Function.comp_apply, g, φ]
    split_ifs with hlt
    · rfl
    · exact ((q ω).antisymm (e p.1.1) (e p.1.2)).symm
  rwa [heq_fun] at hcomp

/-- Relabeling a noisy prediction model by `σStar` reduces the hidden permutation to `1`. -/
theorem IsNoisyPredictionModel.relabel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ σStar ε q) :
    IsNoisyPredictionModel μ 1 ε (fun ω ↦ (q ω).relabel σStar) where
  isProb := h.isProb
  eps_pos := h.eps_pos
  eps_lt_half := h.eps_lt_half
  measurable_entry i j := by
    simpa only [QueryMatrix.relabel_val] using h.measurable_entry (σStar i) (σStar j)
  prob_correct i j hij := by
    simpa only [QueryMatrix.relabel_val, Equiv.Perm.coe_one, id_eq] using h.prob_correct i j hij
  indep := by
    simpa only [QueryMatrix.relabel_val, Equiv.coe_toEmbedding] using
      iIndepFun_query_reindexed h.indep σStar.toEmbedding

/-- Restricting a noisy prediction model with hidden permutation `1` along any strictly monotone
embedding `e : Fin m ↪o Fin n` yields a noisy prediction model on `Fin m` with hidden permutation
`1` and the same bias `ε`. -/
theorem IsNoisyPredictionModel.restrict_one {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) (e : Fin m ↪o Fin n) :
    IsNoisyPredictionModel μ 1 ε (fun ω ↦ (q ω).restrict e.toEmbedding) where
  isProb := h.isProb
  eps_pos := h.eps_pos
  eps_lt_half := h.eps_lt_half
  measurable_entry i j := by
    simp only [QueryMatrix.restrict_val]
    exact h.measurable_entry (e i) (e j)
  prob_correct i j hij := by
    simp only [QueryMatrix.restrict_val, Equiv.Perm.coe_one, id_eq]
    exact h.prob_correct (e i) (e j) (e.strictMono hij)
  indep := by
    simpa only [QueryMatrix.restrict_val] using iIndepFun_query_reindexed h.indep e.toEmbedding

/-! ### Hoeffding Concentration for Noisy Pairwise Queries -/

private theorem integral_query_ge {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) (p : UpperPair n) :
    2 * ε ≤ ∫ ω, ((q ω).val p.1.1 p.1.2 : ℝ) ∂μ := by
  have : IsProbabilityMeasure μ := h.isProb
  let A : Set Ω := {ω | (q ω).val p.1.1 p.1.2 = 1}
  have hA : MeasurableSet A := (h.measurable_entry p.1.1 p.1.2) (measurableSet_singleton 1)
  have hrew : (fun ω ↦ ((q ω).val p.1.1 p.1.2 : ℝ)) =
      fun ω ↦ (2 : ℝ) * A.indicator (1 : Ω → ℝ) ω - 1 := by
    funext ω
    by_cases h1 : (q ω).val p.1.1 p.1.2 = 1
    · have hmem : ω ∈ A := h1
      simp [h1, Set.indicator_of_mem hmem]
      norm_num
    · have hnot : ω ∉ A := h1
      have hm1 : (q ω).val p.1.1 p.1.2 = -1 := ((q ω).val_ne_one_iff p.2.ne).mp h1
      simp [hm1, Set.indicator_of_notMem hnot]
  rw [hrew]
  have hint1 : Integrable (fun ω ↦ (2 : ℝ) * A.indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hA).const_mul 2
  have hint2 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  rw [integral_sub hint1 hint2, integral_const_mul, integral_indicator_one hA,
    integral_const, probReal_univ, one_smul]
  have hprob : (1 : ℝ) / 2 + ε ≤ μ.real A := by
    simpa only [Equiv.Perm.coe_one, id_eq] using h.prob_correct p.1.1 p.1.2 p.2
  linarith

/-- **Hoeffding bound for sums of independent pairwise queries** (`σStar = 1`): for any set `S` of
upper-triangular pairs and `t ≥ 0`, the probability that `∑_{p ∈ S} q(p) ≤ 2 ε |S| - t` is at most
`exp(-t² / (2 |S|))`. -/
theorem hoeffding_query_sum_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) (S : Finset (UpperPair n)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ p ∈ S, ((q ω).val p.1.1 p.1.2 : ℝ) ≤ 2 * ε * (S.card : ℝ) - t} ≤
      Real.exp (-t ^ 2 / (2 * (S.card : ℝ))) := by
  have : IsProbabilityMeasure μ := h.isProb
  let X : UpperPair n → Ω → ℝ := fun p ω ↦ ((q ω).val p.1.1 p.1.2 : ℝ)
  let Y : UpperPair n → Ω → ℝ := fun p ω ↦ -(X p ω - μ[X p])
  have hY_indep : iIndepFun Y μ := by
    let g : UpperPair n → ℤ → ℝ := fun p z ↦ -((z : ℝ) - μ[X p])
    have hg : ∀ p, Measurable (g p) := fun p ↦
      ((measurable_from_top.sub measurable_const).neg)
    exact Kernel.iIndepFun.comp h.indep g hg
  have hY_subG : ∀ p ∈ S, HasSubgaussianMGF (Y p) 1 μ := by
    intro p _
    have hm : AEMeasurable (X p) μ :=
      (measurable_from_top.comp (h.measurable_entry p.1.1 p.1.2)).aemeasurable
    have hb : ∀ᵐ ω ∂μ, X p ω ∈ Set.Icc (-1 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω ↦ (q ω).val_cast_mem_Icc p.1.1 p.1.2
    have hsub := hasSubgaussianMGF_of_mem_Icc hm hb
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
      ext
      norm_num
    rw [hc] at hsub
    exact hsub.neg
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG ht
  have hsub_event : {ω | ∑ p ∈ S, X p ω ≤ 2 * ε * (S.card : ℝ) - t} ⊆
      {ω | t ≤ ∑ p ∈ S, Y p ω} := by
    intro ω hω
    change ∑ p ∈ S, X p ω ≤ 2 * ε * (S.card : ℝ) - t at hω
    change t ≤ ∑ p ∈ S, -(X p ω - μ[X p])
    have hmean : 2 * ε * (S.card : ℝ) ≤ ∑ p ∈ S, μ[X p] := by
      calc 2 * ε * (S.card : ℝ)
          = ∑ _p ∈ S, (2 * ε) := by simp [mul_comm]
        _ ≤ ∑ p ∈ S, μ[X p] := Finset.sum_le_sum fun p _ ↦ integral_query_ge h p
    have hsum : ∑ p ∈ S, -(X p ω - μ[X p]) = (∑ p ∈ S, μ[X p]) - ∑ p ∈ S, X p ω := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hmeas_le : μ.real {ω | ∑ p ∈ S, X p ω ≤ 2 * ε * (S.card : ℝ) - t} ≤
      μ.real {ω | t ≤ ∑ p ∈ S, Y p ω} := measureReal_mono hsub_event
  have hsumc : ((∑ _p ∈ S, (1 : NNReal) : NNReal) : ℝ) = (S.card : ℝ) := by simp
  rw [hsumc] at htail
  exact hmeas_le.trans htail

/-- Special case `t = ε |S|`: `Pr[∑_{p ∈ S} q(p) ≤ ε |S|] ≤ exp(-ε² |S| / 2)`. -/
theorem hoeffding_query_sum_le_eps {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) (S : Finset (UpperPair n)) :
    μ.real {ω | ∑ p ∈ S, ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * (S.card : ℝ)} ≤
      Real.exp (-ε ^ 2 * (S.card : ℝ) / 2) := by
  have ht : 0 ≤ ε * (S.card : ℝ) := mul_nonneg h.eps_pos.le (Nat.cast_nonneg _)
  have h1 := hoeffding_query_sum_le h S ht
  have heq1 : 2 * ε * (S.card : ℝ) - ε * (S.card : ℝ) = ε * (S.card : ℝ) := by ring
  rw [heq1] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  by_cases hS : S.card = 0
  · simp [hS]
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hdiv : -(ε * (S.card : ℝ)) ^ 2 / (2 * (S.card : ℝ)) = -ε ^ 2 * (S.card : ℝ) / 2 := by
      field_simp
    rw [hdiv]

/-- Special case `t = 2 ε |S|`: `Pr[∑_{p ∈ S} q(p) ≤ 0] ≤ exp(-2 ε² |S|)`. -/
theorem hoeffding_query_sum_le_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) (S : Finset (UpperPair n)) :
    μ.real {ω | ∑ p ∈ S, ((q ω).val p.1.1 p.1.2 : ℝ) ≤ 0} ≤
      Real.exp (-2 * ε ^ 2 * (S.card : ℝ)) := by
  have ht : 0 ≤ 2 * ε * (S.card : ℝ) := mul_nonneg (by linarith [h.eps_pos]) (Nat.cast_nonneg _)
  have h1 := hoeffding_query_sum_le h S ht
  rw [sub_self] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  by_cases hS : S.card = 0
  · simp [hS]
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hdiv : -(2 * ε * (S.card : ℝ)) ^ 2 / (2 * (S.card : ℝ)) = -2 * ε ^ 2 * (S.card : ℝ) := by
      field_simp
    rw [hdiv]

/-! ### Deterministic Cut-Crossing and Local Move Lemmas -/

/-- Elements strictly greater than `k` placed at positions `≤ k` in `π`. -/
def crossLeft {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n ↦ k < y.val ∧ (π.symm y).val ≤ k

/-- Elements at most `k` placed at positions `> k` in `π`. -/
def crossRight {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n ↦ y.val ≤ k ∧ k < (π.symm y).val

/-- Membership characterization of `crossLeft`. -/
theorem mem_crossLeft {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ} {y : Fin n} :
    y ∈ crossLeft π k ↔ k < y.val ∧ (π.symm y).val ≤ k := by
  simp only [crossLeft, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization of `crossRight`. -/
theorem mem_crossRight {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ} {y : Fin n} :
    y ∈ crossRight π k ↔ y.val ≤ k ∧ k < (π.symm y).val := by
  simp only [crossRight, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Across every cut `k`, equally many elements cross left-to-right as right-to-left. -/
theorem card_crossLeft_eq_card_crossRight {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (crossLeft π k).card = (crossRight π k).card := by
  let A : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ y.val ≤ k
  let B : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ (π.symm y).val ≤ k
  have hcardAB : A.card = B.card := by
    have hB : B = A.image π := by
      ext y
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hy ↦ ⟨π.symm y, hy, Equiv.apply_symm_apply π y⟩,
        by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
    rw [hB, Finset.card_image_of_injective _ π.injective]
  have hL : crossLeft π k = B \ A := by
    ext y
    simp only [crossLeft, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hR : crossRight π k = A \ B := by
    ext y
    simp only [crossRight, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hL, hR]
  have h1 := Finset.card_sdiff_add_card_inter B A
  have h2 := Finset.card_sdiff_add_card_inter A B
  rw [Finset.inter_comm] at h2
  omega

/-- Cyclic shift permutation `shiftLeftCycle a b` moving position `b` leftwards to position `a`
and shifting `[a, b - 1]` right by 1 (`a ≤ b < n`). -/
private def shiftLeftCycle {n : ℕ} {a b : ℕ} (hab : a ≤ b) (hbn : b < n) : Equiv.Perm (Fin n) :=
  { toFun := fun t ↦
      if t.val = a then ⟨b, hbn⟩
      else if a < t.val ∧ t.val ≤ b then ⟨t.val - 1, by omega⟩
      else t
    invFun := fun t ↦
      if t.val = b then ⟨a, by omega⟩
      else if h2 : a ≤ t.val ∧ t.val < b then ⟨t.val + 1, by omega⟩
      else t
    left_inv := fun t ↦ by
      dsimp only
      by_cases h1 : t.val = a
      · apply Fin.ext
        simp only [h1, ↓reduceIte]
      · by_cases h2 : a < t.val ∧ t.val ≤ b
        · have hne : t.val - 1 ≠ b := by omega
          have hrg : a ≤ t.val - 1 ∧ t.val - 1 < b := by omega
          apply Fin.ext
          simp only [h1, ↓reduceIte, h2, and_self, ↓reduceDIte, hne, hrg]
          omega
        · have hne : t.val ≠ b := by omega
          have hnot : ¬(a ≤ t.val ∧ t.val < b) := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hne, hnot]
    right_inv := fun t ↦ by
      dsimp only
      by_cases h1 : t.val = b
      · apply Fin.ext
        simp only [h1, ↓reduceIte]
      · by_cases h2 : a ≤ t.val ∧ t.val < b
        · have hne : t.val + 1 ≠ a := by omega
          have hrg : a < t.val + 1 ∧ t.val + 1 ≤ b := by omega
          apply Fin.ext
          simp only [h1, ↓reduceIte, h2, and_self, ↓reduceDIte, hne, hrg]
          omega
        · have hne : t.val ≠ a := by omega
          have hnot : ¬(a < t.val ∧ t.val ≤ b) := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hne, hnot] }

private theorem shiftLeftCycle_symm_val {n a b : ℕ} (hab : a ≤ b) (hbn : b < n) (t : Fin n) :
    ((shiftLeftCycle hab hbn).symm t).val =
      if t.val = b then a
      else if a ≤ t.val ∧ t.val < b then t.val + 1
      else t.val := by
  change (if t.val = b then (⟨a, by omega⟩ : Fin n)
    else if h2 : a ≤ t.val ∧ t.val < b then ⟨t.val + 1, by omega⟩
    else t).val = _
  split_ifs <;> rfl

private theorem shiftLeftCycle_apply_val {n a b : ℕ} (hab : a ≤ b) (hbn : b < n) (t : Fin n) :
    ((shiftLeftCycle hab hbn) t).val =
      if t.val = a then b
      else if a < t.val ∧ t.val ≤ b then t.val - 1
      else t.val := by
  change (if t.val = a then (⟨b, hbn⟩ : Fin n)
    else if a < t.val ∧ t.val ≤ b then ⟨t.val - 1, by omega⟩
    else t).val = _
  split_ifs <;> rfl

private theorem inversions_shiftLeftCycle {n a b : ℕ} (hab : a ≤ b) (hbn : b < n) :
    inversions (shiftLeftCycle hab hbn) =
      (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).image
        fun i ↦ (i, (⟨b, hbn⟩ : Fin n)) := by
  ext ⟨i, j⟩
  rw [mem_inversions]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hij, hinv⟩
    have hij' : i.val < j.val := hij
    have hinv' : ((shiftLeftCycle hab hbn).symm j).val < ((shiftLeftCycle hab hbn).symm i).val :=
      hinv
    rw [shiftLeftCycle_symm_val, shiftLeftCycle_symm_val] at hinv'
    have hj : j.val = b := by
      by_contra hne
      split_ifs at hinv' <;> omega
    refine ⟨i, ?_, rfl, Fin.ext hj.symm⟩
    split_ifs at hinv' <;> omega
  · rintro ⟨i', ⟨ha, hb⟩, rfl, rfl⟩
    refine ⟨by change i'.val < b; omega, ?_⟩
    change ((shiftLeftCycle hab hbn).symm ⟨b, hbn⟩).val < ((shiftLeftCycle hab hbn).symm i').val
    rw [shiftLeftCycle_symm_val, shiftLeftCycle_symm_val]
    have hne : i'.val ≠ b := by omega
    simp only [↓reduceIte, hne, ha, hb, and_self]
    omega

private theorem inversions_shiftLeftCycle_symm {n a b : ℕ} (hab : a ≤ b) (hbn : b < n) :
    inversions (shiftLeftCycle hab hbn).symm =
      (Finset.univ.filter fun j : Fin n ↦ a < j.val ∧ j.val ≤ b).image
        fun j ↦ ((⟨a, by omega⟩ : Fin n), j) := by
  ext ⟨i, j⟩
  rw [mem_inversions]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
    Equiv.symm_symm]
  constructor
  · rintro ⟨hij, hinv⟩
    have hij' : i.val < j.val := hij
    have hinv' : (shiftLeftCycle hab hbn j).val < (shiftLeftCycle hab hbn i).val := hinv
    rw [shiftLeftCycle_apply_val, shiftLeftCycle_apply_val] at hinv'
    have hi : i.val = a := by
      by_contra hne
      split_ifs at hinv' <;> omega
    refine ⟨j, ?_, Fin.ext hi.symm, rfl⟩
    split_ifs at hinv' <;> omega
  · rintro ⟨j', ⟨ha, hb⟩, rfl, rfl⟩
    refine ⟨by change a < j'.val; omega, ?_⟩
    change (shiftLeftCycle hab hbn j').val < (shiftLeftCycle hab hbn ⟨a, by omega⟩).val
    rw [shiftLeftCycle_apply_val, shiftLeftCycle_apply_val]
    have hne : j'.val ≠ a := by omega
    simp only [↓reduceIte, hne, ha, hb, and_self]
    omega

/-- Moving an element `x` at position `b = π.symm x` leftwards to position `a ≤ b` in an
`s`-optimal permutation `π` forces `∑_{y : a ≤ π⁻¹(y) < b} q(x, y) ≤ 0`. -/
theorem sum_query_le_zero_of_isSOptimal_right {n : ℕ} {q : QueryMatrix n}
    {π : Equiv.Perm (Fin n)} (hopt : IsSOptimal q π) {x : Fin n} {a : ℕ}
    (ha : a ≤ (π.symm x).val) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < (π.symm x).val),
      q.val x y ≤ 0 := by
  set b := (π.symm x).val
  have hbn : b < n := (π.symm x).isLt
  let c := shiftLeftCycle ha hbn
  have hle : score q (π * c) ≤ score q π := hopt.le (π * c)
  have hdiff : score q π - score q (π * c) =
      2 * ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by
    have h1 : score q π = score (q.relabel π) 1 := by simp [score_relabel]
    have h2 : score q (π * c) = score (q.relabel π) c := (score_relabel q π c).symm
    rw [h1, h2, score_one_sub_score]
  have hsum_nonneg : 0 ≤ ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by omega
  have hsum_eq : ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 =
      -∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < b),
        q.val x y := by
    rw [inversions_shiftLeftCycle ha hbn, Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun i _ ↦ π i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa only [Equiv.symm_apply_apply] using hi
      · intro i₁ _ i₂ _ heq; exact π.injective heq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, Equiv.apply_symm_apply π y⟩
      · intro i _
        simp only [QueryMatrix.relabel_val]
        have hπb : π ⟨b, hbn⟩ = x := by
          have : (⟨b, hbn⟩ : Fin n) = π.symm x := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        rw [hπb, q.antisymm (π i) x]
    · intro i₁ _ i₂ _ heq
      exact (Prod.mk.inj heq).1
  omega

/-- Moving an element `x` at position `a = π.symm x` rightwards to position `b - 1` (`a < b ≤ n`)
in an `s`-optimal permutation `π` forces `∑_{y : a < π⁻¹(y) < b} q(y, x) ≤ 0`. -/
theorem sum_query_le_zero_of_isSOptimal_left {n : ℕ} {q : QueryMatrix n}
    {π : Equiv.Perm (Fin n)} (hopt : IsSOptimal q π) {x : Fin n} {b : ℕ}
    (hb : (π.symm x).val < b) (hbn : b ≤ n) :
    ∑ y ∈ Finset.univ.filter
      (fun y : Fin n ↦ (π.symm x).val < (π.symm y).val ∧ (π.symm y).val < b),
      q.val y x ≤ 0 := by
  set a := (π.symm x).val
  have hab : a ≤ b - 1 := by omega
  have hb1 : b - 1 < n := by omega
  let c := (shiftLeftCycle hab hb1).symm
  have hle : score q (π * c) ≤ score q π := hopt.le (π * c)
  have hdiff : score q π - score q (π * c) =
      2 * ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by
    have h1 : score q π = score (q.relabel π) 1 := by simp [score_relabel]
    have h2 : score q (π * c) = score (q.relabel π) c := (score_relabel q π c).symm
    rw [h1, h2, score_one_sub_score]
  have hsum_nonneg : 0 ≤ ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by omega
  have hsum_eq : ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 =
      -∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a < (π.symm y).val ∧ (π.symm y).val < b),
        q.val y x := by
    rw [inversions_shiftLeftCycle_symm hab hb1, Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simp only [Equiv.symm_apply_apply]
        omega
      · intro j₁ _ j₂ _ heq; exact π.injective heq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨π.symm y, ?_, Equiv.apply_symm_apply π y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j _
        simp only [QueryMatrix.relabel_val]
        have hπa : π ⟨a, by omega⟩ = x := by
          have : (⟨a, by omega⟩ : Fin n) = π.symm x := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        rw [hπa, q.antisymm x (π j)]
    · intro j₁ _ j₂ _ heq
      exact (Prod.mk.inj heq).2
  omega

/-- Symmetric difference bound between a value interval `F = [a, b)` and a position interval
`B = {y : a ≤ π⁻¹(y) < b}` in terms of the two boundary cut-crossing counts (`a ≥ 1`, `b ≥ 1`). -/
theorem sum_diff_interval_le_cross {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin n → ℤ)
    (hg : ∀ y, |g y| ≤ 1) {a b : ℕ} (ha : 1 ≤ a) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b), g y) -
    (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < b), g y) ≤
      2 * ((crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card : ℤ) := by
  let F := Finset.univ.filter fun y : Fin n ↦ a ≤ y.val ∧ y.val < b
  let B := Finset.univ.filter fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < b
  have hFB : F \ B ⊆ crossLeft π (a - 1) ∪ crossRight π (b - 1) := by
    intro y hy
    simp only [F, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, crossLeft, crossRight] at hy ⊢
    omega
  have hBF : B \ F ⊆ crossRight π (a - 1) ∪ crossLeft π (b - 1) := by
    intro y hy
    simp only [F, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, crossLeft, crossRight] at hy ⊢
    omega
  have hc1 : (F \ B).card ≤ (crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card := by
    calc (F \ B).card
        ≤ (crossLeft π (a - 1) ∪ crossRight π (b - 1)).card := Finset.card_le_card hFB
      _ ≤ (crossLeft π (a - 1)).card + (crossRight π (b - 1)).card := Finset.card_union_le _ _
      _ = (crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card := by
          rw [card_crossLeft_eq_card_crossRight π (b - 1)]
  have hc2 : (B \ F).card ≤ (crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card := by
    calc (B \ F).card
        ≤ (crossRight π (a - 1) ∪ crossLeft π (b - 1)).card := Finset.card_le_card hBF
      _ ≤ (crossRight π (a - 1)).card + (crossLeft π (b - 1)).card := Finset.card_union_le _ _
      _ = (crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card := by
          rw [card_crossLeft_eq_card_crossRight π (a - 1)]
  have hF_split : ∑ y ∈ F, g y = (∑ y ∈ F \ B, g y) + ∑ y ∈ F ∩ B, g y := by
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have hB_split : ∑ y ∈ B, g y = (∑ y ∈ B \ F, g y) + ∑ y ∈ B ∩ F, g y := by
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have hsub1 : ∑ y ∈ F \ B, g y ≤ ((F \ B).card : ℤ) := by
    calc ∑ y ∈ F \ B, g y ≤ ∑ _y ∈ F \ B, (1 : ℤ) :=
          Finset.sum_le_sum fun y _ ↦ (abs_le.mp (hg y)).2
      _ = ((F \ B).card : ℤ) := by simp
  have hsub2 : -((B \ F).card : ℤ) ≤ ∑ y ∈ B \ F, g y := by
    calc -((B \ F).card : ℤ) = ∑ _y ∈ B \ F, (-1 : ℤ) := by simp
      _ ≤ ∑ y ∈ B \ F, g y := Finset.sum_le_sum fun y _ ↦ (abs_le.mp (hg y)).1
  rw [hF_split, hB_split, Finset.inter_comm B F]
  have hc1' : ((F \ B).card : ℤ) ≤
      ((crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card : ℤ) := by exact_mod_cast hc1
  have hc2' : ((B \ F).card : ℤ) ≤
      ((crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card : ℤ) := by exact_mod_cast hc2
  linarith

/-! ### Window Sorting and Window-Inversion Score Bound -/

/-- Set of inverted upper-triangular element pairs `(a, b)` of a duplicate-free list `w`:
pairs with `a < b` where `b` precedes `a` in `w`. -/
def listInvPairs {n : ℕ} (w : List (Fin n)) : Finset (UpperPair n) :=
  (Finset.univ : Finset (Fin w.length × Fin w.length)).filter
      (fun p ↦ p.1 < p.2 ∧ w[p.2.val] < w[p.1.val])
    |>.attach.image fun p ↦
      ⟨(w[p.1.2.val], w[p.1.1.val]), (Finset.mem_filter.mp p.2).2.2⟩

/-- Membership characterization of `listInvPairs`. -/
theorem mem_listInvPairs {n : ℕ} {w : List (Fin n)} {r : UpperPair n} :
    r ∈ listInvPairs w ↔
      ∃ (t₁ t₂ : Fin w.length), t₁ < t₂ ∧ w[t₂.val] < w[t₁.val] ∧
        r.1 = (w[t₂.val], w[t₁.val]) := by
  simp only [listInvPairs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, Prod.exists, Subtype.ext_iff]
  constructor
  · rintro ⟨t₁, t₂, ⟨h1, h2⟩, heq⟩; exact ⟨t₁, t₂, h1, h2, heq.symm⟩
  · rintro ⟨t₁, t₂, h1, h2, heq⟩; exact ⟨t₁, t₂, ⟨h1, h2⟩, heq.symm⟩

/-- Sorting positions `[u, v]` of an `s`-optimal permutation `π` forces the sum of `q(a, b)` over
all inverted pairs of `subperm π u v` to be non-positive. -/
theorem sum_listInvPairs_le_zero_of_isSOptimal {n : ℕ} {q : QueryMatrix n}
    {π : Equiv.Perm (Fin n)} (hopt : IsSOptimal q π) {u v : ℕ} (huv : u ≤ v) (hvn : v < n) :
    ∑ p ∈ listInvPairs (subperm π u v), q.val p.1.1 p.1.2 ≤ 0 := by
  let S : Finset (Fin n) := midSet π u v
  have hScard : S.card = v + 1 - u := card_midSet π huv hvn
  let e : Fin (v + 1 - u) ↪o Fin n := S.orderEmbOfFin hScard
  let τFun : Fin n → Fin n := fun t ↦
    if h : u ≤ t.val ∧ t.val ≤ v then e ⟨t.val - u, by omega⟩ else π t
  have hτ_inj : Function.Injective τFun := by
    intro t₁ t₂ heq
    dsimp only [τFun] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hfin := e.injective heq
      exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
    · have hmem : π t₂ ∈ S := by
        rw [← heq]
        exact Finset.orderEmbOfFin_mem S hScard _
      rw [mem_midSet, Equiv.symm_apply_apply] at hmem
      exact absurd hmem h₂
    · have hmem : π t₁ ∈ S := by
        rw [heq]
        exact Finset.orderEmbOfFin_mem S hScard _
      rw [mem_midSet, Equiv.symm_apply_apply] at hmem
      exact absurd hmem h₁
    · exact π.injective heq
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_apply : ∀ t, τ t = τFun t := fun _ ↦ rfl
  let c : Equiv.Perm (Fin n) := π.symm * τ
  have hπc : π * c = τ := by ext t; simp [c]
  have hle : score q τ ≤ score q π := hopt.le τ
  have hdiff : score q π - score q τ = 2 * ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by
    have h1 : score q π = score (q.relabel π) 1 := by simp [score_relabel]
    have h2 : score q τ = score (q.relabel π) c := by rw [score_relabel, hπc]
    rw [h1, h2, score_one_sub_score]
  have hsum_nonneg : 0 ≤ ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 := by omega
  have hτ_outside : ∀ t : Fin n, ¬(u ≤ t.val ∧ t.val ≤ v) → c.symm t = t := by
    intro t ht
    have hτt : τ t = π t := by simp [hτ_apply, τFun, ht]
    have hct : c t = t := by simp [c, hτt]
    exact (Equiv.symm_apply_eq c).mpr hct.symm
  have hτ_inside : ∀ t : Fin n, u ≤ t.val ∧ t.val ≤ v →
      u ≤ (c.symm t).val ∧ (c.symm t).val ≤ v := by
    intro t ht
    have hτcs : τ (c.symm t) = π t := by
      have : π (c (c.symm t)) = π t := by simp
      rwa [← Equiv.Perm.mul_apply, hπc] at this
    by_contra hnot
    have h2 : τ (c.symm t) = π (c.symm t) := by simp [hτ_apply, τFun, hnot]
    have heq : c.symm t = t := π.injective (h2.symm.trans hτcs)
    exact hnot (heq.symm ▸ ht)
  have hτ_mono : ∀ i j : Fin n, u ≤ i.val ∧ i.val ≤ v → u ≤ j.val ∧ j.val ≤ v →
      (c.symm j < c.symm i ↔ π j < π i) := by
    intro i j hi hj
    have hci := hτ_inside i hi
    have hcj := hτ_inside j hj
    have hπi : π i = e ⟨(c.symm i).val - u, by omega⟩ := by
      have h1 : τ (c.symm i) = π i := by
        have : π (c (c.symm i)) = π i := by simp
        rwa [← Equiv.Perm.mul_apply, hπc] at this
      rw [← h1, hτ_apply]
      simp [τFun, hci]
    have hπj : π j = e ⟨(c.symm j).val - u, by omega⟩ := by
      have h1 : τ (c.symm j) = π j := by
        have : π (c (c.symm j)) = π j := by simp
        rwa [← Equiv.Perm.mul_apply, hπc] at this
      rw [← h1, hτ_apply]
      simp [τFun, hcj]
    rw [hπi, hπj, e.lt_iff_lt]
    change (c.symm j).val < (c.symm i).val ↔ (c.symm j).val - u < (c.symm i).val - u
    omega
  have hinv_eq : inversions c =
      Finset.univ.filter fun p : Fin n × Fin n ↦
        u ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ v ∧ π p.2 < π p.1 := by
    ext ⟨i, j⟩
    rw [mem_inversions]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : u ≤ i.val ∧ i.val ≤ v <;> by_cases hj : u ≤ j.val ∧ j.val ≤ v
    · rw [hτ_mono i j hi hj]
      change (i.val < j.val ∧ π j < π i) ↔ _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hi.1, h1, hj.2, h2⟩
      · rintro ⟨_, h1, _, h2⟩; exact ⟨h1, h2⟩
    · rw [hτ_outside j hj]
      have hci := hτ_inside i hi
      change (i.val < j.val ∧ j.val < (c.symm i).val) ↔ _
      omega
    · rw [hτ_outside i hi]
      have hcj := hτ_inside j hj
      change (i.val < j.val ∧ (c.symm j).val < i.val) ↔ _
      omega
    · rw [hτ_outside i hi, hτ_outside j hj]
      change (i.val < j.val ∧ j.val < i.val) ↔ _
      omega
  have hlen : (subperm π u v).length = v + 1 - u := subperm_length π huv hvn
  have hsum_neg : ∑ p ∈ inversions c, (q.relabel π).val p.1 p.2 =
      -∑ p ∈ listInvPairs (subperm π u v), q.val p.1.1 p.1.2 := by
    rw [hinv_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp ↦ ⟨(π p.2, π p.1), (Finset.mem_filter.mp hp).2.2.2.2⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_listInvPairs]
      let t₁ : Fin (subperm π u v).length := ⟨p.1.val - u, by omega⟩
      let t₂ : Fin (subperm π u v).length := ⟨p.2.val - u, by omega⟩
      have h1 : (subperm π u v)[t₁.val] = π p.1 := by
        rw [subperm_getElem π huv hvn]
        congr 1; exact Fin.ext (by dsimp only [t₁]; omega)
      have h2 : (subperm π u v)[t₂.val] = π p.2 := by
        rw [subperm_getElem π huv hvn]
        congr 1; exact Fin.ext (by dsimp only [t₂]; omega)
      refine ⟨t₁, t₂, ?_, ?_, Prod.ext h2.symm h1.symm⟩
      · change t₁.val < t₂.val; dsimp only [t₁, t₂]; omega
      · rw [h1, h2]; exact hp.2.2.2
    · intro p₁ _ p₂ _ heq
      have hval := Prod.mk.inj (congrArg Subtype.val heq)
      exact Prod.ext (π.injective hval.2) (π.injective hval.1)
    · intro r hr
      rw [mem_listInvPairs] at hr
      obtain ⟨t₁, t₂, ht12, hinv, hr_eq⟩ := hr
      let i : Fin n := ⟨u + t₁.val, by omega⟩
      let j : Fin n := ⟨u + t₂.val, by omega⟩
      have hi : (subperm π u v)[t₁.val] = π i := subperm_getElem π huv hvn t₁.val t₁.isLt
      have hj : (subperm π u v)[t₂.val] = π j := subperm_getElem π huv hvn t₂.val t₂.isLt
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, i, j]
        have hlt : t₁.val < t₂.val := ht12
        exact ⟨by omega, by omega, by omega, hi ▸ hj ▸ hinv⟩
      · apply Subtype.ext
        rw [hr_eq]
        exact Prod.ext hj.symm hi.symm
    · intro p _
      simp only [QueryMatrix.relabel_val]
      exact q.antisymm (π p.1) (π p.2)
  omega

/-! ### Lehmer Code and Sub-Exponential Inversion-Count Sum Bound -/

/-- Lehmer code of a duplicate-free list `w` of length `L`: entry `i` counts elements strictly
after index `i` that are strictly smaller than `w[i]`. -/
private def lehmerCode {n : ℕ} (w : List (Fin n)) (i : Fin w.length) : Fin w.length :=
  ⟨((Finset.univ : Finset (Fin w.length)).filter fun j ↦ i < j ∧ w[j.val] < w[i.val]).card,
    by
      have hlt : ((Finset.univ : Finset (Fin w.length)).filter
          fun j ↦ i < j ∧ w[j.val] < w[i.val]).card ≤
          (Finset.univ.erase i : Finset (Fin w.length)).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.mpr ⟨hj.1.ne', Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hlt
      have hi : i.val < w.length := i.isLt
      omega⟩

/-- The sum of the Lehmer code entries equals the number of inverted pairs of `w`. -/
private theorem sum_lehmerCode_eq_card_listInvPairs {n : ℕ} {w : List (Fin n)} (hnd : w.Nodup) :
    ∑ i : Fin w.length, (lehmerCode w i).val = (listInvPairs w).card := by
  let P := (Finset.univ : Finset (Fin w.length × Fin w.length)).filter
      fun p ↦ p.1 < p.2 ∧ w[p.2.val] < w[p.1.val]
  have h1 : ∑ i : Fin w.length, (lehmerCode w i).val = P.card := by
    have hcard : P.card = ∑ i : Fin w.length,
        ((Finset.univ : Finset (Fin w.length)).filter
          fun j ↦ i < j ∧ w[j.val] < w[i.val]).card := by
      simp only [P, Finset.card_filter, Fintype.sum_prod_type]
    exact hcard.symm
  rw [h1]
  unfold listInvPairs
  symm
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_attach
  · intro p₁ _ p₂ _ heq
    have hval := Prod.mk.inj (congrArg Subtype.val heq)
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have h2 : p₁.1.2 = p₂.1.2 := hinj hval.1
    have h1' : p₁.1.1 = p₂.1.1 := hinj hval.2
    exact Subtype.ext (Prod.ext h1' h2)

/-- Two duplicate-free lists of the same set `W` with identical Lehmer codes are equal. -/
private theorem eq_of_lehmerCode_eq {n L : ℕ} :
    ∀ {w₁ w₂ : List (Fin n)}, w₁.Nodup → w₂.Nodup → w₁.toFinset = w₂.toFinset →
      ∀ (hlen₁ : w₁.length = L) (hlen₂ : w₂.length = L),
        (∀ i : Fin L,
          (lehmerCode w₁ (i.cast hlen₁.symm)).val = (lehmerCode w₂ (i.cast hlen₂.symm)).val) →
        w₁ = w₂ := by
  induction L with
  | zero =>
    intro w₁ w₂ _ _ _ hlen₁ hlen₂ _
    rw [List.eq_nil_of_length_eq_zero hlen₁, List.eq_nil_of_length_eq_zero hlen₂]
  | succ L ih =>
    intro w₁ w₂ hnd₁ hnd₂ hset hlen₁ hlen₂ hleh
    rcases w₁ with _ | ⟨x₁, tl₁⟩
    · simp at hlen₁
    rcases w₂ with _ | ⟨x₂, tl₂⟩
    · simp at hlen₂
    have hlen₁' : tl₁.length = L := by simpa using hlen₁
    have hlen₂' : tl₂.length = L := by simpa using hlen₂
    rw [List.nodup_cons] at hnd₁ hnd₂
    have hrank : ∀ (x : Fin n) (tl : List (Fin n)) (hx : x ∉ tl) (hnd : tl.Nodup),
        (lehmerCode (x :: tl) ⟨0, Nat.succ_pos _⟩).val =
          ((x :: tl).toFinset.filter fun y ↦ y < x).card := by
      intro x tl hx hnd
      dsimp only [lehmerCode]
      refine Finset.card_bij (fun j _ ↦ (x :: tl)[j.val]) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem j.isLt), hj.2⟩
      · intro j₁ _ j₂ _ heq
        exact (List.nodup_iff_injective_getElem.mp (List.nodup_cons.mpr ⟨hx, hnd⟩)) heq
      · intro y hy
        simp only [Finset.mem_filter, List.mem_toFinset] at hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.1
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hy.2⟩
        change 0 < j
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        exact lt_irrefl x hy.2
    have h0 := hleh ⟨0, Nat.succ_pos L⟩
    have hr₁ := hrank x₁ tl₁ hnd₁.1 hnd₁.2
    have hr₂ := hrank x₂ tl₂ hnd₂.1 hnd₂.2
    have hcard_eq : ((x₁ :: tl₁).toFinset.filter fun y ↦ y < x₁).card =
        ((x₁ :: tl₁).toFinset.filter fun y ↦ y < x₂).card := by
      rw [← hr₁, hset, ← hr₂]
      exact h0
    have hx₁_mem : x₁ ∈ (x₁ :: tl₁).toFinset := by simp
    have hx₂_mem : x₂ ∈ (x₁ :: tl₁).toFinset := by rw [hset]; simp
    have hx_eq : x₁ = x₂ := by
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · exfalso
        have hss : (x₁ :: tl₁).toFinset.filter (fun y ↦ y < x₁) ⊂
            (x₁ :: tl₁).toFinset.filter (fun y ↦ y < x₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x₁, Finset.mem_filter.mpr ⟨hx₁_mem, hlt⟩,
              fun h ↦ lt_irrefl x₁ (Finset.mem_filter.mp h).2⟩
          · intro y hy
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hlt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
      · exact heq
      · exfalso
        have hss : (x₁ :: tl₁).toFinset.filter (fun y ↦ y < x₂) ⊂
            (x₁ :: tl₁).toFinset.filter (fun y ↦ y < x₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x₂, Finset.mem_filter.mpr ⟨hx₂_mem, hgt⟩,
              fun h ↦ lt_irrefl x₂ (Finset.mem_filter.mp h).2⟩
          · intro y hy
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hgt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
    subst hx_eq
    have hset_tl : tl₁.toFinset = tl₂.toFinset := by
      ext y
      have h1 : y ∈ (x₁ :: tl₁).toFinset ↔ y ∈ (x₁ :: tl₂).toFinset := by rw [hset]
      simp only [List.mem_toFinset, List.mem_cons] at h1 ⊢
      by_cases hyx : y = x₁
      · subst hyx; simp [hnd₁.1, hnd₂.1]
      · simpa [hyx] using h1
    have hleh_succ : ∀ (x : Fin n) (tl : List (Fin n)) (i : Fin tl.length),
        (lehmerCode (x :: tl) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val =
          (lehmerCode tl i).val := by
      intro x tl i
      dsimp only [lehmerCode]
      refine Finset.card_bij (fun j hj ↦ ⟨j.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : i.val + 1 < j.val := hj.1
        have := j.isLt
        simp only [List.length_cons] at this
        omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hlt : i.val + 1 < j.val := hj.1
        have hjlt : j.val < (x :: tl).length := j.isLt
        simp only [List.length_cons] at hjlt
        have hj1 : j.val - 1 < tl.length := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
        refine ⟨by change i.val < j.val - 1; omega, ?_⟩
        have hget : (x :: tl)[j.val] = tl[j.val - 1]'hj1 := by simp [hk]
        simpa only [hget, List.getElem_cons_succ] using hj.2
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have h1 : i.val + 1 < j₁.val := hj₁.1
        have h2 : i.val + 1 < j₂.val := hj₂.1
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : i.val < j.val := hj.1
        refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change i.val + 1 < j.val + 1; omega, by simpa using hj.2⟩
    have htl_eq : tl₁ = tl₂ := ih hnd₁.2 hnd₂.2 hset_tl hlen₁' hlen₂' (fun i ↦ by
      have hi := hleh ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have h1 := hleh_succ x₁ tl₁ (i.cast hlen₁'.symm)
      have h2 := hleh_succ x₁ tl₂ (i.cast hlen₂'.symm)
      simpa only [Fin.cast_mk] using h1.symm.trans (hi.trans h2))
    rw [htl_eq]

/-- All orderings (duplicate-free lists) of a finite set `W : Finset (Fin n)`. -/
def orderings {n : ℕ} (W : Finset (Fin n)) : Finset (List (Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin W.card))).image fun π ↦
    List.ofFn fun i : Fin W.card ↦ (W.orderEmbOfFin rfl) (π i)

/-- Membership characterization of `orderings W`. -/
theorem mem_orderings_iff {n : ℕ} {W : Finset (Fin n)} {w : List (Fin n)} :
    w ∈ orderings W ↔ w.Nodup ∧ w.toFinset = W := by
  let e : Fin W.card ↪o Fin n := W.orderEmbOfFin rfl
  constructor
  · intro hw
    simp only [orderings, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨π, rfl⟩ := hw
    refine ⟨List.nodup_ofFn.mpr (e.injective.comp π.injective), ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem W rfl (π i)
    · intro hx
      have hrange : Set.range e = (W : Set (Fin n)) := Finset.range_orderEmbOfFin W rfl
      have hx' : x ∈ Set.range e := hrange.symm ▸ hx
      obtain ⟨j, hj⟩ := hx'
      refine ⟨π.symm j, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hj
  · rintro ⟨hnd, rfl⟩
    have hlen : w.length = w.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have hrange : Set.range e = (w.toFinset : Set (Fin n)) :=
      Finset.range_orderEmbOfFin w.toFinset rfl
    have hex : ∀ i : Fin w.toFinset.card,
        ∃ j : Fin w.toFinset.card, e j = w[i.val]'(by have := i.isLt; omega) := by
      intro i
      have hi : i.val < w.length := by have := i.isLt; omega
      have hmem : w[i.val]'hi ∈ (w.toFinset : Set (Fin n)) :=
        List.mem_toFinset.mpr (List.getElem_mem hi)
      rw [← hrange] at hmem
      exact hmem
    let f : Fin w.toFinset.card → Fin w.toFinset.card := fun i ↦ Classical.choose (hex i)
    have hf : ∀ i : Fin w.toFinset.card, e (f i) = w[i.val]'(by have := i.isLt; omega) :=
      fun i ↦ Classical.choose_spec (hex i)
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have hi₁ : i₁.val < w.length := by have := i₁.isLt; omega
      have hi₂ : i₂.val < w.length := by have := i₂.isLt; omega
      have h1 : w[i₁.val]'hi₁ = w[i₂.val]'hi₂ := by rw [← hf i₁, ← hf i₂, heq]
      have h2 := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i₁.val, hi₁⟩) (a₂ := ⟨i₂.val, hi₂⟩) h1
      exact Fin.ext (congrArg (fun z : Fin w.length ↦ z.val) h2)
    let π : Equiv.Perm (Fin w.toFinset.card) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    simp only [orderings, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨π, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro t ht _
    simp only [List.getElem_ofFn]
    exact hf ⟨t, by simpa only [List.length_ofFn] using ht⟩

/-- **Sub-exponential inversion-count sum bound**: for any `W : Finset (Fin n)` and `r ∈ [0, 1)`,
`∑ w ∈ orderings W, r ^ (listInvPairs w).card ≤ (1 / (1 - r)) ^ W.card`. -/
theorem sum_rpow_card_listInvPairs_le {n : ℕ} (W : Finset (Fin n)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ w ∈ orderings W, r ^ (listInvPairs w).card ≤ (1 / (1 - r)) ^ W.card := by
  let L := W.card
  let code : List (Fin n) → (Fin L → Fin L) := fun w i ↦
    if h : w.length = L then (lehmerCode w (i.cast h.symm)).cast h
    else ⟨0, by have := i.isLt; omega⟩
  have hinj : Set.InjOn code (orderings W) := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hnd₁, hto₁⟩ := mem_orderings_iff.mp hw₁
    obtain ⟨hnd₂, hto₂⟩ := mem_orderings_iff.mp hw₂
    have hlen₁ : w₁.length = L := by dsimp only [L]; rw [← hto₁, List.toFinset_card_of_nodup hnd₁]
    have hlen₂ : w₂.length = L := by dsimp only [L]; rw [← hto₂, List.toFinset_card_of_nodup hnd₂]
    refine eq_of_lehmerCode_eq hnd₁ hnd₂ (hto₁.trans hto₂.symm) hlen₁ hlen₂ fun i ↦ ?_
    have hi := congrFun heq i
    simp only [code, hlen₁, hlen₂, ↓reduceDIte] at hi
    simpa only [Fin.val_cast] using congrArg Fin.val hi
  have hterm : ∀ w ∈ orderings W,
      r ^ (listInvPairs w).card = ∏ i : Fin L, r ^ (code w i).val := by
    intro w hw
    obtain ⟨hnd, hto⟩ := mem_orderings_iff.mp hw
    have hlen : w.length = L := by dsimp only [L]; rw [← hto, List.toFinset_card_of_nodup hnd]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← sum_lehmerCode_eq_card_listInvPairs hnd]
    symm
    refine Finset.sum_bij (fun i _ ↦ i.cast hlen.symm)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (fun z : Fin w.length ↦ z.val) h))
      (fun j _ ↦ ⟨j.cast hlen, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by simp [code, hlen])
  have himg : ∑ w ∈ orderings W, ∏ i : Fin L, r ^ (code w i).val =
      ∑ d ∈ (orderings W).image code, ∏ i : Fin L, r ^ (d i).val :=
    (Finset.sum_image (f := fun d : Fin L → Fin L ↦ ∏ i : Fin L, r ^ (d i).val)
      (fun w₁ hw₁ w₂ hw₂ h ↦ hinj hw₁ hw₂ h)).symm
  have hgeom_le : ∑ m : Fin L, r ^ m.val ≤ 1 / (1 - r) := by
    have hgeom : ∑ m : Fin L, r ^ m.val = ∑ m ∈ Finset.range L, r ^ m := by
      rw [Fin.sum_univ_eq_sum_range]
    rw [hgeom, geom_sum_eq hr1.ne]
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    have hnum : r ^ L - 1 = -(1 - r ^ L) := by ring
    have hden : r - 1 = -(1 - r) := by ring
    rw [hnum, hden, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 L]) hpos.le
  calc ∑ w ∈ orderings W, r ^ (listInvPairs w).card
      = ∑ w ∈ orderings W, ∏ i : Fin L, r ^ (code w i).val := Finset.sum_congr rfl hterm
    _ = ∑ d ∈ (orderings W).image code, ∏ i : Fin L, r ^ (d i).val := himg
    _ ≤ ∑ d : Fin L → Fin L, ∏ i : Fin L, r ^ (d i).val :=
        Finset.sum_le_univ_sum_of_nonneg fun d ↦
          Finset.prod_nonneg fun i _ ↦ pow_nonneg hr0 _
    _ = ∏ _i : Fin L, ∑ m : Fin L, r ^ m.val :=
        (Fintype.prod_sum (fun (_ : Fin L) (m : Fin L) ↦ r ^ m.val)).symm
    _ ≤ ∏ _i : Fin L, (1 / (1 - r)) := by
        rw [Finset.prod_const, Finset.prod_const]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _) hgeom_le _
    _ = (1 / (1 - r)) ^ L := by simp

/-- Elementary exponential bound: `exp (-x) ≤ 1 - x / 2` for `x ∈ [0, 1]`. -/
theorem exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have h3 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact h2.trans h3

end Papers.arxiv_2502_00841
