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

public import Papers.arxiv_2505_05099.AoIMarkovChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Age-of-Information Markov Transition Probabilities

Formalization of the optimal transition probabilities minimizing inter-selection return-time
variance in the `(m' + 1)`-state Age-of-Information (AoI) Markov chain subject to target
stationary selection probability `π_0 = m / n` from arXiv:2505.05099v1 (*Balancing Client
Participation in Federated Learning Using AoI*, Alireza Javani and Zhiying Wang), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05099.optMarkovProbsCase1_mem_Icc`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase1_stationary_zero`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase1_mean`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase1_var`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase1_le_var`,
  `Papers.arxiv_2505_05099.thm_optimal_general_case1`: feasibility, moment realization, and
  global variance optimality of `optMarkovProbsCase1` when `m' + 1 ≤ n / m`.
- `Papers.arxiv_2505_05099.optMarkovProbsCase2_mem_Icc`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase2_stationary_zero`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase2_mean`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase2_var`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase2_le_var`,
  `Papers.arxiv_2505_05099.thm_optimal_general_case2`: feasibility, moment realization, and
  global variance optimality of `optMarkovProbsCase2` when `n / m ≤ m'`.
- `Papers.arxiv_2505_05099.pos_last_of_isUnichain_stationary_eq_div`,
  `Papers.arxiv_2505_05099.thm_optimal_general`,
  `Papers.arxiv_2505_05099.thm_optimal_general_unichain`: combined existence and global
  return-time variance optimality over all unichain AoI Markov selection policies achieving
  stationary probability `m / n` at state `0`.
- `Papers.arxiv_2505_05099.witness_case1_five_one_two`,
  `Papers.arxiv_2505_05099.witness_case2_simulation`: concrete verified parameter instantiations
  at `(n, m, m') = (5, 1, 2)` and `(100, 15, 10)`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Optimal Markov transition probabilities and variance minimization
  (`\label{thm:optimal_general}`, `main.tex:335-360`, citing `[10901731]`).
- Concrete simulation parameter regime `n = 100, m = 15, m' = 10` (`main.tex:993`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-! ### Optimal Transition Probabilities and Variance Minimization -/

section OptimalGeneral

private lemma nat_div_le_real_div {n m : ℕ} (hm : 0 < m) :
    ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm_pos]
  exact_mod_cast Nat.div_mul_le_self n m

private lemma real_div_lt_nat_div_add_one {n m : ℕ} (hm : 0 < m) :
    (n : ℝ) / m < ((n / m : ℕ) : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_lt_iff₀ hm_pos]
  have hlt : n < (n / m + 1) * m := by
    have hmod := Nat.div_add_mod n m
    have hlt_m : n % m < m := Nat.mod_lt n hm
    nlinarith
  exact_mod_cast hlt

/-- Feasibility of `optMarkovProbsCase1 n m m'` in `[0, 1]` when `0 < m` and
`m' + 1 ≤ n / m`. -/
theorem optMarkovProbsCase1_mem_Icc {n m m' : ℕ} (hm : 0 < m) (hcase1 : m' + 1 ≤ n / m)
    (a : Fin (m' + 1)) :
    optMarkovProbsCase1 n m m' a ∈ Set.Icc 0 1 := by
  rw [optMarkovProbsCase1_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hle : (m' : ℝ) + 1 ≤ (n : ℝ) / m :=
      (by exact_mod_cast hcase1 : (m' : ℝ) + 1 ≤ ((n / m : ℕ) : ℝ)).trans (nat_div_le_real_div hm)
    have hden : 1 ≤ (n : ℝ) / m - m' := by linarith
    exact ⟨one_div_nonneg.mpr (by linarith),
      (one_div_le_one_div_of_le zero_lt_one hden).trans_eq one_div_one⟩

/-- Strict positivity of `optMarkovProbsCase1 n m m' m'` when `0 < m` and `m' + 1 ≤ n / m`. -/
theorem optMarkovProbsCase1_last_pos {n m m' : ℕ} (hm : 0 < m) (hcase1 : m' + 1 ≤ n / m) :
    0 < optMarkovProbsCase1 n m m' ⟨m', Nat.lt_succ_self m'⟩ := by
  rw [optMarkovProbsCase1_def]
  simp only [lt_self_iff_false, ↓reduceIte, one_div, inv_pos]
  have hle : (m' : ℝ) + 1 ≤ (n : ℝ) / m :=
    (by exact_mod_cast hcase1 : (m' : ℝ) + 1 ≤ ((n / m : ℕ) : ℝ)).trans (nat_div_le_real_div hm)
  linarith

private lemma optMarkovProbsCase1_survival {n m m' : ℕ} {k : ℕ} (hk : k ≤ m') :
    aoiSurvival m' (optMarkovProbsCase1 n m m') k = 1 := by
  rw [aoiSurvival_def]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs with hjk
  · rw [optMarkovProbsCase1_def]
    simp [lt_of_lt_of_le hjk hk]
  · rfl

/-- Stationary probability `π_0 = m / n` for `optMarkovProbsCase1`. -/
theorem optMarkovProbsCase1_stationary_zero {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m)
    (hmn : m ≤ n) (hcase1 : m' + 1 ≤ n / m) :
    aoiStationaryDist m' (optMarkovProbsCase1 n m m') 0 = (m : ℝ) / n := by
  have hn : 0 < n := hm.trans_le hmn
  have hle : (m' : ℝ) + 1 ≤ (n : ℝ) / m :=
    (by exact_mod_cast hcase1 : (m' : ℝ) + 1 ≤ ((n / m : ℕ) : ℝ)).trans (nat_div_le_real_div hm)
  have hden_ne : (n : ℝ) / m - m' ≠ 0 := by linarith
  have hZ : aoiNormConst m' (optMarkovProbsCase1 n m m') = (n : ℝ) / m := by
    rw [aoiNormConst_eq hm']
    have hsum : ∑ i ∈ Finset.range (m' - 1),
        aoiSurvival m' (optMarkovProbsCase1 n m m') (i + 1) = (m' : ℝ) - 1 := by
      have hcongr : ∀ i ∈ Finset.range (m' - 1),
          aoiSurvival m' (optMarkovProbsCase1 n m m') (i + 1) = 1 := fun i hi ↦
        optMarkovProbsCase1_survival (by have := Finset.mem_range.mp hi; omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub hm', Nat.cast_one]
    have hlast : optMarkovProbsCase1 n m m' ⟨m', Nat.lt_succ_self m'⟩ =
        1 / ((n : ℝ) / m - m') := by
      rw [optMarkovProbsCase1_def]
      simp
    rw [hsum, optMarkovProbsCase1_survival le_rfl, hlast, mul_one]
    field_simp [hden_ne]
    ring
  rw [aoiStationaryDist_zero_eq hm', hZ]
  field_simp [hm.ne', hn.ne']

/-- Mean return time `(n : ℝ) / m` for `optMarkovProbsCase1`. -/
theorem optMarkovProbsCase1_mean {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase1 : m' + 1 ≤ n / m) :
    ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' (optMarkovProbsCase1_mem_Icc hm hcase1)
        (optMarkovProbsCase1_last_pos hm hcase1) =
      (n : ℝ) / m := by
  have hn : 0 < n := hm.trans_le hmn
  rw [aoiReturnTime_mean_eq_inv_stationary_zero hm',
    optMarkovProbsCase1_stationary_zero hm' hm hmn hcase1]
  field_simp [hm.ne', hn.ne']

/-- Return-time variance equals `optMarkovMinVarCase1 n m m'` for `optMarkovProbsCase1`. -/
theorem optMarkovProbsCase1_var {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase1 : m' + 1 ≤ n / m) :
    Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' (optMarkovProbsCase1_mem_Icc hm hcase1)
        (optMarkovProbsCase1_last_pos hm hcase1)] =
      optMarkovMinVarCase1 n m m' := by
  have hmean := optMarkovProbsCase1_mean hm' hm hmn hcase1
  rw [aoiReturnTime_mean_eq_aoiNormConst] at hmean
  rw [aoiReturnTime_variance_eq, hmean, optMarkovMinVarCase1_def]
  have hsum : ∑ j ∈ Finset.range m',
      (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase1 n m m') j = (m' : ℝ) ^ 2 := by
    have hcongr : ∀ j ∈ Finset.range m',
        (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase1 n m m') j =
          ((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := fun j hj ↦ by
      rw [optMarkovProbsCase1_survival (Finset.mem_range.mp hj).le]
      push_cast
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ 2) m']
    simp
  have hlast : optMarkovProbsCase1 n m m' ⟨m', Nat.lt_succ_self m'⟩ =
      1 / ((n : ℝ) / m - m') := by
    rw [optMarkovProbsCase1_def]
    simp
  rw [hsum, optMarkovProbsCase1_survival le_rfl, hlast, one_div_one_div, mul_one]
  ring

/-- Global variance lower bound in the large-ratio regime `m' + 1 ≤ n / m`: every transition
probability vector `p` in `[0, 1]` with `0 < p m'` and `π_0 = m / n` has return-time variance at
least `optMarkovMinVarCase1 n m m'`. -/
theorem optMarkovProbsCase1_le_var {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase1 : m' + 1 ≤ n / m) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩)
    (hstat : aoiStationaryDist m' p 0 = (m : ℝ) / n) :
    optMarkovMinVarCase1 n m m' ≤
      Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos] := by
  have hn : 0 < n := hm.trans_le hmn
  let μ : ℝ := (n : ℝ) / m
  let δ : ℝ := μ - m'
  let q : ℝ := aoiSurvival m' p m'
  let u : ℝ := 1 / p ⟨m', Nat.lt_succ_self m'⟩
  let a : ℕ → ℝ := fun j ↦ aoiReturnTimeMass m' p (j + 1)
  have hμ_mean : ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hp hp_pos = μ := by
    rw [aoiReturnTime_mean_eq_inv_stationary_zero hm' hp hp_pos, hstat]
    dsimp only [μ]
    field_simp [hm.ne', hn.ne']
  have hδ_ge : 1 ≤ δ := by
    have h1 : (m' : ℝ) + 1 ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast hcase1
    have h2 : ((n / m : ℕ) : ℝ) ≤ μ := nat_div_le_real_div hm
    dsimp only [δ]
    linarith
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ aoiReturnTimeMass_nonneg m' hp (j + 1)
  let A : ℝ := ∑ j ∈ Finset.range m', a j
  let S : ℝ := ∑ j ∈ Finset.range m', ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) * a j
  have hA_eq : A = 1 - q := aoiReturnTimeMass_prefix_sum m' p
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (ha_nonneg j)
    have hle : ((j + 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast Finset.mem_range.mp hj
    linarith
  have hqu_eq : q * u = δ + S := by
    have hmean_tail := aoiReturnTime_mean_tail_form m' hp hp_pos
    rw [hμ_mean] at hmean_tail
    have hsum_diff : ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * a j = (m' : ℝ) * A - S := by
      dsimp only [A, S]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    change μ = (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) * a j) + q * ((m' : ℝ) + u)
      at hmean_tail
    rw [hsum_diff, hA_eq] at hmean_tail
    have hqm : q * ((m' : ℝ) + u) = q * (m' : ℝ) + q * u := by ring
    have h1q : (m' : ℝ) * (1 - q) + q * (m' : ℝ) = (m' : ℝ) := by ring
    have hμ_δ : μ - (m' : ℝ) = δ := rfl
    linarith
  have hq_pos : 0 < q := by
    by_contra hq_not
    have hq0 : q = 0 := le_antisymm (not_lt.mp hq_not) (aoiSurvival_nonneg m' hp m')
    rw [hq0, zero_mul] at hqu_eq
    linarith
  have hinv_q : 1 + A ≤ 1 / q := by
    rw [hA_eq, le_div_iff₀ hq_pos]
    nlinarith [sq_nonneg (1 - q)]
  have hquad_tail : 2 * δ ^ 2 * (1 + A) + 4 * δ * S ≤ 2 * q * u ^ 2 := by
    have h1 : 2 * q * u ^ 2 = 2 * (δ + S) ^ 2 / q := by
      field_simp [hq_pos.ne']
      nlinarith [hqu_eq]
    have h2 : (2 * δ ^ 2 + 4 * δ * S) / q ≤ 2 * (δ + S) ^ 2 / q :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg S]) hq_pos.le
    have h3 : 2 * δ ^ 2 * (1 + A) ≤ 2 * δ ^ 2 * (1 / q) :=
      mul_le_mul_of_nonneg_left hinv_q (by positivity)
    have h4 : 4 * δ * S ≤ 4 * δ * S * (1 / q) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) hS_nonneg)
        (one_le_one_div hq_pos (aoiSurvival_le_one m' hp m'))
    rw [h1]
    linarith [show (2 * δ ^ 2 + 4 * δ * S) / q = 2 * δ ^ 2 * (1 / q) + 4 * δ * S * (1 / q)
      by ring]
  have hprob : IsProbabilityMeasure (aoiReturnTimeMeasure m' hp hp_pos) :=
    isProbabilityMeasure_aoiReturnTimeMeasure m' hp hp_pos
  have hvar_eq : Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos] =
      (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * a j) +
        q * (m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) * (q * u) + 2 * q * u ^ 2 - μ ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub (memLp_two_cast_aoiReturnTimeMeasure m' hp hp_pos)]
    simp only [Pi.pow_apply]
    rw [aoiReturnTime_secondMoment_tail_form m' hp hp_pos, hμ_mean]
    change (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * a j) +
      q * ((m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) * u + 2 * u ^ 2) - μ ^ 2 = _
    ring
  have hterm_nonneg : 0 ≤ ∑ j ∈ Finset.range m',
      ((((j + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2 +
        (2 * (m' : ℝ) - 1) * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) +
        2 * δ ^ 2 + 4 * δ * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ))) * a j) := by
    refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (ha_nonneg j)
    let d : ℕ := m' - (j + 1)
    have hd_real : (d : ℝ) = (m' : ℝ) - ((j + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (Finset.mem_range.mp hj)
    have hd_quad : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
      cases d with
      | zero => simp
      | succ d => exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith)
    have hcoeff_id :
        ((j + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2 +
          (2 * (m' : ℝ) - 1) * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) +
          2 * δ ^ 2 + 4 * δ * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        (d : ℝ) * ((d : ℝ) - 1) + 2 * δ ^ 2 + 4 * δ * (d : ℝ) := by
      rw [hd_real]; ring
    rw [hcoeff_id]
    nlinarith [sq_nonneg δ, hd_quad, show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hexpand :
      (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * a j) +
        q * (m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) * (q * u) +
        (2 * δ ^ 2 * (1 + A) + 4 * δ * S) - μ ^ 2 - optMarkovMinVarCase1 n m m' =
      ∑ j ∈ Finset.range m',
        ((((j + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2 +
          (2 * (m' : ℝ) - 1) * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) +
          2 * δ ^ 2 + 4 * δ * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ))) * a j) := by
    rw [optMarkovMinVarCase1_def, hqu_eq]
    have hsum_combine :
        (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ 2 * a j) - (m' : ℝ) ^ 2 * A +
          (2 * (m' : ℝ) - 1) * S + 2 * δ ^ 2 * A + 4 * δ * S =
        ∑ j ∈ Finset.range m',
          ((((j + 1 : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2 +
            (2 * (m' : ℝ) - 1) * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ)) +
            2 * δ ^ 2 + 4 * δ * ((m' : ℝ) - ((j + 1 : ℕ) : ℝ))) * a j) := by
      dsimp only [A, S]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hqm2 : q * (m' : ℝ) ^ 2 = (m' : ℝ) ^ 2 - (m' : ℝ) ^ 2 * A := by rw [hA_eq]; ring
    have hlin1 : (2 * (m' : ℝ) - 1) * (δ + S) =
        (2 * (m' : ℝ) - 1) * δ + (2 * (m' : ℝ) - 1) * S := by ring
    have hlin2 : 2 * δ ^ 2 * (1 + A) = 2 * δ ^ 2 + 2 * δ ^ 2 * A := by ring
    have hbase : (m' : ℝ) ^ 2 + (2 * (m' : ℝ) - 1) * δ + 2 * δ ^ 2 - μ ^ 2 -
        ((n : ℝ) / m - m') * ((n : ℝ) / m - (m' + 1)) = 0 := by
      dsimp only [δ, μ]; ring
    linarith
  rw [hvar_eq]
  linarith [hquad_tail, hterm_nonneg, hexpand]

/-- For `1 ≤ m'`, `0 < m ≤ n`, and `m' + 1 ≤ n / m`, `optMarkovProbsCase1 n m m'` is a feasible
AoI selection policy achieving stationary probability `π_0 = m / n`, mean return time `n / m`,
and minimum return-time variance `optMarkovMinVarCase1 n m m'`. -/
theorem thm_optimal_general_case1 {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase1 : m' + 1 ≤ n / m) :
    (∀ a, optMarkovProbsCase1 n m m' a ∈ Set.Icc 0 1) ∧
      0 < optMarkovProbsCase1 n m m' ⟨m', Nat.lt_succ_self m'⟩ ∧
      aoiStationaryDist m' (optMarkovProbsCase1 n m m') 0 = (m : ℝ) / n ∧
      (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' (optMarkovProbsCase1_mem_Icc hm hcase1)
        (optMarkovProbsCase1_last_pos hm hcase1) = (n : ℝ) / m) ∧
      (Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' (optMarkovProbsCase1_mem_Icc hm hcase1)
        (optMarkovProbsCase1_last_pos hm hcase1)] = optMarkovMinVarCase1 n m m') ∧
      (∀ (p : Fin (m' + 1) → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1)
        (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩),
        aoiStationaryDist m' p 0 = (m : ℝ) / n →
          optMarkovMinVarCase1 n m m' ≤
            Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos]) :=
  ⟨optMarkovProbsCase1_mem_Icc hm hcase1,
    optMarkovProbsCase1_last_pos hm hcase1,
    optMarkovProbsCase1_stationary_zero hm' hm hmn hcase1,
    optMarkovProbsCase1_mean hm' hm hmn hcase1,
    optMarkovProbsCase1_var hm' hm hmn hcase1,
    fun _ hp hp_pos hstat ↦ optMarkovProbsCase1_le_var hm' hm hmn hcase1 hp hp_pos hstat⟩

/-- Feasibility of `optMarkovProbsCase2 n m m'` in `[0, 1]` when `0 < m`. -/
theorem optMarkovProbsCase2_mem_Icc {n m m' : ℕ} (hm : 0 < m) (a : Fin (m' + 1)) :
    optMarkovProbsCase2 n m m' a ∈ Set.Icc 0 1 := by
  rw [optMarkovProbsCase2_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hle := nat_div_le_real_div (n := n) hm
    have hlt := real_div_lt_nat_div_add_one (n := n) hm
    exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- `optMarkovProbsCase2 n m m' m' = 1` when `n / m ≤ m'`. -/
theorem optMarkovProbsCase2_last_eq_one {n m m' : ℕ} (hcase2 : n / m ≤ m') :
    optMarkovProbsCase2 n m m' ⟨m', Nat.lt_succ_self m'⟩ = 1 := by
  rw [optMarkovProbsCase2_def]
  have h1 : ¬ m' + 1 < n / m := by omega
  have h2 : ¬ m' + 1 = n / m := by omega
  simp [h1, h2]

/-- Strict positivity of `optMarkovProbsCase2 n m m' m'` when `n / m ≤ m'`. -/
theorem optMarkovProbsCase2_last_pos {n m m' : ℕ} (hcase2 : n / m ≤ m') :
    0 < optMarkovProbsCase2 n m m' ⟨m', Nat.lt_succ_self m'⟩ := by
  rw [optMarkovProbsCase2_last_eq_one hcase2]
  exact zero_lt_one

private lemma optMarkovProbsCase2_survival_lt {n m m' : ℕ} {k : ℕ} (hk : k < n / m) :
    aoiSurvival m' (optMarkovProbsCase2 n m m') k = 1 := by
  rw [aoiSurvival_def]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs with hjk
  · rw [optMarkovProbsCase2_def]
    have hlt : j.val + 1 < n / m := by omega
    simp [hlt]
  · rfl

private lemma optMarkovProbsCase2_survival_at_div {n m m' : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hcase2 : n / m ≤ m') :
    aoiSurvival m' (optMarkovProbsCase2 n m m') (n / m) = (n : ℝ) / m - ((n / m : ℕ) : ℝ) := by
  have hi_pos : 1 ≤ n / m := Nat.div_pos hmn hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n / m ≠ 0)
  rw [hk, aoiSurvival_succ m' _ (by omega : k ≤ m'),
    optMarkovProbsCase2_survival_lt (by omega), one_mul, optMarkovProbsCase2_def]
  have h1 : ¬ (⟨k, Nat.lt_succ_of_le (by omega : k ≤ m')⟩ : Fin (m' + 1)).val + 1 < n / m := by
    dsimp only; omega
  have h2 : (⟨k, Nat.lt_succ_of_le (by omega : k ≤ m')⟩ : Fin (m' + 1)).val + 1 = n / m :=
    hk.symm
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hk]
  ring

private lemma optMarkovProbsCase2_survival_gt {n m m' : ℕ} (hcase2 : n / m ≤ m') {k : ℕ}
    (hk : n / m < k) :
    aoiSurvival m' (optMarkovProbsCase2 n m m') k = 0 := by
  rw [aoiSurvival_def]
  let idx : Fin (m' + 1) := ⟨n / m, Nat.lt_succ_of_le hcase2⟩
  refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
  have hlt : idx.val < k := hk
  have h1 : ¬ idx.val + 1 < n / m := by dsimp only [idx]; omega
  have h2 : ¬ idx.val + 1 = n / m := by dsimp only [idx]; omega
  simp only [hlt, ↓reduceIte, optMarkovProbsCase2_def, h1, h2, sub_self]

/-- Stationary probability `π_0 = m / n` for `optMarkovProbsCase2`. -/
theorem optMarkovProbsCase2_stationary_zero {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m)
    (hmn : m ≤ n) (hcase2 : n / m ≤ m') :
    aoiStationaryDist m' (optMarkovProbsCase2 n m m') 0 = (m : ℝ) / n := by
  have hn : 0 < n := hm.trans_le hmn
  let i : ℕ := n / m
  have hZ : aoiNormConst m' (optMarkovProbsCase2 n m m') = (n : ℝ) / m := by
    rw [aoiNormConst_def]
    simp_rw [aoiStationaryUnnorm_def]
    have hsplit : ∑ a : Fin (m' + 1),
        (if a.val < m' then aoiSurvival m' (optMarkovProbsCase2 n m m') a.val
          else (1 / optMarkovProbsCase2 n m m' ⟨m', Nat.lt_succ_self m'⟩) *
            aoiSurvival m' (optMarkovProbsCase2 n m m') m') =
        ∑ k ∈ Finset.range (m' + 1), aoiSurvival m' (optMarkovProbsCase2 n m m') k := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < m'
        then aoiSurvival m' (optMarkovProbsCase2 n m m') k
        else (1 / optMarkovProbsCase2 n m m' ⟨m', Nat.lt_succ_self m'⟩) *
          aoiSurvival m' (optMarkovProbsCase2 n m m') m') (m' + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hkm
      · rfl
      · have hk_eq : k = m' := by have := Finset.mem_range.mp hk; omega
        rw [optMarkovProbsCase2_last_eq_one hcase2, one_div_one, one_mul, hk_eq]
    rw [hsplit]
    have hrange_split : Finset.range (m' + 1) = Finset.range i ∪ Finset.Ico i (m' + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range i) (Finset.Ico i (m' + 1)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hrange_split, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ Finset.range i, aoiSurvival m' (optMarkovProbsCase2 n m m') k = (i : ℝ) := by
      have hcongr : ∀ k ∈ Finset.range i,
          aoiSurvival m' (optMarkovProbsCase2 n m m') k = 1 := fun k hk ↦
        optMarkovProbsCase2_survival_lt (Finset.mem_range.mp hk)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hIco : Finset.Ico i (m' + 1) = insert i (Finset.Ico (i + 1) (m' + 1)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have h2 : ∑ k ∈ Finset.Ico i (m' + 1), aoiSurvival m' (optMarkovProbsCase2 n m m') k =
        (n : ℝ) / m - (i : ℝ) := by
      rw [hIco, Finset.sum_insert (by simp), optMarkovProbsCase2_survival_at_div hm hmn hcase2]
      have hzero : ∑ k ∈ Finset.Ico (i + 1) (m' + 1),
          aoiSurvival m' (optMarkovProbsCase2 n m m') k = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          optMarkovProbsCase2_survival_gt hcase2 (by have := Finset.mem_Ico.mp hk; omega)
      rw [hzero, add_zero]
    rw [h1, h2]
    ring
  rw [aoiStationaryDist_zero_eq hm', hZ]
  field_simp [hm.ne', hn.ne']

/-- Mean return time `(n : ℝ) / m` for `optMarkovProbsCase2`. -/
theorem optMarkovProbsCase2_mean {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase2 : n / m ≤ m') :
    ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' (optMarkovProbsCase2_mem_Icc hm)
        (optMarkovProbsCase2_last_pos hcase2) =
      (n : ℝ) / m := by
  have hn : 0 < n := hm.trans_le hmn
  rw [aoiReturnTime_mean_eq_inv_stationary_zero hm',
    optMarkovProbsCase2_stationary_zero hm' hm hmn hcase2]
  field_simp [hm.ne', hn.ne']

/-- Return-time variance equals `optMarkovMinVarCase2 n m` for `optMarkovProbsCase2`. -/
theorem optMarkovProbsCase2_var {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase2 : n / m ≤ m') :
    Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' (optMarkovProbsCase2_mem_Icc hm)
        (optMarkovProbsCase2_last_pos hcase2)] =
      optMarkovMinVarCase2 n m := by
  let i : ℕ := n / m
  let μ : ℝ := (n : ℝ) / m
  let c : ℝ := μ - (i : ℝ)
  have hmean := optMarkovProbsCase2_mean hm' hm hmn hcase2
  rw [aoiReturnTime_mean_eq_aoiNormConst] at hmean
  rw [aoiReturnTime_variance_eq, hmean, optMarkovMinVarCase2_def]
  have hsum : ∑ j ∈ Finset.range m',
      (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j =
      (i : ℝ) ^ 2 + (if i < m' then (2 * (i : ℝ) + 1) * c else 0) := by
    by_cases him' : i < m'
    · have hrange_split : Finset.range m' = Finset.range i ∪ Finset.Ico i m' := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range i) (Finset.Ico i m') :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hrange_split, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ Finset.range i,
          (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j = (i : ℝ) ^ 2 := by
        have hcongr : ∀ j ∈ Finset.range i,
            (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j =
              ((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := fun j hj ↦ by
          rw [optMarkovProbsCase2_survival_lt (Finset.mem_range.mp hj)]
          push_cast; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ 2) i]
        simp
      have hIco : Finset.Ico i m' = insert i (Finset.Ico (i + 1) m') := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : ∑ j ∈ Finset.Ico i m',
          (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j =
          (2 * (i : ℝ) + 1) * c := by
        rw [hIco, Finset.sum_insert (by simp), optMarkovProbsCase2_survival_at_div hm hmn hcase2]
        have hzero : ∑ j ∈ Finset.Ico (i + 1) m',
            (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [optMarkovProbsCase2_survival_gt hcase2 (by have := Finset.mem_Ico.mp hj; omega),
              mul_zero]
        rw [hzero, add_zero]
      simp only [h1, h2, him', ↓reduceIte]
    · have him_eq : i = m' := by omega
      simp only [him', ↓reduceIte, add_zero]
      have hcongr : ∀ j ∈ Finset.range m',
          (2 * (j : ℝ) + 1) * aoiSurvival m' (optMarkovProbsCase2 n m m') j =
            ((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := fun j hj ↦ by
        rw [optMarkovProbsCase2_survival_lt (by have := Finset.mem_range.mp hj; omega)]
        push_cast; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ 2) m']
      simp [him_eq]
  rw [hsum, optMarkovProbsCase2_last_eq_one hcase2, one_div_one]
  by_cases him' : i < m'
  · simp only [him', ↓reduceIte]
    rw [optMarkovProbsCase2_survival_gt hcase2 him', mul_zero, add_zero]
    dsimp only [c, μ, i]
    ring
  · have him_eq : n / m = m' := by dsimp only [i] at him'; omega
    have hsurv_m' : aoiSurvival m' (optMarkovProbsCase2 n m m') m' =
        (n : ℝ) / m - (m' : ℝ) := by
      have hdiv := optMarkovProbsCase2_survival_at_div (m' := m') hm hmn hcase2
      rwa [him_eq] at hdiv
    simp only [him', ↓reduceIte, add_zero]
    dsimp only [c, μ, i]
    rw [hsurv_m', him_eq]
    ring

/-- Global variance lower bound across all integer-valued return-time distributions with mean
`n / m`: every transition probability vector `p` in `[0, 1]` with `0 < p m'` and `π_0 = m / n` has
return-time variance at least `optMarkovMinVarCase2 n m`. -/
theorem optMarkovProbsCase2_le_var {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩)
    (hstat : aoiStationaryDist m' p 0 = (m : ℝ) / n) :
    optMarkovMinVarCase2 n m ≤
      Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos] := by
  have hn : 0 < n := hm.trans_le hmn
  let ν := aoiReturnTimeMeasure m' hp hp_pos
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_aoiReturnTimeMeasure m' hp hp_pos
  have hint1 : Integrable (fun x : ℕ ↦ (x : ℝ)) ν :=
    integrable_cast_aoiReturnTimeMeasure m' hp hp_pos
  have hint2 : Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) ν :=
    integrable_sq_cast_aoiReturnTimeMeasure m' hp hp_pos
  let i : ℕ := n / m
  let μ : ℝ := (n : ℝ) / m
  have hmean : ∫ x : ℕ, (x : ℝ) ∂ν = μ := by
    rw [aoiReturnTime_mean_eq_inv_stationary_zero hm' hp hp_pos, hstat]
    dsimp only [μ]
    field_simp [hm.ne', hn.ne']
  have hquad_nonneg : ∀ x : ℕ, 0 ≤ ((x : ℝ) - i) * ((x : ℝ) - (i + 1)) := fun x ↦ by
    rcases le_or_gt x i with hx | hx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr hx))
        (by have : (x : ℝ) ≤ i := Nat.cast_le.mpr hx; linarith)
    · have : ((i : ℝ) + 1) ≤ x := by exact_mod_cast (hx : i + 1 ≤ x)
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hx.le)) (by linarith)
  have h0_le : 0 ≤ ∫ x : ℕ, ((x : ℝ) - i) * ((x : ℝ) - (i + 1)) ∂ν :=
    integral_nonneg hquad_nonneg
  have hint_quad : Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2 - (2 * (i : ℝ) + 1) * (x : ℝ)) ν :=
    hint2.sub (hint1.const_mul _)
  have hint_quad_eq : ∫ x : ℕ, ((x : ℝ) ^ 2 - (2 * (i : ℝ) + 1) * (x : ℝ)) ∂ν =
      (∫ x : ℕ, (x : ℝ) ^ 2 ∂ν) - (2 * (i : ℝ) + 1) * μ := by
    rw [integral_sub hint2 (hint1.const_mul _), integral_const_mul, hmean]
  have hrew : (fun x : ℕ ↦ ((x : ℝ) - i) * ((x : ℝ) - (i + 1))) =
      fun x : ℕ ↦ ((x : ℝ) ^ 2 - (2 * (i : ℝ) + 1) * (x : ℝ)) + ((i : ℝ) * ((i : ℝ) + 1)) := by
    ext x; ring
  rw [hrew, integral_add hint_quad (integrable_const _), hint_quad_eq, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h0_le
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_cast_aoiReturnTimeMeasure m' hp hp_pos)]
  simp only [Pi.pow_apply]
  rw [hmean, optMarkovMinVarCase2_def]
  have hid : ((n : ℝ) / m - (n / m : ℕ)) * (1 - ((n : ℝ) / m - (n / m : ℕ))) =
      (2 * (i : ℝ) + 1) * μ - (i : ℝ) * ((i : ℝ) + 1) - μ ^ 2 := by
    dsimp only [μ, i]
    ring
  linarith [h0_le, hid]

/-- For `1 ≤ m'`, `0 < m ≤ n`, and `n / m ≤ m'`, `optMarkovProbsCase2 n m m'` is a feasible AoI
selection policy achieving stationary probability `π_0 = m / n`, mean return time `n / m`, and
minimum return-time variance `optMarkovMinVarCase2 n m`. -/
theorem thm_optimal_general_case2 {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n)
    (hcase2 : n / m ≤ m') :
    (∀ a, optMarkovProbsCase2 n m m' a ∈ Set.Icc 0 1) ∧
      0 < optMarkovProbsCase2 n m m' ⟨m', Nat.lt_succ_self m'⟩ ∧
      aoiStationaryDist m' (optMarkovProbsCase2 n m m') 0 = (m : ℝ) / n ∧
      (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' (optMarkovProbsCase2_mem_Icc hm)
        (optMarkovProbsCase2_last_pos hcase2) = (n : ℝ) / m) ∧
      (Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' (optMarkovProbsCase2_mem_Icc hm)
        (optMarkovProbsCase2_last_pos hcase2)] = optMarkovMinVarCase2 n m) ∧
      (∀ (p : Fin (m' + 1) → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1)
        (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩),
        aoiStationaryDist m' p 0 = (m : ℝ) / n →
          optMarkovMinVarCase2 n m ≤
            Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos]) :=
  ⟨optMarkovProbsCase2_mem_Icc hm,
    optMarkovProbsCase2_last_pos hcase2,
    optMarkovProbsCase2_stationary_zero hm' hm hmn hcase2,
    optMarkovProbsCase2_mean hm' hm hmn hcase2,
    optMarkovProbsCase2_var hm' hm hmn hcase2,
    fun _ hp hp_pos hstat ↦ optMarkovProbsCase2_le_var hm' hm hmn hp hp_pos hstat⟩

/-- If `1 ≤ m'`, `0 < m ≤ n`, `p` takes values in `[0, 1]`, `aoiTransitionMatrix m' p` is
unichain, and `huni.stationary 0 = m / n`, then the terminal selection probability `p m'` is
strictly positive. -/
theorem pos_last_of_isUnichain_stationary_eq_div {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m)
    (hmn : m ≤ n) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (huni : (aoiTransitionMatrix m' p).IsUnichain)
    (hstat : huni.stationary 0 = (m : ℝ) / n) :
    0 < p ⟨m', Nat.lt_succ_self m'⟩ := by
  have hn : 0 < n := hm.trans_le hmn
  refine pos_last_of_isUnichain_stationary_pos hm' hp huni ?_
  rw [hstat]
  exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)

/-- Unichain competitor variance lower bound when `m' + 1 ≤ n / m`, deriving `0 < p m'` from
unichain stationarity `huni.stationary 0 = m / n`. -/
theorem optMarkovProbsCase1_le_var_unichain {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m)
    (hmn : m ≤ n) (hcase1 : m' + 1 ≤ n / m) {p : Fin (m' + 1) → ℝ}
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (huni : (aoiTransitionMatrix m' p).IsUnichain)
    (hstat : huni.stationary 0 = (m : ℝ) / n) :
    optMarkovMinVarCase1 n m m' ≤
      Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp
        (pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat)] := by
  let hp_pos := pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat
  refine optMarkovProbsCase1_le_var hm' hm hmn hcase1 hp hp_pos ?_
  rw [congrFun (aoiStationaryDist_eq_stationary m' hp hp_pos huni) 0]
  exact hstat

/-- Unichain competitor variance lower bound across all unichain AoI policies with
`huni.stationary 0 = m / n`, deriving `0 < p m'` automatically. -/
theorem optMarkovProbsCase2_le_var_unichain {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m)
    (hmn : m ≤ n) {p : Fin (m' + 1) → ℝ} (hp : ∀ a, p a ∈ Set.Icc 0 1)
    (huni : (aoiTransitionMatrix m' p).IsUnichain)
    (hstat : huni.stationary 0 = (m : ℝ) / n) :
    optMarkovMinVarCase2 n m ≤
      Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp
        (pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat)] := by
  let hp_pos := pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat
  refine optMarkovProbsCase2_le_var hm' hm hmn hp hp_pos ?_
  rw [congrFun (aoiStationaryDist_eq_stationary m' hp hp_pos huni) 0]
  exact hstat

/-- For every `1 ≤ m'` and `0 < m ≤ n`, either `m' + 1 ≤ n / m` or `n / m ≤ m'` holds, yielding
an explicit unichain AoI transition probability vector minimizing return-time variance subject to
`π_0 = m / n` among all policies in `[0, 1]` with `0 < p m'`. -/
theorem thm_optimal_general {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n) :
    ∃ (pStar : Fin (m' + 1) → ℝ) (hpStar : ∀ a, pStar a ∈ Set.Icc 0 1)
      (hpStar_pos : 0 < pStar ⟨m', Nat.lt_succ_self m'⟩),
      (aoiTransitionMatrix m' pStar).IsUnichain ∧
      aoiStationaryDist m' pStar 0 = (m : ℝ) / n ∧
      (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hpStar hpStar_pos = (n : ℝ) / m) ∧
      (∀ (p : Fin (m' + 1) → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1)
        (hp_pos : 0 < p ⟨m', Nat.lt_succ_self m'⟩),
        aoiStationaryDist m' p 0 = (m : ℝ) / n →
          Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hpStar hpStar_pos] ≤
            Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp hp_pos]) := by
  rcases le_or_gt (m' + 1) (n / m) with hcase1 | hcase2
  · obtain ⟨hp, hp_pos, hstat, hmean, hvar, hopt⟩ :=
      thm_optimal_general_case1 hm' hm hmn hcase1
    refine ⟨optMarkovProbsCase1 n m m', hp, hp_pos,
      aoiTransitionMatrix_isUnichain m' hp hp_pos, hstat, hmean, fun p hp' hp'_pos hstat' ↦ ?_⟩
    rw [hvar]
    exact hopt p hp' hp'_pos hstat'
  · have hle : n / m ≤ m' := by omega
    obtain ⟨hp, hp_pos, hstat, hmean, hvar, hopt⟩ :=
      thm_optimal_general_case2 hm' hm hmn hle
    refine ⟨optMarkovProbsCase2 n m m', hp, hp_pos,
      aoiTransitionMatrix_isUnichain m' hp hp_pos, hstat, hmean, fun p hp' hp'_pos hstat' ↦ ?_⟩
    rw [hvar]
    exact hopt p hp' hp'_pos hstat'

/-- Unichain competitor optimality: for every `1 ≤ m'` and `0 < m ≤ n`, there exists an explicit
AoI transition probability vector `pStar` in `[0, 1]` inducing a unichain Markov chain with
stationary selection probability `huniStar.stationary 0 = m / n` and mean return time `n / m` that
minimizes inter-selection return-time variance among all unichain AoI transition policies `p` in
`[0, 1]` satisfying `huni.stationary 0 = m / n` (deriving `0 < p m'` automatically). -/
theorem thm_optimal_general_unichain {n m m' : ℕ} (hm' : 1 ≤ m') (hm : 0 < m) (hmn : m ≤ n) :
    ∃ (pStar : Fin (m' + 1) → ℝ) (hpStar : ∀ a, pStar a ∈ Set.Icc 0 1)
      (huniStar : (aoiTransitionMatrix m' pStar).IsUnichain)
      (hpStar_pos : 0 < pStar ⟨m', Nat.lt_succ_self m'⟩),
      huniStar.stationary 0 = (m : ℝ) / n ∧
      (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure m' hpStar hpStar_pos = (n : ℝ) / m) ∧
      (∀ (p : Fin (m' + 1) → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1)
        (huni : (aoiTransitionMatrix m' p).IsUnichain)
        (hstat : huni.stationary 0 = (m : ℝ) / n),
        Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hpStar hpStar_pos] ≤
          Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure m' hp
            (pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat)]) := by
  obtain ⟨pStar, hpStar, hpStar_pos, huniStar, hstatStar, hmeanStar, hopt⟩ :=
    thm_optimal_general hm' hm hmn
  have huniStat0 : huniStar.stationary 0 = (m : ℝ) / n := by
    rw [← congrFun (aoiStationaryDist_eq_stationary m' hpStar hpStar_pos huniStar) 0]
    exact hstatStar
  refine ⟨pStar, hpStar, huniStar, hpStar_pos, huniStat0, hmeanStar,
    fun p hp huni hstat ↦ ?_⟩
  let hp_pos := pos_last_of_isUnichain_stationary_eq_div hm' hm hmn hp huni hstat
  have hstat_dist : aoiStationaryDist m' p 0 = (m : ℝ) / n := by
    rw [congrFun (aoiStationaryDist_eq_stationary m' hp hp_pos huni) 0]
    exact hstat
  exact hopt p hp hp_pos hstat_dist

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete low-threshold witness at `(n, m, m') = (5, 1, 2)` (where `m' + 1 = 3 ≤ 5 = ⌊5 / 1⌋`):
`p* = [0, 0, 1/3]`, `π_0 = 1/5`, `E[X] = 5`, `Var[X] = 6`, unichain, and globally optimal. -/
theorem witness_case1_five_one_two :
    (optMarkovProbsCase1 5 1 2 0 = 0 ∧
      optMarkovProbsCase1 5 1 2 1 = 0 ∧
      optMarkovProbsCase1 5 1 2 2 = 1 / 3) ∧
    (aoiTransitionMatrix 2 (optMarkovProbsCase1 5 1 2)).IsUnichain ∧
    aoiStationaryDist 2 (optMarkovProbsCase1 5 1 2) 0 = 1 / 5 ∧
    (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure 2
      (optMarkovProbsCase1_mem_Icc (n := 5) (m := 1) (m' := 2) Nat.zero_lt_one (by decide))
      (optMarkovProbsCase1_last_pos (n := 5) (m := 1) (m' := 2) Nat.zero_lt_one (by decide)) =
      5) ∧
    (Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 2
      (optMarkovProbsCase1_mem_Icc (n := 5) (m := 1) (m' := 2) Nat.zero_lt_one (by decide))
      (optMarkovProbsCase1_last_pos (n := 5) (m := 1) (m' := 2) Nat.zero_lt_one (by decide))] =
      6) ∧
    (∀ (p : Fin 3 → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p 2),
      aoiStationaryDist 2 p 0 = 1 / 5 →
        6 ≤ Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 2 hp hp_pos]) := by
  have hm' : (1 : ℕ) ≤ 2 := by decide
  have hm : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hmn : (1 : ℕ) ≤ 5 := by decide
  have hcase1 : (2 : ℕ) + 1 ≤ 5 / 1 := by decide
  obtain ⟨hp, hp_pos, hstat, hmean, hvar, hopt⟩ :=
    thm_optimal_general_case1 hm' hm hmn hcase1
  have hvals : optMarkovProbsCase1 5 1 2 0 = 0 ∧ optMarkovProbsCase1 5 1 2 1 = 0 ∧
      optMarkovProbsCase1 5 1 2 2 = 1 / 3 := by
    rw [optMarkovProbsCase1_def, optMarkovProbsCase1_def, optMarkovProbsCase1_def]
    norm_num
  have hmin : optMarkovMinVarCase1 5 1 2 = 6 := by
    rw [optMarkovMinVarCase1_def]
    norm_num
  have hstat' : aoiStationaryDist 2 (optMarkovProbsCase1 5 1 2) 0 = 1 / 5 := by
    simpa using hstat
  have hmean' : ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure 2
      (optMarkovProbsCase1_mem_Icc hm hcase1) (optMarkovProbsCase1_last_pos hm hcase1) = 5 := by
    simpa using hmean
  have hvar' : Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 2
      (optMarkovProbsCase1_mem_Icc hm hcase1) (optMarkovProbsCase1_last_pos hm hcase1)] = 6 := by
    simpa [hmin] using hvar
  refine ⟨hvals, aoiTransitionMatrix_isUnichain 2 hp hp_pos, hstat', hmean', hvar', ?_⟩
  intro p hp' hp'_pos hp_stat
  have := hopt p hp' hp'_pos (by simpa using hp_stat)
  rwa [hmin] at this

/-- Concrete high-threshold witness at `(n, m, m') = (100, 15, 10)` (where
`⌊100 / 15⌋ = 6 ≤ 10`): `p_0^* = 0`, `p_5^* = 1/3`, `p_{10}^* = 1`, `π_0 = 3/20`, `E[X] = 20/3`,
`Var[X] = 2/9`, unichain, and globally optimal. -/
theorem witness_case2_simulation :
    (optMarkovProbsCase2 100 15 10 0 = 0 ∧
      optMarkovProbsCase2 100 15 10 5 = 1 / 3 ∧
      optMarkovProbsCase2 100 15 10 10 = 1) ∧
    (aoiTransitionMatrix 10 (optMarkovProbsCase2 100 15 10)).IsUnichain ∧
    aoiStationaryDist 10 (optMarkovProbsCase2 100 15 10) 0 = 3 / 20 ∧
    (∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure 10
      (optMarkovProbsCase2_mem_Icc (n := 100) (m := 15) (m' := 10) (by decide))
      (optMarkovProbsCase2_last_pos (n := 100) (m := 15) (m' := 10) (by decide)) = 20 / 3) ∧
    (Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 10
      (optMarkovProbsCase2_mem_Icc (n := 100) (m := 15) (m' := 10) (by decide))
      (optMarkovProbsCase2_last_pos (n := 100) (m := 15) (m' := 10) (by decide))] = 2 / 9) ∧
    (∀ (p : Fin 11 → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1) (hp_pos : 0 < p 10),
      aoiStationaryDist 10 p 0 = 3 / 20 →
        2 / 9 ≤ Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 10 hp hp_pos]) := by
  have hm' : (1 : ℕ) ≤ 10 := by decide
  have hm : (0 : ℕ) < 15 := by decide
  have hmn : (15 : ℕ) ≤ 100 := by decide
  have hcase2 : 100 / 15 ≤ (10 : ℕ) := by decide
  obtain ⟨hp, hp_pos, hstat, hmean, hvar, hopt⟩ :=
    thm_optimal_general_case2 hm' hm hmn hcase2
  have hvals : optMarkovProbsCase2 100 15 10 0 = 0 ∧
      optMarkovProbsCase2 100 15 10 5 = 1 / 3 ∧
      optMarkovProbsCase2 100 15 10 10 = 1 := by
    rw [optMarkovProbsCase2_def, optMarkovProbsCase2_def, optMarkovProbsCase2_def]
    norm_num
  have hmin : optMarkovMinVarCase2 100 15 = 2 / 9 := by
    rw [optMarkovMinVarCase2_def]
    norm_num
  have h15_100 : ((15 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = 3 / 20 := by norm_num
  have h100_15 : ((100 : ℕ) : ℝ) / ((15 : ℕ) : ℝ) = 20 / 3 := by norm_num
  have hstat' : aoiStationaryDist 10 (optMarkovProbsCase2 100 15 10) 0 = 3 / 20 :=
    hstat.trans h15_100
  have hmean' : ∫ x : ℕ, (x : ℝ) ∂aoiReturnTimeMeasure 10
      (optMarkovProbsCase2_mem_Icc hm) (optMarkovProbsCase2_last_pos hcase2) = 20 / 3 :=
    hmean.trans h100_15
  have hvar' : Var[fun x : ℕ ↦ (x : ℝ); aoiReturnTimeMeasure 10
      (optMarkovProbsCase2_mem_Icc hm) (optMarkovProbsCase2_last_pos hcase2)] = 2 / 9 :=
    hvar.trans hmin
  refine ⟨hvals, aoiTransitionMatrix_isUnichain 10 hp hp_pos, hstat', hmean', hvar', ?_⟩
  intro p hp' hp'_pos hp_stat
  have := hopt p hp' hp'_pos (hp_stat.trans h15_100.symm)
  rwa [hmin] at this

end OptimalGeneral

end Papers.arxiv_2505_05099
