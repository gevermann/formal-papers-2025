module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.Parameters
public import Papers.arxiv_2501_11077.StepExpectation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic One-Step Degree-Count and Degree-Moment Recursions

Exact one-step conditional expectation recursions for isolated-vertex counts, positive-degree
vertex counts, and first and second degree moments in duplication-divergence models with edge
deletion (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Interval-sum invariance: `sum_Icc_eq_of_pred_le_of_eq_zero`,
  `sum_Icc_degreeCount_mul_eq_of_pred_le`, `sum_Icc_div_degreeCount_mul_eq_of_pred_le`,
  `sum_Icc_one_degreeCount_eq_sub`, `sum_Icc_one_div_degreeCount_eq_one_sub`.
* Isolated-vertex (`k = 0`) recursions & drift: `dupDivExpectation_degreeCount_zero_sub`,
  `sum_delOnlyStepGraph_degreeCount_zero_sub`, `modelAStepExpectation_degreeCount_zero_sub`,
  `modelBStepExpectation_degreeCount_zero_sub`, `ddDriftV`, `two_mul_one_sub_le_ddDriftV`,
  `ddDriftV_le`, `modelAStepExpectation_degreeCount_zero`,
  `modelAStepExpectation_one_p_degreeCount_zero`, `modelAStepExpectation_zero_one_degreeCount_zero`,
  `modelAStepExpectation_one_one_degreeCount_zero`.
* Positive-degree (`k ≥ 1`) & degree-moment recursions: `dupDivExpectation_degreeCount_pos_sub`,
  `sum_delOnlyStepGraph_degreeCount_pos_sub`, `modelAStepExpectation_degreeCount_pos_sub`,
  `modelBStepExpectation_degreeCount_pos_sub`, `modelAStepExpectation_one_one_degreeCount_one`,
  `modelAStepExpectation_one_one_degreeCount_of_two_le`, `ddLambda`, `ddLambda_nonneg`,
  `sum_range_pow_mul_degreeCount`, `modelAStepExpectation_sum_vertexDegree`,
  `modelAStepExpectation_sum_sq_vertexDegree`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`): Proposition `\label{prop:recursion}` and
`\eqref{eq:new_nm0_diff}`–`\eqref{eq:new_nm0_diff3}` (lines 452–477, 1010–1077); Equations
`\label{eq:vm}`, `\label{vV}`, and boundary specializations (lines 735–741, 793–805, 826, 868,
880–881); Lemma `\label{lemmafirstmoment}` proof, `\eqref{psi1}`, `\eqref{eq:genpsi2}` (1185–1242).

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset SimpleGraph

/-! ### 1. Interval-sum upper-limit invariance, degree-count partitions, and step-sum kernels -/

/-- Extending a sum over `Finset.Icc k (n - 1)` to `Finset.Icc k M` for `n - 1 ≤ M` leaves the
sum unchanged whenever `F j = 0` for all `j ≥ n`. -/
theorem sum_Icc_eq_of_pred_le_of_eq_zero {n k M : ℕ} (hM : n - 1 ≤ M) {F : ℕ → ℝ}
    (hF : ∀ j, n ≤ j → F j = 0) :
    ∑ j ∈ Finset.Icc k (n - 1), F j = ∑ j ∈ Finset.Icc k M, F j := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun j hj hnot ↦ hF j ?_
  rw [Finset.mem_Icc] at hj hnot; omega

/-- Sums weighted by `(degreeCount G j : ℝ)` over `Finset.Icc k (n - 1)` agree with those over
`Finset.Icc k M` whenever `n - 1 ≤ M`. -/
theorem sum_Icc_degreeCount_mul_eq_of_pred_le {n k M : ℕ} (G : SimpleGraph (Fin n))
    (hM : n - 1 ≤ M) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc k (n - 1), (degreeCount G j : ℝ) * f j =
      ∑ j ∈ Finset.Icc k M, (degreeCount G j : ℝ) * f j :=
  sum_Icc_eq_of_pred_le_of_eq_zero hM fun j hj ↦ by simp [degreeCount_eq_zero_of_ge G hj]

/-- Sums weighted by `(degreeCount G j : ℝ) / n` over `Finset.Icc k (n - 1)` agree with those
over `Finset.Icc k M` whenever `n - 1 ≤ M`. -/
theorem sum_Icc_div_degreeCount_mul_eq_of_pred_le {n k M : ℕ} (G : SimpleGraph (Fin n))
    (hM : n - 1 ≤ M) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc k (n - 1), ((degreeCount G j : ℝ) / n) * f j =
      ∑ j ∈ Finset.Icc k M, ((degreeCount G j : ℝ) / n) * f j :=
  sum_Icc_eq_of_pred_le_of_eq_zero hM fun j hj ↦ by simp [degreeCount_eq_zero_of_ge G hj]

private lemma sum_range_eq_add_sum_Icc_one {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, f j = f 0 + ∑ j ∈ Finset.Icc 1 (n - 1), f j := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_range_ite_le_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, (if k ≤ j then f j else 0) = ∑ j ∈ Finset.Icc k (n - 1), f j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- On a graph with `1 ≤ n` vertices, positive-degree counts sum to `n - degreeCount G 0`. -/
theorem sum_Icc_one_degreeCount_eq_sub {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (degreeCount G j : ℝ) = (n : ℝ) - (degreeCount G 0 : ℝ) := by
  have htot : ∑ j ∈ Finset.range n, (degreeCount G j : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_degreeCount_range G
  rw [sum_range_eq_add_sum_Icc_one hn] at htot; linarith

/-- On a graph with `1 ≤ n` vertices, positive-degree proportions sum to
`1 - (degreeCount G 0 : ℝ) / n`. -/
theorem sum_Icc_one_div_degreeCount_eq_one_sub {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (degreeCount G j : ℝ) / n = 1 - (degreeCount G 0 : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_Icc_one_degreeCount_eq_sub hn G]
  field_simp [hn']

private lemma sum_adj_ite_eq_mul_vertexDegree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → ℝ) :
    (∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then f u else 0) =
      ∑ u : Fin n, (vertexDegree G u : ℝ) * f u := by
  have hdeg (u : Fin n) :
      (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) = (vertexDegree G u : ℝ) := by
    have h : vertexDegree G u = ∑ v : Fin n, if G.Adj u v then 1 else 0 := by
      rw [vertexDegree_def, Set.ncard_eq_toFinset_card', ← Finset.card_filter]; simp
    rw [h]; push_cast; exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp).symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← hdeg u, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]

private lemma sum_dupDivNbrWeight_mul_ite_sum {n : ℕ} (p : ℝ) (g : Fin n → ℝ) :
    (∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr *
      ∑ u : Fin n, (if keepNbr u = true then (1 : ℝ) else 0) * g u) =
      (1 - p) * ∑ u : Fin n, g u := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hu (u : Fin n) : (∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr *
      ((if keepNbr u = true then (1 : ℝ) else 0) * g u)) = (1 - p) * g u := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, sum_dupDivNbrWeight_ite_apply]
  simp_rw [hu]

private lemma sum_delOnlyStepGraph_comp_sub {n : ℕ} (G : SimpleGraph (Fin n)) (φ : ℕ → ℝ) :
    (∑ v : Fin n, ((∑ u : Fin n, φ (vertexDegree (delOnlyStepGraph G v) u)) -
        ∑ u : Fin n, φ (vertexDegree G u))) =
      (n : ℝ) * φ 0 - (∑ v : Fin n, φ (vertexDegree G v)) +
        ∑ u : Fin n,
          (vertexDegree G u : ℝ) * (φ (vertexDegree G u - 1) - φ (vertexDegree G u)) := by
  classical
  have hstep (v : Fin n) :
      (∑ u : Fin n, φ (vertexDegree (delOnlyStepGraph G v) u)) -
          ∑ u : Fin n, φ (vertexDegree G u) = φ 0 - φ (vertexDegree G v) +
        ∑ u : Fin n, if G.Adj v u then φ (vertexDegree G u - 1) - φ (vertexDegree G u) else 0 := by
    have hpt (u : Fin n) : φ (vertexDegree (delOnlyStepGraph G v) u) - φ (vertexDegree G u) =
        (if u = v then φ 0 - φ (vertexDegree G v) else 0) +
          if G.Adj v u then φ (vertexDegree G u - 1) - φ (vertexDegree G u) else 0 := by
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hvu : G.Adj v u
        · simp [huv, hvu, vertexDegree_delOnlyStepGraph_of_adj G hvu]
        · simp [huv, hvu, vertexDegree_delOnlyStepGraph_of_not_adj G huv hvu]
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hstep, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_adj_ite_eq_mul_vertexDegree]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_delAddStepGraph_comp {n : ℕ} (G : SimpleGraph (Fin n)) (φ : ℕ → ℝ) :
    (∑ v : Fin n, ∑ w : Fin (n + 1), φ (vertexDegree (delAddStepGraph G v) w)) =
      2 * (n : ℝ) * φ 0 + ((n : ℝ) - 1) * (∑ u : Fin n, φ (vertexDegree G u)) +
        ∑ u : Fin n,
          (vertexDegree G u : ℝ) * (φ (vertexDegree G u - 1) - φ (vertexDegree G u)) := by
  have hcast (v : Fin n) : (∑ w : Fin (n + 1), φ (vertexDegree (delAddStepGraph G v) w)) =
      φ 0 + ((∑ u : Fin n, φ (vertexDegree (delOnlyStepGraph G v) u)) -
        ∑ u : Fin n, φ (vertexDegree G u)) + ∑ u : Fin n, φ (vertexDegree G u) := by
    rw [Fin.sum_univ_castSucc, vertexDegree_delAddStepGraph_last]
    simp_rw [vertexDegree_delAddStepGraph_castSucc]; ring
  simp_rw [hcast, Finset.sum_add_distrib, sum_delOnlyStepGraph_comp_sub]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma dupDivExpectation_sum_comp {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n)) (φ : ℕ → ℝ) :
    dupDivExpectation p r G (fun H ↦ ∑ w : Fin (n + 1), φ (vertexDegree H w)) =
      (n : ℝ)⁻¹ * ((n : ℝ) * (∑ u : Fin n, φ (vertexDegree G u)) +
        ∑ v : Fin n, ((r + (1 - p) * (vertexDegree G v : ℝ)) *
            (φ (vertexDegree G v + 1) - φ (vertexDegree G v)) +
          r * (∑ m ∈ Finset.range (vertexDegree G v + 1),
            (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
              p ^ (vertexDegree G v - m) * φ (1 + m)) +
          (1 - r) * (∑ m ∈ Finset.range (vertexDegree G v + 1),
            (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
              p ^ (vertexDegree G v - m) * φ m))) := by
  classical
  have hnbr (v : Fin n) (b : Bool) :
      (∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr *
          ∑ w : Fin (n + 1), φ (vertexDegree (dupDivStepGraph G v b keepNbr) w)) =
        (∑ u : Fin n, φ (vertexDegree G u)) +
          (if b = true then φ (vertexDegree G v + 1) - φ (vertexDegree G v) else 0) +
          (1 - p) * (∑ u : Fin n,
            if G.Adj v u then φ (vertexDegree G u + 1) - φ (vertexDegree G u) else 0) +
          ∑ m ∈ Finset.range (vertexDegree G v + 1),
            (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m * p ^ (vertexDegree G v - m) *
              φ ((if b = true then 1 else 0) + m) := by
    have hstep (keepNbr : Fin n → Bool) :
        (∑ w : Fin (n + 1), φ (vertexDegree (dupDivStepGraph G v b keepNbr) w)) =
          (∑ u : Fin n, φ (vertexDegree G u)) +
            (if b = true then φ (vertexDegree G v + 1) - φ (vertexDegree G v) else 0) +
            (∑ u : Fin n, (if keepNbr u = true then (1 : ℝ) else 0) *
              (if G.Adj v u then φ (vertexDegree G u + 1) - φ (vertexDegree G u) else 0)) +
            φ ((if b = true then 1 else 0) +
              {u : Fin n | G.Adj v u ∧ keepNbr u = true}.ncard) := by
      rw [Fin.sum_univ_castSucc, vertexDegree_dupDivStepGraph_last]
      have hpt (u : Fin n) :
          φ (vertexDegree (dupDivStepGraph G v b keepNbr) (Fin.castSucc u)) =
            φ (vertexDegree G u) +
              (if u = v then
                if b = true then φ (vertexDegree G v + 1) - φ (vertexDegree G v) else 0 else 0) +
              (if keepNbr u = true then (1 : ℝ) else 0) *
                (if G.Adj v u then φ (vertexDegree G u + 1) - φ (vertexDegree G u) else 0) := by
        by_cases huv : u = v
        · subst huv
          simp only [vertexDegree_dupDivStepGraph_castSucc_self, ↓reduceIte, SimpleGraph.irrefl,
            mul_zero, add_zero]; cases b <;> simp
        · by_cases hvu : G.Adj v u
          · simp only [vertexDegree_dupDivStepGraph_castSucc_of_adj G b keepNbr hvu, huv,
              ↓reduceIte, add_zero, hvu]; cases keepNbr u <;> simp
          · simp [vertexDegree_dupDivStepGraph_castSucc_of_not_adj G b keepNbr huv hvu, huv, hvu]
      simp_rw [hpt, Finset.sum_add_distrib]; simp
    have hlast := sum_dupDivNbrWeight_of_ncard_inter p (G.neighborSet v)
      (fun m ↦ φ ((if b = true then 1 else 0) + m))
    simp only [mem_neighborSet, ← vertexDegree_def] at hlast
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_dupDivNbrWeight,
      one_mul, sum_dupDivNbrWeight_mul_ite_sum, hlast]
  have hbool (v : Fin n) : (∑ b : Bool, (if b = true then r else 1 - r) *
      ∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr *
        ∑ w : Fin (n + 1), φ (vertexDegree (dupDivStepGraph G v b keepNbr) w)) =
      (∑ u : Fin n, φ (vertexDegree G u)) +
        ((1 - p) * (∑ u : Fin n,
            if G.Adj v u then φ (vertexDegree G u + 1) - φ (vertexDegree G u) else 0) +
          (r * (φ (vertexDegree G v + 1) - φ (vertexDegree G v)) +
            r * (∑ m ∈ Finset.range (vertexDegree G v + 1),
              (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
                p ^ (vertexDegree G v - m) * φ (1 + m)) +
            (1 - r) * (∑ m ∈ Finset.range (vertexDegree G v + 1),
              (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
                p ^ (vertexDegree G v - m) * φ m))) := by
    rw [Fintype.sum_bool]; simp only [hnbr, ↓reduceIte, Bool.false_eq_true, zero_add]; ring
  rw [dupDivExpectation_def]; congr 1
  simp_rw [hbool]; rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_adj_ite_eq_mul_vertexDegree, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dupDivExpectation_sum_comp_sub {n : ℕ} (hn : 1 ≤ n) (p r : ℝ)
    (G : SimpleGraph (Fin n)) (φ : ℕ → ℝ) :
    dupDivExpectation p r G
        (fun H ↦ (∑ w : Fin (n + 1), φ (vertexDegree H w)) - ∑ u : Fin n, φ (vertexDegree G u)) =
      (n : ℝ)⁻¹ * ∑ v : Fin n, ((r + (1 - p) * (vertexDegree G v : ℝ)) *
          (φ (vertexDegree G v + 1) - φ (vertexDegree G v)) +
        r * (∑ m ∈ Finset.range (vertexDegree G v + 1),
          (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
            p ^ (vertexDegree G v - m) * φ (1 + m)) +
        (1 - r) * (∑ m ∈ Finset.range (vertexDegree G v + 1),
          (Nat.choose (vertexDegree G v) m : ℝ) * (1 - p) ^ m *
            p ^ (vertexDegree G v - m) * φ m)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dupDivExpectation_sub, dupDivExpectation_const (by omega : 0 < n),
    dupDivExpectation_sum_comp]; field_simp [hn']; ring

/-! ### 2. Isolated-vertex (`k = 0`) one-step recursions and drift bounds -/

/-- Exact expectation of isolated-vertex count change in one duplication-divergence step. -/
theorem dupDivExpectation_degreeCount_zero_sub {n : ℕ} (hn : 1 ≤ n) (p r : ℝ)
    (G : SimpleGraph (Fin n)) :
    dupDivExpectation p r G (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) =
      (1 - 2 * r) * ((degreeCount G 0 : ℝ) / n) +
        (1 - r) * ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j := by
  simp_rw [degreeCount_cast_eq_sum_ite _ 0]
  rw [dupDivExpectation_sum_comp_sub hn p r G (fun d ↦ if d = 0 then (1 : ℝ) else 0)]
  have hterm (d : ℕ) : (r + (1 - p) * (d : ℝ)) *
        ((if d + 1 = 0 then (1 : ℝ) else 0) - (if d = 0 then (1 : ℝ) else 0)) +
      r * (∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) *
          (if 1 + m = 0 then (1 : ℝ) else 0)) +
      (1 - r) * (∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) *
          (if m = 0 then (1 : ℝ) else 0)) =
      -r * (if d = 0 then (1 : ℝ) else 0) + (1 - r) * p ^ d := by
    have hm1 : ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) *
        (if 1 + m = 0 then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
    have hm0 : ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) *
        (if m = 0 then (1 : ℝ) else 0) = p ^ d := by
      rw [Finset.sum_eq_single 0] <;> simp +contextual
    rw [hm1, hm0]; cases d <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← degreeCount_cast_eq_sum_ite G 0,
    ← sum_range_mul_degreeCount G (fun j ↦ p ^ j),
    sum_range_eq_add_sum_Icc_one hn (fun j ↦ p ^ j * (degreeCount G j : ℝ)), pow_zero, one_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (p ^ j) (degreeCount G j : ℝ)]
  simp_rw [div_eq_mul_inv, mul_right_comm _ (n : ℝ)⁻¹, ← Finset.sum_mul]; ring

/-- Uniform vertex-averaged change in isolated-vertex count under one deletion-only step. -/
theorem sum_delOnlyStepGraph_degreeCount_zero_sub {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (n : ℝ)⁻¹ *
        (∑ v : Fin n, ((degreeCount (delOnlyStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ))) =
      1 + ((degreeCount G 1 : ℝ) - (degreeCount G 0 : ℝ)) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (d : ℕ) : (d : ℝ) *
      ((if d - 1 = 0 then (1 : ℝ) else 0) - (if d = 0 then (1 : ℝ) else 0)) =
      if d = 1 then (1 : ℝ) else 0 := by rcases d with _ | _ | d <;> simp
  simp_rw [degreeCount_cast_eq_sum_ite (delOnlyStepGraph G _) 0, degreeCount_cast_eq_sum_ite G 0]
  rw [sum_delOnlyStepGraph_comp_sub G (fun d ↦ if d = 0 then (1 : ℝ) else 0)]
  simp_rw [hterm, ← degreeCount_cast_eq_sum_ite G 0, ← degreeCount_cast_eq_sum_ite G 1]
  simp only [↓reduceIte, mul_one]; field_simp [hn']; ring

/-- Uniform vertex-averaged isolated-vertex count change under one deletion-and-addition step. -/
theorem sum_delAddStepGraph_degreeCount_zero_sub {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (n : ℝ)⁻¹ *
        (∑ v : Fin n, ((degreeCount (delAddStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ))) =
      2 + ((degreeCount G 1 : ℝ) - (degreeCount G 0 : ℝ)) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep (v : Fin n) : (degreeCount (delAddStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ) =
      ((degreeCount (delOnlyStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ)) + 1 := by
    rw [degreeCount_delAddStepGraph_zero]; push_cast; ring
  simp_rw [hstep, Finset.sum_add_distrib, mul_add, sum_delOnlyStepGraph_degreeCount_zero_sub hn G]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn']; ring

/-- Exact Model A one-step expectation of the change in isolated-vertex count. -/
theorem modelAStepExpectation_degreeCount_zero_sub {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) =
      q * (1 - 2 * r) * ((degreeCount G 0 : ℝ) / n) +
        q * (1 - r) * (∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j) +
        (1 - q) * (2 + ((degreeCount G 1 : ℝ) - (degreeCount G 0 : ℝ)) / n) := by
  rw [modelAStepExpectation_def, dupDivExpectation_degreeCount_zero_sub hn p r G,
    sum_delAddStepGraph_degreeCount_zero_sub hn G]; ring

/-- Exact Model B one-step expectation of the change in isolated-vertex count. -/
theorem modelBStepExpectation_degreeCount_zero_sub {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ))
        (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) =
      q * (1 - 2 * r) * ((degreeCount G 0 : ℝ) / n) +
        q * (1 - r) * (∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j) +
        (1 - q) * (1 + ((degreeCount G 1 : ℝ) - (degreeCount G 0 : ℝ)) / n) := by
  rw [modelBStepExpectation_def, dupDivExpectation_degreeCount_zero_sub hn p r G,
    sum_delOnlyStepGraph_degreeCount_zero_sub hn G]; ring

/-- Model B isolated-vertex recursion with upper summation limit extended to `M ≥ n - 1`. -/
theorem modelBStepExpectation_degreeCount_zero_sub_of_pred_le {n M : ℕ} (hn : 1 ≤ n)
    (hM : n - 1 ≤ M) (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ))
        (fun H ↦ (degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) =
      q * (1 - 2 * r) * ((degreeCount G 0 : ℝ) / n) +
        q * (1 - r) * (∑ j ∈ Finset.Icc 1 M, ((degreeCount G j : ℝ) / n) * p ^ j) +
        (1 - q) * (1 + ((degreeCount G 1 : ℝ) - (degreeCount G 0 : ℝ)) / n) := by
  rw [modelBStepExpectation_degreeCount_zero_sub hn p q r G,
    sum_Icc_div_degreeCount_mul_eq_of_pred_le G hM (fun j ↦ p ^ j)]

/-- Graph-dependent additive drift term in the linearized Model A isolated-vertex recursion. -/
def ddDriftV {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 - q) * (2 + (degreeCount G 1 : ℝ) / n) +
    q * (1 - r) * ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j

theorem ddDriftV_def {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    ddDriftV p q r G = (1 - q) * (2 + (degreeCount G 1 : ℝ) / n) +
      q * (1 - r) * ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j := by rfl

/-- Lower bound `2 * (1 - q) ≤ ddDriftV p q r G` for `p, q, r ∈ [0, 1]`. -/
theorem two_mul_one_sub_le_ddDriftV {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    2 * (1 - q) ≤ ddDriftV p q r G := by
  rw [ddDriftV_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg hp₀ j)
  nlinarith [mul_nonneg h1q (show 0 ≤ (degreeCount G 1 : ℝ) / n by positivity),
    mul_nonneg (mul_nonneg hq₀ h1r) hsum]

/-- Upper bound `ddDriftV p q r G ≤ 3 * (1 - q) + p * q * (1 - r)` for `p, q, r ∈ [0, 1]`. -/
theorem ddDriftV_le {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    ddDriftV p q r G ≤ 3 * (1 - q) + p * q * (1 - r) := by
  rw [ddDriftV_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  have hdeg1 : (degreeCount G 1 : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast degreeCount_le G 1)
  have hsum_le : ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j ≤ p := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hp₀
    · calc ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j
          ≤ ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa only [pow_one] using
                pow_le_pow_of_le_one hp₀ hp₁ (Finset.mem_Icc.mp hj).1) (by positivity)
        _ = (∑ j ∈ Finset.Icc 1 (n - 1), (degreeCount G j : ℝ) / n) * p :=
            (Finset.sum_mul _ _ p).symm
        _ ≤ 1 * p := mul_le_mul_of_nonneg_right (by
            rw [sum_Icc_one_div_degreeCount_eq_one_sub hn G]
            linarith [show (0 : ℝ) ≤ (degreeCount G 0 : ℝ) / n by positivity]) hp₀
        _ = p := one_mul p
  nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hq₀ h1r)]

/-- Linearized one-step expectation of isolated-vertex count in Model A with `ddParamU q r`. -/
theorem modelAStepExpectation_degreeCount_zero {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ (degreeCount H 0 : ℝ)) =
      (1 - ddParamU q r / n) * (degreeCount G 0 : ℝ) +
        ((1 - q) * (2 + (degreeCount G 1 : ℝ) / n) +
          q * (1 - r) * ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * p ^ j) := by
  have hsub := modelAStepExpectation_degreeCount_zero_sub hn p q r G
  rw [modelAStepExpectation_sub, modelAStepExpectation_const (by omega : 0 < n)] at hsub
  rw [eq_add_of_sub_eq hsub, ddParamU_def]; ring

/-- Compact `ddDriftV` form of `modelAStepExpectation_degreeCount_zero`. -/
theorem modelAStepExpectation_degreeCount_zero_eq_ddDriftV {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ (degreeCount H 0 : ℝ)) =
      (1 - ddParamU q r / n) * (degreeCount G 0 : ℝ) + ddDriftV p q r G := by
  rw [modelAStepExpectation_degreeCount_zero hn p q r G, ddDriftV_def]

/-- Specialization of `modelAStepExpectation_degreeCount_zero` to `p = 1`. -/
theorem modelAStepExpectation_one_p_degreeCount_zero {n : ℕ} (hn : 1 ≤ n) (q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation 1 q r G (fun H ↦ (degreeCount H 0 : ℝ)) =
      (1 - (1 - q + q * r) / n) * (degreeCount G 0 : ℝ) +
        (q * (1 - r) + (1 - q) * (2 + (degreeCount G 1 : ℝ) / n)) := by
  rw [modelAStepExpectation_degreeCount_zero hn 1 q r G, ddParamU_def]
  simp only [one_pow, mul_one, sum_Icc_one_div_degreeCount_eq_one_sub hn G]; ring

/-- Two-sided deterministic bounds on the `p = 1` drift term when `q ≤ 1`. -/
theorem one_p_drift_bounds {n : ℕ} {q r : ℝ} (hq₁ : q ≤ 1) (G : SimpleGraph (Fin n)) :
    2 * (1 - q) + q * (1 - r) ≤ q * (1 - r) + (1 - q) * (2 + (degreeCount G 1 : ℝ) / n) ∧
      q * (1 - r) + (1 - q) * (2 + (degreeCount G 1 : ℝ) / n) ≤ 3 * (1 - q) + q * (1 - r) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have hlo : 0 ≤ (degreeCount G 1 : ℝ) / n := by positivity
  have hhi : (degreeCount G 1 : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast degreeCount_le G 1)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Specialization of `modelAStepExpectation_degreeCount_zero` to `p = 0` and `q = 1`. -/
theorem modelAStepExpectation_zero_one_degreeCount_zero {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation 0 1 r G (fun H ↦ (degreeCount H 0 : ℝ)) =
      (1 + (1 - 2 * r) / n) * (degreeCount G 0 : ℝ) := by
  rw [modelAStepExpectation_degreeCount_zero hn 0 1 r G, ddParamU_def]
  have hsum : ∑ j ∈ Finset.Icc 1 (n - 1), ((degreeCount G j : ℝ) / n) * (0 : ℝ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]
  rw [hsum]; ring

/-- Specialization of `modelAStepExpectation_degreeCount_zero` to `p = 1` and `q = 1`. -/
theorem modelAStepExpectation_one_one_degreeCount_zero {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation 1 1 r G (fun H ↦ (degreeCount H 0 : ℝ)) =
      (1 - r / n) * (degreeCount G 0 : ℝ) + (1 - r) := by
  rw [modelAStepExpectation_one_p_degreeCount_zero hn 1 r G]; ring

/-! ### 3. Positive-degree (`k ≥ 1`) one-step recursions and specializations -/

private lemma sum_Icc_pred_choose_split {n k : ℕ} (hk : 1 ≤ k) (p : ℝ) (G : SimpleGraph (Fin n)) :
    ∑ j ∈ Finset.Icc (k - 1) (n - 1), ((Nat.choose j (k - 1) : ℝ) * (1 - p) ^ (k - 1) *
        p ^ (j - (k - 1))) * (degreeCount G j : ℝ) =
      (1 - p) ^ (k - 1) * (degreeCount G (k - 1) : ℝ) +
        ∑ j ∈ Finset.Icc k (n - 1), ((Nat.choose j (k - 1) : ℝ) * (1 - p) ^ (k - 1) *
          p ^ (j - k + 1)) * (degreeCount G j : ℝ) := by
  by_cases hkn : k - 1 ≤ n - 1
  · have hset : Finset.Icc (k - 1) (n - 1) = insert (k - 1) (Finset.Icc k (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j hj ↦ by
      rw [show j - (k - 1) = j - k + 1 by have := (Finset.mem_Icc.mp hj).1; omega])
  · simp [Finset.Icc_eq_empty hkn, Finset.Icc_eq_empty (show ¬ k ≤ n - 1 by omega),
      degreeCount_eq_zero_of_ge G (show n ≤ k - 1 by omega)]

/-- Exact expectation of the change in degree-`k` count (`1 ≤ k`) in one duplication-divergence
step. -/
theorem dupDivExpectation_degreeCount_pos_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p r : ℝ)
    (G : SimpleGraph (Fin n)) :
    dupDivExpectation p r G (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) =
      ((degreeCount G (k - 1) : ℝ) / n) *
          (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
        ((degreeCount G k : ℝ) / n) * (r + (1 - p) * (k : ℝ)) +
        (1 - r) * (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) +
        r * (∑ j ∈ Finset.Icc k (n - 1), ((degreeCount G j : ℝ) / n) *
          (Nat.choose j (k - 1) : ℝ) * p ^ (j - k + 1) * (1 - p) ^ (k - 1)) := by
  simp_rw [degreeCount_cast_eq_sum_ite _ k]
  rw [dupDivExpectation_sum_comp_sub hn p r G (fun d ↦ if d = k then (1 : ℝ) else 0)]
  have hbin_eq (d c : ℕ) : (∑ m ∈ Finset.range (d + 1),
      (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (if m = c then (1 : ℝ) else 0)) =
      if c ≤ d then (Nat.choose d c : ℝ) * (1 - p) ^ c * p ^ (d - c) else 0 := by
    by_cases hcd : c ≤ d
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hcd h', Finset.sum_eq_single c]
      · simp
      · exact fun m _ hmc ↦ by simp [hmc]
      · exact fun habs ↦ absurd (Finset.mem_range.mpr (by omega)) habs
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hcd]
      exact Finset.sum_eq_zero fun m hm ↦ by
        simp [show m ≠ c by have := Finset.mem_range.mp hm; omega]
  have hlin (d : ℕ) : (r + (1 - p) * (d : ℝ)) *
      ((if d + 1 = k then (1 : ℝ) else 0) - (if d = k then (1 : ℝ) else 0)) =
      (r + (1 - p) * ((k - 1 : ℕ) : ℝ)) * (if d = k - 1 then (1 : ℝ) else 0) -
        (r + (1 - p) * (k : ℝ)) * (if d = k then (1 : ℝ) else 0) := by
    by_cases hd1 : d = k - 1
    · subst hd1
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (show k - 1 + 1 = k by omega) h',
        ite_eq_right_iff.mpr fun h' : k - 1 = k ↦ absurd h' (by omega)]; simp
    · rw [ite_eq_right_iff.mpr fun h' : d + 1 = k ↦ False.elim (hd1 (by omega)),
        ite_eq_right_iff.mpr fun h' : d = k - 1 ↦ False.elim (hd1 h')]
      by_cases hdk : d = k <;> simp [hdk]
  have hsum_child (c : ℕ) : (∑ v : Fin n, if c ≤ vertexDegree G v then
      (Nat.choose (vertexDegree G v) c : ℝ) * (1 - p) ^ c * p ^ (vertexDegree G v - c) else 0) =
      ∑ j ∈ Finset.Icc c (n - 1),
        ((Nat.choose j c : ℝ) * (1 - p) ^ c * p ^ (j - c)) * (degreeCount G j : ℝ) := by
    rw [← sum_range_mul_degreeCount G (fun j ↦
      if c ≤ j then (Nat.choose j c : ℝ) * (1 - p) ^ c * p ^ (j - c) else 0)]
    simp_rw [ite_mul, zero_mul]; exact sum_range_ite_le_eq_sum_Icc hn c _
  simp_rw [show ∀ m : ℕ, (1 + m = k ↔ m = k - 1) from fun _ ↦ by omega, hbin_eq, hlin,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← degreeCount_cast_eq_sum_ite G, hsum_child, sum_Icc_pred_choose_split hk p G]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew (c : ℕ) (f : ℕ → ℕ) :
      ∑ j ∈ Finset.Icc k (n - 1),
          ((Nat.choose j c : ℝ) * (1 - p) ^ c * p ^ (f j)) * (degreeCount G j : ℝ) =
        (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j c : ℝ) * p ^ (f j) * (1 - p) ^ c) * n := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn']
  rw [hrew k (fun j ↦ j - k), hrew (k - 1) (fun j ↦ j - k + 1)]
  generalize (∑ j ∈ Finset.Icc k (n - 1),
      ((degreeCount G j : ℝ) / n) * (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) = S₁,
    (∑ j ∈ Finset.Icc k (n - 1), ((degreeCount G j : ℝ) / n) *
      (Nat.choose j (k - 1) : ℝ) * p ^ (j - k + 1) * (1 - p) ^ (k - 1)) = S₂
  field_simp [hn']; ring

/-- Uniform vertex-averaged change in degree-`k` count (`1 ≤ k`) under one deletion-only step. -/
theorem sum_delOnlyStepGraph_degreeCount_pos_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) :
    (n : ℝ)⁻¹ *
        (∑ v : Fin n, ((degreeCount (delOnlyStepGraph G v) k : ℝ) - (degreeCount G k : ℝ))) =
      ((k + 1 : ℕ) : ℝ) * (((degreeCount G (k + 1) : ℝ) - (degreeCount G k : ℝ)) / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (d : ℕ) : (d : ℝ) *
      ((if d - 1 = k then (1 : ℝ) else 0) - (if d = k then (1 : ℝ) else 0)) =
      ((k + 1 : ℕ) : ℝ) * (if d = k + 1 then (1 : ℝ) else 0) -
        (k : ℝ) * (if d = k then (1 : ℝ) else 0) := by
    by_cases hd1 : d = k + 1
    · subst hd1; simp
    · rw [ite_eq_right_iff.mpr fun h' : d - 1 = k ↦ False.elim (hd1 (by omega)),
        ite_eq_right_iff.mpr fun h' : d = k + 1 ↦ False.elim (hd1 h')]
      by_cases hdk : d = k <;> simp [hdk]
  simp_rw [degreeCount_cast_eq_sum_ite (delOnlyStepGraph G _) k, degreeCount_cast_eq_sum_ite G k]
  rw [sum_delOnlyStepGraph_comp_sub G (fun d ↦ if d = k then (1 : ℝ) else 0)]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← degreeCount_cast_eq_sum_ite G]
  rw [ite_eq_right_iff.mpr fun h0 : 0 = k ↦ absurd h0 (by omega)]
  push_cast; field_simp [hn']; ring

/-- Exact Model A one-step expectation of the change in degree-`k` count for `1 ≤ k`. -/
theorem modelAStepExpectation_degreeCount_pos_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) =
      ((degreeCount G (k - 1) : ℝ) / n) * q *
          (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
        ((degreeCount G k : ℝ) / n) * q * (r + (1 - p) * (k : ℝ)) +
        q * (1 - r) * (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) +
        q * r * (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j (k - 1) : ℝ) *
            p ^ (j - k + 1) * (1 - p) ^ (k - 1)) +
        (1 - q) * ((k + 1 : ℕ) : ℝ) *
          (((degreeCount G (k + 1) : ℝ) - (degreeCount G k : ℝ)) / n) := by
  rw [modelAStepExpectation_def, dupDivExpectation_degreeCount_pos_sub hn hk p r G]
  simp_rw [degreeCount_delAddStepGraph_of_pos G _ (by omega : 0 < k),
    sum_delOnlyStepGraph_degreeCount_pos_sub hn hk G]; ring

/-- For `1 ≤ k`, Model B and Model A have identical one-step expectations for the change in
degree-`k` count. -/
theorem modelBStepExpectation_degreeCount_pos_sub_eq_modelA {n k : ℕ} (hk : 1 ≤ k) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ))
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) =
      modelAStepExpectation p q r G (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) := by
  rw [modelBStepExpectation_def, modelAStepExpectation_def]
  simp_rw [degreeCount_delAddStepGraph_of_pos G _ (by omega : 0 < k)]

/-- Exact Model B one-step expectation of the change in degree-`k` count for `1 ≤ k`. -/
theorem modelBStepExpectation_degreeCount_pos_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ))
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) =
      ((degreeCount G (k - 1) : ℝ) / n) * q *
          (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
        ((degreeCount G k : ℝ) / n) * q * (r + (1 - p) * (k : ℝ)) +
        q * (1 - r) * (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) +
        q * r * (∑ j ∈ Finset.Icc k (n - 1),
          ((degreeCount G j : ℝ) / n) * (Nat.choose j (k - 1) : ℝ) *
            p ^ (j - k + 1) * (1 - p) ^ (k - 1)) +
        (1 - q) * ((k + 1 : ℕ) : ℝ) *
          (((degreeCount G (k + 1) : ℝ) - (degreeCount G k : ℝ)) / n) := by
  rw [modelBStepExpectation_degreeCount_pos_sub_eq_modelA hk p q r G,
    modelAStepExpectation_degreeCount_pos_sub hn hk p q r G]

/-- Model B positive-degree recursion (`1 ≤ k`) with upper summation limit extended to
`M ≥ n - 1`. -/
theorem modelBStepExpectation_degreeCount_pos_sub_of_pred_le {n k M : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hM : n - 1 ≤ M) (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ))
        (fun H ↦ (degreeCount H k : ℝ) - (degreeCount G k : ℝ)) =
      ((degreeCount G (k - 1) : ℝ) / n) * q *
          (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
        ((degreeCount G k : ℝ) / n) * q * (r + (1 - p) * (k : ℝ)) +
        q * (1 - r) * (∑ j ∈ Finset.Icc k M,
          ((degreeCount G j : ℝ) / n) * (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) +
        q * r * (∑ j ∈ Finset.Icc k M,
          ((degreeCount G j : ℝ) / n) * (Nat.choose j (k - 1) : ℝ) *
            p ^ (j - k + 1) * (1 - p) ^ (k - 1)) +
        (1 - q) * ((k + 1 : ℕ) : ℝ) *
          (((degreeCount G (k + 1) : ℝ) - (degreeCount G k : ℝ)) / n) := by
  have h1 := sum_Icc_div_degreeCount_mul_eq_of_pred_le (k := k) G hM
    (fun j ↦ (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k)
  have h2 := sum_Icc_div_degreeCount_mul_eq_of_pred_le (k := k) G hM
    (fun j ↦ (Nat.choose j (k - 1) : ℝ) * p ^ (j - k + 1) * (1 - p) ^ (k - 1))
  simp_rw [← mul_assoc] at h1 h2
  rw [modelBStepExpectation_degreeCount_pos_sub hn hk p q r G, h1, h2]

/-- Specialization of the Model A degree-`1` one-step expectation to `p = 1` and `q = 1`. -/
theorem modelAStepExpectation_one_one_degreeCount_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation 1 1 r G (fun H ↦ (degreeCount H 1 : ℝ)) =
      (1 - r / n) * (degreeCount G 1 : ℝ) + r * (1 + (degreeCount G 0 : ℝ) / n) := by
  have hsub := modelAStepExpectation_degreeCount_pos_sub hn (le_refl 1) 1 1 r G
  rw [modelAStepExpectation_sub, modelAStepExpectation_const (by omega : 0 < n)] at hsub
  simp only [Nat.sub_self, pow_zero, pow_one, sub_self, mul_zero, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_pow, mul_one, Finset.sum_const_zero, zero_mul,
    sum_Icc_one_div_degreeCount_eq_one_sub hn G] at hsub
  rw [eq_add_of_sub_eq hsub]; ring

/-- Specialization of the Model A degree-`k` one-step expectation (`2 ≤ k`) to `p = q = 1`. -/
theorem modelAStepExpectation_one_one_degreeCount_of_two_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (r : ℝ) (G : SimpleGraph (Fin n)) :
    modelAStepExpectation 1 1 r G (fun H ↦ (degreeCount H k : ℝ)) =
      (1 - r / n) * (degreeCount G k : ℝ) + r * ((degreeCount G (k - 1) : ℝ) / n) := by
  have hsub := modelAStepExpectation_degreeCount_pos_sub hn (by omega : 1 ≤ k) 1 1 r G
  rw [modelAStepExpectation_sub, modelAStepExpectation_const (by omega : 0 < n)] at hsub
  simp only [sub_self, zero_pow (show k ≠ 0 by omega), zero_pow (show k - 1 ≠ 0 by omega),
    mul_zero, add_zero, zero_mul, Finset.sum_const_zero, mul_one] at hsub
  rw [eq_add_of_sub_eq hsub]; ring

/-! ### 4. First- and second-moment degree-sum identities -/

/-- Auxiliary first-moment coupling parameter in the Model A second-moment recursion. -/
def ddLambda (p q r : ℝ) : ℝ :=
  2 * q * r + q * (1 - p) + (1 - q) + q * p * (1 - p) + 2 * q * r * (1 - p)

theorem ddLambda_def (p q r : ℝ) : ddLambda p q r =
    2 * q * r + q * (1 - p) + (1 - q) + q * p * (1 - p) + 2 * q * r * (1 - p) := by rfl

/-- Nonnegativity of `ddLambda p q r` for `p, q ∈ [0, 1]` and `0 ≤ r`. -/
theorem ddLambda_nonneg {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) : 0 ≤ ddLambda p q r := by
  rw [ddLambda_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  positivity

/-- Fiberwise identity identifying `∑ j < n, j^k * degreeCount G j` with
`∑ v, (vertexDegree G v)^k`. -/
theorem sum_range_pow_mul_degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) ^ k * (degreeCount G j : ℝ) =
      ∑ v : Fin n, (vertexDegree G v : ℝ) ^ k :=
  sum_range_mul_degreeCount G (fun j ↦ (j : ℝ) ^ k)

private lemma binomial_zeroth_moment (p : ℝ) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * (1 - p) ^ k * p ^ (d - k) = 1 := by
  have h := (add_pow (1 - p) p d).symm
  simp only [sub_add_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h

private lemma binomial_succ_term (p : ℝ) (m k : ℕ) :
    (Nat.choose (m + 1) (k + 1) : ℝ) * (1 - p) ^ (k + 1) *
        p ^ (m + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
      (1 - p) * ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * (1 - p) ^ k * p ^ (m - k)) := by
  have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
    exact_mod_cast (show (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k by
      linarith [Nat.add_one_mul_choose_eq m k])
  rw [Nat.succ_sub_succ_eq_sub, pow_succ]
  calc (Nat.choose (m + 1) (k + 1) : ℝ) * ((1 - p) ^ k * (1 - p)) *
          p ^ (m - k) * ((k + 1 : ℕ) : ℝ)
      = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) *
          ((1 - p) * (1 - p) ^ k * p ^ (m - k)) := by ring
    _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) *
          ((1 - p) * (1 - p) ^ k * p ^ (m - k)) := by rw [hch]
    _ = (1 - p) * ((m + 1 : ℕ) : ℝ) *
          ((Nat.choose m k : ℝ) * (1 - p) ^ k * p ^ (m - k)) := by ring

private lemma binomial_first_moment (p : ℝ) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1),
      (Nat.choose d k : ℝ) * (1 - p) ^ k * p ^ (d - k) * (k : ℝ) = (1 - p) * (d : ℝ) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp_rw [Nat.cast_zero, mul_zero, add_zero, binomial_succ_term, ← Finset.mul_sum,
      binomial_zeroth_moment, mul_one]

private lemma binomial_second_moment (p : ℝ) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * (1 - p) ^ k * p ^ (d - k) * (k : ℝ) ^ 2 =
      (1 - p) ^ 2 * (d : ℝ) ^ 2 + p * (1 - p) * (d : ℝ) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hterm (k : ℕ) : (Nat.choose (m + 1) (k + 1) : ℝ) * (1 - p) ^ (k + 1) *
        p ^ (m + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 = (1 - p) * ((m + 1 : ℕ) : ℝ) *
          ((Nat.choose m k : ℝ) * (1 - p) ^ k * p ^ (m - k) * (k : ℝ) +
            (Nat.choose m k : ℝ) * (1 - p) ^ k * p ^ (m - k)) := by
      rw [show ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) by push_cast; ring,
        ← mul_assoc, binomial_succ_term]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, binomial_first_moment,
      binomial_zeroth_moment]; push_cast; ring

/-- Exact one-step expectation of the total vertex-degree sum in Model A. -/
theorem modelAStepExpectation_sum_vertexDegree {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ ∑ w : Fin (n + 1), (vertexDegree H w : ℝ)) =
      (1 + ddKappa p q / n) * (∑ v : Fin n, (vertexDegree G v : ℝ)) + 2 * q * r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbin1 (d : ℕ) : (∑ m ∈ Finset.range (d + 1),
      (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (1 + (m : ℝ))) =
      1 + (1 - p) * (d : ℝ) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, binomial_zeroth_moment,
      binomial_first_moment]
  have hdel (d : ℕ) : (d : ℝ) * (((d - 1 : ℕ) : ℝ) - (d : ℝ)) = -(d : ℝ) := by
    cases d <;> push_cast <;> ring
  rw [modelAStepExpectation_def, dupDivExpectation_sum_comp p r G (fun d ↦ (d : ℝ)),
    sum_delAddStepGraph_comp G (fun d ↦ (d : ℝ)), ddKappa_def]
  simp_rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hbin1, binomial_first_moment, hdel]
  simp_rw [show ∀ v : Fin n,
      (r + (1 - p) * (vertexDegree G v : ℝ)) *
          (((vertexDegree G v : ℝ) + 1) - (vertexDegree G v : ℝ)) +
        r * (1 + (1 - p) * (vertexDegree G v : ℝ)) +
        (1 - r) * ((1 - p) * (vertexDegree G v : ℝ)) =
        2 * r + 2 * (1 - p) * (vertexDegree G v : ℝ) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']; ring

/-- Exact one-step expectation of the sum of squared vertex degrees in Model A. -/
theorem modelAStepExpectation_sum_sq_vertexDegree {n : ℕ} (hn : 1 ≤ n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun H ↦ ∑ w : Fin (n + 1), (vertexDegree H w : ℝ) ^ 2) =
      (1 + ddTau p q / n) * (∑ v : Fin n, (vertexDegree G v : ℝ) ^ 2) +
        (ddLambda p q r / n) * (∑ v : Fin n, (vertexDegree G v : ℝ)) + 2 * q * r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbin2 (d : ℕ) : (∑ m ∈ Finset.range (d + 1),
      (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (1 + (m : ℝ)) ^ 2) =
      1 + 2 * ((1 - p) * (d : ℝ)) + ((1 - p) ^ 2 * (d : ℝ) ^ 2 + p * (1 - p) * (d : ℝ)) := by
    simp_rw [show ∀ m : ℕ, (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (1 + (m : ℝ)) ^ 2 =
        (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) +
          2 * ((Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (m : ℝ)) +
          (Nat.choose d m : ℝ) * (1 - p) ^ m * p ^ (d - m) * (m : ℝ) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, binomial_zeroth_moment, binomial_first_moment,
      binomial_second_moment]
  have hdel (d : ℕ) :
      (d : ℝ) * (((d - 1 : ℕ) : ℝ) ^ 2 - (d : ℝ) ^ 2) = (d : ℝ) - 2 * (d : ℝ) ^ 2 := by
    cases d <;> push_cast <;> ring
  rw [modelAStepExpectation_def, dupDivExpectation_sum_comp p r G (fun d ↦ (d : ℝ) ^ 2),
    sum_delAddStepGraph_comp G (fun d ↦ (d : ℝ) ^ 2), ddTau_def, ddLambda_def]
  simp_rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow two_ne_zero, hbin2,
    binomial_second_moment, hdel]
  simp_rw [show ∀ v : Fin n,
      (r + (1 - p) * (vertexDegree G v : ℝ)) *
          (((vertexDegree G v : ℝ) + 1) ^ 2 - (vertexDegree G v : ℝ) ^ 2) +
        r * (1 + 2 * ((1 - p) * (vertexDegree G v : ℝ)) +
          ((1 - p) ^ 2 * (vertexDegree G v : ℝ) ^ 2 + p * (1 - p) * (vertexDegree G v : ℝ))) +
        (1 - r) * ((1 - p) ^ 2 * (vertexDegree G v : ℝ) ^ 2 +
          p * (1 - p) * (vertexDegree G v : ℝ)) =
        2 * r + (2 * r + (1 - p) + p * (1 - p) + 2 * r * (1 - p)) * (vertexDegree G v : ℝ) +
          (2 * (1 - p) + (1 - p) ^ 2) * (vertexDegree G v : ℝ) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']; ring

end Papers.arxiv_2501_11077
