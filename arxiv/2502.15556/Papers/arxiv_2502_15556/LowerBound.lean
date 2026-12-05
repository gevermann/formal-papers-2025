module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15556.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Query Complexity Lower Bound for Continuous Search Problems

This module formalizes Section 3 (`t1`, `main.tex:266-280`) and Appendix B (`sec-lower-bd`,
`main.tex:471-586`) of `arXiv:2502.15556`, establishing the $\Omega(1/\sqrt{\lambda})$ lower bound
on the query complexity of an arbitrary query-based quantum continuous search algorithm.

## Main definitions

- `QueryAlgorithm`: An arbitrary $q$-query continuous-variable quantum search algorithm
  $|\psi_Q^q\rangle = U_q O_Q(\alpha_q) U_{q-1} \cdots U_1 O_Q(\alpha_1) U_0 |s\rangle$
  (`main.tex:506-516`, Eq. `eqn:search_u_sequence`).
- `evalWithOracle`, `evalNoOracle`, `hybridState`: Final states with oracle, without oracle, and
  along the hybrid telescoping sequence (`main.tex:507, 521, 527`).
- `queryDist`, `avgQueryDist`: Per-region distance
  $d_{q,i} = \||\psi^q\rangle - |\psi_{Q_i}^q\rangle\|$ and average distance
  $d_q = \frac{1}{n} \sum_{i=1}^n d_{q,i}$ (`main.tex:531`).

## Main results

- `lemma1_sum_le_sqrt`, `lemma1_eq_iff`, `lemma1_max_attained`: Lemma 1 (`lemma_1`,
  `main.tex:481-502`), $\sum_{i=1}^n a_i \le \sqrt{n}$ for $\sum a_i^2 \le 1$, with equality iff
  all $a_i = 1/\sqrt{n}$.
- `lemma2_avgQueryDist_le`: Lemma 2 (`lemma_2`, `main.tex:533-549`), $d_q \le \frac{2q}{\sqrt{n}}$
  (proved using the reversed hybrid ordering so the intermediate states $|\psi^j\rangle$ are
  independent of $Q_i$).
- `lemma3_avgQueryDist_ge`, `lemma3_avgQueryDist_ge_of_targetOverlap`: Lemma 3 (`lemma_3`,
  `main.tex:553-578`), $d_q \ge \frac{1}{\sqrt{2}}(1 + \sqrt{p} - \sqrt{1-p} - \frac{2}{\sqrt{n}})$.
- `exists_pairwise_disjoint_subsets_measure_eq`: Atomless-measure partitioning lemma constructing
  disjoint measurable subregions of prescribed measures inside $A$.
- `theorem1_lowerBound_partition`: Theorem 1 (`t1`, `main.tex:270-277`),
  $q \ge \frac{1}{2\sqrt{2}}[(1 + \sqrt{p} - \sqrt{1-p})\sqrt{n} - 2]$.
- `theorem1_lowerBound_ceil`: Theorem 1 with $n = \lceil 1/\lambda \rceil$ for algorithms
  succeeding on all measurable subregions $Q \subseteq A$ of relative measure
  $1 / \lceil 1/\lambda \rceil \le \lambda$.
- `theorem1_lowerBound_exact_overlap`: Sharp Theorem 1 with $n = \lfloor 1/\lambda \rfloor$ for
  algorithms required to succeed only on regions of exact relative measure $\lambda$.
- `theorem1_ceil_counterexample_exact_overlap`: Explicit $0$-query counterexample on $[0, 1]$ with
  $\lambda = p = 24/25$ showing that $\lceil 1/\lambda \rceil = 2$ does not hold under the
  exact-overlap assumption alone (explaining why $\lfloor 1/\lambda \rfloor$ is sharp there while
  $\lceil 1/\lambda \rceil$ holds under the partition/at-most-$\lambda$ hypothesis).
-/

public section

namespace Papers.arxiv_2502_15556

open MeasureTheory Complex
open scoped InnerProductSpace ENNReal

section Lemma1

/-- Lemma 1 (`lemma_1`, `main.tex:481-502`), inequality form: if $\sum_{i=1}^n a_i^2 \le 1$,
then $\sum_{i=1}^n a_i \le \sqrt{n}$. -/
theorem lemma1_sum_le_sqrt {n : ℕ} (a : Fin n → ℝ) (hsq : ∑ i : Fin n, a i ^ 2 ≤ 1) :
    ∑ i : Fin n, a i ≤ Real.sqrt n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hnonneg : 0 ≤ ∑ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexpand : ∑ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 =
        (∑ i : Fin n, a i ^ 2) - (2 / Real.sqrt n) * (∑ i : Fin n, a i) + 1 := by
      have h1 : ∀ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 =
          a i ^ 2 - (2 / Real.sqrt n) * a i + (1 / Real.sqrt n) ^ 2 := fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hconst : (n : ℝ) * (1 / Real.sqrt n) ^ 2 = 1 := by
        rw [one_div, inv_pow, Real.sq_sqrt hn_pos.le]
        exact mul_inv_cancel₀ hn_pos.ne'
      rw [hconst]
    have hmul : (2 / Real.sqrt n) * (∑ i : Fin n, a i) ≤ 2 := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hmul hsqrt_pos.le
    have hsimp : Real.sqrt n * (2 / Real.sqrt n * ∑ i : Fin n, a i) = 2 * ∑ i : Fin n, a i := by
      field_simp [hsqrt_pos.ne']
    linarith

/-- Lemma 1 (`lemma_1`, `main.tex:481-502`), equality characterization: for $n \ge 1$ and
$\sum_{i=1}^n a_i^2 = 1$, equality $\sum_{i=1}^n a_i = \sqrt{n}$ holds iff
every $a_i = 1/\sqrt{n}$. -/
theorem lemma1_eq_iff {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (hsq : ∑ i : Fin n, a i ^ 2 = 1) :
    ∑ i : Fin n, a i = Real.sqrt n ↔ ∀ i : Fin n, a i = 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hexpand : ∑ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 =
      2 - (2 / Real.sqrt n) * (∑ i : Fin n, a i) := by
    have h1 : ∀ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 =
        a i ^ 2 - (2 / Real.sqrt n) * a i + (1 / Real.sqrt n) ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hconst : (n : ℝ) * (1 / Real.sqrt n) ^ 2 = 1 := by
      rw [one_div, inv_pow, Real.sq_sqrt hn_pos.le]
      exact mul_inv_cancel₀ hn_pos.ne'
    rw [hsq, hconst]
    ring
  constructor
  · intro heq
    have hzero : ∑ i : Fin n, (a i - 1 / Real.sqrt n) ^ 2 = 0 := by
      rw [hexpand, heq]
      field_simp [hsqrt_pos.ne']
      ring
    intro i
    have hi : (a i - 1 / Real.sqrt n) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · intro hall
    simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hsqrt_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm

/-- Lemma 1 (`lemma_1`, `main.tex:481-502`), maximum attainment: $a_i = 1/\sqrt{n}$ satisfies
$0 \le a_i \le 1$, $\sum a_i^2 = 1$, and $\sum a_i = \sqrt{n}$. -/
theorem lemma1_max_attained {n : ℕ} (hn : 0 < n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∑ i, a i ^ 2 = 1) ∧
      (∑ i, a i = Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1le
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  refine ⟨fun _ ↦ 1 / Real.sqrt n, ?_, ?_, ?_⟩
  · intro _
    refine ⟨div_nonneg zero_le_one hsqrt_pos.le, ?_⟩
    exact (div_le_one hsqrt_pos).mpr hsqrt_ge1
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow,
      Real.sq_sqrt hn_pos.le]
    exact mul_inv_cancel₀ hn_pos.ne'
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hsqrt_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm

end Lemma1

section QueryAlgorithmModel

variable {X : Type*} [MeasurableSpace X]

/-- An arbitrary $q$-query continuous-variable quantum search algorithm (`main.tex:506-516`,
Eq. `eqn:search_u_sequence`): unitaries $U_0, \dots, U_q$, phases $\alpha_1, \dots, \alpha_q$,
and a normalized source state $|s\rangle \in L^2(X, \mu; \mathbb{C})$. -/
structure QueryAlgorithm (μ : Measure X) (q : ℕ) where
  /-- Arbitrary problem-independent unitary transformations $U_0, \dots, U_q$. -/
  unitaries : Fin (q + 1) → (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
  /-- Phase parameters $\alpha_1, \dots, \alpha_q$ supplied to the oracle $O_Q(\alpha_j)$. -/
  phases : Fin q → ℝ
  /-- Normalized source state $|s\rangle$. -/
  source : Lp ℂ 2 μ
  /-- Normalization $\|\,|s\rangle\,\| = 1$. -/
  norm_source : ‖source‖ = 1

/-- General step-by-step evaluation of a $q$-query algorithm up to step $k \le q$, applying the
oracle $O_Q(\alpha_m)$ at query $m$ iff `useOracle m = true`. -/
noncomputable def evalSteps {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (useOracle : ℕ → Bool) (Q : Set X) (hQ : MeasurableSet Q) :
    (k : ℕ) → k ≤ q → Lp ℂ 2 μ
  | 0, _ => alg.unitaries ⟨0, Nat.zero_lt_succ q⟩ alg.source
  | k + 1, hk =>
    let prev := evalSteps alg useOracle Q hQ k (Nat.le_of_succ_le hk)
    let afterOracle :=
      if useOracle k then
        phaseOracle μ Q hQ (alg.phases ⟨k, hk⟩) prev
      else
        prev
    alg.unitaries ⟨k + 1, Nat.succ_lt_succ hk⟩ afterOracle

/-- Every intermediate state produced by `evalSteps` has unit norm. -/
theorem norm_evalSteps {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (useOracle : ℕ → Bool) (Q : Set X) (hQ : MeasurableSet Q) (k : ℕ) (hk : k ≤ q) :
    ‖evalSteps alg useOracle Q hQ k hk‖ = 1 := by
  induction k with
  | zero =>
    change ‖alg.unitaries ⟨0, Nat.zero_lt_succ q⟩ alg.source‖ = 1
    rw [LinearIsometryEquiv.norm_map, alg.norm_source]
  | succ k ih =>
    simp only [evalSteps, LinearIsometryEquiv.norm_map]
    split_ifs
    · rw [LinearIsometryEquiv.norm_map, ih (Nat.le_of_succ_le hk)]
    · exact ih (Nat.le_of_succ_le hk)

/-- Final state $|\psi_Q^q\rangle = U_q O_Q(\alpha_q) \cdots U_1 O_Q(\alpha_1) U_0 |s\rangle$
(`main.tex:507`, Eq. `eqn:search_u_sequence`). -/
noncomputable def evalWithOracle {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) : Lp ℂ 2 μ :=
  evalSteps alg (fun _ ↦ true) Q hQ q le_rfl

/-- Explicit formula for `evalWithOracle` on a $1$-query algorithm. -/
theorem evalWithOracle_one {μ : Measure X} (alg : QueryAlgorithm μ 1)
    (Q : Set X) (hQ : MeasurableSet Q) :
    evalWithOracle alg Q hQ =
      alg.unitaries 1 (phaseOracle μ Q hQ (alg.phases 0) (alg.unitaries 0 alg.source)) := by
  rfl

/-- Oracle-free state $|\psi^k\rangle = U_k \cdots U_0 |s\rangle$ at step $k \le q$
(`main.tex:521`). -/
noncomputable def evalNoOraclePrefix {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q) :
    (k : ℕ) → k ≤ q → Lp ℂ 2 μ
  | 0, _ => alg.unitaries ⟨0, Nat.zero_lt_succ q⟩ alg.source
  | k + 1, hk =>
    alg.unitaries ⟨k + 1, Nat.succ_lt_succ hk⟩
      (evalNoOraclePrefix alg k (Nat.le_of_succ_le hk))

/-- Final oracle-free state $|\psi^q\rangle = U_q \cdots U_0 |s\rangle$ (`main.tex:521`). -/
noncomputable def evalNoOracle {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q) : Lp ℂ 2 μ :=
  evalNoOraclePrefix alg q le_rfl

/-- Normalization of `evalNoOraclePrefix`. -/
theorem norm_evalNoOraclePrefix {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (k : ℕ) (hk : k ≤ q) :
    ‖evalNoOraclePrefix alg k hk‖ = 1 := by
  induction k with
  | zero =>
    change ‖alg.unitaries ⟨0, Nat.zero_lt_succ q⟩ alg.source‖ = 1
    rw [LinearIsometryEquiv.norm_map, alg.norm_source]
  | succ k ih =>
    simp only [evalNoOraclePrefix, LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le hk)

/-- Normalization of `evalNoOracle`. -/
theorem norm_evalNoOracle {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q) :
    ‖evalNoOracle alg‖ = 1 :=
  norm_evalNoOraclePrefix alg q le_rfl

/-- Normalization of `evalWithOracle`. -/
theorem norm_evalWithOracle {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) :
    ‖evalWithOracle alg Q hQ‖ = 1 :=
  norm_evalSteps alg (fun _ ↦ true) Q hQ q le_rfl

/-- Reversed hybrid state $|\tilde\psi_Q^{j,q}\rangle$ (`main.tex:527` corrected ordering):
applies the oracle only at queries $m \ge j$ and omits it at queries $m < j$. -/
noncomputable def hybridState {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) (j : ℕ) : Lp ℂ 2 μ :=
  evalSteps alg (fun m ↦ decide (j ≤ m)) Q hQ q le_rfl

/-- When `useOracle` is `false` on all steps `< k`, `evalSteps` equals `evalNoOraclePrefix`. -/
private theorem evalSteps_eq_noOraclePrefix {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (useOracle : ℕ → Bool) (Q : Set X) (hQ : MeasurableSet Q) (k : ℕ) (hk : k ≤ q)
    (hfalse : ∀ m < k, useOracle m = false) :
    evalSteps alg useOracle Q hQ k hk = evalNoOraclePrefix alg k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evalSteps, evalNoOraclePrefix, hfalse k (Nat.lt_succ_self k), Bool.false_eq_true,
      ↓reduceIte]
    rw [ih (Nat.le_of_succ_le hk) (fun m hm ↦ hfalse m (Nat.lt_succ_of_lt hm))]

/-- At $j = 0$, `hybridState` equals `evalWithOracle`. -/
theorem hybridState_zero {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) :
    hybridState alg Q hQ 0 = evalWithOracle alg Q hQ := by
  unfold hybridState evalWithOracle
  have hfn : (fun m ↦ decide (0 ≤ m)) = (fun _ ↦ true) := by
    funext m; simp
  rw [hfn]

/-- At $j = q$, `hybridState` equals `evalNoOracle`. -/
theorem hybridState_self {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) :
    hybridState alg Q hQ q = evalNoOracle alg := by
  unfold hybridState evalNoOracle
  refine evalSteps_eq_noOraclePrefix alg _ Q hQ q le_rfl fun m hm ↦ ?_
  simp [Nat.not_le.mpr hm]

/-- Exact single-step hybrid distance identity:
$\||\tilde\psi_Q^{j,q}\rangle - |\tilde\psi_Q^{j+1,q}\rangle\| =
  \|O_Q(\alpha_{j+1}) |\psi^j\rangle - |\psi^j\rangle\|$. -/
theorem norm_hybridState_sub_succ {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) {j : ℕ} (hj : j < q) :
    ‖hybridState alg Q hQ j - hybridState alg Q hQ (j + 1)‖ =
      ‖phaseOracle μ Q hQ (alg.phases ⟨j, hj⟩) (evalNoOraclePrefix alg j hj.le) -
        evalNoOraclePrefix alg j hj.le‖ := by
  unfold hybridState
  suffices h : ∀ (k : ℕ) (hk : k ≤ q), j + 1 ≤ k →
      ‖evalSteps alg (fun m ↦ decide (j ≤ m)) Q hQ k hk -
        evalSteps alg (fun m ↦ decide (j + 1 ≤ m)) Q hQ k hk‖ =
      ‖phaseOracle μ Q hQ (alg.phases ⟨j, hj⟩) (evalNoOraclePrefix alg j hj.le) -
        evalNoOraclePrefix alg j hj.le‖ by
    exact h q le_rfl hj
  intro k hk hjk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkj : k = j
    · subst hkj
      have hnot : ¬ (k + 1 ≤ k) := by omega
      have hkle : k ≤ q := Nat.le_of_succ_le hk
      simp only [evalSteps, le_refl, decide_true, ↓reduceIte, hnot, decide_false,
        Bool.false_eq_true]
      rw [evalSteps_eq_noOraclePrefix alg _ Q hQ k hkle
          (fun m hm ↦ decide_eq_false (Nat.not_le.mpr hm)),
        evalSteps_eq_noOraclePrefix alg _ Q hQ k hkle
          (fun m hm ↦ decide_eq_false (Nat.not_le.mpr (Nat.lt_succ_of_lt hm)))]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    · have hjk' : j + 1 ≤ k := by omega
      have h1 : decide (j ≤ k) = true := decide_eq_true (by omega)
      have h2 : decide (j + 1 ≤ k) = true := decide_eq_true hjk'
      simp only [evalSteps, h1, h2, ↓reduceIte]
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub, LinearIsometryEquiv.norm_map]
      exact ih (Nat.le_of_succ_le hk) hjk'

/-- Distance $d_{q,i} = \||\psi^q\rangle - |\psi_{Q_i}^q\rangle\|$ (`main.tex:531`). -/
noncomputable def queryDist {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Set X) (hQ : MeasurableSet Q) : ℝ :=
  ‖evalNoOracle alg - evalWithOracle alg Q hQ‖

/-- Average distance $d_q = \frac{1}{n} \sum_{i=1}^n d_{q,i}$ (`main.tex:531`). -/
noncomputable def avgQueryDist {μ : Measure X} {q n : ℕ} (alg : QueryAlgorithm μ q)
    (Q : Fin n → Set X) (hQ : ∀ i, MeasurableSet (Q i)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, queryDist alg (Q i) (hQ i)

/-- Lemma 2 (`lemma_2`, `main.tex:533-549`, Upper bound of distance by $q$ queries):
for any $n \ge 1$ pairwise disjoint measurable subregions $Q_1, \dots, Q_n$,
$d_q \le \frac{2q}{\sqrt{n}}$. -/
theorem lemma2_avgQueryDist_le {μ : Measure X} {q n : ℕ} (hn : 0 < n)
    (alg : QueryAlgorithm μ q) {Q : Fin n → Set X} (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) :
    avgQueryDist alg Q hQ ≤ (2 * (q : ℝ)) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- Step 1: telescoping triangle inequality for each region Q_i
  have htele : ∀ i : Fin n, queryDist alg (Q i) (hQ i) ≤
      ∑ j : Fin q, 2 * ‖indicatorProj μ (Q i) (hQ i) (evalNoOraclePrefix alg j.val j.isLt.le)‖ := by
    intro i
    have hsum_eq : evalWithOracle alg (Q i) (hQ i) - evalNoOracle alg =
        ∑ j ∈ Finset.range q,
          (hybridState alg (Q i) (hQ i) j - hybridState alg (Q i) (hQ i) (j + 1)) := by
      rw [← hybridState_zero alg (Q i) (hQ i), ← hybridState_self alg (Q i) (hQ i)]
      symm
      exact Finset.sum_range_sub' (fun j ↦ hybridState alg (Q i) (hQ i) j) q
    calc
      queryDist alg (Q i) (hQ i)
          = ‖evalWithOracle alg (Q i) (hQ i) - evalNoOracle alg‖ := by
        rw [queryDist, norm_sub_rev]
      _ = ‖∑ j ∈ Finset.range q,
            (hybridState alg (Q i) (hQ i) j - hybridState alg (Q i) (hQ i) (j + 1))‖ := by
        rw [hsum_eq]
      _ ≤ ∑ j ∈ Finset.range q,
            ‖hybridState alg (Q i) (hQ i) j - hybridState alg (Q i) (hQ i) (j + 1)‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin q,
            ‖hybridState alg (Q i) (hQ i) j.val - hybridState alg (Q i) (hQ i) (j.val + 1)‖ := by
        symm
        exact Fin.sum_univ_eq_sum_range
          (fun j ↦ ‖hybridState alg (Q i) (hQ i) j - hybridState alg (Q i) (hQ i) (j + 1)‖) q
      _ ≤ ∑ j : Fin q,
            2 * ‖indicatorProj μ (Q i) (hQ i) (evalNoOraclePrefix alg j.val j.isLt.le)‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_hybridState_sub_succ alg (Q i) (hQ i) j.isLt]
        exact norm_phaseOracle_sub_self_le μ (Q i) (hQ i) (alg.phases j) _
  -- Step 2: swap sums and apply Lemma 1 at each query step j
  calc
    avgQueryDist alg Q hQ
        = (1 / (n : ℝ)) * ∑ i : Fin n, queryDist alg (Q i) (hQ i) := rfl
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin q,
          2 * ‖indicatorProj μ (Q i) (hQ i) (evalNoOraclePrefix alg j.val j.isLt.le)‖ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htele i) (by positivity)
    _ = (2 / (n : ℝ)) * ∑ j : Fin q, ∑ i : Fin n,
          ‖indicatorProj μ (Q i) (hQ i) (evalNoOraclePrefix alg j.val j.isLt.le)‖ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    _ ≤ (2 / (n : ℝ)) * ∑ _j : Fin q, Real.sqrt n := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      apply lemma1_sum_le_sqrt
      have hle := sum_norm_sq_indicatorProj_le μ hQ hd (evalNoOraclePrefix alg j.val j.isLt.le)
      rw [norm_evalNoOraclePrefix, one_pow] at hle
      exact hle
    _ = (2 * (q : ℝ)) / Real.sqrt n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      nlinarith

/-- Per-region distance lower bound in Lemma 3 (`main.tex:561-565`):
if $\|P_Q |\psi_Q^q\rangle\|^2 \ge p \ge 0$, then
$d_{q,Q} \ge \frac{1}{\sqrt{2}}(\sqrt{p} - \sqrt{1-p} + 1 - 2\|P_Q|\psi^q\rangle\|)$. -/
theorem lemma3_queryDist_ge {μ : Measure X} {q : ℕ} (alg : QueryAlgorithm μ q)
    {Q : Set X} (hQ : MeasurableSet Q) {p : ℝ} (hp0 : 0 ≤ p)
    (hsucc : p ≤ ‖indicatorProj μ Q hQ (evalWithOracle alg Q hQ)‖ ^ 2) :
    (1 / Real.sqrt 2) *
        (Real.sqrt p - Real.sqrt (1 - p) + 1 -
          2 * ‖indicatorProj μ Q hQ (evalNoOracle alg)‖) ≤
      queryDist alg Q hQ := by
  set ψ := evalNoOracle alg
  set ψQ := evalWithOracle alg Q hQ
  set v := ψQ - ψ
  have hv_norm : ‖v‖ = queryDist alg Q hQ := by
    rw [queryDist, norm_sub_rev]
  -- Step 1: ‖v‖ ≥ (‖P_Q v‖ + ‖P_Q⊥ v‖) / √2
  have hpyth : ‖indicatorProj μ Q hQ v‖ ^ 2 + ‖indicatorProj μ Qᶜ hQ.compl v‖ ^ 2 = ‖v‖ ^ 2 :=
    norm_sq_indicatorProj_add_compl μ Q hQ v
  have hsqrt2 : (1 / Real.sqrt 2) *
      (‖indicatorProj μ Q hQ v‖ + ‖indicatorProj μ Qᶜ hQ.compl v‖) ≤ ‖v‖ := by
    have hsq2 : (‖indicatorProj μ Q hQ v‖ + ‖indicatorProj μ Qᶜ hQ.compl v‖) ^ 2 ≤
        2 * ‖v‖ ^ 2 := by
      have hdiff : 0 ≤ (‖indicatorProj μ Q hQ v‖ - ‖indicatorProj μ Qᶜ hQ.compl v‖) ^ 2 :=
        sq_nonneg _
      nlinarith
    have hroot := Real.sqrt_le_sqrt hsq2
    rw [Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hroot
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [one_div, inv_mul_le_iff₀ hs2]
    exact hroot
  -- Step 2: reverse triangle inequalities on Q and Qᶜ
  have htri1 : ‖indicatorProj μ Q hQ ψQ‖ - ‖indicatorProj μ Q hQ ψ‖ ≤
      ‖indicatorProj μ Q hQ v‖ := by
    have hmap : indicatorProj μ Q hQ v = indicatorProj μ Q hQ ψQ - indicatorProj μ Q hQ ψ :=
      map_sub _ _ _
    rw [hmap]
    exact norm_sub_norm_le _ _
  have htri2 : ‖indicatorProj μ Qᶜ hQ.compl ψ‖ - ‖indicatorProj μ Qᶜ hQ.compl ψQ‖ ≤
      ‖indicatorProj μ Qᶜ hQ.compl v‖ := by
    have hmap : indicatorProj μ Qᶜ hQ.compl v =
        indicatorProj μ Qᶜ hQ.compl ψQ - indicatorProj μ Qᶜ hQ.compl ψ :=
      map_sub _ _ _
    rw [hmap, norm_sub_rev]
    exact norm_sub_norm_le _ _
  -- Step 3: success probability bounds on ψQ (note p ≤ 1 is implied by hsucc and ‖ψQ‖ = 1)
  have hPψQ : Real.sqrt p ≤ ‖indicatorProj μ Q hQ ψQ‖ := by
    have hsq : Real.sqrt p ^ 2 ≤ ‖indicatorProj μ Q hQ ψQ‖ ^ 2 := by
      rwa [Real.sq_sqrt hp0]
    nlinarith [Real.sqrt_nonneg p, norm_nonneg (indicatorProj μ Q hQ ψQ)]
  have hPcψQ : ‖indicatorProj μ Qᶜ hQ.compl ψQ‖ ≤ Real.sqrt (1 - p) := by
    have hpythQ := norm_sq_indicatorProj_add_compl μ Q hQ ψQ
    rw [norm_evalWithOracle, one_pow] at hpythQ
    have hle : ‖indicatorProj μ Qᶜ hQ.compl ψQ‖ ^ 2 ≤ 1 - p := by linarith
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  -- Step 4: triangle inequality 1 = ‖ψ‖ ≤ ‖P_Q ψ‖ + ‖P_Q⊥ ψ‖
  have hPcψ : 1 - ‖indicatorProj μ Q hQ ψ‖ ≤ ‖indicatorProj μ Qᶜ hQ.compl ψ‖ := by
    have h1 : 1 = ‖ψ‖ := (norm_evalNoOracle alg).symm
    have h2 : ψ = indicatorProj μ Q hQ ψ + indicatorProj μ Qᶜ hQ.compl ψ :=
      (indicatorProj_add_compl μ Q hQ ψ).symm
    have h3 : ‖ψ‖ ≤ ‖indicatorProj μ Q hQ ψ‖ + ‖indicatorProj μ Qᶜ hQ.compl ψ‖ := by
      conv_lhs => rw [h2]
      exact norm_add_le _ _
    linarith
  -- Step 5: combine all bounds
  have hs2_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  rw [← hv_norm]
  calc
    (1 / Real.sqrt 2) *
        (Real.sqrt p - Real.sqrt (1 - p) + 1 - 2 * ‖indicatorProj μ Q hQ ψ‖)
        ≤ (1 / Real.sqrt 2) *
            (‖indicatorProj μ Q hQ v‖ + ‖indicatorProj μ Qᶜ hQ.compl v‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hs2_nonneg
      linarith
    _ ≤ ‖v‖ := hsqrt2

/-- Lemma 3 (`lemma_3`, `main.tex:553-578`, Lower bound of distance by $q$ queries):
if $\|P_{Q_i} |\psi_{Q_i}^q\rangle\|^2 \ge p \ge 0$ for all $n \ge 1$ pairwise disjoint measurable
subregions $Q_1, \dots, Q_n$, then
$d_q \ge \frac{1}{\sqrt{2}}(1 + \sqrt{p} - \sqrt{1-p} - \frac{2}{\sqrt{n}})$. -/
theorem lemma3_avgQueryDist_ge {μ : Measure X} {q n : ℕ} (hn : 0 < n)
    (alg : QueryAlgorithm μ q) {Q : Fin n → Set X} (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)))
    {p : ℝ} (hp0 : 0 ≤ p)
    (hsucc : ∀ i : Fin n,
      p ≤ ‖indicatorProj μ (Q i) (hQ i) (evalWithOracle alg (Q i) (hQ i))‖ ^ 2) :
    (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) - 2 / Real.sqrt n) ≤
      avgQueryDist alg Q hQ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsum_le : ∑ i : Fin n, ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖ ≤ Real.sqrt n := by
    apply lemma1_sum_le_sqrt
    have hle := sum_norm_sq_indicatorProj_le μ hQ hd (evalNoOracle alg)
    rw [norm_evalNoOracle, one_pow] at hle
    exact hle
  have havg_ge : (1 / (n : ℝ)) * ∑ i : Fin n,
      (1 / Real.sqrt 2) * (Real.sqrt p - Real.sqrt (1 - p) + 1 -
        2 * ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖) ≤
      avgQueryDist alg Q hQ := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact lemma3_queryDist_ge alg (hQ i) hp0 (hsucc i)
  have halg : (1 / (n : ℝ)) * ∑ i : Fin n,
      (1 / Real.sqrt 2) * (Real.sqrt p - Real.sqrt (1 - p) + 1 -
        2 * ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖) =
      (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) -
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hn_pos.ne']
    ring
  rw [halg] at havg_ge
  have hterm : (2 / (n : ℝ)) * ∑ i : Fin n, ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖ ≤
      2 / Real.sqrt n := by
    calc
      (2 / (n : ℝ)) * ∑ i : Fin n, ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖
          ≤ (2 / (n : ℝ)) * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 / Real.sqrt n := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_pos.ne']
        nlinarith
  have hs2_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  calc
    (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) - 2 / Real.sqrt n)
        ≤ (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) -
            (2 / (n : ℝ)) * ∑ i : Fin n, ‖indicatorProj μ (Q i) (hQ i) (evalNoOracle alg)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hs2_nonneg
      linarith
    _ ≤ avgQueryDist alg Q hQ := havg_ge

/-- Corollary of Lemma 3 when success is stated via overlap
$|\langle t_i | \psi_{Q_i}^q \rangle|^2 \ge p \ge 0$ with unit target states $|t_i\rangle$
supported on $Q_i$ (`main.tex:268, 554`). -/
theorem lemma3_avgQueryDist_ge_of_targetOverlap {μ : Measure X} {q n : ℕ} (hn : 0 < n)
    (alg : QueryAlgorithm μ q) {Q : Fin n → Set X} (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)))
    {t : Fin n → Lp ℂ 2 μ} (ht_norm : ∀ i, ‖t i‖ = 1)
    (ht_supp : ∀ i, indicatorProj μ (Q i) (hQ i) (t i) = t i)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hsucc : ∀ i : Fin n, p ≤ ‖⟪t i, evalWithOracle alg (Q i) (hQ i)⟫_ℂ‖ ^ 2) :
    (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) - 2 / Real.sqrt n) ≤
      avgQueryDist alg Q hQ := by
  refine lemma3_avgQueryDist_ge hn alg hQ hd hp0 fun i ↦ ?_
  calc
    p ≤ ‖⟪t i, evalWithOracle alg (Q i) (hQ i)⟫_ℂ‖ ^ 2 := hsucc i
    _ = ‖⟪indicatorProj μ (Q i) (hQ i) (t i), evalWithOracle alg (Q i) (hQ i)⟫_ℂ‖ ^ 2 := by
      rw [ht_supp i]
    _ = ‖⟪t i, indicatorProj μ (Q i) (hQ i) (evalWithOracle alg (Q i) (hQ i))⟫_ℂ‖ ^ 2 := by
      rw [inner_indicatorProj_left]
    _ ≤ (‖t i‖ * ‖indicatorProj μ (Q i) (hQ i) (evalWithOracle alg (Q i) (hQ i))‖) ^ 2 := by
      gcongr
      exact norm_inner_le_norm (𝕜 := ℂ) _ _
    _ = ‖indicatorProj μ (Q i) (hQ i) (evalWithOracle alg (Q i) (hQ i))‖ ^ 2 := by
      rw [ht_norm i, one_mul]

/-- Theorem 1 (`t1`, `main.tex:270-277, 581-585`), partition form:
combining Lemma 2 and Lemma 3 yields
$q \ge \frac{1}{2\sqrt{2}} [(1 + \sqrt{p} - \sqrt{1-p})\sqrt{n} - 2]$. -/
theorem theorem1_lowerBound_partition {μ : Measure X} {q n : ℕ} (hn : 0 < n)
    (alg : QueryAlgorithm μ q) {Q : Fin n → Set X} (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)))
    {p : ℝ} (hp0 : 0 ≤ p)
    (hsucc : ∀ i : Fin n,
      p ≤ ‖indicatorProj μ (Q i) (hQ i) (evalWithOracle alg (Q i) (hQ i))‖ ^ 2) :
    (1 / (2 * Real.sqrt 2)) *
        ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt n - 2) ≤ (q : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 := lemma2_avgQueryDist_le hn alg hQ hd
  have h3 := lemma3_avgQueryDist_ge hn alg hQ hd hp0 hsucc
  have hcomb : (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) - 2 / Real.sqrt n) ≤
      (2 * (q : ℝ)) / Real.sqrt n := le_trans h3 h2
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (div_nonneg hsqrt_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hlhs : (1 / Real.sqrt 2) * (1 + Real.sqrt p - Real.sqrt (1 - p) - 2 / Real.sqrt n) *
      (Real.sqrt n / 2) =
      (1 / (2 * Real.sqrt 2)) * ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt n - 2) := by
    field_simp [hsqrt_pos.ne', hs2_pos.ne']
  have hrhs : (2 * (q : ℝ)) / Real.sqrt n * (Real.sqrt n / 2) = (q : ℝ) := by
    field_simp [hsqrt_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

end QueryAlgorithmModel

section AtomlessCSPPartitions

/-- Atomless-measure partitioning lemma (via `TauCeti`'s Sierpiński/atomless transport theorem):
inside any measurable set $A$ of finite measure in a standard Borel space with a diffuse measure
(`NullSingletonClass μ`), any finite family of nonnegative target measures summing to $\le \mu(A)$
is realized by pairwise disjoint measurable subsets $Q_1, \dots, Q_n \subseteq A$. -/
theorem exists_pairwise_disjoint_subsets_measure_eq {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [NullSingletonClass μ]
    {A : Set X} (hA : MeasurableSet A) (hA_lt : μ A ≠ ∞)
    {n : ℕ} (v : Fin n → ℝ≥0∞) (hv : ∑ i : Fin n, v i ≤ μ A) :
    ∃ Q : Fin n → Set X,
      (∀ i, Q i ⊆ A) ∧
      (∀ i, MeasurableSet (Q i)) ∧
      Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) ∧
      (∀ i, μ (Q i) = v i) := by
  induction n generalizing A with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    have hv_split : v 0 + ∑ i : Fin n, v i.succ ≤ μ A := by
      simpa [Fin.sum_univ_succ] using hv
    have hv0_le : v 0 ≤ μ A := le_trans le_self_add hv_split
    obtain ⟨Q0, hQ0_sub, hQ0_meas, hQ0_vol⟩ :=
      Measure.exists_subset_measure_eq_of_nullSingleton μ hA hA_lt hv0_le
    have hrem_meas : MeasurableSet (A \ Q0) := hA.diff hQ0_meas
    have hrem_lt : μ (A \ Q0) ≠ ∞ := ne_top_of_le_ne_top hA_lt (measure_mono Set.sdiff_subset)
    have hQ0_lt : μ Q0 ≠ ∞ := ne_top_of_le_ne_top hA_lt (measure_mono hQ0_sub)
    have hrem_vol : μ (A \ Q0) = μ A - μ Q0 :=
      measure_sdiff hQ0_sub hQ0_meas.nullMeasurableSet hQ0_lt
    have hv_tail : ∑ i : Fin n, v i.succ ≤ μ (A \ Q0) := by
      rw [hrem_vol, hQ0_vol]
      exact ENNReal.le_sub_of_add_le_left (hQ0_vol ▸ hQ0_lt) (by simpa [add_comm] using hv_split)
    obtain ⟨Qtail, htail_sub, htail_meas, htail_disj, htail_vol⟩ :=
      ih hrem_meas hrem_lt (fun i ↦ v i.succ) hv_tail
    let Q : Fin (n + 1) → Set X := Fin.cons Q0 Qtail
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hQ0_sub (fun j ↦ (htail_sub j).trans Set.sdiff_subset) i
    · intro i
      refine Fin.cases hQ0_meas htail_meas i
    · intro i
      refine Fin.cases (motive := fun i ↦ ∀ j, i ≠ j → Disjoint (Q i) (Q j)) ?_ ?_ i
      · intro j
        refine Fin.cases (motive := fun j ↦ (0 : Fin (n + 1)) ≠ j → Disjoint (Q 0) (Q j)) ?_ ?_ j
        · intro h
          exact absurd rfl h
        · intro j' _
          simpa [Q] using Set.disjoint_of_subset_right (htail_sub j') disjoint_sdiff_self_right
      · intro i' j
        refine Fin.cases (motive := fun j ↦ i'.succ ≠ j → Disjoint (Q i'.succ) (Q j)) ?_ ?_ j
        · intro _
          simpa [Q] using Set.disjoint_of_subset_left (htail_sub i') disjoint_sdiff_self_left
        · intro j' hij'
          have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.succ h)
          simpa [Q] using htail_disj hne
    · intro i
      refine Fin.cases hQ0_vol htail_vol i

/-- Theorem 1 (`t1`, `main.tex:270-277`) with $n = \lceil 1/\lambda \rceil$ on any diffuse standard
Borel search space (including compact measurable $A \subseteq \mathbb{R}^d$ with Lebesgue measure):
if a $q$-query quantum algorithm succeeds with probability $\ge p \ge 0$ on every measurable
subregion $Q \subseteq A$ of relative measure $\mu(Q)/\mu(A) = 1 / \lceil 1/\lambda \rceil$
(the partition piece size $\le \lambda$ used in Appendix B, `main.tex:517`), then
$q \ge \frac{1}{2\sqrt{2}} [(1 + \sqrt{p} - \sqrt{1-p})\sqrt{\lceil 1/\lambda \rceil} - 2]$. -/
theorem theorem1_lowerBound_ceil {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [NullSingletonClass μ]
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (hA_lt : μ A ≠ ∞)
    {lam p : ℝ} (hlam0 : 0 < lam) (hp0 : 0 ≤ p)
    {q : ℕ} (alg : QueryAlgorithm μ q)
    (hsolve : ∀ (Q : Set X) (hQ : MeasurableSet Q), Q ⊆ A →
      μ.real Q / μ.real A = 1 / (Nat.ceil (1 / lam) : ℝ) →
      p ≤ ‖indicatorProj μ Q hQ (evalWithOracle alg Q hQ)‖ ^ 2) :
    let n : ℕ := Nat.ceil (1 / lam)
    (1 / (2 * Real.sqrt 2)) *
        ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt n - 2) ≤ (q : ℝ) := by
  intro n
  have hn : 0 < n := Nat.ceil_pos.mpr (one_div_pos.mpr hlam0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrealA_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_lt
  set piece : ℝ≥0∞ := ENNReal.ofReal (μ.real A / (n : ℝ))
  have hsum_piece : ∑ _i : Fin n, piece ≤ μ A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      mul_div_cancel₀ _ hn_pos.ne', Measure.real, ENNReal.ofReal_toReal hA_lt]
  obtain ⟨Q, hQ_sub, hQ_meas, hQ_disj, hQ_vol⟩ :=
    exists_pairwise_disjoint_subsets_measure_eq μ hA hA_lt (fun _ : Fin n ↦ piece) hsum_piece
  refine theorem1_lowerBound_partition hn alg hQ_meas hQ_disj hp0 fun i ↦ ?_
  have hQreal : μ.real (Q i) = μ.real A / (n : ℝ) := by
    rw [Measure.real, hQ_vol i, ENNReal.toReal_ofReal (div_nonneg hrealA_pos.le hn_pos.le)]
  have hratio : μ.real (Q i) / μ.real A = 1 / (n : ℝ) := by
    rw [hQreal]
    field_simp [hrealA_pos.ne', hn_pos.ne']
  exact hsolve (Q i) (hQ_meas i) (hQ_sub i) hratio

/-- Sharp Theorem 1 (`t1`, `main.tex:270-277`) with $n = \lfloor 1/\lambda \rfloor$ for algorithms
required to succeed only on measurable target regions of *exact* relative measure
$\mu(Q)/\mu(A) = \lambda$ (valid for all $0 < \lambda \le 1$). -/
theorem theorem1_lowerBound_exact_overlap {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [NullSingletonClass μ]
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (hA_lt : μ A ≠ ∞)
    {lam p : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hp0 : 0 ≤ p)
    {q : ℕ} (alg : QueryAlgorithm μ q)
    (hsolve : ∀ (Q : Set X) (hQ : MeasurableSet Q), Q ⊆ A →
      μ.real Q / μ.real A = lam →
      p ≤ ‖indicatorProj μ Q hQ (evalWithOracle alg Q hQ)‖ ^ 2) :
    let n : ℕ := Nat.floor (1 / lam)
    (1 / (2 * Real.sqrt 2)) *
        ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt n - 2) ≤ (q : ℝ) := by
  intro n
  have h1le : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
  have hn : 0 < n := Nat.floor_pos.mpr h1le
  have hrealA_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_lt
  set piece : ℝ≥0∞ := ENNReal.ofReal (lam * μ.real A)
  have hsum_piece : ∑ _i : Fin n, piece ≤ μ A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_toReal hA_lt]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfl : (n : ℝ) ≤ 1 / lam := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hfl (mul_nonneg hlam0.le hrealA_pos.le)
    calc
      (n : ℝ) * (lam * μ.real A) ≤ (1 / lam) * (lam * μ.real A) := hmul
      _ = μ.real A := by field_simp [hlam0.ne']
  obtain ⟨Q, hQ_sub, hQ_meas, hQ_disj, hQ_vol⟩ :=
    exists_pairwise_disjoint_subsets_measure_eq μ hA hA_lt (fun _ : Fin n ↦ piece) hsum_piece
  refine theorem1_lowerBound_partition hn alg hQ_meas hQ_disj hp0 fun i ↦ ?_
  have hQreal : μ.real (Q i) = lam * μ.real A := by
    rw [Measure.real, hQ_vol i, ENNReal.toReal_ofReal (mul_nonneg hlam0.le hrealA_pos.le)]
  refine hsolve (Q i) (hQ_meas i) (hQ_sub i) ?_
  rw [hQreal, mul_div_cancel_right₀ _ hrealA_pos.ne']

/-- Explicit $0$-query counterexample showing why $n = \lceil 1/\lambda \rceil$ fails when an
algorithm is only required to succeed on regions of *exact* relative measure $\lambda$:
on $A = [0, 1] \subset \mathbb{R}$ with $\lambda = p = 24/25$, the $0$-query uniform state
$|\varphi_e\rangle$ achieves overlap $|\langle t_Q | \varphi_e \rangle|^2 = 24/25 = p$ for every
measurable $Q \subseteq [0, 1]$ with $\mu(Q)/\mu(A) = 24/25$, yet the $\lceil 1/\lambda \rceil = 2$
bound evaluates to a strictly positive lower bound $> 0 = q$. -/
theorem theorem1_ceil_counterexample_exact_overlap :
    let A : Set ℝ := Set.Icc 0 1
    let lam : ℝ := 24 / 25
    let p : ℝ := 24 / 25
    MeasurableSet A ∧ 0 < volume A ∧ volume A ≠ ∞ ∧
      ∃ alg : QueryAlgorithm (volume : Measure ℝ) 0,
        (∀ (Q : Set ℝ) (hQ : MeasurableSet Q), Q ⊆ A →
          volume.real Q / volume.real A = lam →
          p ≤ ‖indicatorProj (volume : Measure ℝ) Q hQ (evalWithOracle alg Q hQ)‖ ^ 2) ∧
        (0 : ℝ) < (1 / (2 * Real.sqrt 2)) *
          ((1 + Real.sqrt p - Real.sqrt (1 - p)) * Real.sqrt (Nat.ceil (1 / lam) : ℕ) - 2) := by
  intro A lam p
  have hA : MeasurableSet A := measurableSet_Icc
  have hvolA : volume A = 1 := by
    simp [A, Real.volume_Icc]
  have hA_pos : 0 < volume A := by simp [hvolA]
  have hA_lt : volume A ≠ ∞ := by simp [hvolA]
  let alg : QueryAlgorithm (volume : Measure ℝ) 0 :=
    { unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ))
      phases := Fin.elim0
      source := uniformState (volume : Measure ℝ) A hA hA_lt
      norm_source := norm_uniformState (volume : Measure ℝ) hA hA_pos hA_lt }
  refine ⟨hA, hA_pos, hA_lt, alg, ?_, ?_⟩
  · intro Q hQ hQA hratio
    have heval : evalWithOracle alg Q hQ = uniformState (volume : Measure ℝ) A hA hA_lt := rfl
    rw [heval]
    have hov := targetOverlap_uniformState (volume : Measure ℝ) hA hQ hQA hA_pos hA_lt
    rw [targetOverlap_eq_norm_sq] at hov
    rw [hov, hratio]
  · have hceil : Nat.ceil (1 / lam) = 2 := by
      have h1 : (1 : ℝ) < 1 / lam := by norm_num [lam]
      have h2 : 1 / lam ≤ 2 := by norm_num [lam]
      exact le_antisymm (Nat.ceil_le.mpr (by simpa using h2))
        (Nat.lt_ceil.mpr (by simpa using h1))
    rw [hceil]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine mul_pos (by positivity) ?_
    have hsp : (9 / 10 : ℝ) < Real.sqrt p := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num [p]
    have hs1mp : Real.sqrt (1 - p) = 1 / 5 := by
      rw [show (1 : ℝ) - p = (1 / 5) ^ 2 by norm_num [p]]
      exact Real.sqrt_sq (by norm_num)
    have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [hs1mp]
    simp only [Nat.cast_ofNat]
    nlinarith

end AtomlessCSPPartitions

end Papers.arxiv_2502_15556

end
