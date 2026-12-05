module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17543.SemidefiniteTools
public import Papers.arxiv_2504_17543.Formulations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Valid Inequalities, Strengthened SDP Models, and Non-ROAD Counterexamples

Formalization under standard Lean axioms of the valid inequalities and strengthened semidefinite
models from Section 3.1 and the non-ROAD family `(CE)_m`, Conjecture 2, and `m = 5` witnesses from
Appendix B of Villuendas, Besançon, and Malick,
"Knapsack with compactness: a semidefinite approach" (`arXiv:2504.17543`).

## Main declarations

- **Sherali–Adams cuts and Frobenius Cauchy–Schwarz linearization**:
  `prod_mul_prod_one_sub_nonneg`, `trace_transpose_mul_sq_le`, `trace_diagonal_mul_sq_le`,
  `dotProduct_sq_eq_linearized_vecMulVec`, `IsMcCormickValid`, `IsTriangleCutValid`,
  `IsKnapsackRLTValid`, `IsCauchySchwarzCutValid`, `IsStrengthenedValid`, and
  `isStrengthenedValid_vecMulVec`.
- **Strengthened SDP relaxations `(mKPC)^+_SDP` and `(PmKPC)^+`**:
  `IsStrengthenedSDPFeasible`, `IsStrengthenedSDPOptimal`, `strengthenedSDPFeasibleSet`,
  `strengthenedSDPOptVal`, `isCompact_strengthenedSDPFeasibleSet`,
  `convex_strengthenedSDPFeasibleSet`, `exists_isStrengthenedSDPOptimal_of_feasible`,
  `isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible`,
  `isMKPCLPRelaxFeasible_diag_of_isStrengthenedSDPFeasible`,
  `mkpcLPOptVal_le_strengthenedSDPOptVal`, `strengthenedSDPOptVal_le_mkpcOptVal`,
  `strengthenedPenalizedSDPObj`, `IsStrengthenedPenalizedSDPFeasible`,
  `IsStrengthenedPenalizedSDPOptimal`, `strengthenedPenalizedSDPFeasibleSet`,
  `strengthenedPenalizedSDPOptVal`, `isCompact_strengthenedPenalizedSDPFeasibleSet`,
  `convex_strengthenedPenalizedSDPFeasibleSet`,
  `exists_isStrengthenedPenalizedSDPOptimal_of_feasible`,
  `strengthenedPenalizedSDPOptVal_le_strengthenedSDPOptVal`, and
  `strengthenedPenalizedSDPOptVal_le_mkpcOptVal`.
- **Appendix B non-ROAD family `(CE)_m`, Conjecture 2, and `m = 5` gap theorems**:
  `ceWeight`, `ceCost`, `ceThreshold`, `ceAltVec`, `isMKPCFeasible_one_ce`, `mkpcOptVal_ce`,
  `NonROADCEMConjecture`, `roadMatrix_not_quadCompact_of_witness`,
  `ce5LPWitness`, `isMKPCLPRelaxOptimal_ce5LPWitness`, `mkpcLPOptVal_ce5`,
  `ce5LPWitness_violates_quad_compact`, `ce5SDPWitness`,
  `ce5SDPWitness_obj_lt_mkpcLPOptVal`, `ce5SDPWitness_strict_gap`, and
  `not_isMcCormickValid_ce5SDPWitness`.

## Source correspondence

Corresponds to
`Knapsack_with_compactness,_a_semidefinite_approach.tex`:
- Section 3.1: Eqs. (11)–(14), `(mKPC)^+_SDP`, `(PmKPC)^+`.
- Appendix B: `(CE)_m`,
  Conjecture 2, `m = 5` LP witness
  `14/3`, quadratic compactness violation at `(2, 9)`, and SDP gap witness `ce5SDPWitness` (`9/2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2504_17543

/-! ### Sherali–Adams cuts and valid inequalities (Section 3.1, Eqs. (11)–(14)) -/

section ValidInequalities

variable {ι : Type*}

/-- General Sherali–Adams product inequality for binary vectors: for any `I, J : Finset ι`,
`0 ≤ (∏ i ∈ I, x i) * (∏ j ∈ J, (1 - x j))`. -/
theorem prod_mul_prod_one_sub_nonneg {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (I J : Finset ι) : 0 ≤ (∏ i ∈ I, x i) * (∏ j ∈ J, (1 - x j)) :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ hx.nonneg i)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx.le_one j))

/-- Degree-2 Sherali–Adams product `x i * x j ≥ 0` on binary vectors. -/
theorem mul_nonneg_of_isBinaryVec {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) (i j : ι) :
    0 ≤ x i * x j := mul_nonneg (hx.nonneg i) (hx.nonneg j)

/-- Degree-2 Sherali–Adams product `x i * (1 - x j) ≥ 0` on binary vectors. -/
theorem mul_one_sub_nonneg_of_isBinaryVec {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (i j : ι) : 0 ≤ x i * (1 - x j) :=
  mul_nonneg (hx.nonneg i) (sub_nonneg.mpr (hx.le_one j))

/-- Degree-2 Sherali–Adams product `(1 - x i) * (1 - x j) ≥ 0` on binary vectors. -/
theorem one_sub_mul_one_sub_nonneg_of_isBinaryVec {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (i j : ι) : 0 ≤ (1 - x i) * (1 - x j) :=
  mul_nonneg (sub_nonneg.mpr (hx.le_one i)) (sub_nonneg.mpr (hx.le_one j))

/-- Binary triangle quadratic inequality `(x k - x i) * (x k - x j) ≥ 0`. -/
theorem sub_mul_sub_nonneg_of_isBinaryVec {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (i j k : ι) : 0 ≤ (x k - x i) * (x k - x j) := by
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx k with hk | hk
  · rw [hk, zero_sub, zero_sub, neg_mul_neg]; exact mul_nonneg (hx.nonneg i) (hx.nonneg j)
  · rw [hk]; exact mul_nonneg (sub_nonneg.mpr (hx.le_one i)) (sub_nonneg.mpr (hx.le_one j))

/-- Binary triangle quadratic inequality `(1 - x k - x i) * (1 - x k - x j) ≥ 0`. -/
theorem one_sub_sub_mul_nonneg_of_isBinaryVec {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (i j k : ι) : 0 ≤ (1 - x k - x i) * (1 - x k - x j) := by
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx k with hk | hk <;>
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with hi | hi <;>
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx j with hj | hj <;>
    norm_num [hk, hi, hj]

end ValidInequalities

section FrobeniusCauchySchwarz

/-- General Frobenius Cauchy–Schwarz inequality for matrices:
`((Aᵀ * B).trace) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * (∑ i, ∑ j, B i j ^ 2)`. -/
theorem trace_transpose_mul_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ((Aᵀ * B).trace) ^ 2 ≤ (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ i : m, ∑ j : n, B i j ^ 2) := by
  have htr : (Aᵀ * B).trace = ∑ p : m × n, A p.1 p.2 * B p.1 p.2 := by
    calc
      (Aᵀ * B).trace = ∑ j : n, ∑ i : m, A i j * B i j := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ i : m, ∑ j : n, A i j * B i j := Finset.sum_comm
      _ = ∑ p : m × n, A p.1 p.2 * B p.1 p.2 :=
          (Fintype.sum_prod_type (fun p : m × n ↦ A p.1 p.2 * B p.1 p.2)).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  rw [← htr, Fintype.sum_prod_type (fun p : m × n ↦ A p.1 p.2 ^ 2),
    Fintype.sum_prod_type (fun p : m × n ↦ B p.1 p.2 ^ 2)] at hcs
  exact hcs

private lemma trace_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) (X : Matrix n n ℝ) :
    (Matrix.diagonal w * X).trace = ∑ i : n, w i * X i i := by
  simp [Matrix.trace, Matrix.diag]

/-- Squared Frobenius norm of a diagonal matrix:
`∑ i, ∑ j, (Matrix.diagonal w i j) ^ 2 = ∑ i, w i ^ 2`. -/
theorem sum_sum_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) :
    ∑ i : n, ∑ j : n, (Matrix.diagonal w i j) ^ 2 = ∑ i : n, w i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : n, (Matrix.diagonal w i j) ^ 2 =
      ∑ j : n, if i = j then w i ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]
  rw [hrow, Finset.sum_ite_eq Finset.univ i (fun _ ↦ w i ^ 2)]; simp

/-- Frobenius Cauchy–Schwarz inequality specialized to `A = Matrix.diagonal w`:
`((Matrix.diagonal w * X).trace) ^ 2 ≤ (∑ i, w i ^ 2) * (∑ i, ∑ j, X i j ^ 2)`. -/
theorem trace_diagonal_mul_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) (X : Matrix n n ℝ) :
    ((Matrix.diagonal w * X).trace) ^ 2 ≤
      (∑ i : n, w i ^ 2) * (∑ i : n, ∑ j : n, X i j ^ 2) := by
  have h := trace_transpose_mul_sq_le (Matrix.diagonal w) X
  rwa [Matrix.diagonal_transpose, sum_sum_diagonal_sq] at h

/-- Diagonal of `vecMulVec x x` equals `x` when `x` is binary. -/
theorem diag_vecMulVec_of_isBinaryVec {ι : Type*} {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) : Matrix.diag (Matrix.vecMulVec x x) = x := by
  ext i; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq]; exact hx.sq_eq i

/-- For binary `x`, `(Matrix.diagonal w * vecMulVec x x).trace = w ⬝ᵥ x`. -/
theorem trace_diagonal_mul_vecMulVec_of_isBinaryVec {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (Matrix.diagonal w * Matrix.vecMulVec x x).trace = w ⬝ᵥ x := by
  rw [trace_diagonal_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.vecMulVec_apply, ← sq, hx.sq_eq i]

/-- Decomposition of `(∑ i : Fin n, a i) ^ 2` into diagonal squares and upper-triangular cross
terms. -/
theorem sum_sq_eq_sum_sq_add_two_mul_sum_lt {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 = (∑ i : Fin n, a i ^ 2) +
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j := by
  have hsplit : ∀ i : Fin n, (∑ j : Fin n, a i * a j) =
      a i ^ 2 + (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), a i * a j := fun i ↦ by
    calc
      ∑ j : Fin n, a i * a j = ∑ j : Fin n, ((if j = i then a i ^ 2 else 0) +
          (if i < j then a i * a j else 0) + (if j < i then a i * a j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rcases lt_trichotomy i j with hij | rfl | hij
          · simp [ne_of_gt hij, hij, not_lt_of_gt hij]
          · simp [sq]
          · simp [ne_of_lt hij, hij, not_lt_of_gt hij]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
  have hsymm :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), a i * a j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j := by
    rw [show (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), a i * a j) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), a p.1 * a p.2 by
      simp only [Finset.sum_filter]; rw [Fintype.sum_prod_type]]
    rw [show (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), a p.1 * a p.2 by
      simp only [Finset.sum_filter]; rw [Fintype.sum_prod_type]]
    exact Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ hp ↦ Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa using hq, rfl⟩) (fun _ _ ↦ mul_comm _ _)
  calc
    (∑ i : Fin n, a i) ^ 2 = (∑ i : Fin n, a i) * (∑ j : Fin n, a j) := sq _
    _ = ∑ i : Fin n, ∑ j : Fin n, a i * a j := Finset.sum_mul_sum Finset.univ Finset.univ a a
    _ = ∑ i : Fin n, (a i ^ 2 + (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), a i * a j) :=
        Finset.sum_congr rfl fun i _ ↦ hsplit i
    _ = (∑ i : Fin n, a i ^ 2) +
          2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), a i * a j := by
        simp only [Finset.sum_add_distrib, hsymm]; ring

/-- Linearized expansion of `(w ⬝ᵥ x) ^ 2` in terms of `Matrix.vecMulVec x x`. -/
theorem dotProduct_sq_eq_linearized_vecMulVec {n : ℕ} (w x : Fin n → ℝ) :
    (w ⬝ᵥ x) ^ 2 =
      (∑ i : Fin n, w i ^ 2 * Matrix.vecMulVec x x i i) +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          w i * w j * Matrix.vecMulVec x x i j := by
  rw [show (w ⬝ᵥ x) ^ 2 = (∑ i : Fin n, w i * x i) ^ 2 from rfl,
    sum_sq_eq_sum_sq_add_two_mul_sum_lt (fun i : Fin n ↦ w i * x i)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Matrix.vecMulVec_apply]; ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.vecMulVec_apply]; ring

/-- For binary `x`, every entry of `Matrix.vecMulVec x x` is in `{0, 1}`, so its squared
Frobenius norm equals the grand sum of its entries. -/
theorem sum_sum_vecMulVec_sq_eq_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    ∑ i : Fin n, ∑ j : Fin n, Matrix.vecMulVec x x i j ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, Matrix.vecMulVec x x i j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with hi | hi <;>
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx j with hj | hj <;> norm_num [hi, hj]

end FrobeniusCauchySchwarz

section CutDefinitions

variable {n : ℕ}

/-- McCormick linearization cuts (Eq. (11)): for all `i, j : Fin n`,
`0 ≤ X i j`, `X i j ≤ X i i`, and `X i i + X j j - 1 ≤ X i j`. -/
def IsMcCormickValid (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ X i j ∧ X i j ≤ X i i ∧ X i i + X j j - 1 ≤ X i j
lemma isMcCormickValid_def (X : Matrix (Fin n) (Fin n) ℝ) : IsMcCormickValid X =
    (∀ i j : Fin n, 0 ≤ X i j ∧ X i j ≤ X i i ∧ X i i + X j j - 1 ≤ X i j) := rfl
@[simp, grind =] lemma isMcCormickValid_iff (X : Matrix (Fin n) (Fin n) ℝ) : IsMcCormickValid X ↔
    ∀ i j : Fin n, 0 ≤ X i j ∧ X i j ≤ X i i ∧ X i i + X j j - 1 ≤ X i j := Iff.rfl

/-- Triangle valid inequalities (Eq. (12)): for all `i, j, k : Fin n`,
`X i k + X j k ≤ X k k + X i j` and `X i i + X j j + X k k - 1 ≤ X i k + X j k + X i j`. -/
def IsTriangleCutValid (X : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j k : Fin n,
  X i k + X j k ≤ X k k + X i j ∧ X i i + X j j + X k k - 1 ≤ X i k + X j k + X i j
lemma isTriangleCutValid_def (X : Matrix (Fin n) (Fin n) ℝ) : IsTriangleCutValid X =
    (∀ i j k : Fin n, X i k + X j k ≤ X k k + X i j ∧
      X i i + X j j + X k k - 1 ≤ X i k + X j k + X i j) := rfl
@[simp, grind =] lemma isTriangleCutValid_iff (X : Matrix (Fin n) (Fin n) ℝ) :
    IsTriangleCutValid X ↔ ∀ i j k : Fin n, X i k + X j k ≤ X k k + X i j ∧
      X i i + X j j + X k k - 1 ≤ X i k + X j k + X i j := Iff.rfl

/-- Knapsack Reformulation-Linearization Technique (RLT) cuts (Eq. (13)): for every `j : Fin n`,
`q * X j j ≤ ∑ i, w i * X i j` and `∑ i, w i * X i j ≤ q * (X j j - 1) + ∑ i, w i * X i i`. -/
def IsKnapsackRLTValid (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, q * X j j ≤ (∑ i : Fin n, w i * X i j) ∧
    (∑ i : Fin n, w i * X i j) ≤ q * (X j j - 1) + ∑ i : Fin n, w i * X i i
lemma isKnapsackRLTValid_def (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsKnapsackRLTValid w q X = (∀ j : Fin n, q * X j j ≤ (∑ i : Fin n, w i * X i j) ∧
      (∑ i : Fin n, w i * X i j) ≤ q * (X j j - 1) + ∑ i : Fin n, w i * X i i) := rfl
@[simp, grind =] lemma isKnapsackRLTValid_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsKnapsackRLTValid w q X ↔
    ∀ j : Fin n, q * X j j ≤ (∑ i : Fin n, w i * X i j) ∧
      (∑ i : Fin n, w i * X i j) ≤ q * (X j j - 1) + ∑ i : Fin n, w i * X i i := Iff.rfl

/-- Linearized Frobenius Cauchy–Schwarz valid inequality (Eq. (14)):
`∑ i, w i ^ 2 * X i i + 2 * ∑_{i < j} w i * w j * X i j ≤ (∑ i, w i ^ 2) * (∑ i, ∑ j, X i j)`.
-/
def IsCauchySchwarzCutValid (w : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∑ i : Fin n, w i ^ 2 * X i i) +
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * X i j) ≤
    (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, ∑ j : Fin n, X i j)
lemma isCauchySchwarzCutValid_def (w : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsCauchySchwarzCutValid w X = ((∑ i : Fin n, w i ^ 2 * X i i) +
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * X i j) ≤
      (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, ∑ j : Fin n, X i j)) := rfl
@[simp, grind =] lemma isCauchySchwarzCutValid_iff (w : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsCauchySchwarzCutValid w X ↔ (∑ i : Fin n, w i ^ 2 * X i i) +
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * X i j) ≤
      (∑ i : Fin n, w i ^ 2) * (∑ i : Fin n, ∑ j : Fin n, X i j) := Iff.rfl

/-- Conjunction of all four valid inequality families (Eqs. (11)–(14)) used in `(mKPC)^+_SDP` and
`(PmKPC)^+`. -/
def IsStrengthenedValid (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMcCormickValid X ∧ IsTriangleCutValid X ∧ IsKnapsackRLTValid w q X ∧
    IsCauchySchwarzCutValid w X
lemma isStrengthenedValid_def (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsStrengthenedValid w q X = (IsMcCormickValid X ∧ IsTriangleCutValid X ∧
      IsKnapsackRLTValid w q X ∧ IsCauchySchwarzCutValid w X) := rfl
@[simp, grind =] lemma isStrengthenedValid_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedValid w q X ↔ IsMcCormickValid X ∧
    IsTriangleCutValid X ∧ IsKnapsackRLTValid w q X ∧ IsCauchySchwarzCutValid w X := Iff.rfl

/-- Validity of McCormick cuts (Eq. (11)) on binary outer products `Matrix.vecMulVec x x`. -/
theorem isMcCormickValid_vecMulVec {x : Fin n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    IsMcCormickValid (Matrix.vecMulVec x x) := by
  intro i j
  have h1 := mul_nonneg_of_isBinaryVec hx i j
  have h2 := mul_one_sub_nonneg_of_isBinaryVec hx i j
  have h3 := one_sub_mul_one_sub_nonneg_of_isBinaryVec hx i j
  have hxi : x i ^ 2 = x i := hx.sq_eq i
  have hxj : x j ^ 2 = x j := hx.sq_eq j
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.vecMulVec_apply]
  · exact h1
  · linarith [show x i ^ 2 = x i * x i by ring]
  · linarith [show x i ^ 2 = x i * x i by ring, show x j ^ 2 = x j * x j by ring]

/-- Validity of triangle cuts (Eq. (12)) on binary outer products `Matrix.vecMulVec x x`. -/
theorem isTriangleCutValid_vecMulVec {x : Fin n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    IsTriangleCutValid (Matrix.vecMulVec x x) := by
  intro i j k
  have h1 := sub_mul_sub_nonneg_of_isBinaryVec hx i j k
  have h2 := one_sub_sub_mul_nonneg_of_isBinaryVec hx i j k
  have hxi : x i ^ 2 = x i := hx.sq_eq i
  have hxj : x j ^ 2 = x j := hx.sq_eq j
  have hxk : x k ^ 2 = x k := hx.sq_eq k
  constructor <;> simp only [Matrix.vecMulVec_apply]
  · linarith
  · linarith [show x i ^ 2 = x i * x i by ring, show x j ^ 2 = x j * x j by ring,
      show x k ^ 2 = x k * x k by ring]

/-- Validity of knapsack RLT cuts (Eq. (13)) on binary outer products `Matrix.vecMulVec x x`. -/
theorem isKnapsackRLTValid_vecMulVec {w : Fin n → ℝ} {q : ℝ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hq : q ≤ w ⬝ᵥ x) :
    IsKnapsackRLTValid w q (Matrix.vecMulVec x x) := by
  intro j
  have hxj_sq : x j * x j = x j := by rw [← sq]; exact hx.sq_eq j
  have hcol : ∑ i : Fin n, w i * Matrix.vecMulVec x x i j = (w ⬝ᵥ x) * x j := by
    calc
      ∑ i : Fin n, w i * Matrix.vecMulVec x x i j = ∑ i : Fin n, (w i * x i) * x j :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.vecMulVec_apply]; ring
      _ = (w ⬝ᵥ x) * x j := (Finset.sum_mul _ _ _).symm
  have hdiag : ∑ i : Fin n, w i * Matrix.vecMulVec x x i i = w ⬝ᵥ x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.vecMulVec_apply, ← sq, hx.sq_eq i]
  have hlow := mul_le_mul_of_nonneg_right hq (hx.nonneg j)
  have hupp := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (hx.le_one j))
  rw [hcol, hdiag, Matrix.vecMulVec_apply, hxj_sq]; constructor <;> linarith

/-- Validity of the linearized Frobenius Cauchy–Schwarz cut (Eq. (14)) on binary outer products
`Matrix.vecMulVec x x`. -/
theorem isCauchySchwarzCutValid_vecMulVec {w x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) : IsCauchySchwarzCutValid w (Matrix.vecMulVec x x) := by
  rw [isCauchySchwarzCutValid_iff, ← dotProduct_sq_eq_linearized_vecMulVec w x,
    ← trace_diagonal_mul_vecMulVec_of_isBinaryVec w hx,
    ← sum_sum_vecMulVec_sq_eq_of_isBinaryVec hx]
  exact trace_diagonal_mul_sq_le w (Matrix.vecMulVec x x)

/-- Validity of all four cut families (Eqs. (11)–(14)) on `Matrix.vecMulVec x x` for any binary
vector satisfying the knapsack constraint. -/
theorem isStrengthenedValid_vecMulVec {w : Fin n → ℝ} {q : ℝ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hq : q ≤ w ⬝ᵥ x) :
    IsStrengthenedValid w q (Matrix.vecMulVec x x) :=
  ⟨isMcCormickValid_vecMulVec hx, isTriangleCutValid_vecMulVec hx,
    isKnapsackRLTValid_vecMulVec hx hq, isCauchySchwarzCutValid_vecMulVec hx⟩

/-- Validity of all four cut families on `Matrix.vecMulVec x x` for any classical min-knapsack
feasible vector. -/
theorem isStrengthenedValid_vecMulVec_of_isMinKnapsackFeasible {w : Fin n → ℝ} {q : ℝ}
    {x : Fin n → ℝ} (hx : IsMinKnapsackFeasible w q x) :
    IsStrengthenedValid w q (Matrix.vecMulVec x x) := by
  rw [isMinKnapsackFeasible_iff] at hx; exact isStrengthenedValid_vecMulVec hx.1 hx.2

/-- Validity of all four cut families on `Matrix.vecMulVec x x` for any `(mKPC)` feasible
vector. -/
theorem isStrengthenedValid_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsStrengthenedValid w q (Matrix.vecMulVec x x) := by
  rw [isMKPCFeasible_iff] at hx; exact isStrengthenedValid_vecMulVec hx.1 hx.2.1

end CutDefinitions

/-! ### Strengthened SDP models `(mKPC)^+_SDP` and `(PmKPC)^+` -/

section StrengthenedSDPModels

variable {n : ℕ}

/-- Feasibility predicate for the strengthened semidefinite relaxation `(mKPC)^+_SDP`. -/
def IsStrengthenedSDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  q ≤ w ⬝ᵥ Matrix.diag X ∧
    (∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k) ∧
    (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X
lemma isStrengthenedSDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedSDPFeasible w q Δ X =
    (q ≤ w ⬝ᵥ Matrix.diag X ∧ (∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k) ∧
      (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X) := rfl
@[simp, grind =] lemma isStrengthenedSDPFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedSDPFeasible w q Δ X ↔
    q ≤ w ⬝ᵥ Matrix.diag X ∧ (∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k) ∧
      (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X := Iff.rfl

/-- Optimality predicate for `(mKPC)^+_SDP`. -/
def IsStrengthenedSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsStrengthenedSDPFeasible w q Δ X ∧
    ∀ Y, IsStrengthenedSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y
lemma isStrengthenedSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedSDPOptimal c w q Δ X =
    (IsStrengthenedSDPFeasible w q Δ X ∧
      ∀ Y, IsStrengthenedSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) := rfl
@[simp, grind =] lemma isStrengthenedSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedSDPOptimal c w q Δ X ↔
    IsStrengthenedSDPFeasible w q Δ X ∧
      ∀ Y, IsStrengthenedSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y := Iff.rfl

/-- Feasible set of `(mKPC)^+_SDP`. -/
def strengthenedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ) := {X | IsStrengthenedSDPFeasible w q Δ X}
@[simp, grind =] lemma mem_strengthenedSDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ strengthenedSDPFeasibleSet w q Δ ↔ IsStrengthenedSDPFeasible w q Δ X := Iff.rfl

/-- Optimal objective value of `(mKPC)^+_SDP` via `sInf`. -/
noncomputable def strengthenedSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' strengthenedSDPFeasibleSet w q Δ)
lemma strengthenedSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    strengthenedSDPOptVal c w q Δ =
      sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' strengthenedSDPFeasibleSet w q Δ) := rfl

/-- Objective function of the penalized SDP model `(PmKPC)` / `(PmKPC)^+` (Eq. (8)). -/
def strengthenedPenalizedSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  c ⬝ᵥ Matrix.diag X +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k)
lemma strengthenedPenalizedSDPObj_def (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : strengthenedPenalizedSDPObj c Δ lam X =
    c ⬝ᵥ Matrix.diag X + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) := rfl
@[simp, grind =] lemma strengthenedPenalizedSDPObj_apply (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : strengthenedPenalizedSDPObj c Δ lam X =
    c ⬝ᵥ Matrix.diag X + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) := rfl

/-- Feasibility predicate for the strengthened penalized SDP model `(PmKPC)^+`. -/
def IsStrengthenedPenalizedSDPFeasible (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X
lemma isStrengthenedPenalizedSDPFeasible_def (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedPenalizedSDPFeasible w q X =
    (q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X) := rfl
@[simp, grind =] lemma isStrengthenedPenalizedSDPFeasible_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedPenalizedSDPFeasible w q X ↔
    q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef ∧ IsStrengthenedValid w q X := Iff.rfl

/-- Optimality predicate for `(PmKPC)^+`. -/
def IsStrengthenedPenalizedSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsStrengthenedPenalizedSDPFeasible w q X ∧
    ∀ Y, IsStrengthenedPenalizedSDPFeasible w q Y →
      strengthenedPenalizedSDPObj c Δ lam X ≤ strengthenedPenalizedSDPObj c Δ lam Y
lemma isStrengthenedPenalizedSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedPenalizedSDPOptimal c w q Δ lam X =
    (IsStrengthenedPenalizedSDPFeasible w q X ∧ ∀ Y, IsStrengthenedPenalizedSDPFeasible w q Y →
      strengthenedPenalizedSDPObj c Δ lam X ≤ strengthenedPenalizedSDPObj c Δ lam Y) := rfl
@[simp, grind =] lemma isStrengthenedPenalizedSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (lam : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : IsStrengthenedPenalizedSDPOptimal c w q Δ lam X ↔
    IsStrengthenedPenalizedSDPFeasible w q X ∧ ∀ Y, IsStrengthenedPenalizedSDPFeasible w q Y →
      strengthenedPenalizedSDPObj c Δ lam X ≤ strengthenedPenalizedSDPObj c Δ lam Y := Iff.rfl

/-- Feasible set of `(PmKPC)^+`. -/
def strengthenedPenalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) := {X | IsStrengthenedPenalizedSDPFeasible w q X}
@[simp, grind =] lemma mem_strengthenedPenalizedSDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ strengthenedPenalizedSDPFeasibleSet w q ↔
      IsStrengthenedPenalizedSDPFeasible w q X := Iff.rfl

/-- Optimal objective value of `(PmKPC)^+` via `sInf`. -/
noncomputable def strengthenedPenalizedSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (lam : ℝ) : ℝ :=
  sInf (strengthenedPenalizedSDPObj c Δ lam '' strengthenedPenalizedSDPFeasibleSet w q)
lemma strengthenedPenalizedSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) :
    strengthenedPenalizedSDPOptVal c w q Δ lam =
      sInf (strengthenedPenalizedSDPObj c Δ lam '' strengthenedPenalizedSDPFeasibleSet w q) := rfl

/-- Every feasible point of `(mKPC)^+_SDP` is feasible for `(PmKPC)^+`. -/
theorem IsStrengthenedSDPFeasible.isStrengthenedPenalizedSDPFeasible {w : Fin n → ℝ} {q : ℝ}
    {Δ : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStrengthenedSDPFeasible w q Δ X) :
    IsStrengthenedPenalizedSDPFeasible w q X :=
  ⟨hX.1, hX.2.2.1, hX.2.2.2⟩

/-- Under nonnegative penalty `0 ≤ lam`, every `(mKPC)^+_SDP`-feasible matrix has penalized
objective at most `c ⬝ᵥ Matrix.diag X`. -/
theorem strengthenedPenalizedSDPObj_le_dotProduct_diag {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsStrengthenedSDPFeasible w q Δ X) :
    strengthenedPenalizedSDPObj c Δ lam X ≤ c ⬝ᵥ Matrix.diag X := by
  rw [strengthenedPenalizedSDPObj_apply]
  have hpen :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
        lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos hlam
        (sub_nonpos.mpr (hX.2.1 i j (Finset.mem_filter.mp hj).2))
  linarith

private lemma continuous_matElem (i j : Fin n) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i j) :=
  continuous_id.matrix_elem i j

private lemma continuous_dotProduct_diag (v : Fin n → ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ v ⬝ᵥ Matrix.diag X) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_matElem i i)

private lemma continuous_strengthenedPenalizedSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) :
    Continuous (strengthenedPenalizedSDPObj c Δ lam) :=
  (continuous_dotProduct_diag c).add <|
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul <| (continuous_const.mul (continuous_matElem i j)).sub
        (continuous_finsetSum _ fun k _ ↦ continuous_matElem k k)

private lemma continuous_sdpLiftMatrix :
    Continuous (sdpLiftMatrix :
      Matrix (Fin n) (Fin n) ℝ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) := by
  refine continuous_matrix fun a b ↦ ?_
  rcases a with u | i <;> rcases b with v | j
  · simp only [sdpLiftMatrix_inl_inl]; exact continuous_const
  · simp only [sdpLiftMatrix_inl_inr]; exact continuous_matElem j j
  · simp only [sdpLiftMatrix_inr_inl]; exact continuous_matElem i i
  · simp only [sdpLiftMatrix_inr_inr]; exact continuous_matElem i j

private lemma isClosed_posSemidef (α : Type*) [Finite α] :
    IsClosed {M : Matrix α α ℝ | M.PosSemidef} := by
  have : Fintype α := Fintype.ofFinite α
  have hEq : {M : Matrix α α ℝ | M.PosSemidef} =
      (⋂ (i : α) (j : α), {M : Matrix α α ℝ | M j i = M i j}) ∩
        ⋂ z : α → ℝ, {M : Matrix α α ℝ | 0 ≤ star z ⬝ᵥ M *ᵥ z} := by
    ext M
    rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hH, hpos⟩
      exact ⟨fun i j ↦ by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hH i) j, hpos⟩
    · rintro ⟨hsymm, hpos⟩
      exact ⟨by ext i j; simpa [Matrix.conjTranspose_apply, star_trivial] using hsymm i j, hpos⟩
  rw [hEq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)).inter
    (isClosed_iInter fun z ↦
      isClosed_le continuous_const
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

private lemma isClosed_isStrengthenedValid (w : Fin n → ℝ) (q : ℝ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsStrengthenedValid w q X} := by
  let C := continuous_matElem (n := n)
  have hMc : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsMcCormickValid X} := by
    rw [show {X : Matrix (Fin n) (Fin n) ℝ | IsMcCormickValid X} =
        ⋂ (i : Fin n) (j : Fin n),
          ({X | 0 ≤ X i j} ∩ {X | X i j ≤ X i i} ∩ {X | X i i + X j j - 1 ≤ X i j}) from
      by ext X; simp [IsMcCormickValid, and_assoc]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      ((isClosed_le continuous_const (C i j)).inter (isClosed_le (C i j) (C i i))).inter
        (isClosed_le (((C i i).add (C j j)).sub continuous_const) (C i j))
  have hTri : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsTriangleCutValid X} := by
    rw [show {X : Matrix (Fin n) (Fin n) ℝ | IsTriangleCutValid X} =
        ⋂ (i : Fin n) (j : Fin n) (k : Fin n),
          ({X | X i k + X j k ≤ X k k + X i j} ∩
            {X | X i i + X j j + X k k - 1 ≤ X i k + X j k + X i j}) from
      by ext X; simp [IsTriangleCutValid]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      (isClosed_le ((C i k).add (C j k)) ((C k k).add (C i j))).inter
        (isClosed_le ((((C i i).add (C j j)).add (C k k)).sub continuous_const)
          (((C i k).add (C j k)).add (C i j)))
  have hRLT : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsKnapsackRLTValid w q X} := by
    rw [show {X : Matrix (Fin n) (Fin n) ℝ | IsKnapsackRLTValid w q X} =
        ⋂ j : Fin n, ({X | q * X j j ≤ ∑ i : Fin n, w i * X i j} ∩
          {X | ∑ i : Fin n, w i * X i j ≤ q * (X j j - 1) + ∑ i : Fin n, w i * X i i}) from
      by ext X; simp [IsKnapsackRLTValid]]
    have hcol : ∀ j, Continuous fun X : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i, w i * X i j :=
      fun j ↦ continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (C i j)
    refine isClosed_iInter fun j ↦
      (isClosed_le (continuous_const.mul (C j j)) (hcol j)).inter (isClosed_le (hcol j)
        ((continuous_const.mul ((C j j).sub continuous_const)).add
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (C i i))))
  have hCS : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsCauchySchwarzCutValid w X} :=
    isClosed_le
      ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (C i i)).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ continuous_const.mul (C i j))))
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ C i j))
  rw [show {X : Matrix (Fin n) (Fin n) ℝ | IsStrengthenedValid w q X} =
      {X | IsMcCormickValid X} ∩ {X | IsTriangleCutValid X} ∩
        {X | IsKnapsackRLTValid w q X} ∩ {X | IsCauchySchwarzCutValid w X} from
    by ext X; simp [IsStrengthenedValid, and_assoc]]
  exact ((hMc.inter hTri).inter hRLT).inter hCS

private lemma isClosed_strengthenedPenalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    IsClosed (strengthenedPenalizedSDPFeasibleSet w q) := by
  rw [show strengthenedPenalizedSDPFeasibleSet w q =
      {X | q ≤ w ⬝ᵥ Matrix.diag X} ∩ (sdpLiftMatrix ⁻¹' {M | M.PosSemidef}) ∩
        {X | IsStrengthenedValid w q X} from
    by ext X; simp [strengthenedPenalizedSDPFeasibleSet, IsStrengthenedPenalizedSDPFeasible,
      and_assoc]]
  exact ((isClosed_le continuous_const (continuous_dotProduct_diag w)).inter
    ((isClosed_posSemidef (Unit ⊕ Fin n)).preimage continuous_sdpLiftMatrix)).inter
    (isClosed_isStrengthenedValid w q)

/-- The `(PmKPC)^+` feasible set is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_strengthenedPenalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    IsCompact (strengthenedPenalizedSDPFeasibleSet w q) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix
    (isClosed_strengthenedPenalizedSDPFeasibleSet w q) ?_
  intro X hX i j
  rw [mem_strengthenedPenalizedSDPFeasibleSet_iff, isStrengthenedPenalizedSDPFeasible_iff] at hX
  exact abs_le.mp (abs_apply_le_one_of_posSemidef_sdpLiftMatrix hX.2.1 i j)

/-- The `(mKPC)^+_SDP` feasible set is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_strengthenedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    IsCompact (strengthenedSDPFeasibleSet w q Δ) := by
  have hcomp : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k} := by
    rw [show {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j : Fin n, i.1 + Δ < j.1 →
          (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i.1 + Δ < j.1),
          {X | (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k} from
      by ext X; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_const.mul (continuous_matElem i j))
        (continuous_finsetSum _ fun k _ ↦ continuous_matElem k k)
  rw [show strengthenedSDPFeasibleSet w q Δ = strengthenedPenalizedSDPFeasibleSet w q ∩
      {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j : Fin n, i.1 + Δ < j.1 →
        (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k} from
    by ext X; simp [strengthenedSDPFeasibleSet, strengthenedPenalizedSDPFeasibleSet]; tauto]
  exact (isCompact_strengthenedPenalizedSDPFeasibleSet w q).inter_right hcomp

private lemma sdpLiftMatrix_convex_comb (X Y : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    sdpLiftMatrix (a • X + b • Y) = a • sdpLiftMatrix X + b • sdpLiftMatrix Y := by
  ext (u | i) (v | j) <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sdpLiftMatrix_inl_inl, sdpLiftMatrix_inl_inr, sdpLiftMatrix_inr_inl, sdpLiftMatrix_inr_inr]
  linarith

private lemma dotProduct_diag_convex_comb (v : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) :
    v ⬝ᵥ Matrix.diag (a • X + b • Y) = a * (v ⬝ᵥ Matrix.diag X) + b * (v ⬝ᵥ Matrix.diag Y) := by
  simp only [dotProduct, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_mul_convex_col (v : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (j : Fin n) : ∑ i : Fin n, v i * (a • X + b • Y) i j =
      a * (∑ i : Fin n, v i * X i j) + b * (∑ i : Fin n, v i * Y i j) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_mul_convex_diag (v : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    ∑ i : Fin n, v i * (a • X + b • Y) i i =
      a * (∑ i : Fin n, v i * X i i) + b * (∑ i : Fin n, v i * Y i i) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma convex_isStrengthenedValid (w : Fin n → ℝ) (q : ℝ) :
    Convex ℝ {X : Matrix (Fin n) (Fin n) ℝ | IsStrengthenedValid w q X} := by
  rintro X hX Y hY a b ha hb hab
  simp only [Set.mem_ofPred_eq, isStrengthenedValid_iff] at hX hY ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hXi := hX.1 i j; have hYi := hY.1 i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hXi.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hYi.2.2 hb
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro i j k
    have hXi := hX.2.1 i j k; have hYi := hY.2.1 i j k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hXi.2 ha
    have h2 := mul_le_mul_of_nonneg_left hYi.2 hb
    exact ⟨by nlinarith, by nlinarith⟩
  · intro j
    have hXj := hX.2.2.1 j; have hYj := hY.2.2.1 j
    rw [sum_mul_convex_col, sum_mul_convex_diag]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hXj.1 ha; have h2 := mul_le_mul_of_nonneg_left hYj.1 hb
    have h3 := mul_le_mul_of_nonneg_left hXj.2 ha; have h4 := mul_le_mul_of_nonneg_left hYj.2 hb
    constructor
    · calc
        q * (a * X j j + b * Y j j) = a * (q * X j j) + b * (q * Y j j) := by ring
        _ ≤ a * (∑ i : Fin n, w i * X i j) + b * (∑ i : Fin n, w i * Y i j) := add_le_add h1 h2
    · calc
        a * (∑ i : Fin n, w i * X i j) + b * (∑ i : Fin n, w i * Y i j) ≤
            a * (q * (X j j - 1) + ∑ i : Fin n, w i * X i i) +
              b * (q * (Y j j - 1) + ∑ i : Fin n, w i * Y i i) := add_le_add h3 h4
        _ = q * (a * X j j + b * Y j j - (a + b)) +
              (a * (∑ i : Fin n, w i * X i i) + b * (∑ i : Fin n, w i * Y i i)) := by ring
        _ = q * (a * X j j + b * Y j j - 1) +
              (a * (∑ i : Fin n, w i * X i i) + b * (∑ i : Fin n, w i * Y i i)) := by rw [hab]
  · have hXcs := hX.2.2.2; have hYcs := hY.2.2.2
    rw [isCauchySchwarzCutValid_iff] at hXcs hYcs ⊢
    have hdiag := sum_mul_convex_diag (fun i ↦ w i ^ 2) X Y a b
    have hoff :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * (a • X + b • Y) i j) =
          a * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * X i j) +
            b * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), w i * w j * Y i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have htot : (∑ i : Fin n, ∑ j : Fin n, (a • X + b • Y) i j) =
        a * (∑ i : Fin n, ∑ j : Fin n, X i j) + b * (∑ i : Fin n, ∑ j : Fin n, Y i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    rw [hdiag, hoff, htot]
    linarith [mul_le_mul_of_nonneg_left hXcs ha, mul_le_mul_of_nonneg_left hYcs hb]

/-- The `(PmKPC)^+` feasible set is convex. -/
theorem convex_strengthenedPenalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    Convex ℝ (strengthenedPenalizedSDPFeasibleSet w q) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_strengthenedPenalizedSDPFeasibleSet_iff, isStrengthenedPenalizedSDPFeasible_iff]
    at hX hY ⊢
  refine ⟨?_, ?_, convex_isStrengthenedValid w q hX.2.2 hY.2.2 ha hb hab⟩
  · rw [dotProduct_diag_convex_comb]
    calc
      q = (a + b) * q := by rw [hab, one_mul]
      _ = a * q + b * q := by ring
      _ ≤ a * (w ⬝ᵥ Matrix.diag X) + b * (w ⬝ᵥ Matrix.diag Y) :=
          add_le_add (mul_le_mul_of_nonneg_left hX.1 ha) (mul_le_mul_of_nonneg_left hY.1 hb)
  · rw [sdpLiftMatrix_convex_comb X Y hab]; exact (hX.2.1.smul ha).add (hY.2.1.smul hb)

/-- The `(mKPC)^+_SDP` feasible set is convex. -/
theorem convex_strengthenedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Convex ℝ (strengthenedSDPFeasibleSet w q Δ) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_strengthenedSDPFeasibleSet_iff, isStrengthenedSDPFeasible_iff] at hX hY ⊢
  have hpen := convex_strengthenedPenalizedSDPFeasibleSet w q
    ⟨hX.1, hX.2.2.1, hX.2.2.2⟩ ⟨hY.1, hY.2.2.1, hY.2.2.2⟩ ha hb hab
  refine ⟨hpen.1, fun i j hij ↦ ?_, hpen.2.1, hpen.2.2⟩
  have h1 := mul_le_mul_of_nonneg_left (hX.2.1 i j hij) ha
  have h2 := mul_le_mul_of_nonneg_left (hY.2.1 i j hij) hb
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith

/-- Objective values on the `(mKPC)^+_SDP` feasible set are bounded below. -/
theorem bddBelow_strengthenedSDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    BddBelow ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' strengthenedSDPFeasibleSet w q Δ) := by
  refine ⟨∑ i : Fin n, -|c i|, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  rw [mem_strengthenedSDPFeasibleSet_iff, isStrengthenedSDPFeasible_iff] at hX
  have hbox := isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix hX.2.2.1
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases le_total 0 (c i) with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith [(hbox i).1, (hbox i).2]
  · rw [abs_of_nonpos hc]; nlinarith [(hbox i).1, (hbox i).2]

/-- Objective values on the `(PmKPC)^+` feasible set are bounded below. -/
theorem bddBelow_strengthenedPenalizedSDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (lam : ℝ) :
    BddBelow (strengthenedPenalizedSDPObj c Δ lam '' strengthenedPenalizedSDPFeasibleSet w q) :=
  ((isCompact_strengthenedPenalizedSDPFeasibleSet w q).image
    (continuous_strengthenedPenalizedSDPObj c Δ lam)).bddBelow

/-- Every nonempty `(mKPC)^+_SDP` instance attains an optimal solution. -/
theorem exists_isStrengthenedSDPOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ X₀, IsStrengthenedSDPFeasible w q Δ X₀) : ∃ X, IsStrengthenedSDPOptimal c w q Δ X :=
  let ⟨XStar, hXStar, hmin⟩ := (isCompact_strengthenedSDPFeasibleSet w q Δ).exists_isMinOn hne
    (continuous_dotProduct_diag c).continuousOn
  ⟨XStar, hXStar, fun _ hY ↦ hmin hY⟩

/-- Every nonempty `(PmKPC)^+` instance attains an optimal solution. -/
theorem exists_isStrengthenedPenalizedSDPOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (lam : ℝ) (hne : ∃ X₀, IsStrengthenedPenalizedSDPFeasible w q X₀) :
    ∃ X, IsStrengthenedPenalizedSDPOptimal c w q Δ lam X :=
  let ⟨XStar, hXStar, hmin⟩ := (isCompact_strengthenedPenalizedSDPFeasibleSet w q).exists_isMinOn
    hne (continuous_strengthenedPenalizedSDPObj c Δ lam).continuousOn
  ⟨XStar, hXStar, fun _ hY ↦ hmin hY⟩

/-- An optimal `(mKPC)^+_SDP` solution achieves `strengthenedSDPOptVal`. -/
theorem IsStrengthenedSDPOptimal.eq_strengthenedSDPOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStrengthenedSDPOptimal c w q Δ X) :
    c ⬝ᵥ Matrix.diag X = strengthenedSDPOptVal c w q Δ :=
  le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ fun _ ⟨Y, hY, hEq⟩ ↦ hEq ▸ hX.2 Y hY)
    (csInf_le (bddBelow_strengthenedSDPFeasibleSet_image c w q Δ) ⟨X, hX.1, rfl⟩)

/-- An optimal `(PmKPC)^+` solution achieves `strengthenedPenalizedSDPOptVal`. -/
theorem IsStrengthenedPenalizedSDPOptimal.eq_strengthenedPenalizedSDPOptVal {c w : Fin n → ℝ}
    {q : ℝ} {Δ : ℕ} {lam : ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsStrengthenedPenalizedSDPOptimal c w q Δ lam X) :
    strengthenedPenalizedSDPObj c Δ lam X = strengthenedPenalizedSDPOptVal c w q Δ lam :=
  le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ fun _ ⟨Y, hY, hEq⟩ ↦ hEq ▸ hX.2 Y hY)
    (csInf_le (bddBelow_strengthenedPenalizedSDPFeasibleSet_image c w q Δ lam) ⟨X, hX.1, rfl⟩)

/-- Lifting any `(mKPC)` feasible binary vector `x` to `Matrix.vecMulVec x x` yields a feasible
solution of `(mKPC)^+_SDP`. -/
theorem isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsStrengthenedSDPFeasible w q Δ (Matrix.vecMulVec x x) := by
  rw [isMKPCFeasible_iff] at hx
  rcases hx with ⟨hxbin, hknap, hcomp⟩
  refine ⟨by rwa [diag_vecMulVec_of_isBinaryVec hxbin], fun i j hij ↦ ?_,
    posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec hxbin,
    isStrengthenedValid_vecMulVec hxbin hknap⟩
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.vecMulVec_apply, ← sq, hxbin.sq_eq k]]
  rcases (UnitCommitment.isBinaryVec_iff x).mp hxbin i with hi0 | hi1
  · rw [Matrix.vecMulVec_apply, hi0, zero_mul, mul_zero]
    exact Finset.sum_nonneg fun k _ ↦ hxbin.nonneg k
  · rcases (UnitCommitment.isBinaryVec_iff x).mp hxbin j with hj0 | hj1
    · rw [Matrix.vecMulVec_apply, hj0, mul_zero, mul_zero]
      exact Finset.sum_nonneg fun k _ ↦ hxbin.nonneg k
    · have hc := hcomp i j hij; rw [hi1, hj1] at hc
      simpa [Matrix.vecMulVec_apply, hi1, hj1] using hc

/-- Lifting any classical min-knapsack feasible vector `x` to `Matrix.vecMulVec x x` yields a
feasible solution of `(PmKPC)^+`. -/
theorem isStrengthenedPenalizedSDPFeasible_vecMulVec_of_isMinKnapsackFeasible {w : Fin n → ℝ}
    {q : ℝ} {x : Fin n → ℝ} (hx : IsMinKnapsackFeasible w q x) :
    IsStrengthenedPenalizedSDPFeasible w q (Matrix.vecMulVec x x) := by
  rw [isMinKnapsackFeasible_iff] at hx
  refine ⟨?_, posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec hx.1,
    isStrengthenedValid_vecMulVec hx.1 hx.2⟩
  rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hx.2

/-- Lifting any `(mKPC)` feasible vector `x` to `Matrix.vecMulVec x x` yields a feasible solution
of `(PmKPC)^+`. -/
theorem isStrengthenedPenalizedSDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ}
    {Δ : ℕ} {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsStrengthenedPenalizedSDPFeasible w q (Matrix.vecMulVec x x) :=
  (isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx).isStrengthenedPenalizedSDPFeasible

/-- Because `(mKPC)^+_SDP` includes the McCormick cut `X i i + X j j - 1 ≤ X i j` and the conic
constraint `sdpLiftMatrix X ≽ 0` forcing `diag X ∈ [0, 1]^n`, the diagonal `Matrix.diag X` of any
feasible `(mKPC)^+_SDP` matrix is feasible for `(mKPC)_LP`. -/
theorem isMKPCLPRelaxFeasible_diag_of_isStrengthenedSDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsStrengthenedSDPFeasible w q Δ X) :
    IsMKPCLPRelaxFeasible w q Δ (Matrix.diag X) := by
  rw [isStrengthenedSDPFeasible_iff] at hX
  rcases hX with ⟨hknap, hcomp, hpsd, hvalid⟩
  rw [isMKPCLPRelaxFeasible_iff]
  refine ⟨isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix hpsd, hknap, fun i j hij ↦ ?_⟩
  have hmc : X i i + X j j - 1 ≤ X i j := (hvalid.1 i j).2.2
  have hmul := mul_le_mul_of_nonneg_left hmc (Nat.cast_nonneg (compactnessCoeff Δ i j))
  simpa [Matrix.diag_apply] using hmul.trans (hcomp i j hij)

/-- Unconditional lower bound: whenever `(mKPC)^+_SDP` is feasible,
`mkpcLPOptVal c w q Δ ≤ strengthenedSDPOptVal c w q Δ`. -/
theorem mkpcLPOptVal_le_strengthenedSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ X₀, IsStrengthenedSDPFeasible w q Δ X₀) :
    mkpcLPOptVal c w q Δ ≤ strengthenedSDPOptVal c w q Δ := by
  obtain ⟨X₀, hX₀⟩ := hne
  rw [mkpcLPOptVal_def, strengthenedSDPOptVal_def]
  refine le_csInf ⟨c ⬝ᵥ Matrix.diag X₀, X₀, hX₀, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  exact csInf_le (bddBelow_mkpcLPFeasibleSet_image c w q Δ)
    ⟨Matrix.diag X, isMKPCLPRelaxFeasible_diag_of_isStrengthenedSDPFeasible hX, rfl⟩

/-- Whenever `(mKPC)` is feasible, `strengthenedSDPOptVal c w q Δ ≤ mkpcOptVal c w q Δ`. -/
theorem strengthenedSDPOptVal_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    strengthenedSDPOptVal c w q Δ ≤ mkpcOptVal c w q Δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [strengthenedSDPOptVal_def, mkpcOptVal_def]
  refine le_csInf ⟨c ⬝ᵥ x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_mkpcFeasibleSet_iff] at hx
  have hfeas := isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx
  have hdiag : c ⬝ᵥ Matrix.diag (Matrix.vecMulVec x x) = c ⬝ᵥ x := by
    rw [isMKPCFeasible_iff] at hx; rw [diag_vecMulVec_of_isBinaryVec hx.1]
  dsimp only; rw [← hdiag]
  exact csInf_le (bddBelow_strengthenedSDPFeasibleSet_image c w q Δ)
    ⟨Matrix.vecMulVec x x, hfeas, rfl⟩

/-- Unconditional relaxation sandwich for `(mKPC)^+_SDP`: for every feasible `(mKPC)` instance,
`mkpcLPOptVal c w q Δ ≤ strengthenedSDPOptVal c w q Δ ≤ mkpcOptVal c w q Δ`. -/
theorem mkpcLPOptVal_le_strengthenedSDPOptVal_and_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ)
    (Δ : ℕ) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    mkpcLPOptVal c w q Δ ≤ strengthenedSDPOptVal c w q Δ ∧
      strengthenedSDPOptVal c w q Δ ≤ mkpcOptVal c w q Δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨mkpcLPOptVal_le_strengthenedSDPOptVal c w q Δ
      ⟨Matrix.vecMulVec x₀ x₀, isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx₀⟩,
    strengthenedSDPOptVal_le_mkpcOptVal c w q Δ ⟨x₀, hx₀⟩⟩

/-- Under nonnegative penalty `0 ≤ lam`, whenever `(mKPC)^+_SDP` is feasible, the `(PmKPC)^+`
optimal value is a lower bound on `strengthenedSDPOptVal c w q Δ`. -/
theorem strengthenedPenalizedSDPOptVal_le_strengthenedSDPOptVal (c w : Fin n → ℝ) (q : ℝ)
    (Δ : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (hne : ∃ X₀, IsStrengthenedSDPFeasible w q Δ X₀) :
    strengthenedPenalizedSDPOptVal c w q Δ lam ≤ strengthenedSDPOptVal c w q Δ := by
  obtain ⟨X₀, hX₀⟩ := hne
  rw [strengthenedPenalizedSDPOptVal_def, strengthenedSDPOptVal_def]
  refine le_csInf ⟨c ⬝ᵥ Matrix.diag X₀, X₀, hX₀, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  exact (csInf_le (bddBelow_strengthenedPenalizedSDPFeasibleSet_image c w q Δ lam)
    ⟨X, hX.isStrengthenedPenalizedSDPFeasible, rfl⟩).trans
    (strengthenedPenalizedSDPObj_le_dotProduct_diag hlam hX)

/-- Under nonnegative penalty `0 ≤ lam`, whenever `(mKPC)` is feasible, the `(PmKPC)^+` optimal
value is a lower bound on `mkpcOptVal c w q Δ`. -/
theorem strengthenedPenalizedSDPOptVal_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    strengthenedPenalizedSDPOptVal c w q Δ lam ≤ mkpcOptVal c w q Δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (strengthenedPenalizedSDPOptVal_le_strengthenedSDPOptVal c w q Δ hlam
    ⟨Matrix.vecMulVec x₀ x₀, isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx₀⟩).trans
    (strengthenedSDPOptVal_le_mkpcOptVal c w q Δ ⟨x₀, hx₀⟩)

end StrengthenedSDPModels

/-! ### Appendix B: Non-ROAD family `(CE)_m`, Conjecture 2, and `m = 5` theorems -/

section NonROADFamily

/-- Weight vector of instance `(CE)_m` (Eq. (17)): endpoints have weight `2m + 1` and interior
items have weight `1`. -/
def ceWeight (m : ℕ) : Fin (2 * m) → ℝ :=
  fun k ↦ if k.1 = 0 ∨ k.1 + 1 = 2 * m then (2 * m + 1 : ℝ) else 1
lemma ceWeight_def (m : ℕ) : ceWeight m = fun k : Fin (2 * m) ↦
    if k.1 = 0 ∨ k.1 + 1 = 2 * m then (2 * m + 1 : ℝ) else 1 := rfl
@[simp, grind =] lemma ceWeight_apply (m : ℕ) (k : Fin (2 * m)) :
    ceWeight m k = if k.1 = 0 ∨ k.1 + 1 = 2 * m then (2 * m + 1 : ℝ) else 1 := rfl

/-- Cost vector of `(CE)_m` (Eq. (17)): all ones. -/
def ceCost (m : ℕ) : Fin (2 * m) → ℝ := 1
lemma ceCost_def (m : ℕ) : ceCost m = (1 : Fin (2 * m) → ℝ) := rfl
@[simp, grind =] lemma ceCost_apply (m : ℕ) (k : Fin (2 * m)) : ceCost m k = 1 := rfl

/-- Knapsack weight threshold of `(CE)_m` (Eq. (17)): `4m + 2`. -/
def ceThreshold (m : ℕ) : ℝ := 4 * m + 2
lemma ceThreshold_def (m : ℕ) : ceThreshold m = 4 * m + 2 := rfl

/-- Alternating binary vector on `Fin (2 * m)` selecting all even indices and the final index
`2m - 1`, achieving the minimum cost `m + 1` in `(CE)_m` for `2 ≤ m`. -/
def ceAltVec (m : ℕ) : Fin (2 * m) → ℝ :=
  fun k ↦ if k.1 % 2 = 0 ∨ k.1 + 1 = 2 * m then 1 else 0
lemma ceAltVec_def (m : ℕ) : ceAltVec m = fun k : Fin (2 * m) ↦
    if k.1 % 2 = 0 ∨ k.1 + 1 = 2 * m then 1 else 0 := rfl
@[simp, grind =] lemma ceAltVec_apply (m : ℕ) (k : Fin (2 * m)) :
    ceAltVec m k = if k.1 % 2 = 0 ∨ k.1 + 1 = 2 * m then 1 else 0 := rfl

lemma isBinaryVec_ceAltVec (m : ℕ) : UnitCommitment.IsBinaryVec (ceAltVec m) := fun k ↦ by
  simp only [ceAltVec_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma card_filter_even_Ioo_ge :
    ∀ d a b : ℕ, b - a = d →
      (b - a - 1) / 2 ≤ ((Finset.Ioo a b).filter (fun k ↦ k % 2 = 0)).card := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd
    by_cases hle : d ≤ 2
    · rw [show (b - a - 1) / 2 = 0 by omega]; exact Nat.zero_le _
    · let b' := b - 2
      have hsub := ih (b' - a) (by omega) a b' rfl
      have hdisj : (Finset.Ioo a b').filter (fun k ↦ k % 2 = 0) ⊆
          (Finset.Ioo a b).filter (fun k ↦ k % 2 = 0) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢; exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
      have hex : ∃ k₀ ∈ (Finset.Ioo a b).filter (fun k ↦ k % 2 = 0),
          k₀ ∉ (Finset.Ioo a b').filter (fun k ↦ k % 2 = 0) := by
        by_cases hpar : b' % 2 = 0
        · exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hpar⟩,
            by simp [Finset.mem_filter, Finset.mem_Ioo]⟩
        · exact ⟨b' + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]; intro; omega⟩
      obtain ⟨k₀, hk₀_in, hk₀_not⟩ := hex
      have hcard := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hdisj, fun heq ↦ hk₀_not (heq ▸ hk₀_in)⟩)
      have hdiv : (b - a - 1) / 2 = (b' - a - 1) / 2 + 1 := by omega
      omega

private lemma ceWeight_endpoints_le {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m) → ℝ}
    (hx_nonneg : ∀ k, 0 ≤ x k) (hx0 : x ⟨0, by omega⟩ = 1)
    (hxL : x ⟨2 * m - 1, by omega⟩ = 1) : ceThreshold m ≤ ceWeight m ⬝ᵥ x := by
  let i0 : Fin (2 * m) := ⟨0, by omega⟩; let iLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hne : i0 ≠ iLast := fun h ↦ by
    have := congrArg Fin.val h; simp only [i0, iLast] at this; omega
  have hle : ∑ k ∈ ({i0, iLast} : Finset (Fin (2 * m))), ceWeight m k * x k ≤ ceWeight m ⬝ᵥ x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      mul_nonneg (by rw [ceWeight_apply]; split_ifs <;> positivity) (hx_nonneg k)
  have hpair : ∑ k ∈ ({i0, iLast} : Finset (Fin (2 * m))), ceWeight m k * x k =
      ceThreshold m := by
    rw [Finset.sum_pair hne, ceThreshold_def, hx0, hxL]
    rw [show ceWeight m i0 = 2 * m + 1 by simp [i0, ceWeight_apply],
      show ceWeight m iLast = 2 * m + 1 by
        simp [show iLast.1 + 1 = 2 * m by simp only [iLast]; omega, ceWeight_apply]]
    ring
  linarith

/-- The alternating binary vector `ceAltVec m` is feasible for `(CE)_m` whenever `1 ≤ m`. -/
theorem isMKPCFeasible_ceAltVec {m : ℕ} (hm : 1 ≤ m) :
    IsMKPCFeasible (ceWeight m) (ceThreshold m) 2 (ceAltVec m) := by
  rw [isMKPCFeasible_iff]
  refine ⟨isBinaryVec_ceAltVec m, ?_, ?_⟩
  · exact ceWeight_endpoints_le hm (isBinaryVec_ceAltVec m).nonneg
      (by simp [ceAltVec_apply]) (by simp [ceAltVec_apply, show 2 * m - 1 + 1 = 2 * m by omega])
  · intro i j hij
    have hle1 : ceAltVec m i + ceAltVec m j - 1 ≤ 1 := by
      linarith [(isBinaryVec_ceAltVec m).le_one i, (isBinaryVec_ceAltVec m).le_one j]
    have hmul := mul_le_of_le_one_right (Nat.cast_nonneg (compactnessCoeff 2 i j)) hle1
    have hcard_nat : compactnessCoeff 2 i j ≤
        ((Finset.Ioo i.1 j.1).filter (fun k ↦ k % 2 = 0)).card := by
      rw [compactnessCoeff_apply]; exact card_filter_even_Ioo_ge (j.1 - i.1) i.1 j.1 rfl
    have hcard_fin : ((Finset.Ioo i.1 j.1).filter (fun k ↦ k % 2 = 0)).card ≤
        ((Finset.Ioo i j).filter (fun k : Fin (2 * m) ↦ k.1 % 2 = 0)).card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ if hk : k < 2 * m then ⟨k, hk⟩ else i) ?_ ?_
      · intro k hk; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioo] at hk ⊢
        simp only [hk.1.2.trans j.isLt, ↓reduceDIte]
        exact ⟨⟨Fin.lt_def.mpr hk.1.1, Fin.lt_def.mpr hk.1.2⟩, hk.2⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioo] at hk₁ hk₂
        simp only [hk₁.1.2.trans j.isLt, hk₂.1.2.trans j.isLt, ↓reduceDIte] at heq
        exact congrArg Fin.val heq
    have hsum_ge :
        (((Finset.Ioo i j).filter (fun k : Fin (2 * m) ↦ k.1 % 2 = 0)).card : ℝ) ≤
          ∑ k ∈ Finset.Ioo i j, ceAltVec m k := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k.1 % 2 = 0
      · simp [hk, ceAltVec_apply]
      · simp [hk, ceAltVec_apply]; split_ifs <;> norm_num
    have hcast : (compactnessCoeff 2 i j : ℝ) ≤
        (((Finset.Ioo i j).filter (fun k : Fin (2 * m) ↦ k.1 % 2 = 0)).card : ℝ) := by
      exact_mod_cast hcard_nat.trans hcard_fin
    exact hmul.trans (hcast.trans hsum_ge)

/-- The all-ones vector is feasible for `(CE)_m` whenever `1 ≤ m`. -/
theorem isMKPCFeasible_one_ce {m : ℕ} (hm : 1 ≤ m) :
    IsMKPCFeasible (ceWeight m) (ceThreshold m) 2 1 := by
  rw [isMKPCFeasible_iff]
  refine ⟨UnitCommitment.isBinaryVec_one, ceWeight_endpoints_le hm (fun _ ↦ zero_le_one) rfl rfl,
    fun i j _ ↦ ?_⟩
  simp only [Pi.one_apply, add_sub_cancel_right, mul_one, Finset.sum_const, nsmul_eq_mul,
    Fin.card_Ioo]
  exact_mod_cast (by rw [compactnessCoeff_apply]; exact Nat.div_le_self _ _ :
    compactnessCoeff 2 i j ≤ j.1 - i.1 - 1)

/-- Every `(CE)_m` instance with `1 ≤ m` is feasible. -/
theorem exists_isMKPCFeasible_ce {m : ℕ} (hm : 1 ≤ m) :
    ∃ x : Fin (2 * m) → ℝ, IsMKPCFeasible (ceWeight m) (ceThreshold m) 2 x :=
  ⟨1, isMKPCFeasible_one_ce hm⟩

/-- Objective value of `ceAltVec m` in `(CE)_m` equals `m + 1` for `1 ≤ m`. -/
theorem ceCost_dotProduct_ceAltVec {m : ℕ} (hm : 1 ≤ m) :
    ceCost m ⬝ᵥ ceAltVec m = (m : ℝ) + 1 := by
  have hsum : ceCost m ⬝ᵥ ceAltVec m =
      ∑ k : Fin (2 * m), if k.1 % 2 = 0 ∨ k.1 + 1 = 2 * m then (1 : ℝ) else 0 := by
    simp [dotProduct, ceCost_apply, ceAltVec_apply]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let S_even : Finset (Fin (2 * m)) := Finset.univ.filter (fun k ↦ k.1 % 2 = 0)
  let iLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hiLast_not : iLast ∉ S_even := by
    simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and, iLast]; omega
  have hfilter : Finset.univ.filter (fun k : Fin (2 * m) ↦ k.1 % 2 = 0 ∨ k.1 + 1 = 2 * m) =
      insert iLast S_even := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_even, iLast]
    exact ⟨fun h ↦ h.elim Or.inr (fun hk ↦ Or.inl (Fin.ext (by dsimp; omega))),
      fun h ↦ h.elim (fun hk ↦ Or.inr (by rw [hk]; dsimp; omega)) Or.inl⟩
  have hcard_even : S_even.card = m := by
    refine Finset.card_eq_of_bijective (fun i _ ↦ ⟨2 * i, by omega⟩) ?_ ?_ ?_
    · intro k hk; simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨k.1 / 2, by omega, Fin.ext (by dsimp; omega)⟩
    · intro i _; simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i j _ _ heq; have := congrArg Fin.val heq; dsimp at this; omega
  rw [hfilter, Finset.card_insert_of_notMem hiLast_not, hcard_even]; push_cast; ring

/-- Exact optimal value of `(CE)_m` for `2 ≤ m`:
`mkpcOptVal (ceCost m) (ceWeight m) (ceThreshold m) 2 = m + 1`. -/
theorem mkpcOptVal_ce {m : ℕ} (hm : 2 ≤ m) :
    mkpcOptVal (ceCost m) (ceWeight m) (ceThreshold m) 2 = (m : ℝ) + 1 := by
  have hm1 : 1 ≤ m := by omega
  have hfeas := isMKPCFeasible_ceAltVec hm1
  refine le_antisymm ?_ ?_
  · calc
      mkpcOptVal (ceCost m) (ceWeight m) (ceThreshold m) 2 ≤ ceCost m ⬝ᵥ ceAltVec m := by
        rw [mkpcOptVal_def]
        exact csInf_le (bddBelow_mkpcFeasibleSet_image _ _ _ _) ⟨ceAltVec m, hfeas, rfl⟩
      _ = (m : ℝ) + 1 := ceCost_dotProduct_ceAltVec hm1
  · rw [mkpcOptVal_def]
    refine le_csInf ⟨ceCost m ⬝ᵥ ceAltVec m, ceAltVec m, hfeas, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_mkpcFeasibleSet_iff, isMKPCFeasible_iff] at hy
    rcases hy with ⟨hybin, hyw, hycomp⟩
    let i0 : Fin (2 * m) := ⟨0, by omega⟩
    let iLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hne : i0 ≠ iLast := fun h ↦ by
      have := congrArg Fin.val h; simp only [i0, iLast] at this; omega
    have hpart : (Finset.univ : Finset (Fin (2 * m))) =
        insert i0 (insert iLast (Finset.Ioo i0 iLast)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioo, true_iff, i0, iLast]
      by_cases hk0 : k.1 = 0
      · left; exact Fin.ext hk0
      · by_cases hkL : k.1 = 2 * m - 1
        · right; left; exact Fin.ext hkL
        · right; right; exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    have hi0_not : i0 ∉ insert iLast (Finset.Ioo i0 iLast) := by simp [hne, Finset.mem_Ioo]
    have hiLast_not : iLast ∉ Finset.Ioo i0 iLast := by simp [Finset.mem_Ioo]
    have hIoo_w : ∑ k ∈ Finset.Ioo i0 iLast, ceWeight m k * y k =
        ∑ k ∈ Finset.Ioo i0 iLast, y k := Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      have h1 : i0.1 < k.1 := Fin.lt_def.mp hk'.1
      have h2 : k.1 < iLast.1 := Fin.lt_def.mp hk'.2
      simp only [i0, iLast] at h1 h2
      simp [ceWeight_apply, show k.1 ≠ 0 by omega, show k.1 + 1 ≠ 2 * m by omega]
    have hIoo_le : ∑ k ∈ Finset.Ioo i0 iLast, y k ≤ (2 * m - 2 : ℕ) :=
      (Finset.sum_le_sum fun k _ ↦ hybin.le_one k).trans_eq
        (by simp [Fin.card_Ioo, i0, iLast]; omega)
    have hwy : ceWeight m ⬝ᵥ y =
        (2 * m + 1 : ℝ) * (y i0 + y iLast) + ∑ k ∈ Finset.Ioo i0 iLast, y k := by
      rw [dotProduct, hpart, Finset.sum_insert hi0_not, Finset.sum_insert hiLast_not, hIoo_w]
      have hw0 : ceWeight m i0 = 2 * m + 1 := by simp [i0, ceWeight_apply]
      have hwL : ceWeight m iLast = 2 * m + 1 := by
        simp [show iLast.1 + 1 = 2 * m by simp only [iLast]; omega, ceWeight_apply]
      rw [hw0, hwL]; ring
    have hcast2 : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hend_one : ∀ e ∈ ({i0, iLast} : Finset (Fin (2 * m))), y e = 1 := fun e he ↦ by
      rcases (UnitCommitment.isBinaryVec_iff y).mp hybin e with h0 | h1
      · exfalso
        have hsum_le : ceWeight m ⬝ᵥ y ≤ (2 * m + 1 : ℝ) * 1 + (2 * m - 2 : ℕ) := by
          rcases Finset.mem_insert.mp he with rfl | heL
          · rw [hwy, h0, zero_add]
            exact add_le_add (mul_le_mul_of_nonneg_left (hybin.le_one _) (by positivity)) hIoo_le
          · rw [Finset.mem_singleton.mp heL] at h0; rw [hwy, h0, add_zero]
            exact add_le_add (mul_le_mul_of_nonneg_left (hybin.le_one _) (by positivity)) hIoo_le
        rw [ceThreshold_def] at hyw; rw [hcast2] at hsum_le; linarith
      · exact h1
    have hy0_one : y i0 = 1 := hend_one i0 (Finset.mem_insert_self _ _)
    have hyLast_one : y iLast = 1 :=
      hend_one iLast (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hcomp_ends := hycomp i0 iLast (by simp only [i0, iLast]; omega)
    have hcoeff : compactnessCoeff 2 i0 iLast = m - 1 := by
      rw [compactnessCoeff_apply]; simp only [i0, iLast]; omega
    rw [hcoeff, hy0_one, hyLast_one, show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by
      rw [Nat.cast_sub hm1]; push_cast; ring] at hcomp_ends
    have hcy : ceCost m ⬝ᵥ y = y i0 + y iLast + ∑ k ∈ Finset.Ioo i0 iLast, y k := by
      rw [dotProduct, hpart, Finset.sum_insert hi0_not, Finset.sum_insert hiLast_not]
      simp [ceCost_apply, add_assoc]
    dsimp only; rw [hcy, hy0_one, hyLast_one]; linarith

/-- **Conjecture 2**:
for every `m ≥ 2`, there is an optimal solution `x` of the linear relaxation of `(CE)_m` and
indices `i, j : Fin (2 * m)` with `i.1 + 2 < j.1` violating the quadratic compactness inequality
`⌊(j - i - 1) / 2⌋ * x_i * x_j ≤ ∑_{i < k < j} x_k`. -/
def NonROADCEMConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ x : Fin (2 * m) → ℝ,
      IsMKPCLPRelaxOptimal (ceCost m) (ceWeight m) (ceThreshold m) 2 x ∧
        ∃ i j : Fin (2 * m), i.1 + 2 < j.1 ∧
          ∑ k ∈ Finset.Ioo i j, x k < (compactnessCoeff 2 i j : ℝ) * (x i * x j)

lemma nonROADCEMConjecture_def : NonROADCEMConjecture =
    (∀ m : ℕ, 2 ≤ m → ∃ x : Fin (2 * m) → ℝ,
      IsMKPCLPRelaxOptimal (ceCost m) (ceWeight m) (ceThreshold m) 2 x ∧
        ∃ i j : Fin (2 * m), i.1 + 2 < j.1 ∧
          ∑ k ∈ Finset.Ioo i j, x k < (compactnessCoeff 2 i j : ℝ) * (x i * x j)) := rfl

@[simp, grind =]
lemma nonROADCEMConjecture_iff : NonROADCEMConjecture ↔
    ∀ m : ℕ, 2 ≤ m → ∃ x : Fin (2 * m) → ℝ,
      IsMKPCLPRelaxOptimal (ceCost m) (ceWeight m) (ceThreshold m) 2 x ∧
        ∃ i j : Fin (2 * m), i.1 + 2 < j.1 ∧
          ∑ k ∈ Finset.Ioo i j, x k < (compactnessCoeff 2 i j : ℝ) * (x i * x j) := Iff.rfl

/-- Second sentence of Conjecture 2: whenever `x` violates the quadratic compactness inequality at
some pair `(i, j)` with `i.1 + 2 < j.1`, `roadMatrix x` violates the `(mKPC)_SDP` quadratic
compactness constraint. -/
theorem roadMatrix_not_quadCompact_of_witness {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hwit : ∃ i j : Fin (2 * m), i.1 + 2 < j.1 ∧
      ∑ k ∈ Finset.Ioo i j, x k < (compactnessCoeff 2 i j : ℝ) * (x i * x j)) :
    ¬ (∀ i j : Fin (2 * m), i.1 + 2 < j.1 →
      (compactnessCoeff 2 i j : ℝ) * roadMatrix x i j ≤
        ∑ k ∈ Finset.Ioo i j, roadMatrix x k k) := by
  intro hquad
  obtain ⟨i, j, hij, hlt⟩ := hwit
  have hq := hquad i j hij
  rw [roadMatrix_apply_of_ne x (fun h ↦ by subst h; omega)] at hq
  rw [Finset.sum_congr rfl fun k _ ↦ roadMatrix_apply_self x k] at hq
  linarith

/-- Conjecture 2 implies that for every `m ≥ 2`, there is an LP-optimal solution `x` of `(CE)_m`
whose ROAD matrix `roadMatrix x` fails the `(mKPC)_SDP` quadratic compactness constraint. -/
theorem nonROADCEMConjecture_implies_roadMatrix_not_quadCompact
    (hconj : NonROADCEMConjecture) {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : Fin (2 * m) → ℝ,
      IsMKPCLPRelaxOptimal (ceCost m) (ceWeight m) (ceThreshold m) 2 x ∧
        ¬ (∀ i j : Fin (2 * m), i.1 + 2 < j.1 →
          (compactnessCoeff 2 i j : ℝ) * roadMatrix x i j ≤
            ∑ k ∈ Finset.Ioo i j, roadMatrix x k k) := by
  obtain ⟨x, hxopt, hwit⟩ := hconj m hm
  exact ⟨x, hxopt, roadMatrix_not_quadCompact_of_witness hwit⟩

end NonROADFamily

section CE5Counterexample

/-- Explicit optimal LP solution `x_5^∘` of `(CE)_5^(LP)` (Appendix B, `m = 5`). -/
noncomputable def ce5LPWitness : Fin 10 → ℝ :=
  ![1, 3 / 4, 119 / 180, 0, 17 / 135, 251 / 540, 0, 107 / 540, 11 / 15, 11 / 15]

lemma ce5LPWitness_def : ce5LPWitness =
    ![1, 3 / 4, 119 / 180, 0, 17 / 135, 251 / 540, 0, 107 / 540, 11 / 15, 11 / 15] := rfl

private def ce5LPNum : Fin 10 → ℤ := ![540, 405, 357, 0, 68, 251, 0, 107, 396, 396]

private lemma ce5LPWitness_eq_div (k : Fin 10) : ce5LPWitness k = (ce5LPNum k : ℝ) / 540 := by
  fin_cases k <;> norm_num [ce5LPWitness, ce5LPNum]

private lemma ce5LPNum_box : ∀ k : Fin 10, 0 ≤ ce5LPNum k ∧ ce5LPNum k ≤ 540 := by decide

private lemma ce5LPNum_compact :
    ∀ i j : Fin 10, i.1 + 2 < j.1 →
      (compactnessCoeff 2 i j : ℤ) * (ce5LPNum i + ce5LPNum j - 540) ≤
        ∑ k ∈ Finset.Ioo i j, ce5LPNum k := by decide

private lemma ce5_finset_Ioo_zero_nine : (Finset.univ : Finset (Fin 10)) =
    insert (0 : Fin 10) (insert (9 : Fin 10) (Finset.Ioo (0 : Fin 10) 9)) := by decide

private lemma ce5_zero_notMem :
    (0 : Fin 10) ∉ insert (9 : Fin 10) (Finset.Ioo (0 : Fin 10) 9) := by decide

private lemma ce5_nine_notMem : (9 : Fin 10) ∉ Finset.Ioo (0 : Fin 10) 9 := by decide

private lemma ce5_weight_sum (y : Fin 10 → ℝ) :
    ceWeight 5 ⬝ᵥ y = 11 * y 0 + 11 * y 9 + ∑ k ∈ Finset.Ioo (0 : Fin 10) 9, y k := by
  have hIoo : ∑ k ∈ Finset.Ioo (0 : Fin 10) 9, ceWeight 5 k * y k =
      ∑ k ∈ Finset.Ioo (0 : Fin 10) 9, y k := Finset.sum_congr rfl fun k hk ↦ by
    have := Finset.mem_Ioo.mp hk
    simp [ceWeight_apply, show k.1 ≠ 0 by omega, show k.1 + 1 ≠ 10 by omega]
  rw [dotProduct, ce5_finset_Ioo_zero_nine, Finset.sum_insert ce5_zero_notMem,
    Finset.sum_insert ce5_nine_notMem, hIoo]
  rw [show ceWeight 5 0 = 11 by norm_num [ceWeight_apply],
    show ceWeight 5 9 = 11 by norm_num [ceWeight_apply]]; ring

private lemma ce5_cost_sum (y : Fin 10 → ℝ) :
    ceCost 5 ⬝ᵥ y = y 0 + y 9 + ∑ k ∈ Finset.Ioo (0 : Fin 10) 9, y k := by
  rw [dotProduct, ce5_finset_Ioo_zero_nine, Finset.sum_insert ce5_zero_notMem,
    Finset.sum_insert ce5_nine_notMem]
  simp only [ceCost_apply, one_mul]; ring

/-- `ce5LPWitness` is feasible for `(CE)_5^(LP)`. -/
theorem isMKPCLPRelaxFeasible_ce5LPWitness :
    IsMKPCLPRelaxFeasible (ceWeight 5) (ceThreshold 5) 2 ce5LPWitness := by
  rw [isMKPCLPRelaxFeasible_iff]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rw [ce5LPWitness_eq_div k]
    have h0 : (0 : ℝ) ≤ ce5LPNum k := by exact_mod_cast (ce5LPNum_box k).1
    have h1 : (ce5LPNum k : ℝ) ≤ 540 := by exact_mod_cast (ce5LPNum_box k).2
    exact ⟨by positivity, by linarith⟩
  · rw [ce5_weight_sum, ceThreshold_def,
      show Finset.Ioo (0 : Fin 10) 9 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    norm_num [ce5LPWitness]
  · intro i j hij
    have hcompR : (compactnessCoeff 2 i j : ℝ) *
        ((ce5LPNum i : ℝ) + (ce5LPNum j : ℝ) - 540) ≤
        ∑ k ∈ Finset.Ioo i j, (ce5LPNum k : ℝ) := by exact_mod_cast ce5LPNum_compact i j hij
    simp_rw [ce5LPWitness_eq_div]; rw [← Finset.sum_div]; linarith

/-- Objective value of `ce5LPWitness` in `(CE)_5^(LP)` equals `14 / 3`. -/
theorem ceCost_dotProduct_ce5LPWitness : ceCost 5 ⬝ᵥ ce5LPWitness = 14 / 3 := by
  rw [ce5_cost_sum, show Finset.Ioo (0 : Fin 10) 9 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  norm_num [ce5LPWitness]

/-- `ce5LPWitness` is globally optimal for `(CE)_5^(LP)`, certified by the exact dual multiplier
`(1/3) * knapsack + (2/3) * compactness(0, 9)`. -/
theorem isMKPCLPRelaxOptimal_ce5LPWitness :
    IsMKPCLPRelaxOptimal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 ce5LPWitness := by
  rw [isMKPCLPRelaxOptimal_iff]
  refine ⟨isMKPCLPRelaxFeasible_ce5LPWitness, fun y hy ↦ ?_⟩
  rw [isMKPCLPRelaxFeasible_iff] at hy
  have hknap := hy.2.1; rw [ce5_weight_sum, ceThreshold_def] at hknap
  have hcomp := hy.2.2 0 9 (by decide)
  rw [show compactnessCoeff 2 (0 : Fin 10) 9 = 4 by decide] at hcomp
  norm_num at hknap hcomp; rw [ceCost_dotProduct_ce5LPWitness, ce5_cost_sum]; linarith

/-- Exact LP relaxation optimum of `(CE)_5`: `mkpcLPOptVal = 14 / 3`. -/
theorem mkpcLPOptVal_ce5 : mkpcLPOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 = 14 / 3 := by
  rw [← isMKPCLPRelaxOptimal_ce5LPWitness.eq_mkpcLPOptVal, ceCost_dotProduct_ce5LPWitness]

/-- At 0-indexed `(1, 8)` (1-indexed `(2, 9)`), `ce5LPWitness` violates the quadratic compactness
inequality: `33 / 20 > 29 / 20`, settling Conjecture 2 affirmatively at `m = 5`. -/
theorem ce5LPWitness_violates_quad_compact :
    (compactnessCoeff 2 (1 : Fin 10) 8 : ℝ) * (ce5LPWitness 1 * ce5LPWitness 8) = 33 / 20 ∧
      ∑ k ∈ Finset.Ioo (1 : Fin 10) 8, ce5LPWitness k = 29 / 20 ∧
      ∑ k ∈ Finset.Ioo (1 : Fin 10) 8, ce5LPWitness k <
        (compactnessCoeff 2 (1 : Fin 10) 8 : ℝ) * (ce5LPWitness 1 * ce5LPWitness 8) := by
  have hlhs : (compactnessCoeff 2 (1 : Fin 10) 8 : ℝ) * (ce5LPWitness 1 * ce5LPWitness 8) =
      33 / 20 := by
    rw [show compactnessCoeff 2 (1 : Fin 10) 8 = 3 by decide]; norm_num [ce5LPWitness]
  have hrhs : ∑ k ∈ Finset.Ioo (1 : Fin 10) 8, ce5LPWitness k = 29 / 20 := by
    rw [show Finset.Ioo (1 : Fin 10) 8 = {2, 3, 4, 5, 6, 7} by decide]; norm_num [ce5LPWitness]
  exact ⟨hlhs, hrhs, by linarith⟩

/-- Consequently, `roadMatrix ce5LPWitness` violates the `(mKPC)_SDP` quadratic compactness
constraint. -/
theorem roadMatrix_ce5LPWitness_not_quadCompact :
    ¬ (∀ i j : Fin 10, i.1 + 2 < j.1 →
      (compactnessCoeff 2 i j : ℝ) * roadMatrix ce5LPWitness i j ≤
        ∑ k ∈ Finset.Ioo i j, roadMatrix ce5LPWitness k k) :=
  roadMatrix_not_quadCompact_of_witness (m := 5)
    ⟨1, 8, by decide, ce5LPWitness_violates_quad_compact.2.2⟩

/-- Target diagonal vector for `ce5SDPWitness`. -/
noncomputable def ce5SDPDiag : Fin 10 → ℝ :=
  ![7 / 8, 11 / 32, 11 / 32, 11 / 32, 11 / 32, 11 / 32, 11 / 32, 11 / 32, 11 / 32, 7 / 8]

/-- Rank-1 rank-increasing direction for `ce5SDPWitness` coupling endpoints `(0, 9)`. -/
def ce5SDPU : Fin 10 → ℝ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1]

/-- Nonnegative diagonal adjustment for `ce5SDPWitness`. -/
noncomputable def ce5SDPD : Fin 10 → ℝ :=
  ![0, 231 / 1024, 231 / 1024, 231 / 1024, 231 / 1024,
    231 / 1024, 231 / 1024, 231 / 1024, 231 / 1024, 0]

/-- Explicit rational PSD matrix witnessing the strict `(mKPC)_SDP < (mKPC)_LP` gap on `(CE)_5`,
with objective `9 / 2 < 14 / 3`. -/
noncomputable def ce5SDPWitness : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.vecMulVec ce5SDPDiag ce5SDPDiag +
    (7 / 64 : ℝ) • Matrix.vecMulVec ce5SDPU ce5SDPU + Matrix.diagonal ce5SDPD

lemma ce5SDPWitness_def : ce5SDPWitness =
    Matrix.vecMulVec ce5SDPDiag ce5SDPDiag +
      (7 / 64 : ℝ) • Matrix.vecMulVec ce5SDPU ce5SDPU + Matrix.diagonal ce5SDPD := rfl

/-- Diagonal of `ce5SDPWitness` equals `ce5SDPDiag`. -/
theorem diag_ce5SDPWitness : Matrix.diag ce5SDPWitness = ce5SDPDiag := by
  ext i
  simp only [ce5SDPWitness_def, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Matrix.diagonal_apply, ↓reduceIte]
  fin_cases i <;> norm_num [ce5SDPDiag, ce5SDPU, ce5SDPD]

/-- `sdpLiftMatrix ce5SDPWitness` is positive semidefinite. -/
theorem posSemidef_sdpLiftMatrix_ce5SDPWitness : (sdpLiftMatrix ce5SDPWitness).PosSemidef := by
  rw [posSemidef_sdpLiftMatrix_iff, diag_ce5SDPWitness, ce5SDPWitness_def]
  have hsub :
      Matrix.vecMulVec ce5SDPDiag ce5SDPDiag + (7 / 64 : ℝ) • Matrix.vecMulVec ce5SDPU ce5SDPU +
          Matrix.diagonal ce5SDPD - Matrix.vecMulVec ce5SDPDiag ce5SDPDiag =
        (7 / 64 : ℝ) • Matrix.vecMulVec ce5SDPU ce5SDPU + Matrix.diagonal ce5SDPD := by abel
  rw [hsub]
  exact ((Matrix.posSemidef_vecMulVec_self_star ce5SDPU).smul (by norm_num)).add
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [ce5SDPD])

/-- `ce5SDPWitness` satisfies the knapsack constraint
`22 ≤ ceWeight 5 ⬝ᵥ Matrix.diag ce5SDPWitness`. -/
theorem knapsack_ce5SDPWitness : ceThreshold 5 ≤ ceWeight 5 ⬝ᵥ Matrix.diag ce5SDPWitness := by
  rw [diag_ce5SDPWitness, ce5_weight_sum, ceThreshold_def,
    show Finset.Ioo (0 : Fin 10) 9 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  norm_num [ce5SDPDiag]

/-- `ce5SDPWitness` satisfies every quadratic compactness constraint of `(mKPC)_SDP` for `(CE)_5`.
-/
theorem quadCompact_ce5SDPWitness :
    ∀ i j : Fin 10, i.1 + 2 < j.1 →
      (compactnessCoeff 2 i j : ℝ) * ce5SDPWitness i j ≤
        ∑ k ∈ Finset.Ioo i j, ce5SDPWitness k k := by
  intro i j hij
  have hdiag_k : ∀ k ∈ Finset.Ioo i j, ce5SDPWitness k k = 11 / 32 := fun k hk ↦ by
    have hk_eq := congrFun diag_ce5SDPWitness k; rw [Matrix.diag_apply] at hk_eq; rw [hk_eq]
    have hk' := Finset.mem_Ioo.mp hk
    have h0 : 0 < k.1 := Fin.lt_def.mp (Fin.zero_le i |>.trans_lt hk'.1)
    have h9 : k.1 < 9 := Fin.lt_def.mp (hk'.2.trans_le (Fin.le_last j))
    fin_cases k <;> simp at h0 h9 <;> norm_num [ce5SDPDiag]
  have hrhs : ∑ k ∈ Finset.Ioo i j, ce5SDPWitness k k =
      ((j.1 - i.1 - 1 : ℕ) : ℝ) * (11 / 32) := by
    rw [Finset.sum_congr rfl hdiag_k, Finset.sum_const, nsmul_eq_mul, Fin.card_Ioo]
  have hdiag_off : Matrix.diagonal ce5SDPD i j = 0 :=
    Matrix.diagonal_apply_ne ce5SDPD (fun h ↦ by subst h; omega)
  by_cases h09 : i = 0 ∧ j = 9
  · rcases h09 with ⟨rfl, rfl⟩
    have hval : ce5SDPWitness 0 9 = 21 / 32 := by
      rw [ce5SDPWitness_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, hdiag_off]
      norm_num [ce5SDPDiag, ce5SDPU]
    rw [show compactnessCoeff 2 (0 : Fin 10) 9 = 4 by decide, hval, hrhs]; norm_num
  · have hcases : i ≠ 0 ∨ j ≠ 9 := not_and_or.mp h09
    have hu_zero : ce5SDPU i * ce5SDPU j = 0 := by
      rcases hcases with hi0 | hj9
      · have hi9 : i ≠ 9 := fun h ↦ by subst h; omega
        rw [show ce5SDPU i = 0 by fin_cases i <;> simp at hi0 hi9 <;> norm_num [ce5SDPU], zero_mul]
      · have hj0 : j ≠ 0 := fun h ↦ by subst h; omega
        rw [show ce5SDPU j = 0 by fin_cases j <;> simp at hj0 hj9 <;> norm_num [ce5SDPU], mul_zero]
    have hentry : ce5SDPWitness i j = ce5SDPDiag i * ce5SDPDiag j := by
      rw [ce5SDPWitness_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, hdiag_off, hu_zero]; ring
    have hbound : ∀ k : Fin 10, 0 ≤ ce5SDPDiag k ∧ ce5SDPDiag k ≤ 7 / 8 := fun k ↦ by
      fin_cases k <;> norm_num [ce5SDPDiag]
    have hmid : ∀ k : Fin 10, k ≠ 0 → k ≠ 9 → ce5SDPDiag k = 11 / 32 := fun k h0 h9 ↦ by
      fin_cases k <;> simp at h0 h9 <;> norm_num [ce5SDPDiag]
    have hprod_le : ce5SDPDiag i * ce5SDPDiag j ≤ 77 / 256 := by
      rcases hcases with hi0 | hj9
      · rw [hmid i hi0 (fun h ↦ by subst h; omega)]; nlinarith [(hbound j).1, (hbound j).2]
      · rw [hmid j (fun h ↦ by subst h; omega) hj9]; nlinarith [(hbound i).1, (hbound i).2]
    have hcoeff_le : (compactnessCoeff 2 i j : ℝ) ≤ ((j.1 - i.1 - 1 : ℕ) : ℝ) / 2 := by
      rw [compactnessCoeff_apply, le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (j.1 - i.1 - 1) 2
    calc
      (compactnessCoeff 2 i j : ℝ) * ce5SDPWitness i j
          = (compactnessCoeff 2 i j : ℝ) * (ce5SDPDiag i * ce5SDPDiag j) := by rw [hentry]
      _ ≤ (compactnessCoeff 2 i j : ℝ) * (77 / 256) :=
          mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ ≤ (((j.1 - i.1 - 1 : ℕ) : ℝ) / 2) * (77 / 256) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by norm_num)
      _ ≤ ((j.1 - i.1 - 1 : ℕ) : ℝ) * (11 / 32) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (j.1 - i.1 - 1)]
      _ = ∑ k ∈ Finset.Ioo i j, ce5SDPWitness k k := hrhs.symm

/-- Objective value of `ce5SDPWitness` in `(CE)_5` equals `9 / 2`. -/
theorem ce5SDPWitness_obj_eq : ceCost 5 ⬝ᵥ Matrix.diag ce5SDPWitness = 9 / 2 := by
  rw [diag_ce5SDPWitness, ce5_cost_sum,
    show Finset.Ioo (0 : Fin 10) 9 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  norm_num [ce5SDPDiag]

/-- Strict gap on `(CE)_5`: `ce5SDPWitness` achieves objective `9 / 2 < 14 / 3 = mkpcLPOptVal`. -/
theorem ce5SDPWitness_obj_lt_mkpcLPOptVal :
    ceCost 5 ⬝ᵥ Matrix.diag ce5SDPWitness <
      mkpcLPOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 := by
  rw [ce5SDPWitness_obj_eq, mkpcLPOptVal_ce5]; norm_num

/-- Complete `(CE)_5` strict gap bundle: `ce5SDPWitness` satisfies every constraint of `(mKPC)_SDP`
and achieves objective strictly below `mkpcLPOptVal`. -/
theorem ce5SDPWitness_strict_gap :
    ∃ X : Matrix (Fin 10) (Fin 10) ℝ,
      ceThreshold 5 ≤ ceWeight 5 ⬝ᵥ Matrix.diag X ∧
        (∀ i j : Fin 10, i.1 + 2 < j.1 →
          (compactnessCoeff 2 i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k) ∧
        (sdpLiftMatrix X).PosSemidef ∧
        ceCost 5 ⬝ᵥ Matrix.diag X < mkpcLPOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 :=
  ⟨ce5SDPWitness, knapsack_ce5SDPWitness, quadCompact_ce5SDPWitness,
    posSemidef_sdpLiftMatrix_ce5SDPWitness, ce5SDPWitness_obj_lt_mkpcLPOptVal⟩

/-- The McCormick inequality (Eq. (11)) separates `ce5SDPWitness` at `(0, 9)`:
`X 0 0 + X 9 9 - 1 = 3 / 4 > 21 / 32 = X 0 9`. -/
theorem not_isMcCormickValid_ce5SDPWitness : ¬ IsMcCormickValid ce5SDPWitness := by
  intro hmc
  have h09 := (hmc 0 9).2.2
  have h00 : ce5SDPWitness 0 0 = 7 / 8 := by
    have h := congrFun diag_ce5SDPWitness 0; rw [Matrix.diag_apply] at h; simpa [ce5SDPDiag] using h
  have h99 : ce5SDPWitness 9 9 = 7 / 8 := by
    have h := congrFun diag_ce5SDPWitness 9; rw [Matrix.diag_apply] at h; simpa [ce5SDPDiag] using h
  have hval : ce5SDPWitness 0 9 = 21 / 32 := by
    have hdiag_off : Matrix.diagonal ce5SDPD 0 9 = 0 :=
      Matrix.diagonal_apply_ne ce5SDPD (by decide : (0 : Fin 10) ≠ 9)
    rw [ce5SDPWitness_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, hdiag_off]
    norm_num [ce5SDPDiag, ce5SDPU]
  rw [h00, h99, hval] at h09; norm_num at h09

/-- Consequently, `ce5SDPWitness` is not feasible for `(mKPC)^+_SDP`, illustrating how Section 3.1's
valid inequalities close the naive SDP violation below `14 / 3`. -/
theorem not_isStrengthenedSDPFeasible_ce5SDPWitness :
    ¬ IsStrengthenedSDPFeasible (ceWeight 5) (ceThreshold 5) 2 ce5SDPWitness := fun hfeas ↦
  not_isMcCormickValid_ce5SDPWitness hfeas.2.2.2.1

/-- Non-vacuity and sandwich on `(CE)_5`: `(mKPC)^+_SDP` is feasible on `(CE)_5` and its optimal
value satisfies `14 / 3 ≤ strengthenedSDPOptVal ≤ 6 = mkpcOptVal`. -/
theorem strengthenedSDPOptVal_ce5_bounds :
    14 / 3 ≤ strengthenedSDPOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 ∧
      strengthenedSDPOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 ≤ 6 ∧
      mkpcOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 = 6 := by
  have hfeas : ∃ x₀, IsMKPCFeasible (ceWeight 5) (ceThreshold 5) 2 x₀ :=
    ⟨ceAltVec 5, isMKPCFeasible_ceAltVec (by norm_num)⟩
  have hsand := mkpcLPOptVal_le_strengthenedSDPOptVal_and_le_mkpcOptVal
    (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 hfeas
  have hopt : mkpcOptVal (ceCost 5) (ceWeight 5) (ceThreshold 5) 2 = 6 := by
    rw [mkpcOptVal_ce (m := 5) (by norm_num)]; norm_num
  rw [mkpcLPOptVal_ce5, hopt] at hsand
  exact ⟨hsand.1, hsand.2, hopt⟩

end CE5Counterexample

end Papers.arxiv_2504_17543
