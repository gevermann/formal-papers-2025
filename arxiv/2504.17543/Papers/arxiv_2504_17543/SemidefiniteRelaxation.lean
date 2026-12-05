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
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semidefinite Reformulations, Naive and Penalized Relaxations, and the ROAD Property

Formalization under standard Lean axioms of Sections 2.1, 2.2, and 2.3 (excluding the solution
quality indicators, formalized in `Formulations`) of Villuendas, Besançon, and Malick,
"Knapsack with compactness: a semidefinite approach" (`arXiv:2504.17543`).

## Main declarations

- **Polyhedron $\mathcal{X}$**: `IsMatrixQuadCompact`, `IsInSDPPolyhedron`, `sdpPolyhedron`,
  `convex_sdpPolyhedron`, `isClosed_sdpPolyhedron`.
- **Rank-1 binary SDP equivalence (Proposition 1)**: `IsRankOneBinarySDPFeasible`,
  `IsRankOneBinarySDPOptimal`, `rankOneBinarySDPFeasibleSet`, `rankOneBinarySDPOptVal`,
  `IsRankLeOneBinarySDPFeasible`, `IsRankLeOneBinarySDPOptimal`, `rankLeOneBinarySDPFeasibleSet`,
  `rankLeOneBinarySDPOptVal`, `counterexample_prop1_zero_threshold`, positive-threshold
  equivalence (`0 < q`), and unconditional `X.rank ≤ 1` equivalence for all `q : ℝ`.
- **Conic rank-1 SDP equivalence (Proposition 2)**: `IsLiteralConicRankOneSDPFeasible`,
  `IsLiteralConicRankOneSDPOptimal`, `IsConicRankOneSDPFeasible`, `IsConicRankOneSDPOptimal`,
  `conicRankOneSDPFeasibleSet`, `conicRankOneSDPOptVal`, `counterexample_literal_prop2_fin3`,
  `isConicRankOneSDPFeasible_iff`, and `conicRankOneSDPOptVal_eq_mkpcOptVal`.
- **Naive SDP relaxation `(mKPC)_SDP`**: `IsNaiveSDPFeasible`, `IsNaiveSDPOptimal`,
  `naiveSDPFeasibleSet`, `naiveSDPOptVal`, `convex_naiveSDPFeasibleSet`,
  `isCompact_naiveSDPFeasibleSet`, `exists_isNaiveSDPOptimal_of_feasible`, and
  `naiveSDPOptVal_le_mkpcOptVal`.
- **ROAD property and Conjecture 1**: `IsQuadCompact`, `HasUniversalROADProperty`,
  `HasROADProperty`, `isNaiveSDPFeasible_roadMatrix_iff`, `hasUniversalROADProperty_witness`,
  `SDPLPRelaxationBoundConjecture`, `naiveSDPOptVal_le_mkpcLPOptVal_of_hasROADProperty`, and
  `sdpLPRelaxationBounds_of_hasROADProperty`.
- **Penalized SDP `(PmKPC)` and Lagrangian penalization**: `penalizedSDPObj`,
  `IsPenalizedSDPFeasible`, `IsPenalizedSDPOptimal`, `penalizedSDPFeasibleSet`,
  `penalizedSDPOptVal`, `convex_penalizedSDPFeasibleSet`, `isCompact_penalizedSDPFeasibleSet`,
  `exists_isPenalizedSDPOptimal_of_feasible`, `penalizedSDPOptVal_le_naiveSDPOptVal`,
  `lagrangianSDPObj`, `lagrangianSDPOptVal`, `penalizedSDPObj_le_lagrangianSDPObj`, and
  `exists_roadMatrix_lagrangianSDPObj_eq_mkpcLPOptVal_of_hasROADProperty`.

## Source correspondence

- Section 2.1, Eq. (3):
  `IsMatrixQuadCompact`, `IsInSDPPolyhedron`, `sdpPolyhedron`.
- Section 2.1, Prop. 1:
  `IsRankOneBinarySDPOptimal`, `isRankOneBinarySDPOptimal_vecMulVec_of_isMKPCOptimal`,
  `isMKPCOptimal_diag_of_isRankOneBinarySDPOptimal`, and `rankOneBinarySDPOptVal_eq_mkpcOptVal`
  under positive threshold `0 < q`, together with the unconditional `X.rank ≤ 1` equivalence for
  all `q : ℝ` (`isRankLeOneBinarySDPOptimal_iff_exists_isMKPCOptimal`,
  `rankLeOneBinarySDPOptVal_eq_mkpcOptVal`) and the `q = 0` boundary witness
  `counterexample_prop1_zero_threshold`.
- Section 2.1, Prop. 2:
  `IsLiteralConicRankOneSDPOptimal`, `counterexample_literal_prop2_fin3`,
  `IsConicRankOneSDPOptimal`, `isConicRankOneSDPFeasible_iff`,
  `conicRankOneSDPOptVal_eq_mkpcOptVal`.
- Section 2.2: `IsNaiveSDPFeasible`,
  `IsNaiveSDPOptimal`, `HasUniversalROADProperty`, `HasROADProperty`,
  `isNaiveSDPFeasible_roadMatrix_iff`, `SDPLPRelaxationBoundConjecture`, and
  `sdpLPRelaxationBounds_of_hasROADProperty`.
- Section 2.3 (`\label{eq: penality-based SDP}` and Remark 2): `penalizedSDPObj`,
  `IsPenalizedSDPFeasible`, `IsPenalizedSDPOptimal`, `penalizedSDPOptVal_le_naiveSDPOptVal`,
  `lagrangianSDPObj`, `exists_roadMatrix_lagrangianSDPObj_eq_mkpcLPOptVal_of_hasROADProperty`.

## Formalization Notes

- **Section 2.1, Proposition 2**: The lifted formulation states $\mathrm{rank}(X) = 1$ rather
  than $\mathrm{rank}(Y) = 1$ on $Y = \begin{pmatrix} 1 & \mathrm{diag}(X)^\top \\
  \mathrm{diag}(X) & X \end{pmatrix}$. On `Fin 3` with $w = (2, 1, 1)$, $c = (2, 2, 2)$, $q = 1$,
  and $\Delta = 1$, $X = \frac{1}{2} e_0 e_0^\top$ is optimal for the literal $\mathrm{rank}(X)=1$
  problem with value $1 < 2 = \mathrm{Opt}(\mathrm{mKPC})$, refuting both directions
  (`counterexample_literal_prop2_fin3`). Using $\mathrm{rank}(Y) = 1$ yields an unconditional
  equivalence for all $q \in \mathbb{R}$ (`isConicRankOneSDPFeasible_iff`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17543

open PaperLib

/-! ### Shared topology, convexity, and compactness helpers -/

section Helpers

private lemma continuous_sdpLiftMatrix {n : ℕ} :
    Continuous (sdpLiftMatrix : Matrix (Fin n) (Fin n) ℝ →
      Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) := by
  have h : Continuous fun X : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (Matrix.replicateRow Unit (Matrix.diag X))
        (Matrix.replicateCol Unit (Matrix.diag X)) X :=
    Continuous.matrix_fromBlocks continuous_const
      continuous_matrix_diag.matrix_replicateRow
      continuous_matrix_diag.matrix_replicateCol continuous_id
  simpa only [← sdpLiftMatrix_def] using h

private lemma isClosed_setOfPred_posSemidef_sdpLiftMatrix {n : ℕ} :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | (sdpLiftMatrix X).PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage continuous_sdpLiftMatrix

private lemma isCompact_setOfPred_posSemidef_sdpLiftMatrix {n : ℕ} :
    IsCompact {X : Matrix (Fin n) (Fin n) ℝ | (sdpLiftMatrix X).PosSemidef} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix
    isClosed_setOfPred_posSemidef_sdpLiftMatrix fun X hX i j ↦ ?_
  exact abs_le.mp (abs_apply_le_one_of_posSemidef_sdpLiftMatrix hX i j)

private lemma sdpLiftMatrix_smul_add_smul {n : ℕ} {a b : ℝ} (hab : a + b = 1)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    sdpLiftMatrix (a • X + b • Y) = a • sdpLiftMatrix X + b • sdpLiftMatrix Y := by
  ext (u | i) (v | j)
  · simp [sdpLiftMatrix_inl_inl, hab]
  · simp [sdpLiftMatrix_inl_inr]
  · simp [sdpLiftMatrix_inr_inl]
  · simp [sdpLiftMatrix_inr_inr]

private lemma convex_setOfPred_posSemidef_sdpLiftMatrix {n : ℕ} :
    Convex ℝ {X : Matrix (Fin n) (Fin n) ℝ | (sdpLiftMatrix X).PosSemidef} := by
  intro X hX Y hY a b ha hb hab
  change (sdpLiftMatrix (a • X + b • Y)).PosSemidef
  rw [sdpLiftMatrix_smul_add_smul hab]
  exact (hX.smul ha).add (hY.smul hb)

private lemma isSymm_vecMulVec_self {n : ℕ} (x : Fin n → ℝ) : (Matrix.vecMulVec x x).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma diag_vecMulVec_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) : Matrix.diag (Matrix.vecMulVec x x) = x := by
  ext i; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq]; exact hx.sq_eq i

private lemma isBinaryMatrix_vecMulVec_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    UnitCommitment.IsBinaryMatrix (Matrix.vecMulVec x x) := by
  rw [UnitCommitment.isBinaryMatrix_iff]
  intro i j
  rcases hx i with hi0 | hi1 <;> rcases hx j with hj0 | hj1
  · left; simp [Matrix.vecMulVec_apply, hi0, hj0]
  · left; simp [Matrix.vecMulVec_apply, hi0, hj1]
  · left; simp [Matrix.vecMulVec_apply, hi1, hj0]
  · right; simp [Matrix.vecMulVec_apply, hi1, hj1]

private lemma continuous_dotProduct_diag {n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ c ⬝ᵥ Matrix.diag X) :=
  continuous_const.dotProduct continuous_matrix_diag

private lemma knapsack_smul_add_smul {n : ℕ} {w : Fin n → ℝ} {q a b : ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : q ≤ w ⬝ᵥ Matrix.diag X)
    (hY : q ≤ w ⬝ᵥ Matrix.diag Y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    q ≤ w ⬝ᵥ Matrix.diag (a • X + b • Y) := by
  have hdot : w ⬝ᵥ Matrix.diag (a • X + b • Y) =
      a * (w ⬝ᵥ Matrix.diag X) + b * (w ⬝ᵥ Matrix.diag Y) := by
    simp only [dotProduct, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  rw [hdot]
  calc q = a * q + b * q := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (w ⬝ᵥ Matrix.diag X) + b * (w ⬝ᵥ Matrix.diag Y) :=
        add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)

private lemma isClosed_knapsackDiag {n : ℕ} (w : Fin n → ℝ) (q : ℝ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | q ≤ w ⬝ᵥ Matrix.diag X} :=
  isClosed_le continuous_const (continuous_dotProduct_diag w)

end Helpers

/-! ### Section 2.1: Affine polyhedron $\mathcal{X}$ and compactness lifting -/

section SDPPolyhedron

variable {n : ℕ}

/-- Matrix quadratic compactness inequality: for all `i, j` with `i.1 + Δ < j.1`,
`⌊(j - i - 1) / Δ⌋ * X i j ≤ ∑_{i < k < j} X k k`. -/
def IsMatrixQuadCompact (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + Δ < j.1 →
    (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k

lemma isMatrixQuadCompact_def (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixQuadCompact Δ X = (∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k) := rfl

@[simp, grind =] lemma isMatrixQuadCompact_iff (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixQuadCompact Δ X ↔ ∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k := Iff.rfl

/-- Equivalence between `IsMatrixQuadCompact Δ (vecMulVec x x)` and `IsLinearCompact Δ x` for
any binary vector `x ∈ {0, 1}^n` (valid for all `Δ : ℕ`). -/
theorem isMatrixQuadCompact_vecMulVec_iff_isLinearCompact {Δ : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    IsMatrixQuadCompact Δ (Matrix.vecMulVec x x) ↔ IsLinearCompact Δ x := by
  rw [isMatrixQuadCompact_iff, isLinearCompact_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  have hsum : ∑ k ∈ Finset.Ioo i j, Matrix.vecMulVec x x k k = ∑ k ∈ Finset.Ioo i j, x k :=
    Finset.sum_congr rfl fun k _ ↦ by simpa [Matrix.vecMulVec_apply, ← sq] using hx.sq_eq k
  rw [hsum, Matrix.vecMulVec_apply]
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ioo i j, x k := Finset.sum_nonneg fun k _ ↦ hx.nonneg k
  rcases hx i with hi0 | hi1
  · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one j]
    have hmul : (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    rw [hi0, zero_mul, mul_zero]
    rw [hi0] at hmul
    exact ⟨fun _ ↦ hmul.trans hnonneg, fun _ ↦ hnonneg⟩
  · rcases hx j with hj0 | hj1
    · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one i]
      have hmul : (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
      rw [hj0, mul_zero, mul_zero]
      rw [hj0] at hmul
      exact ⟨fun _ ↦ hmul.trans hnonneg, fun _ ↦ hnonneg⟩
    · simp [hi1, hj1]

/-- Membership predicate for $\mathcal{X} \subseteq \mathbb{S}^n$ (Eq. (3)): symmetric
matrices satisfying the knapsack constraint on `diag X` and `IsMatrixQuadCompact`. -/
def IsInSDPPolyhedron (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X

lemma isInSDPPolyhedron_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsInSDPPolyhedron w q Δ X =
      (X.IsSymm ∧ q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X) := rfl

@[simp, grind =] lemma isInSDPPolyhedron_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsInSDPPolyhedron w q Δ X ↔
      X.IsSymm ∧ q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X := Iff.rfl

/-- Affine polyhedron $\mathcal{X} \subseteq \mathbb{S}^n$ from Eq. (3). -/
def sdpPolyhedron (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsInSDPPolyhedron w q Δ X}

@[simp, grind =] lemma mem_sdpPolyhedron_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ sdpPolyhedron w q Δ ↔ IsInSDPPolyhedron w q Δ X := Iff.rfl

private lemma isMatrixQuadCompact_smul_add_smul {Δ : ℕ} {a b : ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : IsMatrixQuadCompact Δ X) (hY : IsMatrixQuadCompact Δ Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsMatrixQuadCompact Δ (a • X + b • Y) := by
  intro i j hij
  have hlhs : (compactnessCoeff Δ i j : ℝ) * (a • X + b • Y) i j =
      a * ((compactnessCoeff Δ i j : ℝ) * X i j) +
        b * ((compactnessCoeff Δ i j : ℝ) * Y i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hrhs : ∑ k ∈ Finset.Ioo i j, (a • X + b • Y) k k =
      a * ∑ k ∈ Finset.Ioo i j, X k k + b * ∑ k ∈ Finset.Ioo i j, Y k k := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [hlhs, hrhs]
  exact add_le_add (mul_le_mul_of_nonneg_left (hX i j hij) ha)
    (mul_le_mul_of_nonneg_left (hY i j hij) hb)

private lemma isClosed_isMatrixQuadCompact (Δ : ℕ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | IsMatrixQuadCompact Δ X} := by
  have hEq : {X : Matrix (Fin n) (Fin n) ℝ | IsMatrixQuadCompact Δ X} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i.1 + Δ < j.1), {X : Matrix (Fin n) (Fin n) ℝ |
        (compactnessCoeff Δ i j : ℝ) * X i j ≤ ∑ k ∈ Finset.Ioo i j, X k k} := by
    ext X; simp [isMatrixQuadCompact_iff]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.mul (continuous_id.matrix_elem i j))
      (continuous_finsetSum _ fun k _ ↦ continuous_id.matrix_elem k k)

/-- The polyhedron `sdpPolyhedron w q Δ` is convex. -/
theorem convex_sdpPolyhedron (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Convex ℝ (sdpPolyhedron w q Δ) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨?_, knapsack_smul_add_smul hX.2.1 hY.2.1 ha hb hab,
    isMatrixQuadCompact_smul_add_smul hX.2.2 hY.2.2 ha hb⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hX.1.apply i j, hY.1.apply i j]

/-- The polyhedron `sdpPolyhedron w q Δ` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_sdpPolyhedron (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    IsClosed (sdpPolyhedron w q Δ) := by
  have hsymm : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} := by
    have hEq : {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} =
        ⋂ (i : Fin n) (j : Fin n), {X : Matrix (Fin n) (Fin n) ℝ | X j i = X i j} := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ h.apply i j, fun h ↦ by ext i j; exact h i j⟩
    rw [hEq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)
  have hset : sdpPolyhedron w q Δ =
      ({X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} ∩
        {X : Matrix (Fin n) (Fin n) ℝ | q ≤ w ⬝ᵥ Matrix.diag X}) ∩
        {X : Matrix (Fin n) (Fin n) ℝ | IsMatrixQuadCompact Δ X} := by
    ext X; simp [mem_sdpPolyhedron_iff, isInSDPPolyhedron_iff, and_assoc]
  rw [hset]
  exact (hsymm.inter (isClosed_knapsackDiag w q)).inter (isClosed_isMatrixQuadCompact Δ)

end SDPPolyhedron

/-! ### Section 2.1: Proposition 1 (rank-1 binary SDP equivalence) -/

section Proposition1

variable {n : ℕ}

/-- Feasibility predicate for the rank-1 binary SDP reformulation (Eq. (4)). -/
def IsRankOneBinarySDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧ UnitCommitment.IsBinaryMatrix X ∧ X.rank = 1

lemma isRankOneBinarySDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankOneBinarySDPFeasible w q Δ X =
      (X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
        UnitCommitment.IsBinaryMatrix X ∧ X.rank = 1) := rfl

@[simp, grind =] lemma isRankOneBinarySDPFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankOneBinarySDPFeasible w q Δ X ↔
      X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧ UnitCommitment.IsBinaryMatrix X ∧ X.rank = 1 :=
  Iff.rfl

/-- Optimality predicate for the rank-1 binary SDP reformulation (Eq. (4)). -/
def IsRankOneBinarySDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRankOneBinarySDPFeasible w q Δ X ∧
    ∀ Y, IsRankOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y

lemma isRankOneBinarySDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankOneBinarySDPOptimal c w q Δ X = (IsRankOneBinarySDPFeasible w q Δ X ∧
      ∀ Y, IsRankOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) := rfl

@[simp, grind =] lemma isRankOneBinarySDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankOneBinarySDPOptimal c w q Δ X ↔ IsRankOneBinarySDPFeasible w q Δ X ∧
      ∀ Y, IsRankOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y :=
  Iff.rfl

/-- Feasible set for the rank-1 binary SDP reformulation (Eq. (4)). -/
def rankOneBinarySDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsRankOneBinarySDPFeasible w q Δ X}

@[simp, grind =] lemma mem_rankOneBinarySDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ rankOneBinarySDPFeasibleSet w q Δ ↔ IsRankOneBinarySDPFeasible w q Δ X := Iff.rfl

/-- Optimal objective value of the rank-1 binary SDP reformulation (Eq. (4)) via `sInf`. -/
noncomputable def rankOneBinarySDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' rankOneBinarySDPFeasibleSet w q Δ)

lemma rankOneBinarySDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    rankOneBinarySDPOptVal c w q Δ =
      sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' rankOneBinarySDPFeasibleSet w q Δ) := rfl

/-- Objective values on `rankOneBinarySDPFeasibleSet` are bounded below. -/
theorem bddBelow_rankOneBinarySDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    BddBelow ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' rankOneBinarySDPFeasibleSet w q Δ) := by
  refine ⟨∑ i : Fin n, -|c i|, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases hX.2.2.1 i i with h0 | h1
  · simp [Matrix.diag_apply, h0]
  · simpa [Matrix.diag_apply, h1] using neg_abs_le (c i)

/-- An optimal rank-1 binary SDP solution achieves `rankOneBinarySDPOptVal`. -/
theorem IsRankOneBinarySDPOptimal.eq_rankOneBinarySDPOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsRankOneBinarySDPOptimal c w q Δ X) :
    c ⬝ᵥ Matrix.diag X = rankOneBinarySDPOptVal c w q Δ :=
  le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ fun _ ⟨Y, hY, hy⟩ ↦ hy ▸ hX.2 Y hY)
    (csInf_le (bddBelow_rankOneBinarySDPFeasibleSet_image c w q Δ) ⟨X, hX.1, rfl⟩)

/-- Feasibility predicate for the `X.rank ≤ 1` binary SDP reformulation (including `q ≤ 0`). -/
def IsRankLeOneBinarySDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧ UnitCommitment.IsBinaryMatrix X ∧ X.rank ≤ 1

lemma isRankLeOneBinarySDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOneBinarySDPFeasible w q Δ X =
      (X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
        UnitCommitment.IsBinaryMatrix X ∧ X.rank ≤ 1) := rfl

@[simp, grind =] lemma isRankLeOneBinarySDPFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOneBinarySDPFeasible w q Δ X ↔
      X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧ UnitCommitment.IsBinaryMatrix X ∧ X.rank ≤ 1 :=
  Iff.rfl

/-- Optimality predicate for the `X.rank ≤ 1` binary SDP reformulation. -/
def IsRankLeOneBinarySDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRankLeOneBinarySDPFeasible w q Δ X ∧
    ∀ Y, IsRankLeOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y

lemma isRankLeOneBinarySDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOneBinarySDPOptimal c w q Δ X = (IsRankLeOneBinarySDPFeasible w q Δ X ∧
      ∀ Y, IsRankLeOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) :=
  rfl

@[simp, grind =] lemma isRankLeOneBinarySDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOneBinarySDPOptimal c w q Δ X ↔ IsRankLeOneBinarySDPFeasible w q Δ X ∧
      ∀ Y, IsRankLeOneBinarySDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y :=
  Iff.rfl

/-- Feasible set for the `X.rank ≤ 1` binary SDP reformulation. -/
def rankLeOneBinarySDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsRankLeOneBinarySDPFeasible w q Δ X}

@[simp, grind =] lemma mem_rankLeOneBinarySDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ rankLeOneBinarySDPFeasibleSet w q Δ ↔ IsRankLeOneBinarySDPFeasible w q Δ X := Iff.rfl

/-- Optimal objective value of the `X.rank ≤ 1` binary SDP reformulation via `sInf`. -/
noncomputable def rankLeOneBinarySDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' rankLeOneBinarySDPFeasibleSet w q Δ)

lemma rankLeOneBinarySDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    rankLeOneBinarySDPOptVal c w q Δ =
      sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' rankLeOneBinarySDPFeasibleSet w q Δ) := rfl

/-- Boundary counterexample to Proposition 1 at threshold `q = 0`: on `Fin 2` with `w = ![1, 1]`,
`c = ![1, 1]`, `q = 0`, and `Δ = 1`, `x* = 0` is `(mKPC)`-optimal with cost `0`, whereas
`vecMulVec 0 0 = 0` has rank `0 ≠ 1` (and every rank-1 binary feasible `Y` has cost `≥ 1`). -/
theorem counterexample_prop1_zero_threshold :
    let w : Fin 2 → ℝ := ![1, 1]
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ c i) ∧
      IsMKPCOptimal c w 0 1 0 ∧
      ¬ IsRankOneBinarySDPFeasible w 0 1 (Matrix.vecMulVec 0 0) ∧
      ∀ Y, IsRankOneBinarySDPFeasible w 0 1 Y → 1 ≤ c ⬝ᵥ Matrix.diag Y := by
  let w : Fin 2 → ℝ := ![1, 1]
  let c : Fin 2 → ℝ := ![1, 1]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hfeas0 : IsMKPCFeasible w 0 1 0 :=
    ⟨UnitCommitment.isBinaryVec_zero, by simp, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij⟩
  have hopt0 : IsMKPCOptimal c w 0 1 0 := ⟨hfeas0, fun y hy ↦ by
    have hsum : 0 ≤ ∑ i : Fin 2, c i * y i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_nn i) (hy.1.nonneg i)
    simpa [dotProduct] using hsum⟩
  have hnot : ¬ IsRankOneBinarySDPFeasible w 0 1 (Matrix.vecMulVec 0 0) := fun h ↦ by
    have hrank := h.2.2.2
    rw [Matrix.zero_vecMulVec, Matrix.rank_zero] at hrank
    exact one_ne_zero hrank.symm
  have hge1 : ∀ Y, IsRankOneBinarySDPFeasible w 0 1 Y → 1 ≤ c ⬝ᵥ Matrix.diag Y := by
    intro Y hY
    obtain ⟨_, hdiag, hne⟩ :=
      eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_eq_one hY.1 hY.2.2.1 hY.2.2.2
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hi₀_one : Matrix.diag Y i₀ = 1 := (hdiag i₀).resolve_left hi₀
    have hterm := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc_nn i) (hdiag.nonneg i))
      (Finset.mem_univ i₀)
    have hci₀ : c i₀ = 1 := by fin_cases i₀ <;> rfl
    rw [hci₀, hi₀_one, one_mul] at hterm
    exact hterm
  exact ⟨hw_nn, hc_nn, hopt0, hnot, hge1⟩

/-- **Proposition 1 (forward feasibility, `0 < q`)**. -/
theorem isRankOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hq : 0 < q) (hx : IsMKPCFeasible w q Δ x) :
    IsRankOneBinarySDPFeasible w q Δ (Matrix.vecMulVec x x) := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by have hw := hx.2.1; rw [h0, dotProduct_zero] at hw; linarith
  refine ⟨Matrix.posSemidef_vecMulVec_self_star x, ⟨isSymm_vecMulVec_self x, ?_, ?_⟩,
    isBinaryMatrix_vecMulVec_of_isBinaryVec hx.1, rank_vecMulVec_self_eq_one_of_ne_zero hx_ne⟩
  · rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hx.2.1
  · exact (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hx.1).mpr hx.2.2

/-- **Proposition 1 (converse feasibility)**. -/
theorem isMKPCFeasible_diag_of_isRankOneBinarySDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsRankOneBinarySDPFeasible w q Δ X) :
    IsMKPCFeasible w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨hXeq, hdiag, _⟩ :=
    eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_eq_one hX.1 hX.2.2.1 hX.2.2.2
  have hcomp : IsLinearCompact Δ (Matrix.diag X) :=
    (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hdiag).mp
      (by simpa only [← hXeq] using hX.2.1.2.2)
  exact ⟨⟨hdiag, hX.2.1.2.1, hcomp⟩, hXeq⟩

/-- **Proposition 1 (forward optimality, `0 < q`)**. -/
theorem isRankOneBinarySDPOptimal_vecMulVec_of_isMKPCOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hq : 0 < q) (hx : IsMKPCOptimal c w q Δ x) :
    IsRankOneBinarySDPOptimal c w q Δ (Matrix.vecMulVec x x) := by
  refine ⟨isRankOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible hq hx.1, fun Y hY ↦ ?_⟩
  rw [diag_vecMulVec_of_isBinaryVec hx.1.1]
  exact hx.2 (Matrix.diag Y) (isMKPCFeasible_diag_of_isRankOneBinarySDPFeasible hY).1

/-- **Proposition 1 (converse optimality, `0 < q`)**. -/
theorem isMKPCOptimal_diag_of_isRankOneBinarySDPOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hq : 0 < q) (hX : IsRankOneBinarySDPOptimal c w q Δ X) :
    IsMKPCOptimal c w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨hfeas, hXeq⟩ := isMKPCFeasible_diag_of_isRankOneBinarySDPFeasible hX.1
  refine ⟨⟨hfeas, fun y hy ↦ ?_⟩, hXeq⟩
  have hle := hX.2 (Matrix.vecMulVec y y)
    (isRankOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible hq hy)
  rwa [diag_vecMulVec_of_isBinaryVec hy.1] at hle

/-- **Proposition 1 (optimal value equality, `0 < q`)**. -/
theorem rankOneBinarySDPOptVal_eq_mkpcOptVal (c w : Fin n → ℝ) {q : ℝ} (Δ : ℕ)
    (hq : 0 < q) (hne : ∃ x, IsMKPCFeasible w q Δ x) :
    rankOneBinarySDPOptVal c w q Δ = mkpcOptVal c w q Δ := by
  obtain ⟨xStar, hxStar⟩ := exists_isMKPCOptimal_of_feasible c w q Δ hne
  have hXStar := isRankOneBinarySDPOptimal_vecMulVec_of_isMKPCOptimal hq hxStar
  calc rankOneBinarySDPOptVal c w q Δ = c ⬝ᵥ Matrix.diag (Matrix.vecMulVec xStar xStar) :=
        hXStar.eq_rankOneBinarySDPOptVal.symm
    _ = c ⬝ᵥ xStar := by rw [diag_vecMulVec_of_isBinaryVec hxStar.1.1]
    _ = mkpcOptVal c w q Δ := hxStar.eq_mkpcOptVal

/-- Unconditional Proposition 1 feasibility (`X.rank ≤ 1`, valid for all `q : ℝ`). -/
theorem isRankLeOneBinarySDPFeasible_iff_exists_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsRankLeOneBinarySDPFeasible w q Δ X ↔
      ∃ x : Fin n → ℝ, IsMKPCFeasible w q Δ x ∧ X = Matrix.vecMulVec x x := by
  constructor
  · intro hX
    obtain ⟨hXeq, hdiag⟩ :=
      eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one hX.1 hX.2.2.1 hX.2.2.2
    have hcomp : IsLinearCompact Δ (Matrix.diag X) :=
      (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hdiag).mp
        (by simpa only [← hXeq] using hX.2.1.2.2)
    exact ⟨Matrix.diag X, ⟨hdiag, hX.2.1.2.1, hcomp⟩, hXeq⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Matrix.posSemidef_vecMulVec_self_star x, ⟨isSymm_vecMulVec_self x, ?_, ?_⟩,
      isBinaryMatrix_vecMulVec_of_isBinaryVec hx.1, Matrix.rank_vecMulVec_le x x⟩
    · rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hx.2.1
    · exact (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hx.1).mpr hx.2.2

/-- Unconditional Proposition 1 forward feasibility (`X.rank ≤ 1`). -/
theorem isRankLeOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsRankLeOneBinarySDPFeasible w q Δ (Matrix.vecMulVec x x) :=
  isRankLeOneBinarySDPFeasible_iff_exists_isMKPCFeasible.mpr ⟨x, hx, rfl⟩

/-- Unconditional Proposition 1 converse feasibility (`X.rank ≤ 1`). -/
theorem isMKPCFeasible_diag_of_isRankLeOneBinarySDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsRankLeOneBinarySDPFeasible w q Δ X) :
    IsMKPCFeasible w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨x, hx, rfl⟩ := isRankLeOneBinarySDPFeasible_iff_exists_isMKPCFeasible.mp hX
  rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact ⟨hx, rfl⟩

/-- Unconditional Proposition 1 forward optimality (`X.rank ≤ 1`). -/
theorem isRankLeOneBinarySDPOptimal_vecMulVec_of_isMKPCOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCOptimal c w q Δ x) :
    IsRankLeOneBinarySDPOptimal c w q Δ (Matrix.vecMulVec x x) := by
  refine ⟨isRankLeOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible hx.1, fun Y hY ↦ ?_⟩
  rw [diag_vecMulVec_of_isBinaryVec hx.1.1]
  exact hx.2 (Matrix.diag Y) (isMKPCFeasible_diag_of_isRankLeOneBinarySDPFeasible hY).1

/-- Unconditional Proposition 1 converse optimality (`X.rank ≤ 1`). -/
theorem isMKPCOptimal_diag_of_isRankLeOneBinarySDPOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsRankLeOneBinarySDPOptimal c w q Δ X) :
    IsMKPCOptimal c w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨hfeas, hXeq⟩ := isMKPCFeasible_diag_of_isRankLeOneBinarySDPFeasible hX.1
  refine ⟨⟨hfeas, fun y hy ↦ ?_⟩, hXeq⟩
  have hle := hX.2 (Matrix.vecMulVec y y)
    (isRankLeOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible hy)
  rwa [diag_vecMulVec_of_isBinaryVec hy.1] at hle

/-- Unconditional Proposition 1 optimality equivalence (`X.rank ≤ 1`, valid for all `q : ℝ`). -/
theorem isRankLeOneBinarySDPOptimal_iff_exists_isMKPCOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsRankLeOneBinarySDPOptimal c w q Δ X ↔
      ∃ x : Fin n → ℝ, IsMKPCOptimal c w q Δ x ∧ X = Matrix.vecMulVec x x :=
  ⟨fun hX ↦ let ⟨hopt, hXeq⟩ := isMKPCOptimal_diag_of_isRankLeOneBinarySDPOptimal hX
     ⟨Matrix.diag X, hopt, hXeq⟩,
   fun ⟨_, hx, h⟩ ↦ h ▸ isRankLeOneBinarySDPOptimal_vecMulVec_of_isMKPCOptimal hx⟩

/-- Unconditional Proposition 1 optimal-value equality (`X.rank ≤ 1`, valid for all `q : ℝ`). -/
theorem rankLeOneBinarySDPOptVal_eq_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    rankLeOneBinarySDPOptVal c w q Δ = mkpcOptVal c w q Δ := by
  rw [rankLeOneBinarySDPOptVal_def, mkpcOptVal_def]
  congr 1; ext r
  exact ⟨fun ⟨X, hX, hr⟩ ↦ ⟨Matrix.diag X,
      (isMKPCFeasible_diag_of_isRankLeOneBinarySDPFeasible hX).1, hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨Matrix.vecMulVec x x,
      isRankLeOneBinarySDPFeasible_vecMulVec_of_isMKPCFeasible hx,
      by dsimp only; rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hr⟩⟩

end Proposition1

/-! ### Section 2.1: Proposition 2 (conic rank-1 SDP formulation and sharp repair) -/

section Proposition2

variable {n : ℕ}

/-- Literal feasibility predicate from Eq. (5) imposing `X.rank = 1`. -/
def IsLiteralConicRankOneSDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧ (sdpLiftMatrix X).PosSemidef ∧ X.rank = 1

lemma isLiteralConicRankOneSDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralConicRankOneSDPFeasible w q Δ X = (X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
      (sdpLiftMatrix X).PosSemidef ∧ X.rank = 1) := rfl

@[simp, grind =] lemma isLiteralConicRankOneSDPFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralConicRankOneSDPFeasible w q Δ X ↔ X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
      (sdpLiftMatrix X).PosSemidef ∧ X.rank = 1 := Iff.rfl

/-- Literal optimality predicate from Eq. (5) imposing `X.rank = 1`. -/
def IsLiteralConicRankOneSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLiteralConicRankOneSDPFeasible w q Δ X ∧
    ∀ Y, IsLiteralConicRankOneSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y

lemma isLiteralConicRankOneSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralConicRankOneSDPOptimal c w q Δ X = (IsLiteralConicRankOneSDPFeasible w q Δ X ∧
      ∀ Y, IsLiteralConicRankOneSDPFeasible w q Δ Y →
        c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) := rfl

@[simp, grind =] lemma isLiteralConicRankOneSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralConicRankOneSDPOptimal c w q Δ X ↔ IsLiteralConicRankOneSDPFeasible w q Δ X ∧
      ∀ Y, IsLiteralConicRankOneSDPFeasible w q Δ Y →
        c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y := Iff.rfl

/-- Repaired conic rank-1 SDP feasibility predicate (`(sdpLiftMatrix X).rank = 1`). -/
def IsConicRankOneSDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
    (sdpLiftMatrix X).PosSemidef ∧ (sdpLiftMatrix X).rank = 1

lemma isConicRankOneSDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsConicRankOneSDPFeasible w q Δ X = (X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
      (sdpLiftMatrix X).PosSemidef ∧ (sdpLiftMatrix X).rank = 1) := rfl

@[simp, grind =] lemma isConicRankOneSDPFeasible_iff_components (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsConicRankOneSDPFeasible w q Δ X ↔ X.PosSemidef ∧ IsInSDPPolyhedron w q Δ X ∧
      (sdpLiftMatrix X).PosSemidef ∧ (sdpLiftMatrix X).rank = 1 := Iff.rfl

/-- Repaired conic rank-1 SDP optimality predicate (`(sdpLiftMatrix X).rank = 1`). -/
def IsConicRankOneSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsConicRankOneSDPFeasible w q Δ X ∧
    ∀ Y, IsConicRankOneSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y

lemma isConicRankOneSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsConicRankOneSDPOptimal c w q Δ X = (IsConicRankOneSDPFeasible w q Δ X ∧
      ∀ Y, IsConicRankOneSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) := rfl

@[simp, grind =] lemma isConicRankOneSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsConicRankOneSDPOptimal c w q Δ X ↔ IsConicRankOneSDPFeasible w q Δ X ∧
      ∀ Y, IsConicRankOneSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y :=
  Iff.rfl

/-- Feasible set for the repaired conic rank-1 SDP reformulation. -/
def conicRankOneSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsConicRankOneSDPFeasible w q Δ X}

@[simp, grind =] lemma mem_conicRankOneSDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ conicRankOneSDPFeasibleSet w q Δ ↔ IsConicRankOneSDPFeasible w q Δ X := Iff.rfl

/-- Optimal objective value of the repaired conic rank-1 SDP reformulation via `sInf`. -/
noncomputable def conicRankOneSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' conicRankOneSDPFeasibleSet w q Δ)

lemma conicRankOneSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    conicRankOneSDPOptVal c w q Δ =
      sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' conicRankOneSDPFeasibleSet w q Δ) := rfl

/-- **Counterexample to literal Proposition 2 (`X.rank = 1`)**: on `Fin 3` with strictly positive
weights `w = ![2, 1, 1]`, strictly positive costs `c = ![2, 2, 2]`, `q = 1`, and `Δ = 1`,
`x* = ![1, 0, 0]` is `(mKPC)`-optimal with cost `2`, while `X = (1/2) • vecMulVec x* x*` is
optimal for Eq. (5) with cost `1 < 2`, refuting both directions. -/
theorem counterexample_literal_prop2_fin3 :
    let w : Fin 3 → ℝ := ![2, 1, 1]
    let c : Fin 3 → ℝ := ![2, 2, 2]
    let xStar : Fin 3 → ℝ := ![1, 0, 0]
    let X : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • Matrix.vecMulVec xStar xStar
    (∀ i, 0 < w i) ∧ (∀ i, 0 < c i) ∧
      IsMKPCOptimal c w 1 1 xStar ∧
      IsLiteralConicRankOneSDPOptimal c w 1 1 X ∧
      c ⬝ᵥ Matrix.diag X < c ⬝ᵥ xStar ∧
      ¬ IsMKPCFeasible w 1 1 (Matrix.diag X) ∧
      ¬ IsLiteralConicRankOneSDPOptimal c w 1 1 (Matrix.vecMulVec xStar xStar) := by
  let w : Fin 3 → ℝ := ![2, 1, 1]
  let c : Fin 3 → ℝ := ![2, 2, 2]
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  have hxStar_single : xStar = Pi.single 0 1 := by ext i; fin_cases i <;> simp [xStar]
  let X : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • Matrix.vecMulVec xStar xStar
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hc_pos : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hxStar_bin : UnitCommitment.IsBinaryVec xStar := fun i ↦ by fin_cases i <;> simp [xStar]
  have hIoo : Finset.Ioo (0 : Fin 3) 2 = {1} := by decide
  have hxStar_feas : IsMKPCFeasible w 1 1 xStar := by
    refine ⟨hxStar_bin, ?_, fun i j hij ↦ ?_⟩
    · simp [w, xStar, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> simp at hij; dsimp; rw [hIoo]; simp [xStar]
  have hxStar_val : c ⬝ᵥ xStar = 2 := by simp [c, xStar, dotProduct, Fin.sum_univ_three]
  have hxStar_opt : IsMKPCOptimal c w 1 1 xStar := by
    refine ⟨hxStar_feas, fun y hy ↦ ?_⟩
    rw [hxStar_val]
    have hy01 := hy.1; have hw_y := hy.2.1
    simp [w, dotProduct, Fin.sum_univ_three] at hw_y
    simp only [c, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rcases hy01 0 with h0 | h0 <;> rcases hy01 1 with h1 | h1 <;> rcases hy01 2 with h2 | h2 <;>
      linarith
  have hce := counterexample_rank_one_not_isBinaryMatrix 2
  dsimp only at hce
  rw [← hxStar_single] at hce
  have hX_poly : IsInSDPPolyhedron w 1 1 X := by
    refine ⟨hce.2.1, ?_, fun i j hij ↦ ?_⟩
    · simp [X, w, xStar, dotProduct, Matrix.diag_apply, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> simp at hij
      dsimp; rw [hIoo]; simp [X, xStar]
  have hX_feas : IsLiteralConicRankOneSDPFeasible w 1 1 X :=
    ⟨posSemidef_of_posSemidef_sdpLiftMatrix hce.2.2.1, hX_poly, hce.2.2.1, hce.2.2.2.1⟩
  have hX_val : c ⬝ᵥ Matrix.diag X = 1 := by
    simp [X, c, xStar, dotProduct, Matrix.diag_apply, Fin.sum_univ_three]
  have hX_opt : IsLiteralConicRankOneSDPOptimal c w 1 1 X := by
    refine ⟨hX_feas, fun Y hY ↦ ?_⟩
    rw [hX_val]
    have hY_diag : ∀ i, 0 ≤ Y i i := fun _ ↦ hY.1.diag_nonneg
    have hY_knap := hY.2.1.2.1
    simp [w, dotProduct, Matrix.diag_apply, Fin.sum_univ_three] at hY_knap
    simp only [c, dotProduct, Matrix.diag_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith [hY_diag 0, hY_diag 1, hY_diag 2]
  have hnot_mkpc : ¬ IsMKPCFeasible w 1 1 (Matrix.diag X) := fun h ↦ by
    rcases h.1 0 with h0 | h0 <;> simp [X, xStar, Matrix.diag_apply] at h0
  have hnot_lit : ¬ IsLiteralConicRankOneSDPOptimal c w 1 1 (Matrix.vecMulVec xStar xStar) := by
    intro hopt
    have hle := hopt.2 X hX_feas
    rw [diag_vecMulVec_of_isBinaryVec hxStar_bin, hxStar_val, hX_val] at hle
    linarith
  exact ⟨hw_pos, hc_pos, hxStar_opt, hX_opt, by linarith, hnot_mkpc, hnot_lit⟩

/-- **Repaired Proposition 2 (feasibility equivalence, valid for all `q : ℝ`)**. -/
theorem isConicRankOneSDPFeasible_iff {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsConicRankOneSDPFeasible w q Δ X ↔
      ∃ x : Fin n → ℝ, IsMKPCFeasible w q Δ x ∧ X = Matrix.vecMulVec x x := by
  constructor
  · intro hX
    obtain ⟨hXeq, hdiag⟩ := eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one hX.2.2.1 hX.2.2.2
    have hcomp : IsLinearCompact Δ (Matrix.diag X) :=
      (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hdiag).mp
        (by simpa only [← hXeq] using hX.2.1.2.2)
    exact ⟨Matrix.diag X, ⟨hdiag, hX.2.1.2.1, hcomp⟩, hXeq⟩
  · rintro ⟨x, hx, rfl⟩
    have hlift := posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec hx.1
    have hrank := (rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix hlift).mpr
      (isBinaryMatrix_vecMulVec_of_isBinaryVec hx.1)
    refine ⟨Matrix.posSemidef_vecMulVec_self_star x, ⟨isSymm_vecMulVec_self x, ?_, ?_⟩,
      hlift, hrank⟩
    · rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hx.2.1
    · exact (isMatrixQuadCompact_vecMulVec_iff_isLinearCompact hx.1).mpr hx.2.2

/-- **Repaired Proposition 2 (forward feasibility)**. -/
theorem isConicRankOneSDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsConicRankOneSDPFeasible w q Δ (Matrix.vecMulVec x x) :=
  isConicRankOneSDPFeasible_iff.mpr ⟨x, hx, rfl⟩

/-- **Repaired Proposition 2 (converse feasibility)**. -/
theorem isMKPCFeasible_diag_of_isConicRankOneSDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsConicRankOneSDPFeasible w q Δ X) :
    IsMKPCFeasible w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨x, hx, rfl⟩ := isConicRankOneSDPFeasible_iff.mp hX
  rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact ⟨hx, rfl⟩

/-- **Repaired Proposition 2 (forward optimality)**. -/
theorem isConicRankOneSDPOptimal_vecMulVec_of_isMKPCOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCOptimal c w q Δ x) :
    IsConicRankOneSDPOptimal c w q Δ (Matrix.vecMulVec x x) := by
  refine ⟨isConicRankOneSDPFeasible_vecMulVec_of_isMKPCFeasible hx.1, fun Y hY ↦ ?_⟩
  rw [diag_vecMulVec_of_isBinaryVec hx.1.1]
  exact hx.2 (Matrix.diag Y) (isMKPCFeasible_diag_of_isConicRankOneSDPFeasible hY).1

/-- **Repaired Proposition 2 (converse optimality)**. -/
theorem isMKPCOptimal_diag_of_isConicRankOneSDPOptimal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsConicRankOneSDPOptimal c w q Δ X) :
    IsMKPCOptimal c w q Δ (Matrix.diag X) ∧
      X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  obtain ⟨hfeas, hXeq⟩ := isMKPCFeasible_diag_of_isConicRankOneSDPFeasible hX.1
  refine ⟨⟨hfeas, fun y hy ↦ ?_⟩, hXeq⟩
  have hle := hX.2 (Matrix.vecMulVec y y) (isConicRankOneSDPFeasible_vecMulVec_of_isMKPCFeasible hy)
  rwa [diag_vecMulVec_of_isBinaryVec hy.1] at hle

/-- **Repaired Proposition 2 (optimal value equality, valid for all `q : ℝ`)**. -/
theorem conicRankOneSDPOptVal_eq_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    conicRankOneSDPOptVal c w q Δ = mkpcOptVal c w q Δ := by
  rw [conicRankOneSDPOptVal_def, mkpcOptVal_def]
  congr 1; ext r
  exact ⟨fun ⟨X, hX, hr⟩ ↦ ⟨Matrix.diag X,
      (isMKPCFeasible_diag_of_isConicRankOneSDPFeasible hX).1, hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨Matrix.vecMulVec x x,
      isConicRankOneSDPFeasible_vecMulVec_of_isMKPCFeasible hx,
      by dsimp only; rw [diag_vecMulVec_of_isBinaryVec hx.1]; exact hr⟩⟩

end Proposition2

/-! ### Section 2.2: Naive SDP relaxation `(mKPC)_SDP`, ROAD property, and Conjecture 1 -/

section NaiveSDPRelaxation

variable {n : ℕ}

/-- Feasibility predicate for the naive semidefinite relaxation `(mKPC)_SDP` (Section 2.2). -/
def IsNaiveSDPFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X ∧ (sdpLiftMatrix X).PosSemidef

lemma isNaiveSDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsNaiveSDPFeasible w q Δ X =
      (q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X ∧ (sdpLiftMatrix X).PosSemidef) := rfl

@[simp, grind =] lemma isNaiveSDPFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsNaiveSDPFeasible w q Δ X ↔
      q ≤ w ⬝ᵥ Matrix.diag X ∧ IsMatrixQuadCompact Δ X ∧ (sdpLiftMatrix X).PosSemidef := Iff.rfl

theorem IsNaiveSDPFeasible.posSemidef {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) : X.PosSemidef :=
  posSemidef_of_posSemidef_sdpLiftMatrix hX.2.2

theorem IsNaiveSDPFeasible.isSymm {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) : X.IsSymm :=
  isSymm_of_posSemidef_sdpLiftMatrix hX.2.2

theorem IsNaiveSDPFeasible.isInSDPPolyhedron {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) :
    IsInSDPPolyhedron w q Δ X :=
  ⟨hX.isSymm, hX.1, hX.2.1⟩

theorem IsNaiveSDPFeasible.isUnitBoxVec_diag {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) :
    UnitCommitment.IsUnitBoxVec (Matrix.diag X) :=
  isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix hX.2.2

theorem IsNaiveSDPFeasible.abs_apply_le_one {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) (i j : Fin n) :
    |X i j| ≤ 1 :=
  abs_apply_le_one_of_posSemidef_sdpLiftMatrix hX.2.2 i j

/-- Optimality predicate for the naive semidefinite relaxation `(mKPC)_SDP`. -/
def IsNaiveSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsNaiveSDPFeasible w q Δ X ∧
    ∀ Y, IsNaiveSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y

lemma isNaiveSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsNaiveSDPOptimal c w q Δ X = (IsNaiveSDPFeasible w q Δ X ∧
      ∀ Y, IsNaiveSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y) := rfl

@[simp, grind =] lemma isNaiveSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsNaiveSDPOptimal c w q Δ X ↔ IsNaiveSDPFeasible w q Δ X ∧
      ∀ Y, IsNaiveSDPFeasible w q Δ Y → c ⬝ᵥ Matrix.diag X ≤ c ⬝ᵥ Matrix.diag Y := Iff.rfl

/-- Feasible set of `(mKPC)_SDP`. -/
def naiveSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsNaiveSDPFeasible w q Δ X}

@[simp, grind =] lemma mem_naiveSDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ naiveSDPFeasibleSet w q Δ ↔ IsNaiveSDPFeasible w q Δ X := Iff.rfl

/-- Optimal objective value of `(mKPC)_SDP` via `sInf`. -/
noncomputable def naiveSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' naiveSDPFeasibleSet w q Δ)

lemma naiveSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    naiveSDPOptVal c w q Δ =
      sInf ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' naiveSDPFeasibleSet w q Δ) := rfl

/-- The `(mKPC)_SDP` feasible set is convex. -/
theorem convex_naiveSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Convex ℝ (naiveSDPFeasibleSet w q Δ) := by
  intro X hX Y hY a b ha hb hab
  exact ⟨knapsack_smul_add_smul hX.1 hY.1 ha hb hab,
    isMatrixQuadCompact_smul_add_smul hX.2.1 hY.2.1 ha hb,
    convex_setOfPred_posSemidef_sdpLiftMatrix hX.2.2 hY.2.2 ha hb hab⟩

/-- The `(mKPC)_SDP` feasible set is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_naiveSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    IsCompact (naiveSDPFeasibleSet w q Δ) := by
  have hset : naiveSDPFeasibleSet w q Δ =
      ({X : Matrix (Fin n) (Fin n) ℝ | (sdpLiftMatrix X).PosSemidef} ∩
        {X : Matrix (Fin n) (Fin n) ℝ | q ≤ w ⬝ᵥ Matrix.diag X}) ∩
        {X : Matrix (Fin n) (Fin n) ℝ | IsMatrixQuadCompact Δ X} := by
    ext X; simp [mem_naiveSDPFeasibleSet_iff, isNaiveSDPFeasible_iff, and_comm, and_assoc]
  rw [hset]
  exact (isCompact_setOfPred_posSemidef_sdpLiftMatrix.inter_right
    (isClosed_knapsackDiag w q)).inter_right (isClosed_isMatrixQuadCompact Δ)

/-- Objective values on `naiveSDPFeasibleSet` are bounded below. -/
theorem bddBelow_naiveSDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    BddBelow ((fun X ↦ c ⬝ᵥ Matrix.diag X) '' naiveSDPFeasibleSet w q Δ) :=
  ((isCompact_naiveSDPFeasibleSet w q Δ).image (continuous_dotProduct_diag c)).bddBelow

/-- Every nonempty `(mKPC)_SDP` instance attains an optimal matrix solution. -/
theorem exists_isNaiveSDPOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ X₀, IsNaiveSDPFeasible w q Δ X₀) :
    ∃ X, IsNaiveSDPOptimal c w q Δ X := by
  obtain ⟨XStar, hXStar, hmin⟩ := (isCompact_naiveSDPFeasibleSet w q Δ).exists_isMinOn hne
    (continuous_dotProduct_diag c).continuousOn
  exact ⟨XStar, hXStar, fun Y hY ↦ hmin hY⟩

/-- An optimal `(mKPC)_SDP` solution achieves `naiveSDPOptVal`. -/
theorem IsNaiveSDPOptimal.eq_naiveSDPOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPOptimal c w q Δ X) :
    c ⬝ᵥ Matrix.diag X = naiveSDPOptVal c w q Δ :=
  le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ fun _ ⟨Y, hY, hy⟩ ↦ hy ▸ hX.2 Y hY)
    (csInf_le (bddBelow_naiveSDPFeasibleSet_image c w q Δ) ⟨X, hX.1, rfl⟩)

/-- Every conic rank-1 SDP feasible matrix is feasible for `(mKPC)_SDP`. -/
theorem isNaiveSDPFeasible_of_isConicRankOneSDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsConicRankOneSDPFeasible w q Δ X) :
    IsNaiveSDPFeasible w q Δ X :=
  ⟨hX.2.1.2.1, hX.2.1.2.2, hX.2.2.1⟩

/-- Every `(mKPC)`-feasible vector `x` lifts via `vecMulVec x x` to `(mKPC)_SDP`. -/
theorem isNaiveSDPFeasible_vecMulVec_of_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x) :
    IsNaiveSDPFeasible w q Δ (Matrix.vecMulVec x x) :=
  isNaiveSDPFeasible_of_isConicRankOneSDPFeasible
    (isConicRankOneSDPFeasible_vecMulVec_of_isMKPCFeasible hx)

/-- Under feasibility of `(mKPC)`, `Opt((mKPC)_SDP) ≤ Opt(mKPC)`. -/
theorem naiveSDPOptVal_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    naiveSDPOptVal c w q Δ ≤ mkpcOptVal c w q Δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine csInf_le_csInf (bddBelow_naiveSDPFeasibleSet_image c w q Δ) ⟨c ⬝ᵥ x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Matrix.vecMulVec x x, isNaiveSDPFeasible_vecMulVec_of_isMKPCFeasible hx,
    by dsimp only; rw [diag_vecMulVec_of_isBinaryVec hx.1]⟩

end NaiveSDPRelaxation

section ROADAndConjecture1

variable {n : ℕ}

/-- Strengthened quadratic compactness inequality on `x : Fin n → ℝ`:
`⌊(j - i - 1) / Δ⌋ * (x i * x j) ≤ ∑_{i < k < j} x k` for all `i.1 + Δ < j.1`. -/
def IsQuadCompact (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + Δ < j.1 →
    (compactnessCoeff Δ i j : ℝ) * (x i * x j) ≤ ∑ k ∈ Finset.Ioo i j, x k

lemma isQuadCompact_def (Δ : ℕ) (x : Fin n → ℝ) :
    IsQuadCompact Δ x = (∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * (x i * x j) ≤ ∑ k ∈ Finset.Ioo i j, x k) := rfl

@[simp, grind =] lemma isQuadCompact_iff (Δ : ℕ) (x : Fin n → ℝ) :
    IsQuadCompact Δ x ↔ ∀ i j : Fin n, i.1 + Δ < j.1 →
      (compactnessCoeff Δ i j : ℝ) * (x i * x j) ≤ ∑ k ∈ Finset.Ioo i j, x k := Iff.rfl

/-- Universal ROAD property: `(mKPC)_LP` attains an optimum, and every optimal `(mKPC)_LP`
solution `x` lifts via `roadMatrix x` to `(mKPC)_SDP`. -/
def HasUniversalROADProperty (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Prop :=
  (∃ x, IsMKPCLPRelaxOptimal c w q Δ x) ∧
    ∀ x, IsMKPCLPRelaxOptimal c w q Δ x → IsNaiveSDPFeasible w q Δ (roadMatrix x)

lemma hasUniversalROADProperty_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    HasUniversalROADProperty c w q Δ = ((∃ x, IsMKPCLPRelaxOptimal c w q Δ x) ∧
      ∀ x, IsMKPCLPRelaxOptimal c w q Δ x → IsNaiveSDPFeasible w q Δ (roadMatrix x)) := rfl

@[simp, grind =] lemma hasUniversalROADProperty_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    HasUniversalROADProperty c w q Δ ↔ (∃ x, IsMKPCLPRelaxOptimal c w q Δ x) ∧
      ∀ x, IsMKPCLPRelaxOptimal c w q Δ x → IsNaiveSDPFeasible w q Δ (roadMatrix x) := Iff.rfl

/-- Existential ROAD property: some optimal `(mKPC)_LP` solution `x` lifts via `roadMatrix x` to
`(mKPC)_SDP`. -/
def HasROADProperty (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Prop :=
  ∃ x, IsMKPCLPRelaxOptimal c w q Δ x ∧ IsNaiveSDPFeasible w q Δ (roadMatrix x)

lemma hasROADProperty_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    HasROADProperty c w q Δ =
      (∃ x, IsMKPCLPRelaxOptimal c w q Δ x ∧ IsNaiveSDPFeasible w q Δ (roadMatrix x)) := rfl

@[simp, grind =] lemma hasROADProperty_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    HasROADProperty c w q Δ ↔
      ∃ x, IsMKPCLPRelaxOptimal c w q Δ x ∧ IsNaiveSDPFeasible w q Δ (roadMatrix x) := Iff.rfl

/-- The universal ROAD property implies the existential ROAD property. -/
theorem HasUniversalROADProperty.hasROADProperty {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    (h : HasUniversalROADProperty c w q Δ) : HasROADProperty c w q Δ :=
  let ⟨x, hx⟩ := h.1; ⟨x, hx, h.2 x hx⟩

/-- Matrix quadratic compactness on `roadMatrix x` coincides with `IsQuadCompact Δ x`. -/
theorem isMatrixQuadCompact_roadMatrix_iff (Δ : ℕ) (x : Fin n → ℝ) :
    IsMatrixQuadCompact Δ (roadMatrix x) ↔ IsQuadCompact Δ x := by
  rw [isMatrixQuadCompact_iff, isQuadCompact_iff]
  refine forall₃_congr fun i j hij ↦ ?_
  have hne : i ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
  have hsum : ∑ k ∈ Finset.Ioo i j, roadMatrix x k k = ∑ k ∈ Finset.Ioo i j, x k :=
    Finset.sum_congr rfl fun k _ ↦ roadMatrix_apply_self x k
  rw [roadMatrix_apply_of_ne x hne, hsum]

/-- Appendix B characterization: for any `(mKPC)_LP`-feasible `x`, `roadMatrix x` is feasible
for `(mKPC)_SDP` iff `IsQuadCompact Δ x`. -/
theorem isNaiveSDPFeasible_roadMatrix_iff {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {x : Fin n → ℝ}
    (hx : IsMKPCLPRelaxFeasible w q Δ x) :
    IsNaiveSDPFeasible w q Δ (roadMatrix x) ↔ IsQuadCompact Δ x := by
  rw [isNaiveSDPFeasible_iff, diag_roadMatrix, isMatrixQuadCompact_roadMatrix_iff]
  exact ⟨fun h ↦ h.2.1, fun hq ↦ ⟨hx.2.1, hq, posSemidef_sdpLiftMatrix_roadMatrix hx.1⟩⟩

/-- Non-degenerate `Fin 4` fractional-LP witness satisfying `HasUniversalROADProperty`:
with `c = ![1, 2, 3, 3]`, `w = ![2, 0, 0, 2]`, `q = 3`, and `Δ = 2`, the unique LP optimum is
`x* = ![1, 1 / 2, 0, 1 / 2]`. -/
theorem hasUniversalROADProperty_witness :
    let c : Fin 4 → ℝ := ![1, 2, 3, 3]
    let w : Fin 4 → ℝ := ![2, 0, 0, 2]
    let xStar : Fin 4 → ℝ := ![1, 1 / 2, 0, 1 / 2]
    HasUniversalROADProperty c w 3 2 ∧ HasROADProperty c w 3 2 ∧
      IsMKPCLPRelaxOptimal c w 3 2 xStar ∧ ¬ UnitCommitment.IsBinaryVec xStar := by
  let c : Fin 4 → ℝ := ![1, 2, 3, 3]
  let w : Fin 4 → ℝ := ![2, 0, 0, 2]
  let xStar : Fin 4 → ℝ := ![1, 1 / 2, 0, 1 / 2]
  have hIoo : Finset.Ioo (0 : Fin 4) 3 = {1, 2} := by decide
  have hxStar_feas : IsMKPCLPRelaxFeasible w 3 2 xStar := by
    refine ⟨fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [xStar] <;> norm_num
    · simp [w, xStar, dotProduct, Fin.sum_univ_four]; norm_num
    · fin_cases i <;> fin_cases j <;> simp at hij
      dsimp; rw [hIoo, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num [xStar]
  have hxStar_val : c ⬝ᵥ xStar = 7 / 2 := by
    simp [c, xStar, dotProduct, Fin.sum_univ_four]; norm_num
  have hid (y : Fin 4 → ℝ) : c ⬝ᵥ y - 7 / 2 =
      2 * (y 1 + y 2 - (y 0 + y 3 - 1)) + y 2 + 5 * (y 0 + y 3 - 3 / 2) + 2 * (1 - y 0) := by
    simp only [c, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hbounds (y : Fin 4 → ℝ) (hy : IsMKPCLPRelaxFeasible w 3 2 y) :
      3 ≤ 2 * y 0 + 2 * y 3 ∧ y 0 + y 3 - 1 ≤ y 1 + y 2 ∧ y 0 ≤ 1 ∧ 0 ≤ y 2 := by
    have hk := hy.2.1; simp [w, dotProduct, Fin.sum_univ_four] at hk
    have hc := hy.2.2 0 3 (by decide)
    rw [hIoo, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), compactnessCoeff_apply] at hc
    norm_num at hc
    exact ⟨by linarith, by linarith, (hy.1 0).2, (hy.1 2).1⟩
  have hxStar_opt : IsMKPCLPRelaxOptimal c w 3 2 xStar := by
    refine ⟨hxStar_feas, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hbounds y hy
    have hi := hid y
    rw [hxStar_val]; linarith
  have hunique : ∀ y, IsMKPCLPRelaxOptimal c w 3 2 y → y = xStar := by
    intro y hy
    have hle : c ⬝ᵥ y ≤ 7 / 2 := hxStar_val ▸ hy.2 xStar hxStar_feas
    obtain ⟨h1, h2, h3, h4⟩ := hbounds y hy.1
    have hi := hid y
    have hy0 : y 0 = 1 := by linarith
    have hy3 : y 3 = 1 / 2 := by linarith
    have hy2 : y 2 = 0 := by linarith
    have hy1 : y 1 = 1 / 2 := by linarith
    ext i; fin_cases i <;> simp [xStar, hy0, hy1, hy2, hy3]
  have hroad_xStar : IsNaiveSDPFeasible w 3 2 (roadMatrix xStar) := by
    rw [isNaiveSDPFeasible_roadMatrix_iff hxStar_feas]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp; rw [hIoo, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num [xStar]
  have huniv : HasUniversalROADProperty c w 3 2 :=
    ⟨⟨xStar, hxStar_opt⟩, fun x hx ↦ (hunique x hx).symm ▸ hroad_xStar⟩
  have hfrac : ¬ UnitCommitment.IsBinaryVec xStar := fun hbin ↦ by
    rcases hbin 1 with h0 | h0 <;> simp [xStar] at h0
  exact ⟨huniv, huniv.hasROADProperty, hxStar_opt, hfrac⟩

/-- **Conjecture 1**:
for every `(mKPC)` instance with `c ≥ 0`, `w ≥ 0`, `0 < Δ`, and nonempty feasible set,
`Opt((mKPC)_SDP) ≤ Opt((mKPC)_LP) ≤ Opt(mKPC)`. -/
def SDPLPRelaxationBoundConjecture : Prop :=
  ∀ (n : ℕ) (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ),
    (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ w i) → 0 < Δ → (∃ x, IsMKPCFeasible w q Δ x) →
      naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ ∧
        mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ

lemma sdpLPRelaxationBoundConjecture_def :
    SDPLPRelaxationBoundConjecture = (∀ (n : ℕ) (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ),
      (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ w i) → 0 < Δ → (∃ x, IsMKPCFeasible w q Δ x) →
        naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ ∧
          mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ) := rfl

@[simp, grind =] lemma sdpLPRelaxationBoundConjecture_iff :
    SDPLPRelaxationBoundConjecture ↔ ∀ (n : ℕ) (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ),
      (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ w i) → 0 < Δ → (∃ x, IsMKPCFeasible w q Δ x) →
        naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ ∧
          mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ := Iff.rfl

/-- Under `HasROADProperty`, `Opt((mKPC)_SDP) ≤ Opt((mKPC)_LP)`. -/
theorem naiveSDPOptVal_le_mkpcLPOptVal_of_hasROADProperty {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    (hroad : HasROADProperty c w q Δ) :
    naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ := by
  obtain ⟨xStar, hxOpt, hxRoad⟩ := hroad
  have hle := csInf_le (bddBelow_naiveSDPFeasibleSet_image c w q Δ) ⟨roadMatrix xStar, hxRoad, rfl⟩
  dsimp only at hle
  rwa [diag_roadMatrix, hxOpt.eq_mkpcLPOptVal] at hle

/-- Under `HasUniversalROADProperty`, `Opt((mKPC)_SDP) ≤ Opt((mKPC)_LP)`. -/
theorem naiveSDPOptVal_le_mkpcLPOptVal_of_hasUniversalROADProperty {c w : Fin n → ℝ} {q : ℝ}
    {Δ : ℕ} (hroad : HasUniversalROADProperty c w q Δ) :
    naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ :=
  naiveSDPOptVal_le_mkpcLPOptVal_of_hasROADProperty hroad.hasROADProperty

/-- Paper's deduction (Section 2.2): any feasible instance with `HasROADProperty` satisfies
both inequalities of Conjecture 1. -/
theorem sdpLPRelaxationBounds_of_hasROADProperty {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    (hroad : HasROADProperty c w q Δ) (hne : ∃ x, IsMKPCFeasible w q Δ x) :
    naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ ∧
      mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ :=
  ⟨naiveSDPOptVal_le_mkpcLPOptVal_of_hasROADProperty hroad, mkpcLPOptVal_le_mkpcOptVal c w q Δ hne⟩

/-- Universal-ROAD form of the two-sided relaxation bound from Conjecture 1. -/
theorem sdpLPRelaxationBounds_of_hasUniversalROADProperty {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    (hroad : HasUniversalROADProperty c w q Δ) (hne : ∃ x, IsMKPCFeasible w q Δ x) :
    naiveSDPOptVal c w q Δ ≤ mkpcLPOptVal c w q Δ ∧
      mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ :=
  sdpLPRelaxationBounds_of_hasROADProperty hroad.hasROADProperty hne

end ROADAndConjecture1

/-! ### Section 2.3: Penalized SDP `(PmKPC)` and Remark 2 (Lagrangian penalization) -/

section PenalizedSDPRelaxation

variable {n : ℕ}

/-- Objective function of the penalized SDP model `(PmKPC)` (Eq. (7)). -/
def penalizedSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  c ⬝ᵥ Matrix.diag X +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k)

lemma penalizedSDPObj_def (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    penalizedSDPObj c Δ lam X = c ⬝ᵥ Matrix.diag X +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
        lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) := rfl

private lemma continuous_penalizedSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) :
    Continuous (penalizedSDPObj c Δ lam) := by
  have heq : penalizedSDPObj c Δ lam = fun X ↦ c ⬝ᵥ Matrix.diag X +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
        lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) :=
    funext (penalizedSDPObj_def c Δ lam)
  rw [heq]
  refine (continuous_dotProduct_diag c).add (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_)
  exact (continuous_const.mul (continuous_id.matrix_elem i j)).sub
    (continuous_finsetSum _ fun k _ ↦ continuous_id.matrix_elem k k)

/-- Feasibility predicate for the penalized SDP `(PmKPC)` (Eq. (7)). -/
def IsPenalizedSDPFeasible (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef

lemma isPenalizedSDPFeasible_def (w : Fin n → ℝ) (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsPenalizedSDPFeasible w q X = (q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef) := rfl

@[simp, grind =] lemma isPenalizedSDPFeasible_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsPenalizedSDPFeasible w q X ↔ q ≤ w ⬝ᵥ Matrix.diag X ∧ (sdpLiftMatrix X).PosSemidef :=
  Iff.rfl

theorem IsPenalizedSDPFeasible.posSemidef {w : Fin n → ℝ} {q : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPFeasible w q X) : X.PosSemidef :=
  posSemidef_of_posSemidef_sdpLiftMatrix hX.2

theorem IsPenalizedSDPFeasible.isSymm {w : Fin n → ℝ} {q : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPFeasible w q X) : X.IsSymm :=
  isSymm_of_posSemidef_sdpLiftMatrix hX.2

theorem IsPenalizedSDPFeasible.isUnitBoxVec_diag {w : Fin n → ℝ} {q : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPFeasible w q X) :
    UnitCommitment.IsUnitBoxVec (Matrix.diag X) :=
  isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix hX.2

theorem IsPenalizedSDPFeasible.abs_apply_le_one {w : Fin n → ℝ} {q : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPFeasible w q X) (i j : Fin n) :
    |X i j| ≤ 1 :=
  abs_apply_le_one_of_posSemidef_sdpLiftMatrix hX.2 i j

theorem IsNaiveSDPFeasible.isPenalizedSDPFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsNaiveSDPFeasible w q Δ X) :
    IsPenalizedSDPFeasible w q X :=
  ⟨hX.1, hX.2.2⟩

/-- Optimality predicate for the penalized SDP `(PmKPC)`. -/
def IsPenalizedSDPOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPenalizedSDPFeasible w q X ∧
    ∀ Y, IsPenalizedSDPFeasible w q Y → penalizedSDPObj c Δ lam X ≤ penalizedSDPObj c Δ lam Y

lemma isPenalizedSDPOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsPenalizedSDPOptimal c w q Δ lam X = (IsPenalizedSDPFeasible w q X ∧
      ∀ Y, IsPenalizedSDPFeasible w q Y →
        penalizedSDPObj c Δ lam X ≤ penalizedSDPObj c Δ lam Y) := rfl

@[simp, grind =] lemma isPenalizedSDPOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsPenalizedSDPOptimal c w q Δ lam X ↔ IsPenalizedSDPFeasible w q X ∧
      ∀ Y, IsPenalizedSDPFeasible w q Y →
        penalizedSDPObj c Δ lam X ≤ penalizedSDPObj c Δ lam Y := Iff.rfl

/-- Feasible set of `(PmKPC)`. -/
def penalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | IsPenalizedSDPFeasible w q X}

@[simp, grind =] lemma mem_penalizedSDPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ penalizedSDPFeasibleSet w q ↔ IsPenalizedSDPFeasible w q X := Iff.rfl

/-- Optimal objective value of `(PmKPC)` via `sInf`. -/
noncomputable def penalizedSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) : ℝ :=
  sInf ((fun X ↦ penalizedSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q)

lemma penalizedSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) :
    penalizedSDPOptVal c w q Δ lam =
      sInf ((fun X ↦ penalizedSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q) := rfl

/-- The `(PmKPC)` feasible set is convex. -/
theorem convex_penalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    Convex ℝ (penalizedSDPFeasibleSet w q) := fun _ hX _ hY _ _ ha hb hab ↦
  ⟨knapsack_smul_add_smul hX.1 hY.1 ha hb hab,
    convex_setOfPred_posSemidef_sdpLiftMatrix hX.2 hY.2 ha hb hab⟩

/-- The `(PmKPC)` feasible set is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_penalizedSDPFeasibleSet (w : Fin n → ℝ) (q : ℝ) :
    IsCompact (penalizedSDPFeasibleSet w q) := by
  have hset : penalizedSDPFeasibleSet w q =
      {X : Matrix (Fin n) (Fin n) ℝ | (sdpLiftMatrix X).PosSemidef} ∩
        {X : Matrix (Fin n) (Fin n) ℝ | q ≤ w ⬝ᵥ Matrix.diag X} := by
    ext X; simp [mem_penalizedSDPFeasibleSet_iff, isPenalizedSDPFeasible_iff, and_comm]
  rw [hset]
  exact isCompact_setOfPred_posSemidef_sdpLiftMatrix.inter_right (isClosed_knapsackDiag w q)

/-- Objective values of `(PmKPC)` on `penalizedSDPFeasibleSet` are bounded below. -/
theorem bddBelow_penalizedSDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) :
    BddBelow ((fun X ↦ penalizedSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q) :=
  ((isCompact_penalizedSDPFeasibleSet w q).image (continuous_penalizedSDPObj c Δ lam)).bddBelow

/-- Every nonempty `(PmKPC)` instance attains an optimal matrix solution. -/
theorem exists_isPenalizedSDPOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ)
    (hne : ∃ X₀, IsPenalizedSDPFeasible w q X₀) :
    ∃ X, IsPenalizedSDPOptimal c w q Δ lam X := by
  obtain ⟨XStar, hXStar, hmin⟩ := (isCompact_penalizedSDPFeasibleSet w q).exists_isMinOn hne
    (continuous_penalizedSDPObj c Δ lam).continuousOn
  exact ⟨XStar, hXStar, fun Y hY ↦ hmin hY⟩

/-- An optimal `(PmKPC)` solution achieves `penalizedSDPOptVal`. -/
theorem IsPenalizedSDPOptimal.eq_penalizedSDPOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {lam : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsPenalizedSDPOptimal c w q Δ lam X) :
    penalizedSDPObj c Δ lam X = penalizedSDPOptVal c w q Δ lam :=
  le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ fun _ ⟨Y, hY, hy⟩ ↦ hy ▸ hX.2 Y hY)
    (csInf_le (bddBelow_penalizedSDPFeasibleSet_image c w q Δ lam) ⟨X, hX.1, rfl⟩)

/-- Reward property (Section 2.3): for `0 ≤ lam`, `IsMatrixQuadCompact Δ X` implies
`penalizedSDPObj c Δ lam X ≤ c ⬝ᵥ Matrix.diag X`. -/
theorem penalizedSDPObj_le_dotProduct_diag_of_isMatrixQuadCompact (c : Fin n → ℝ) {Δ : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix (Fin n) (Fin n) ℝ}
    (hcomp : IsMatrixQuadCompact Δ X) :
    penalizedSDPObj c Δ lam X ≤ c ⬝ᵥ Matrix.diag X := by
  rw [penalizedSDPObj_def]
  have hpen : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos
      hlam (sub_nonpos.mpr (hcomp i j (Finset.mem_filter.mp hj).2))
  linarith

/-- Reward property specialized to `(mKPC)_SDP`-feasible matrices. -/
theorem penalizedSDPObj_le_dotProduct_diag_of_isNaiveSDPFeasible (c : Fin n → ℝ) {w : Fin n → ℝ}
    {q : ℝ} {Δ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsNaiveSDPFeasible w q Δ X) :
    penalizedSDPObj c Δ lam X ≤ c ⬝ᵥ Matrix.diag X :=
  penalizedSDPObj_le_dotProduct_diag_of_isMatrixQuadCompact c hlam hX.2.1

/-- For `0 ≤ lam` and feasible `(mKPC)_SDP`, `Opt(PmKPC) ≤ Opt((mKPC)_SDP)`. -/
theorem penalizedSDPOptVal_le_naiveSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hne : ∃ X₀, IsNaiveSDPFeasible w q Δ X₀) :
    penalizedSDPOptVal c w q Δ lam ≤ naiveSDPOptVal c w q Δ := by
  obtain ⟨XStar, hXStar⟩ := exists_isNaiveSDPOptimal_of_feasible c w q Δ hne
  have hle1 := csInf_le (bddBelow_penalizedSDPFeasibleSet_image c w q Δ lam)
    ⟨XStar, hXStar.1.isPenalizedSDPFeasible, rfl⟩
  dsimp only at hle1
  have hle2 := penalizedSDPObj_le_dotProduct_diag_of_isNaiveSDPFeasible c hlam hXStar.1
  rw [← hXStar.eq_naiveSDPOptVal]
  exact hle1.trans hle2

/-- For `0 ≤ lam` and feasible `(mKPC)`, `Opt(PmKPC) ≤ Opt(mKPC)`. -/
theorem penalizedSDPOptVal_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    penalizedSDPOptVal c w q Δ lam ≤ mkpcOptVal c w q Δ :=
  let ⟨x₀, hx₀⟩ := hne
  (penalizedSDPOptVal_le_naiveSDPOptVal c w q Δ hlam
    ⟨_, isNaiveSDPFeasible_vecMulVec_of_isMKPCFeasible hx₀⟩).trans
    (naiveSDPOptVal_le_mkpcOptVal c w q Δ ⟨x₀, hx₀⟩)

/-- Standard Lagrangian penalization objective $\varphi_\lambda(X)$ from Remark 2. -/
def lagrangianSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  c ⬝ᵥ Matrix.diag X +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * max 0 ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k)

lemma lagrangianSDPObj_def (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    lagrangianSDPObj c Δ lam X = c ⬝ᵥ Matrix.diag X +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
        lam * max 0 ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) := rfl

/-- Optimal objective value of the Lagrangian-penalized SDP from Remark 2 via `sInf`. -/
noncomputable def lagrangianSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) : ℝ :=
  sInf ((fun X ↦ lagrangianSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q)

lemma lagrangianSDPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) :
    lagrangianSDPOptVal c w q Δ lam =
      sInf ((fun X ↦ lagrangianSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q) := rfl

private lemma continuous_lagrangianSDPObj (c : Fin n → ℝ) (Δ : ℕ) (lam : ℝ) :
    Continuous (lagrangianSDPObj c Δ lam) := by
  have heq : lagrangianSDPObj c Δ lam = fun X ↦ c ⬝ᵥ Matrix.diag X +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
        lam * max 0 ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) :=
    funext (lagrangianSDPObj_def c Δ lam)
  rw [heq]
  refine (continuous_dotProduct_diag c).add (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_const.max ?_))
  exact (continuous_const.mul (continuous_id.matrix_elem i j)).sub
    (continuous_finsetSum _ fun k _ ↦ continuous_id.matrix_elem k k)

/-- Objective values of the Lagrangian-penalized SDP are bounded below. -/
theorem bddBelow_lagrangianSDPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (lam : ℝ) :
    BddBelow ((fun X ↦ lagrangianSDPObj c Δ lam X) '' penalizedSDPFeasibleSet w q) :=
  ((isCompact_penalizedSDPFeasibleSet w q).image (continuous_lagrangianSDPObj c Δ lam)).bddBelow

/-- Remark 2 comparison: for `0 ≤ lam`, `penalizedSDPObj ≤ lagrangianSDPObj`. -/
theorem penalizedSDPObj_le_lagrangianSDPObj (c : Fin n → ℝ) (Δ : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    penalizedSDPObj c Δ lam X ≤ lagrangianSDPObj c Δ lam X := by
  rw [penalizedSDPObj_def, lagrangianSDPObj_def]
  exact add_le_add (le_refl _) (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (le_max_right _ _) hlam)

/-- Remark 2 comparison: for `0 ≤ lam`, `c ⬝ᵥ Matrix.diag X ≤ lagrangianSDPObj c Δ lam X`. -/
theorem dotProduct_diag_le_lagrangianSDPObj (c : Fin n → ℝ) (Δ : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    c ⬝ᵥ Matrix.diag X ≤ lagrangianSDPObj c Δ lam X := by
  rw [lagrangianSDPObj_def]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * max 0 ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg hlam (le_max_left _ _)
  linarith

/-- For `0 ≤ lam` and feasible `(PmKPC)`, `Opt(PmKPC)` is at most the Lagrangian optimum. -/
theorem penalizedSDPOptVal_le_lagrangianSDPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hne : ∃ X₀, IsPenalizedSDPFeasible w q X₀) :
    penalizedSDPOptVal c w q Δ lam ≤ lagrangianSDPOptVal c w q Δ lam := by
  obtain ⟨X₀, hX₀⟩ := hne
  refine le_csInf ⟨_, X₀, hX₀, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  have hle := csInf_le (bddBelow_penalizedSDPFeasibleSet_image c w q Δ lam) ⟨X, hX, rfl⟩
  exact hle.trans (penalizedSDPObj_le_lagrangianSDPObj c Δ hlam X)

/-- Remark 2: on `IsMatrixQuadCompact Δ X`, `lagrangianSDPObj c Δ lam X = c ⬝ᵥ Matrix.diag X`. -/
theorem lagrangianSDPObj_eq_dotProduct_diag_of_isMatrixQuadCompact (c : Fin n → ℝ) {Δ : ℕ}
    (lam : ℝ) {X : Matrix (Fin n) (Fin n) ℝ} (hcomp : IsMatrixQuadCompact Δ X) :
    lagrangianSDPObj c Δ lam X = c ⬝ᵥ Matrix.diag X := by
  rw [lagrangianSDPObj_def]
  have hpen : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + Δ < j.1),
      lam * max 0 ((compactnessCoeff Δ i j : ℝ) * X i j - ∑ k ∈ Finset.Ioo i j, X k k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [max_eq_left (sub_nonpos.mpr (hcomp i j (Finset.mem_filter.mp hj).2)), mul_zero]
  rw [hpen, add_zero]

/-- Remark 2: every `x ∈ [0, 1]^n` with `q ≤ w ⬝ᵥ x` gives `IsPenalizedSDPFeasible` at
`roadMatrix x`. -/
theorem isPenalizedSDPFeasible_roadMatrix_of_isUnitBoxVec {w : Fin n → ℝ} {q : ℝ}
    {x : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec x) (hq : q ≤ w ⬝ᵥ x) :
    IsPenalizedSDPFeasible w q (roadMatrix x) :=
  ⟨by rw [diag_roadMatrix]; exact hq, posSemidef_sdpLiftMatrix_roadMatrix hx⟩

/-- Remark 2: if `x` is `(mKPC)_LP`-optimal and `roadMatrix x` is `(mKPC)_SDP`-feasible, then
`roadMatrix x` is feasible for the Lagrangian-penalized SDP with `φ_λ(roadMatrix x) = Opt_LP`. -/
theorem isPenalizedSDPFeasible_and_lagrangianSDPObj_roadMatrix_of_isNaiveSDPFeasible
    {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} (lam : ℝ) {x : Fin n → ℝ}
    (hxOpt : IsMKPCLPRelaxOptimal c w q Δ x) (hxRoad : IsNaiveSDPFeasible w q Δ (roadMatrix x)) :
    IsPenalizedSDPFeasible w q (roadMatrix x) ∧
      lagrangianSDPObj c Δ lam (roadMatrix x) = c ⬝ᵥ x ∧ c ⬝ᵥ x = mkpcLPOptVal c w q Δ :=
  ⟨hxRoad.isPenalizedSDPFeasible,
    by rw [lagrangianSDPObj_eq_dotProduct_diag_of_isMatrixQuadCompact c lam hxRoad.2.1,
      diag_roadMatrix],
    hxOpt.eq_mkpcLPOptVal⟩

/-- Remark 2: under `HasROADProperty`, an `(mKPC)_LP`-optimal `x*` gives a Lagrangian-feasible
`roadMatrix x*` with `φ_λ(roadMatrix x*) = c ⬝ᵥ x* = mkpcLPOptVal`. -/
theorem exists_roadMatrix_lagrangianSDPObj_eq_mkpcLPOptVal_of_hasROADProperty
    {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} (lam : ℝ) (hroad : HasROADProperty c w q Δ) :
    ∃ x : Fin n → ℝ, IsMKPCLPRelaxOptimal c w q Δ x ∧
      IsPenalizedSDPFeasible w q (roadMatrix x) ∧
      lagrangianSDPObj c Δ lam (roadMatrix x) = c ⬝ᵥ x ∧ c ⬝ᵥ x = mkpcLPOptVal c w q Δ :=
  let ⟨xStar, hxOpt, hxRoad⟩ := hroad
  ⟨xStar, hxOpt,
    isPenalizedSDPFeasible_and_lagrangianSDPObj_roadMatrix_of_isNaiveSDPFeasible lam hxOpt hxRoad⟩

/-- Remark 2 corollary: under `HasROADProperty`, `lagrangianSDPOptVal ≤ mkpcLPOptVal`. -/
theorem lagrangianSDPOptVal_le_mkpcLPOptVal_of_hasROADProperty
    {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} (lam : ℝ) (hroad : HasROADProperty c w q Δ) :
    lagrangianSDPOptVal c w q Δ lam ≤ mkpcLPOptVal c w q Δ := by
  obtain ⟨xStar, _, hfeas, hobj, hval⟩ :=
    exists_roadMatrix_lagrangianSDPObj_eq_mkpcLPOptVal_of_hasROADProperty lam hroad
  have hle := csInf_le (bddBelow_lagrangianSDPFeasibleSet_image c w q Δ lam)
    ⟨roadMatrix xStar, hfeas, rfl⟩
  dsimp only at hle
  rw [← lagrangianSDPOptVal_def] at hle
  linarith

end PenalizedSDPRelaxation

end Papers.arxiv_2504_17543
