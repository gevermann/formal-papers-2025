module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Communication Topology, Trackability, and Ensemble Interaction Matrices

This module formalizes the graph-theoretic and matrix-analytic foundations of multi-agent
spacecraft servicing from Sections 2.1, 3.3, 4.3, and 5 of `arXiv:2501.04160v1`:

- Combinatorial Laplacian action `(G.lapMatrix ℝ *ᵥ x) i = ∑ j ∈ G.neighborFinset i, (x i - x j)`
  and Dirichlet energy identity.
- Block-diagonal `3 × 3` operator `blockDiag3` and ensemble interaction matrix
  `interactionMatrix` ($\mathcal{H} = (L \otimes I_3) + \mathcal{C}$).
- Collective observability matrix `collectiveObservabilityMatrix`
  ($\sum_{i=1}^N b_i C_i^\top C_i$) and target trackability predicate
  `IsTrackable` ($\mathrm{rank}(\sum_{i=1}^N b_i C_i^\top C_i) = 3$).
- Positive definiteness and Rayleigh quotient bounds for $\mathcal{H}$ under connectivity and
  trackability (`interactionMatrix_quadratic_pos`, `interactionMatrix_posDef`,
  `minEigInteraction_pos`, `interactionMatrix_rayleigh_sandwich`,
  `norm_interactionMatrix_toEuclideanLin_le`), together with necessity counterexamples when
  connectivity or trackability fails.
- Parameter interaction matrix `paramInteractionMatrix`
  ($\mathcal{J} = (\mathcal{L}_G + I_N) \otimes I_p$), its positive definiteness,
  $\lambda_{\min}(\mathcal{J}) \ge 1$, and Rayleigh quotient bounds.

## Main declarations

- `lapMatrix_mulVec_apply`, `lapMatrix_quadratic_eq`
- `blockDiag3`, `blockDiag3_apply`, `blockDiag3_mulVec_apply`, `dotProduct_blockDiag3_mulVec`
- `interactionMatrix`, `isSymm_interactionMatrix`, `isHermitian_interactionMatrix`,
  `interactionMatrix_mulVec_apply`, `dotProduct_interactionMatrix_mulVec`,
  `posSemidef_interactionMatrix`
- `collectiveObservabilityMatrix`, `IsTrackable`, `isTrackable_def`,
  `interactionMatrix_quadratic_pos`, `interactionMatrix_posDef`
- `minEigInteraction`, `maxEigInteraction`, `minEigInteraction_pos`,
  `minEigInteraction_le_maxEigInteraction`, `interactionMatrix_rayleigh_sandwich`,
  `norm_interactionMatrix_toEuclideanLin_le`
- `paramInteractionMatrix`, `isSymm_paramInteractionMatrix`, `isHermitian_paramInteractionMatrix`,
  `posSemidef_paramInteractionMatrix`, `posDef_paramInteractionMatrix`,
  `minEigParamInteraction`, `maxEigParamInteraction`, `one_le_minEigParamInteraction`,
  `minEigParamInteraction_pos`, `minEigParamInteraction_le_maxEigParamInteraction`,
  `paramInteractionMatrix_rayleigh_sandwich`
- `not_posDef_interactionMatrix_of_disconnected`, `not_posDef_interactionMatrix_of_untrackable`

## Source correspondence

- Section 2.1 (`\label{subsec:Communication-Topology}`): `lapMatrix_mulVec_apply`,
  `lapMatrix_quadratic_eq`.
- Section 4.3 (`\label{eq:Augmented Interaction Matrix}`): `blockDiag3`, `interactionMatrix`,
  `isSymm_interactionMatrix`, `posSemidef_interactionMatrix`.
- Section 4.3 (`Definition 1`, Trackability): `collectiveObservabilityMatrix`, `IsTrackable`,
  `isTrackable_def`.
- Section 5 (`\label{eq:weightinteractionmatrix}`): `paramInteractionMatrix`,
  `posDef_paramInteractionMatrix`, `one_le_minEigParamInteraction`,
  `paramInteractionMatrix_rayleigh_sandwich`.
- Section 5 (`Lemma 1`, `\label{lem:trackability}`): `interactionMatrix_quadratic_pos`,
  `interactionMatrix_posDef`, `minEigInteraction_pos`, `interactionMatrix_rayleigh_sandwich`.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix InnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Combinatorial Graph Laplacian Identities -/

section LaplacianIdentities

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Coordinate formula for the graph Laplacian action `(L *ᵥ x) i = ∑ j ∈ N_i, (x i - x j)`. -/
theorem lapMatrix_mulVec_apply (x : Fin N → ℝ) (i : Fin N) :
    (G.lapMatrix ℝ *ᵥ x) i = ∑ j ∈ G.neighborFinset i, (x i - x j) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix_mulVec_apply,
    SimpleGraph.adjMatrix_mulVec_apply, ← G.card_neighborFinset_eq_degree, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]

private lemma sum_neighborFinset_comm (f : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, f i j =
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, f j i := by
  have h1 : ∀ i : Fin N, ∑ j ∈ G.neighborFinset i, f i j =
      ∑ j : Fin N, if G.Adj i j then f i j else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  have h2 : ∀ i : Fin N, ∑ j ∈ G.neighborFinset i, f j i =
      ∑ j : Fin N, if G.Adj i j then f j i else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : G.Adj i j
  · simp [hij, (G.adj_comm i j).mp hij]
  · have hji : ¬ G.Adj j i := fun h ↦ hij ((G.adj_comm i j).mpr h)
    simp [hij, hji]

/-- Dirichlet energy identity for the combinatorial graph Laplacian:
`x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (1 / 2) * ∑ i, ∑ j ∈ N_i, (x i - x j) ^ 2`. -/
theorem lapMatrix_quadratic_eq (x : Fin N → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (x i - x j) ^ 2 := by
  have hL : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, x i * (x i - x j) := by
    simp only [dotProduct, lapMatrix_mulVec_apply, Finset.mul_sum]
  have hR : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, x j * (x j - x i) := by
    rw [hL]
    exact sum_neighborFinset_comm G fun i j ↦ x i * (x i - x j)
  have hsum : 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (x i - x j) ^ 2 := by
    calc 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
        = (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) + (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := two_mul _
      _ = (∑ i : Fin N, ∑ j ∈ G.neighborFinset i, x i * (x i - x j)) +
            (∑ i : Fin N, ∑ j ∈ G.neighborFinset i, x j * (x j - x i)) :=
          congrArg₂ (· + ·) hL hR
      _ = ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (x i * (x i - x j) + x j * (x j - x i)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (x i - x j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

end LaplacianIdentities

/-! ### 2. Block-Diagonal `3 × 3` Matrices and Interaction Matrix `H` -/

section InteractionMatrix

/-- Block-diagonal matrix on `Fin N × Fin 3` formed from `N` matrices of size `3 × 3`. -/
def blockDiag3 {N : ℕ} (B : Fin N → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦ if i = j then B i a b else 0

lemma blockDiag3_def {N : ℕ} (B : Fin N → Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiag3 B = Matrix.of fun (i, a) (j, b) ↦ if i = j then B i a b else 0 := rfl

@[simp, grind =]
theorem blockDiag3_apply {N : ℕ} (B : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin N)
    (a b : Fin 3) :
    blockDiag3 B (i, a) (j, b) = if i = j then B i a b else 0 := rfl

@[simp, grind =]
theorem blockDiag3_mulVec_apply {N : ℕ} (B : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    (blockDiag3 B *ᵥ x) (i, a) = (B i *ᵥ fun b ↦ x (i, b)) a := by
  simp only [Matrix.mulVec, dotProduct, blockDiag3_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem dotProduct_blockDiag3_mulVec {N : ℕ} (B : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N × Fin 3 → ℝ) :
    x ⬝ᵥ (blockDiag3 B *ᵥ x) =
      ∑ i : Fin N, (fun a ↦ x (i, a)) ⬝ᵥ (B i *ᵥ fun a ↦ x (i, a)) := by
  simp only [dotProduct, Fintype.sum_prod_type, blockDiag3_mulVec_apply]

/-- Augmented ensemble interaction matrix `H = (L ⊗ I_3) + blkdiag(b_1 C_1ᵀ C_1, ..., b_N C_Nᵀ C_N)`
on `Fin N × Fin 3` (`eq:Augmented Interaction Matrix`). -/
def interactionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
    blockDiag3 fun i ↦ b i • ((C i)ᵀ * C i)

lemma interactionMatrix_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    interactionMatrix G b C =
      (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
        blockDiag3 fun i ↦ b i • ((C i)ᵀ * C i) := rfl

/-- The augmented interaction matrix `H` is real symmetric. -/
theorem isSymm_interactionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    (interactionMatrix G b C).IsSymm := by
  rw [interactionMatrix_def]
  refine Matrix.IsSymm.add ((G.isSymm_lapMatrix ℝ).kronecker Matrix.isSymm_one) ?_
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.transpose_apply, blockDiag3_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.mul_apply, mul_comm]
  · simp [hij, Ne.symm hij]

/-- The augmented interaction matrix `H` is Hermitian. -/
theorem isHermitian_interactionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    (interactionMatrix G b C).IsHermitian :=
  isSymm_interactionMatrix G b C

/-- Coordinatewise action of `H = (L ⊗ I_3) + C` on an ensemble vector `x : Fin N × Fin 3 → ℝ`. -/
@[simp, grind =]
theorem interactionMatrix_mulVec_apply {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (x : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    (interactionMatrix G b C *ᵥ x) (i, a) =
      (∑ j ∈ G.neighborFinset i, (x (i, a) - x (j, a))) +
        b i * (((C i)ᵀ * C i) *ᵥ fun c ↦ x (i, c)) a := by
  rw [interactionMatrix_def, Matrix.add_mulVec, Pi.add_apply, blockDiag3_mulVec_apply]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hswap :
        (∑ x_1 : Fin N, ∑ x_2 : Fin 3,
          G.lapMatrix ℝ i x_1 * (if a = x_2 then (1 : ℝ) else 0) * x (x_1, x_2)) =
          (G.lapMatrix ℝ *ᵥ fun k ↦ x (k, a)) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [hca.symm]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    rw [hswap, lapMatrix_mulVec_apply]
  · simp [Matrix.smul_mulVec]

/-- Explicit quadratic form of the augmented interaction matrix `H`:
`x ⬝ᵥ (H *ᵥ x) = (1 / 2) ∑_i ∑_{j ∈ N_i} ‖x_i - x_j‖^2 + ∑_i b_i ‖C_i x_i‖^2`. -/
theorem dotProduct_interactionMatrix_mulVec {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (x : Fin N × Fin 3 → ℝ) :
    x ⬝ᵥ (interactionMatrix G b C *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3, (x (i, a) - x (j, a)) ^ 2 +
        ∑ i : Fin N, b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ x (i, a)) r ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, interactionMatrix_mulVec_apply, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · have hcoord :
        (∑ i : Fin N, ∑ a : Fin 3, x (i, a) * ∑ j ∈ G.neighborFinset i, (x (i, a) - x (j, a))) =
          ∑ a : Fin 3, (fun i ↦ x (i, a)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ x (i, a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [dotProduct, lapMatrix_mulVec_apply]
    rw [hcoord]
    simp_rw [lapMatrix_quadratic_eq]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set v : Fin 3 → ℝ := fun a ↦ x (i, a)
    have hgram : ∑ a : Fin 3, v a * (((C i)ᵀ * C i) *ᵥ v) a =
        ∑ r : Fin (m i), (C i *ᵥ v) r ^ 2 := by
      calc ∑ a : Fin 3, v a * (((C i)ᵀ * C i) *ᵥ v) a
          = v ⬝ᵥ (((C i)ᵀ * C i) *ᵥ v) := rfl
        _ = (C i *ᵥ v) ⬝ᵥ (C i *ᵥ v) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ r : Fin (m i), (C i *ᵥ v) r ^ 2 := by
            simp [dotProduct, sq]
    have hmul : ∑ a : Fin 3, x (i, a) * (b i * (((C i)ᵀ * C i) *ᵥ v) a) =
        b i * ∑ a : Fin 3, v a * (((C i)ᵀ * C i) *ᵥ v) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hmul, hgram]

/-- Whenever `0 ≤ b i` for all agents `i` (in particular for `b i ∈ {0, 1}`), `H` is positive
semidefinite. -/
theorem posSemidef_interactionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    (interactionMatrix G b C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_interactionMatrix G b C)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_interactionMatrix_mulVec]
  refine add_nonneg (mul_nonneg (by norm_num) ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i)
      (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)

end InteractionMatrix

/-! ### 3. Trackability Condition and Positive Definiteness of `H` -/

section Trackability

/-- Collective target observability matrix `∑_{i ∈ V} b_i C_iᵀ C_i ∈ ℝ^{3 × 3}`. -/
def collectiveObservabilityMatrix {N : ℕ} (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin N, b i • ((C i)ᵀ * C i)

lemma collectiveObservabilityMatrix_def {N : ℕ} (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    collectiveObservabilityMatrix b C = ∑ i : Fin N, b i • ((C i)ᵀ * C i) := rfl

/-- Trackability condition (`Definition 1`): the target agent is trackable when
`rank(∑_{i ∈ V} b_i C_iᵀ C_i) = 3`. -/
def IsTrackable {N : ℕ} (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) : Prop :=
  (collectiveObservabilityMatrix b C).rank = 3

theorem isTrackable_def {N : ℕ} (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    IsTrackable b C ↔ (collectiveObservabilityMatrix b C).rank = 3 := Iff.rfl

private lemma isSymm_collectiveObservabilityMatrix {N : ℕ} (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    (collectiveObservabilityMatrix b C).IsSymm := by
  rw [Matrix.IsSymm, collectiveObservabilityMatrix_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posSemidef_collectiveObservabilityMatrix {N : ℕ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 ≤ b i) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    (collectiveObservabilityMatrix b C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_collectiveObservabilityMatrix b C) fun v ↦ ?_
  rw [star_trivial]
  calc 0 ≤ ∑ i : Fin N, b i * ∑ r : Fin (m i), (C i *ᵥ v) r ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = v ⬝ᵥ (collectiveObservabilityMatrix b C *ᵥ v) := by
        simp only [collectiveObservabilityMatrix_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
          dotProduct_sum, dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]

private lemma eq_zero_of_posSemidef_dotProduct_mulVec_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hfull : M.rank = n)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) : v = 0 := by
  have hMv : M *ᵥ v = 0 := hM.dotProduct_mulVec_zero_iff.mp (by simpa using hv)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
      (by simp)]
    have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = n := by
      simpa [Matrix.rank] using hfull
    exact Submodule.eq_top_of_finrank_eq (by simpa using hrange)
  exact hinj (by simpa using hMv)

/-- **Trackability Lemma (`Lemma 1`, `\label{lem:trackability}`)**: if `G` is connected,
`0 ≤ b i` for all `i`, and the target is trackable (`rank(∑_i b_i C_iᵀ C_i) = 3`), then
`z ⬝ᵥ (H *ᵥ z) > 0` for every nonzero ensemble vector `z : Fin N × Fin 3 → ℝ`. -/
theorem interactionMatrix_quadratic_pos {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) (htrack : IsTrackable b C)
    {z : Fin N × Fin 3 → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ (interactionMatrix G b C *ᵥ z) := by
  have hpsd := (posSemidef_interactionMatrix G hb C).dotProduct_mulVec_nonneg z
  rw [star_trivial] at hpsd
  refine lt_of_le_of_ne hpsd (fun heq ↦ hz ?_)
  have hquad := dotProduct_interactionMatrix_mulVec G b C z
  rw [← heq] at hquad
  have hterm1 :
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3, (z (i, a) - z (j, a)) ^ 2 =
        0 := by
    have h1 : 0 ≤ (1 / 2 : ℝ) *
        ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3, (z (i, a) - z (j, a)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin N, b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ z (i, a)) r ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hterm2 : ∑ i : Fin N, b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ z (i, a)) r ^ 2 = 0 := by
    linarith
  have hadj_eq : ∀ {i j : Fin N}, G.Adj i j → ∀ a : Fin 3, z (i, a) = z (j, a) := by
    intro i j hij a
    have hsum0 :
        ∑ i' : Fin N, ∑ j' ∈ G.neighborFinset i', ∑ a' : Fin 3, (z (i', a') - z (j', a')) ^ 2 =
          0 := by
      linarith
    have hi0 : (∑ j' ∈ G.neighborFinset i, ∑ a' : Fin 3, (z (i, a') - z (j', a')) ^ 2) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp hsum0 i (Finset.mem_univ i)
    have hj0 : (∑ a' : Fin 3, (z (i, a') - z (j, a')) ^ 2) = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _) |>.mp hi0 j ((G.mem_neighborFinset i j).mpr hij)
    have ha0 : (z (i, a) - z (j, a)) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hj0 a (Finset.mem_univ a)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)
  have hwalk_eq : ∀ {i j : Fin N}, G.Walk i j → ∀ a : Fin 3, z (i, a) = z (j, a) := by
    intro i j w a
    induction w with
    | nil => rfl
    | cons hij _ ih => exact (hadj_eq hij a).trans ih
  have hconst : ∀ i : Fin N, ∀ a : Fin 3, z (i, a) = z (0, a) := fun i a ↦ by
    obtain ⟨w⟩ := hG.preconnected i 0
    exact hwalk_eq w a
  set v : Fin 3 → ℝ := fun a ↦ z (0, a)
  have hv_obs : v ⬝ᵥ (collectiveObservabilityMatrix b C *ᵥ v) = 0 := by
    have hsub : ∀ i : Fin N, (fun a ↦ z (i, a)) = v := fun i ↦ funext fun a ↦ hconst i a
    simp_rw [hsub] at hterm2
    calc v ⬝ᵥ (collectiveObservabilityMatrix b C *ᵥ v)
        = ∑ i : Fin N, b i * (v ⬝ᵥ (((C i)ᵀ * C i) *ᵥ v)) := by
            simp [collectiveObservabilityMatrix_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
              dotProduct_sum, dotProduct_smul, smul_eq_mul]
      _ = ∑ i : Fin N, b i * ∑ r : Fin (m i), (C i *ᵥ v) r ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            simp [dotProduct, sq]
      _ = 0 := hterm2
  have hv0 : v = 0 := eq_zero_of_posSemidef_dotProduct_mulVec_eq_zero
    (posSemidef_collectiveObservabilityMatrix hb C) htrack hv_obs
  ext ⟨i, a⟩
  rw [hconst i a]
  exact congrFun hv0 a

/-- Under connectivity and trackability, the augmented interaction matrix `H` is positive
definite. -/
theorem interactionMatrix_posDef {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) (htrack : IsTrackable b C) :
    (interactionMatrix G b C).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_interactionMatrix G b C)
    fun z hz ↦ ?_
  rw [star_trivial]
  exact interactionMatrix_quadratic_pos G hG hb C htrack hz

/-- Smallest eigenvalue `λ_min(H)` of the augmented interaction matrix `H`. -/
noncomputable def minEigInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) : ℝ :=
  (isHermitian_interactionMatrix G b C).eigenvalues₀
    ⟨Fintype.card (Fin N × Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Largest eigenvalue `λ_max(H)` of the augmented interaction matrix `H`. -/
noncomputable def maxEigInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) : ℝ :=
  (isHermitian_interactionMatrix G b C).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Under connectivity and trackability, `λ_min(H) > 0`. -/
theorem minEigInteraction_pos {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) (htrack : IsTrackable b C) :
    0 < minEigInteraction G b C := by
  have hpd := interactionMatrix_posDef G hG hb C htrack
  let idx : Fin (Fintype.card (Fin N × Fin 3)) :=
    ⟨Fintype.card (Fin N × Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : minEigInteraction G b C =
      (isHermitian_interactionMatrix G b C).eigenvalues
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N × Fin 3))) idx) :=
    (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq
      (isHermitian_interactionMatrix G b C) idx).symm
  rw [heig]
  exact hpd.eigenvalues_pos _

/-- Ordering `λ_min(H) ≤ λ_max(H)`. -/
theorem minEigInteraction_le_maxEigInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) :
    minEigInteraction G b C ≤ maxEigInteraction G b C :=
  (isHermitian_interactionMatrix G b C).eigenvalues₀_antitone (Fin.zero_le _)

/-- Two-sided Rayleigh quotient sandwich for `H`:
`λ_min(H) * ‖x‖^2 ≤ ⟪x, H x⟫_ℝ ≤ λ_max(H) * ‖x‖^2`. -/
theorem interactionMatrix_rayleigh_sandwich {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ}
    (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin N × Fin 3)) :
    minEigInteraction G b C * ‖x‖ ^ 2 ≤
        ⟪x, (interactionMatrix G b C).toEuclideanLin x⟫_ℝ ∧
      ⟪x, (interactionMatrix G b C).toEuclideanLin x⟫_ℝ ≤
        maxEigInteraction G b C * ‖x‖ ^ 2 :=
  (isHermitian_interactionMatrix G b C).rayleigh_sandwich_toEuclideanLin x

/-- Euclidean operator-norm bound `‖H x‖ ≤ λ_max(H) * ‖x‖` when `0 ≤ b i`. -/
theorem norm_interactionMatrix_toEuclideanLin_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin 3)) :
    ‖(interactionMatrix G b C).toEuclideanLin x‖ ≤ maxEigInteraction G b C * ‖x‖ :=
  (posSemidef_interactionMatrix G hb C).norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x

end Trackability

/-! ### 4. Parameter Interaction Matrix `J = (L_G + I_N) ⊗ I_p` -/

section ParamInteractionMatrix

/-- Parameter interaction matrix `J = (L_G + I_N) ⊗ I_p ∈ ℝ^{pN × pN}`
(`\label{eq:weightinteractionmatrix}`). -/
def paramInteractionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  (G.lapMatrix ℝ + (1 : Matrix (Fin N) (Fin N) ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma paramInteractionMatrix_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ) :
    paramInteractionMatrix G p =
      (G.lapMatrix ℝ + (1 : Matrix (Fin N) (Fin N) ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Symmetry of `J = (L_G + I_N) ⊗ I_p`. -/
theorem isSymm_paramInteractionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) : (paramInteractionMatrix G p).IsSymm :=
  ((G.isSymm_lapMatrix ℝ).add Matrix.isSymm_one).kronecker Matrix.isSymm_one

/-- Hermitian property of `J = (L_G + I_N) ⊗ I_p`. -/
theorem isHermitian_paramInteractionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) : (paramInteractionMatrix G p).IsHermitian :=
  isSymm_paramInteractionMatrix G p

/-- Quadratic form identity for `J = (L_G + I_N) ⊗ I_p`:
`x ⬝ᵥ (J *ᵥ x) = x ⬝ᵥ ((L_G ⊗ I_p) *ᵥ x) + x ⬝ᵥ x`. -/
theorem dotProduct_paramInteractionMatrix_mulVec {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) (x : Fin N × Fin p → ℝ) :
    x ⬝ᵥ (paramInteractionMatrix G p *ᵥ x) =
      x ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) + x ⬝ᵥ x := by
  rw [paramInteractionMatrix_def, Matrix.add_kronecker, Matrix.one_kronecker_one,
    Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]

private lemma dotProduct_kronLap_mulVec_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) (x : Fin N × Fin p → ℝ) :
    0 ≤ x ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) := by
  have hsplit :
      x ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) =
        ∑ c : Fin p, (fun i ↦ x (i, c)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ x (i, c)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [hc'.symm]
    · intro hc
      exact False.elim (hc (Finset.mem_univ c))
  rw [hsplit]
  exact Finset.sum_nonneg fun c _ ↦ by
    simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (fun i ↦ x (i, c))

/-- Positive semidefiniteness of `J = (L_G + I_N) ⊗ I_p`. -/
theorem posSemidef_paramInteractionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) : (paramInteractionMatrix G p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_paramInteractionMatrix G p)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_paramInteractionMatrix_mulVec]
  exact add_nonneg (dotProduct_kronLap_mulVec_nonneg G p x)
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))

/-- Positive definiteness of `J = (L_G + I_N) ⊗ I_p` for every finite graph `G` and `p ≥ 1`. -/
theorem posDef_paramInteractionMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) : (paramInteractionMatrix G p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_paramInteractionMatrix G p)
    fun x hx ↦ ?_
  rw [star_trivial, dotProduct_paramInteractionMatrix_mulVec]
  have h1 := dotProduct_kronLap_mulVec_nonneg G p x
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h2 : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  linarith

/-- Smallest eigenvalue `λ_min(J)` of `J = (L_G + I_N) ⊗ I_p`. -/
noncomputable def minEigParamInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) [NeZero p] : ℝ :=
  (isHermitian_paramInteractionMatrix G p).eigenvalues₀
    ⟨Fintype.card (Fin N × Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Largest eigenvalue `λ_max(J)` of `J = (L_G + I_N) ⊗ I_p`. -/
noncomputable def maxEigParamInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) [NeZero p] : ℝ :=
  (isHermitian_paramInteractionMatrix G p).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Lower eigenvalue bound `1 ≤ λ_min(J)` for `J = (L_G + I_N) ⊗ I_p`. -/
theorem one_le_minEigParamInteraction {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) [NeZero p] :
    1 ≤ minEigParamInteraction G p := by
  let hH := isHermitian_paramInteractionMatrix G p
  let idx : Fin (Fintype.card (Fin N × Fin p)) :=
    ⟨Fintype.card (Fin N × Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N × Fin p)))
  let v : EuclideanSpace ℝ (Fin N × Fin p) := hH.eigenvectorBasis (e idx)
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx)
  have hv_eig : paramInteractionMatrix G p *ᵥ ⇑v = minEigParamInteraction G p • ⇑v := by
    have heq : minEigParamInteraction G p = hH.eigenvalues (e idx) :=
      (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH idx).symm
    rw [heq]
    exact hH.mulVec_eigenvectorBasis (e idx)
  have hvv : ⇑v ⬝ᵥ ⇑v = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hquad : 1 ≤ ⇑v ⬝ᵥ (paramInteractionMatrix G p *ᵥ ⇑v) := by
    rw [dotProduct_paramInteractionMatrix_mulVec, hvv]
    linarith [dotProduct_kronLap_mulVec_nonneg G p ⇑v]
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one] at hquad
  exact hquad

/-- Positivity `0 < λ_min(J)`. -/
theorem minEigParamInteraction_pos {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) [NeZero p] :
    0 < minEigParamInteraction G p :=
  lt_of_lt_of_le zero_lt_one (one_le_minEigParamInteraction G p)

/-- Ordering `λ_min(J) ≤ λ_max(J)`. -/
theorem minEigParamInteraction_le_maxEigParamInteraction {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ) [NeZero p] :
    minEigParamInteraction G p ≤ maxEigParamInteraction G p :=
  (isHermitian_paramInteractionMatrix G p).eigenvalues₀_antitone (Fin.zero_le _)

/-- Two-sided Rayleigh quotient sandwich for `J = (L_G + I_N) ⊗ I_p`:
`λ_min(J) * ‖x‖^2 ≤ ⟪x, J x⟫_ℝ ≤ λ_max(J) * ‖x‖^2`. -/
theorem paramInteractionMatrix_rayleigh_sandwich {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : ℕ) [NeZero p] (x : EuclideanSpace ℝ (Fin N × Fin p)) :
    minEigParamInteraction G p * ‖x‖ ^ 2 ≤
        ⟪x, (paramInteractionMatrix G p).toEuclideanLin x⟫_ℝ ∧
      ⟪x, (paramInteractionMatrix G p).toEuclideanLin x⟫_ℝ ≤
        maxEigParamInteraction G p * ‖x‖ ^ 2 :=
  (isHermitian_paramInteractionMatrix G p).rayleigh_sandwich_toEuclideanLin x

/-- Euclidean operator-norm bound `‖J x‖ ≤ λ_max(J) * ‖x‖`. -/
theorem norm_paramInteractionMatrix_toEuclideanLin_le {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ) [NeZero p]
    (x : EuclideanSpace ℝ (Fin N × Fin p)) :
    ‖(paramInteractionMatrix G p).toEuclideanLin x‖ ≤ maxEigParamInteraction G p * ‖x‖ :=
  (posSemidef_paramInteractionMatrix G p).norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x

end ParamInteractionMatrix

/-! ### 5. Necessity Counterexamples for Connectivity and Trackability -/

section NecessityCounterexamples

/-- **Necessity of graph connectivity**: on `⊥ : SimpleGraph (Fin 2)` with `b = ![1, 0]` and
`C 0 = I_3`, the target is trackable (`rank = 3`), yet `H` has a nontrivial null vector
`z ≠ 0` with `z ⬝ᵥ (H *ᵥ z) = 0`. -/
theorem not_posDef_interactionMatrix_of_disconnected :
    let G : SimpleGraph (Fin 2) := ⊥
    let b : Fin 2 → ℝ := ![1, 0]
    let C : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ if i = 0 then 1 else 0
    IsTrackable b C ∧ ¬ (interactionMatrix G b C).PosDef := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊥
  set b : Fin 2 → ℝ := ![1, 0]
  set C : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ if i = 0 then 1 else 0
  have hobs : collectiveObservabilityMatrix b C = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [collectiveObservabilityMatrix_def, Fin.sum_univ_two]
    ext i j
    simp [b, C]
  have htrack : IsTrackable b C := by
    rw [isTrackable_def, hobs, Matrix.rank_one]
    simp
  refine ⟨htrack, fun hpd ↦ ?_⟩
  let z : Fin 2 × Fin 3 → ℝ := fun (i, _) ↦ if i = 1 then 1 else 0
  have hz : z ≠ 0 := fun h ↦ by
    have h1 := congrFun h (1, 0)
    simp [z] at h1
  have hquad := hpd.dotProduct_mulVec_pos hz
  rw [star_trivial, dotProduct_interactionMatrix_mulVec] at hquad
  have h1 : ∀ i : Fin 2, G.neighborFinset i = ∅ := fun i ↦ by
    ext j
    simp [G]
  have hzero :
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3, (z (i, a) - z (j, a)) ^ 2 +
        ∑ i : Fin 2, b i * ∑ r : Fin 3, (C i *ᵥ fun a ↦ z (i, a)) r ^ 2 = 0 := by
    simp only [h1, Finset.sum_empty, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_two]
    simp [b, C, z]
  linarith

/-- **Necessity of trackability**: on the connected two-agent graph `⊤ : SimpleGraph (Fin 2)` with
`b = ![1, 0]` (satisfying `∃ i, b i = 1`) and `C 0 = diagonal ![1, 1, 0]`, `G.Connected` holds,
yet `¬ IsTrackable b C` (`rank = 2 ≠ 3`) and `H` is singular. -/
theorem not_posDef_interactionMatrix_of_untrackable :
    let G : SimpleGraph (Fin 2) := ⊤
    let b : Fin 2 → ℝ := ![1, 0]
    let C : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun i ↦ if i = 0 then Matrix.diagonal ![1, 1, 0] else 0
    G.Connected ∧ (∃ i, b i = 1) ∧ ¬ IsTrackable b C ∧ ¬ (interactionMatrix G b C).PosDef := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set b : Fin 2 → ℝ := ![1, 0]
  set C : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun i ↦ if i = 0 then Matrix.diagonal ![1, 1, 0] else 0
  have hG : G.Connected := SimpleGraph.connected_top
  have hb1 : ∃ i, b i = 1 := ⟨0, by simp [b]⟩
  have hobs : collectiveObservabilityMatrix b C = Matrix.diagonal ![(1 : ℝ), 1, 0] := by
    rw [collectiveObservabilityMatrix_def, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, C]
  have hnot_track : ¬ IsTrackable b C := by
    rw [isTrackable_def, hobs]
    intro hrank
    have hinj : Function.Injective (Matrix.diagonal ![(1 : ℝ), 1, 0]).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
        (by simp)]
      exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hrank)
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    have hmul : Matrix.diagonal ![(1 : ℝ), 1, 0] *ᵥ e2 = 0 := by
      ext i
      fin_cases i <;> simp [e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have he2 : e2 = 0 := hinj (by simpa using hmul)
    have h2 := congrFun he2 2
    simp [e2] at h2
  refine ⟨hG, hb1, hnot_track, fun hpd ↦ ?_⟩
  let z : Fin 2 × Fin 3 → ℝ := fun (_, a) ↦ if a = 2 then 1 else 0
  have hz : z ≠ 0 := fun h ↦ by
    have h1 := congrFun h (0, 2)
    simp [z] at h1
  have hquad := hpd.dotProduct_mulVec_pos hz
  rw [star_trivial, dotProduct_interactionMatrix_mulVec] at hquad
  have h1 :
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3, (z (i, a) - z (j, a)) ^ 2 =
        0 := by
    have hdiff : ∀ i j : Fin 2, ∀ a : Fin 3, z (i, a) - z (j, a) = 0 := fun _ _ a ↦ by
      simp [z]
    simp [hdiff]
  have h2 : ∑ i : Fin 2, b i * ∑ r : Fin 3, (C i *ᵥ fun a ↦ z (i, a)) r ^ 2 = 0 := by
    rw [Fin.sum_univ_two]
    simp [b, C, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith

end NecessityCounterexamples

end Papers.arxiv_2501_04160

