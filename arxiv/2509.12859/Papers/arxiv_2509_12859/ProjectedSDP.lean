module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Buehrle, Christoph Stiller,
   "Polynomial Optimization via Random Projection and Consensus", arXiv:2509.12859,
   https://arxiv.org/abs/2509.12859v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Optimization.Conic.SymmetricKronecker

/-!
# Projected and Consensus Semidefinite Programming Duality

This module formalizes standard-form primal and dual semidefinite programs, subspace compression
and outer-product lift operators, projected primal and dual proper cones, the consensus projected
semidefinite program and its outer-product dual, cone dimension formulas, and low-rank
unboundedness versus consensus exactness witnesses under standard Lean axioms:

1. **Standard-form primal and dual semidefinite programs**: primal trace objective `sdpPrimalObj`,
   dual Euclidean objective `sdpDualObj`, primal feasible set `sdpPrimalFeasible`, slack-pair dual
   feasible set `sdpDualPairFeasible`, extended-real optimal values `sdpPrimalOptVal` and
   `sdpDualOptVal`, Fejér self-duality equivalence, exact duality gap, weak duality,
   Karush–Kuhn–Tucker complementary slackness, and primal/dual Slater strong duality.
2. **Subspace compression and outer-product lift operators**: congruence operators
   `subspaceCompress` ($X \mapsto U^\top X U$) and `subspaceLift` ($S \mapsto U S U^\top$),
   Frobenius Hilbert adjointness, forward positive semidefiniteness preservation, reverse
   indefiniteness witnesses (both general and orthonormal when $\mathrm{card}(r) \le
   \mathrm{card}(n)$), and measure monotonicity of indefiniteness detection with respect to
   projection rank $r$.
3. **Projected primal/dual proper cones and consensus SDP duality**: intersection cone
   `projectedPrimalCone` and closed outer-product sum cone `projectedDualCone` (proved closed
   unconditionally without rank assumptions via generalized matrix inverses and coercive cone-image
   closedness), mutual inner duality, primal consensus relaxation `csdpPrimalFeasible` /
   `csdpPrimalOptVal`, explicit consensus variable reformulation, outer-product dual
   `csdpDualPairFeasible` / `csdpDualOptVal`, duality gap, complementary slackness, and inherited
   primal Slater strong duality for arbitrary subspace families.
4. **Projected cone dimensions and concrete `Fin 2` witnesses**: exact dimension formula
   $\dim_{\mathbb{R}} \mathbb{S}^r = r(r+1)/2$, verification of all ten benchmark cone sizes, and a
   concrete `Fin 2` semidefinite program satisfying primal Slater where a single rank-one projection
   is unbounded below ($-\infty$) while two rank-one consensus projections recover the exact finite
   optimum $0$.

## Main declarations

- `Papers.arxiv_2509_12859.sdpPrimalObj`, `Papers.arxiv_2509_12859.sdpDualObj`,
  `Papers.arxiv_2509_12859.sdpPrimalFeasible`, `Papers.arxiv_2509_12859.sdpPrimalOptVal`,
  `Papers.arxiv_2509_12859.sdpDualPairFeasible`, `Papers.arxiv_2509_12859.sdpDualOptVal`.
- `Papers.arxiv_2509_12859.subspaceCompress`, `Papers.arxiv_2509_12859.subspaceLift`,
  `Papers.arxiv_2509_12859.sampledSubspaceMatrix`,
  `Papers.arxiv_2509_12859.measure_indefiniteDetection_mono`.
- `Papers.arxiv_2509_12859.projectedPrimalCone`, `Papers.arxiv_2509_12859.projectedDualCone`,
  `Papers.arxiv_2509_12859.innerDual_projectedDualCone`,
  `Papers.arxiv_2509_12859.innerDual_projectedPrimalCone`.
- `Papers.arxiv_2509_12859.csdpPrimalFeasible`, `Papers.arxiv_2509_12859.csdpPrimalOptVal`,
  `Papers.arxiv_2509_12859.csdpDualPairFeasible`, `Papers.arxiv_2509_12859.csdpDualOptVal`,
  `Papers.arxiv_2509_12859.csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater`.
- `Papers.arxiv_2509_12859.finrank_symmFrobenius`,
  `Papers.arxiv_2509_12859.table1_cone_sizes`,
  `Papers.arxiv_2509_12859.fin2_rankOne_unbounded_and_consensus_exact`.

## Source correspondence

Source paper: Etienne Buehrle and Christoph Stiller, *Polynomial Optimization via Random Projection
and Consensus*, `arXiv:2509.12859` (`main.tex`):
- Section 2: `sdpPrimalObj`, `sdpPrimalFeasible`, `sdpPrimalOptVal`.
- Section 2.1 (`\label{eq:sdp-dual}`, line 64): `sdpDualObj`, `sdpDualPairFeasible`,
  `sdpDualOptVal`, `exists_mem_sdpDualPairFeasible_iff`, `sdpDualOptVal_eq_properCone_dualOptVal`,
  `sdp_duality_gap`, `sdpDualOptVal_le_sdpPrimalOptVal`, `sdp_complementary_slackness_iff`,
  `sdpDualOptVal_eq_sdpPrimalOptVal_of_primalSlater`,
  `sdpDualOptVal_eq_sdpPrimalOptVal_of_dualSlater`.
- Section 3 (lines 37, 67, 71, 73): `subspaceCompress`, `subspaceLift`,
  `subspaceCompress_mem_psdCone`, `subspaceLift_mem_psdCone`,
  `exists_subspaceCompress_indefinite_of_neg_quadForm`,
  `exists_orthonormal_subspaceCompress_indefinite_of_neg_quadForm`,
  `mem_psdCone_iff_forall_subspaceCompress`,
  `mem_psdCone_iff_forall_orthonormal_subspaceCompress`, `sampledSubspaceMatrix`,
  `indefiniteDetection_subset_of_le`, `measure_indefiniteDetection_mono`, `projectedPrimalCone`,
  `csdpPrimalFeasible`, `csdpPrimalOptVal`, `mem_csdpPrimalFeasible_iff_consensus`.
- Section 3.1 (`\label{eq:csdp-dual}`, line 81): `multiSubspaceCompress`, `multiSubspaceLift`,
  `projectedDualCone`, `innerDual_projectedDualCone`, `innerDual_projectedPrimalCone`,
  `csdpDualPairFeasible`, `csdpDualOptVal`, `exists_mem_csdpDualPairFeasible_iff`,
  `csdpDualOptVal_eq_projectedPrimalCone_dualOptVal`,
  `sdpDualPairFeasible_of_csdpDualPairFeasible`, `csdpDualOptVal_le_sdpDualOptVal`,
  `csdp_duality_gap`, `csdpDualOptVal_le_csdpPrimalOptVal`, `csdp_complementary_slackness_iff`,
  `csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater`,
  `exists_csdpDualPair_optimal_of_primalSlater`.
- Section 4.1: `finrank_symmFrobenius`, `finrank_symmFrobenius_fin`,
  `table1_cone_sizes`, `fin2_rankOne_unbounded_and_consensus_exact`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_12859

/-! ### 1. Standard-form primal and dual semidefinite programs -/

section StandardSDP

/-- Primal semidefinite programming objective $\mathrm{Tr}(C X)$ for symmetric matrices
`C, X : Matrix.SymmFrobenius n`. -/
def sdpPrimalObj {n : Type*} [Fintype n] (C X : Matrix.SymmFrobenius n) : ℝ :=
  (C.toMatrix * X.toMatrix).trace

/-- Definitional trace formula for `sdpPrimalObj`. -/
lemma sdpPrimalObj_def {n : Type*} [Fintype n] (C X : Matrix.SymmFrobenius n) :
    sdpPrimalObj C X = (C.toMatrix * X.toMatrix).trace := rfl

/-- The primal trace objective `sdpPrimalObj C X` coincides with the Frobenius inner product
`inner ℝ C X` on `Matrix.SymmFrobenius n`. -/
@[simp, grind =] theorem sdpPrimalObj_eq_inner {n : Type*} [Fintype n]
    (C X : Matrix.SymmFrobenius n) : sdpPrimalObj C X = inner ℝ C X :=
  (Matrix.SymmFrobenius.inner_eq_trace_mul C X).symm

/-- Dual semidefinite programming objective $\langle b, y \rangle$ on `EuclideanSpace ℝ m`. -/
noncomputable def sdpDualObj {m : Type*} [Fintype m] (b y : EuclideanSpace ℝ m) : ℝ := inner ℝ b y

/-- Definitional inner-product formula for `sdpDualObj`. -/
lemma sdpDualObj_def {m : Type*} [Fintype m] (b y : EuclideanSpace ℝ m) :
    sdpDualObj b y = inner ℝ b y := rfl

/-- Evaluation formula `sdpDualObj b y = inner ℝ b y`. -/
@[simp, grind =] lemma sdpDualObj_apply {m : Type*} [Fintype m] (b y : EuclideanSpace ℝ m) :
    sdpDualObj b y = inner ℝ b y := rfl

/-- Coordinate dot-product representation $b^\top y$ of `sdpDualObj b y`. -/
theorem sdpDualObj_eq_dotProduct {m : Type*} [Fintype m] (b y : EuclideanSpace ℝ m) :
    sdpDualObj b y = dotProduct b.ofLp y.ofLp := by
  rw [sdpDualObj_def, PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Primal feasible set $\{X \in \mathbb{S}^n : X \succeq 0 \wedge \mathcal{A}(X) = b\}$ of a
standard-form semidefinite program. -/
noncomputable def sdpPrimalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) : Set (Matrix.SymmFrobenius n) :=
  (ProperCone.psdCone n).primalFeasible A b

/-- Definitional conic-program formula for `sdpPrimalFeasible`. -/
lemma sdpPrimalFeasible_def (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) : sdpPrimalFeasible A b = (ProperCone.psdCone n).primalFeasible A b :=
  rfl

/-- Membership in `sdpPrimalFeasible A b` means `X.toMatrix.PosSemidef` and `A X = b`. -/
@[simp, grind =] lemma mem_sdpPrimalFeasible_iff
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {X : Matrix.SymmFrobenius n} :
    X ∈ sdpPrimalFeasible A b ↔ X.toMatrix.PosSemidef ∧ A X = b := by
  rw [sdpPrimalFeasible_def, ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff]

/-- Extended-real optimal value $\inf \{\mathrm{Tr}(C X) : X \succeq 0, \mathcal{A}(X) = b\}$ of a
standard-form primal semidefinite program (`⊤` when infeasible). -/
noncomputable def sdpPrimalOptVal (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) : EReal :=
  (ProperCone.psdCone n).primalOptVal A b C

/-- Definitional conic-program formula for `sdpPrimalOptVal`. -/
lemma sdpPrimalOptVal_def (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    sdpPrimalOptVal A b C = (ProperCone.psdCone n).primalOptVal A b C := rfl

/-- Explicit `sInf` trace-objective representation of `sdpPrimalOptVal`. -/
theorem sdpPrimalOptVal_eq_sInf (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    sdpPrimalOptVal A b C =
      sInf ((fun X : Matrix.SymmFrobenius n ↦ (sdpPrimalObj C X : EReal)) ''
        sdpPrimalFeasible A b) := by
  simp only [sdpPrimalOptVal_def, ProperCone.primalOptVal_def, sdpPrimalFeasible_def,
    sdpPrimalObj_eq_inner]

/-- Slack-pair dual feasible set $\{(y, S) \in \mathbb{R}^m \times \mathbb{S}^n : S \succeq 0
\wedge \mathcal{A}^*(y) + S = C\}$ of a standard-form dual semidefinite program. -/
noncomputable def sdpDualPairFeasible (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : Set (EuclideanSpace ℝ m × Matrix.SymmFrobenius n) :=
  {p | p.2 ∈ ProperCone.psdCone n ∧ A.adjoint p.1 + p.2 = C}

/-- Definitional set equality for `sdpDualPairFeasible`. -/
lemma sdpDualPairFeasible_def (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) :
    sdpDualPairFeasible A C = {p | p.2 ∈ ProperCone.psdCone n ∧ A.adjoint p.1 + p.2 = C} := rfl

/-- Membership in `sdpDualPairFeasible A C` means `p.2.toMatrix.PosSemidef` and
`A.adjoint p.1 + p.2 = C`. -/
@[simp, grind =] lemma mem_sdpDualPairFeasible_iff
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {C : Matrix.SymmFrobenius n}
    {p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n} :
    p ∈ sdpDualPairFeasible A C ↔ p.2.toMatrix.PosSemidef ∧ A.adjoint p.1 + p.2 = C := .rfl

/-- Extended-real optimal value $\sup \{b^\top y : (y, S) \in \mathrm{sdpDualPairFeasible}(A, C)\}$
of a standard-form dual semidefinite program (`⊥` when infeasible). -/
noncomputable def sdpDualOptVal (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) : EReal :=
  sSup ((fun p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n ↦ (sdpDualObj b p.1 : EReal)) ''
    sdpDualPairFeasible A C)

/-- Definitional `sSup` formula for `sdpDualOptVal`. -/
lemma sdpDualOptVal_def (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    sdpDualOptVal A b C =
      sSup ((fun p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n ↦ (sdpDualObj b p.1 : EReal)) ''
        sdpDualPairFeasible A C) := rfl

/-- By Fejér self-duality of the positive semidefinite cone, a multiplier `y` admits a positive
semidefinite slack `S` with `A.adjoint y + S = C` if and only if `y` lies in the abstract conic dual
feasible set `(ProperCone.psdCone n).dualFeasible A C`. -/
theorem exists_mem_sdpDualPairFeasible_iff {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m}
    {C : Matrix.SymmFrobenius n} {y : EuclideanSpace ℝ m} :
    (∃ S, (y, S) ∈ sdpDualPairFeasible A C) ↔ y ∈ (ProperCone.psdCone n).dualFeasible A C := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun hy ↦ ⟨C - A.adjoint y, hy, add_sub_cancel _ _⟩⟩
  rw [mem_sdpDualPairFeasible_iff] at hS
  simpa [sub_eq_of_eq_add' hS.2.symm] using hS.1

/-- The slack-pair dual optimal value `sdpDualOptVal A b C` coincides with the conic dual optimal
value `(ProperCone.psdCone n).dualOptVal A b C`. -/
theorem sdpDualOptVal_eq_properCone_dualOptVal
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) :
    sdpDualOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C := by
  rw [sdpDualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v
  simp only [Set.mem_image, Prod.exists, sdpDualObj_apply]
  refine ⟨fun ⟨y, S, hS, hv⟩ ↦ ⟨y, exists_mem_sdpDualPairFeasible_iff.mp ⟨S, hS⟩, hv⟩,
    fun ⟨y, hy, hv⟩ ↦ let ⟨S, hS⟩ := exists_mem_sdpDualPairFeasible_iff.mpr hy; ⟨y, S, hS, hv⟩⟩

/-- Exact primal–dual objective gap identity $\mathrm{Tr}(C X) - b^\top y = \mathrm{Tr}(S X)$ for
primal feasible `X` and dual feasible `(y, S)`. -/
theorem sdp_duality_gap {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m}
    {b : EuclideanSpace ℝ m} {C X : Matrix.SymmFrobenius n}
    {p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n}
    (hX : X ∈ sdpPrimalFeasible A b) (hp : p ∈ sdpDualPairFeasible A C) :
    sdpPrimalObj C X - sdpDualObj b p.1 = (p.2.toMatrix * X.toMatrix).trace := by
  rw [sdpPrimalFeasible_def] at hX; rw [mem_sdpDualPairFeasible_iff] at hp
  rw [sdpPrimalObj_eq_inner, sdpDualObj_apply, ProperCone.sub_inner_eq_inner_dualSlack hX,
    sub_eq_of_eq_add' hp.2.symm, real_inner_comm, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Pointwise weak semidefinite duality: $b^\top y \le \mathrm{Tr}(C X)$ for primal feasible `X`
and dual feasible `p = (y, S)`. -/
theorem sdpDualObj_le_sdpPrimalObj {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m}
    {b : EuclideanSpace ℝ m} {C X : Matrix.SymmFrobenius n}
    {p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n}
    (hX : X ∈ sdpPrimalFeasible A b) (hp : p ∈ sdpDualPairFeasible A C) :
    sdpDualObj b p.1 ≤ sdpPrimalObj C X := by
  linarith [sdp_duality_gap hX hp,
    (mem_sdpDualPairFeasible_iff.mp hp).1.trace_mul_nonneg (mem_sdpPrimalFeasible_iff.mp hX).1]

/-- Unconditional weak semidefinite programming duality in `EReal`:
`sdpDualOptVal A b C ≤ sdpPrimalOptVal A b C`. -/
theorem sdpDualOptVal_le_sdpPrimalOptVal (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    sdpDualOptVal A b C ≤ sdpPrimalOptVal A b C := by
  rw [sdpDualOptVal_eq_properCone_dualOptVal, sdpPrimalOptVal_def]
  exact (ProperCone.psdCone n).dualOptVal_le_primalOptVal A b C

/-- Semidefinite programming complementary slackness: for primal feasible `X` and dual feasible
`p = (y, S)`, zero duality gap `sdpPrimalObj C X = sdpDualObj b p.1` holds if and only if the matrix
product `p.2.toMatrix * X.toMatrix` vanishes. -/
theorem sdp_complementary_slackness_iff {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m}
    {b : EuclideanSpace ℝ m} {C X : Matrix.SymmFrobenius n}
    {p : EuclideanSpace ℝ m × Matrix.SymmFrobenius n}
    (hX : X ∈ sdpPrimalFeasible A b) (hp : p ∈ sdpDualPairFeasible A C) :
    sdpPrimalObj C X = sdpDualObj b p.1 ↔ p.2.toMatrix * X.toMatrix = 0 := by
  rw [← sub_eq_zero, sdp_duality_gap hX hp]
  exact (mem_sdpDualPairFeasible_iff.mp hp).1.trace_mul_eq_zero_iff
    (mem_sdpPrimalFeasible_iff.mp hX).1

/-- Primal Slater strong duality for standard-form semidefinite programs: if there exists a positive
definite `X` satisfying `A X = b`, then `sdpDualOptVal A b C = sdpPrimalOptVal A b C`. -/
theorem sdpDualOptVal_eq_sdpPrimalOptVal_of_primalSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    (C : Matrix.SymmFrobenius n)
    (hSlater : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b) :
    sdpDualOptVal A b C = sdpPrimalOptVal A b C := by
  obtain ⟨X, hX, hAX⟩ := hSlater
  have hP : (ProperCone.psdCone n).HasPrimalSlater A b :=
    ProperCone.hasPrimalSlater_iff.mpr ⟨X, ProperCone.mem_interior_psdCone_iff.mpr hX, hAX⟩
  rw [sdpDualOptVal_eq_properCone_dualOptVal, sdpPrimalOptVal_def]
  exact hP.dualOptVal_eq_primalOptVal

/-- Primal Slater dual attainment for standard-form semidefinite programs: if a positive definite
`X` satisfies `A X = b` and `⊥ < sdpPrimalOptVal A b C`, then an optimal dual pair `(y, S)` in
`sdpDualPairFeasible A C` attains both `sdpPrimalOptVal A b C` and `sdpDualOptVal A b C`. -/
theorem exists_sdpDualPair_optimal_of_primalSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {C : Matrix.SymmFrobenius n}
    (hSlater : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b)
    (hfin : ⊥ < sdpPrimalOptVal A b C) :
    ∃ p ∈ sdpDualPairFeasible A C,
      (sdpDualObj b p.1 : EReal) = sdpPrimalOptVal A b C ∧
        (sdpDualObj b p.1 : EReal) = sdpDualOptVal A b C := by
  obtain ⟨X, hX, hAX⟩ := hSlater
  have hP : (ProperCone.psdCone n).HasPrimalSlater A b :=
    ProperCone.hasPrimalSlater_iff.mpr ⟨X, ProperCone.mem_interior_psdCone_iff.mpr hX, hAX⟩
  rw [sdpPrimalOptVal_def] at hfin
  obtain ⟨y, hyOpt, hyEq⟩ := hP.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
  obtain ⟨hyFeas, hyDual⟩ := ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt
  obtain ⟨S, hS⟩ := exists_mem_sdpDualPairFeasible_iff.mpr hyFeas
  exact ⟨(y, S), hS, by simpa only [sdpDualObj_apply, sdpPrimalOptVal_def] using hyEq,
    by simpa only [sdpDualObj_apply, sdpDualOptVal_eq_properCone_dualOptVal] using hyDual.symm⟩

/-- Dual Slater strong duality for standard-form semidefinite programs: if there exists `y` such
that `(C - A.adjoint y).toMatrix` is positive definite, then
`sdpDualOptVal A b C = sdpPrimalOptVal A b C`. -/
theorem sdpDualOptVal_eq_sdpPrimalOptVal_of_dualSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} (b : EuclideanSpace ℝ m)
    {C : Matrix.SymmFrobenius n}
    (hSlater : ∃ y : EuclideanSpace ℝ m, (C - A.adjoint y).toMatrix.PosDef) :
    sdpDualOptVal A b C = sdpPrimalOptVal A b C := by
  obtain ⟨y, hy⟩ := hSlater
  have hD : (ProperCone.psdCone n).HasDualSlater A C := by
    rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_psdCone]
    exact ⟨y, ProperCone.mem_interior_psdCone_iff.mpr hy⟩
  rw [sdpDualOptVal_eq_properCone_dualOptVal, sdpPrimalOptVal_def]
  exact hD.dualOptVal_eq_primalOptVal

/-- Dual Slater primal attainment for standard-form semidefinite programs: if there exists `y` with
`(C - A.adjoint y).toMatrix.PosDef` and `sdpDualOptVal A b C < ⊤`, then an optimal primal matrix
`X ∈ sdpPrimalFeasible A b` attains both `sdpDualOptVal A b C` and `sdpPrimalOptVal A b C`. -/
theorem exists_sdpPrimal_optimal_of_dualSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {C : Matrix.SymmFrobenius n}
    (hSlater : ∃ y : EuclideanSpace ℝ m, (C - A.adjoint y).toMatrix.PosDef)
    (hfin : sdpDualOptVal A b C < ⊤) :
    ∃ X ∈ sdpPrimalFeasible A b,
      (sdpPrimalObj C X : EReal) = sdpDualOptVal A b C ∧
        (sdpPrimalObj C X : EReal) = sdpPrimalOptVal A b C := by
  obtain ⟨y, hy⟩ := hSlater
  have hD : (ProperCone.psdCone n).HasDualSlater A C := by
    rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_psdCone]
    exact ⟨y, ProperCone.mem_interior_psdCone_iff.mpr hy⟩
  rw [sdpDualOptVal_eq_properCone_dualOptVal] at hfin
  obtain ⟨X, hXOpt, hXEq⟩ := hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
  obtain ⟨hXFeas, hXPrim⟩ := ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hXOpt
  exact ⟨X, hXFeas,
    by simpa only [sdpPrimalObj_eq_inner, sdpDualOptVal_eq_properCone_dualOptVal] using hXEq,
    by simpa only [sdpPrimalObj_eq_inner, sdpPrimalOptVal_def] using hXPrim.symm⟩

end StandardSDP

/-! ### 2. Subspace compression, outer-product lift, and rank monotonicity -/

section SubspaceOperators

/-- Congruence $U^\top A U$ of a symmetric matrix $A$ by any rectangular matrix $U$ is symmetric. -/
lemma isSymm_transpose_mul_mul {n r : Type*} [Fintype n] (U : Matrix n r ℝ)
    {A : Matrix n n ℝ} (hA : A.IsSymm) : (Uᵀ * A * U).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- Outer congruence $U B U^\top$ of a symmetric matrix $B$ by any rectangular matrix $U$ is
symmetric. -/
lemma isSymm_mul_mul_transpose {n r : Type*} [Fintype r] (U : Matrix n r ℝ)
    {B : Matrix r r ℝ} (hB : B.IsSymm) : (U * B * Uᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hB.eq, Matrix.mul_assoc]

/-- Continuous linear subspace compression operator $X \mapsto U^\top X U$ from
`Matrix.SymmFrobenius n` to `Matrix.SymmFrobenius r` induced by `U : Matrix n r ℝ`. -/
noncomputable def subspaceCompress {n r : Type*} [Fintype n] [Fintype r] (U : Matrix n r ℝ) :
    Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius r :=
  ({ toFun := fun X ↦ Matrix.SymmFrobenius.ofIsSymm (Uᵀ * X.toMatrix * U)
       (isSymm_transpose_mul_mul U X.isSymm_toMatrix)
     map_add' := fun X Y ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
       simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c X ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
       simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul, Matrix.mul_smul,
         Matrix.smul_mul, RingHom.id_apply] } :
    Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius r).toContinuousLinearMap

/-- Definitional `ofIsSymm` formula for `subspaceCompress U X`. -/
lemma subspaceCompress_def {n r : Type*} [Fintype n] [Fintype r] (U : Matrix n r ℝ)
    (X : Matrix.SymmFrobenius n) :
    subspaceCompress U X = Matrix.SymmFrobenius.ofIsSymm (Uᵀ * X.toMatrix * U)
      (isSymm_transpose_mul_mul U X.isSymm_toMatrix) := rfl

/-- Underlying matrix `(subspaceCompress U X).toMatrix = Uᵀ * X.toMatrix * U`. -/
@[simp, grind =] lemma toMatrix_subspaceCompress {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (X : Matrix.SymmFrobenius n) :
    (subspaceCompress U X).toMatrix = Uᵀ * X.toMatrix * U := rfl

/-- Continuous linear outer-product lift operator $S \mapsto U S U^\top$ from
`Matrix.SymmFrobenius r` to `Matrix.SymmFrobenius n` induced by `U : Matrix n r ℝ`. -/
noncomputable def subspaceLift {n r : Type*} [Fintype n] [Fintype r] (U : Matrix n r ℝ) :
    Matrix.SymmFrobenius r →L[ℝ] Matrix.SymmFrobenius n :=
  ({ toFun := fun S ↦ Matrix.SymmFrobenius.ofIsSymm (U * S.toMatrix * Uᵀ)
       (isSymm_mul_mul_transpose U S.isSymm_toMatrix)
     map_add' := fun S₁ S₂ ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
       simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c S ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
       simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul, Matrix.mul_smul,
         Matrix.smul_mul, RingHom.id_apply] } :
    Matrix.SymmFrobenius r →ₗ[ℝ] Matrix.SymmFrobenius n).toContinuousLinearMap

/-- Definitional `ofIsSymm` formula for `subspaceLift U S`. -/
lemma subspaceLift_def {n r : Type*} [Fintype n] [Fintype r] (U : Matrix n r ℝ)
    (S : Matrix.SymmFrobenius r) :
    subspaceLift U S = Matrix.SymmFrobenius.ofIsSymm (U * S.toMatrix * Uᵀ)
      (isSymm_mul_mul_transpose U S.isSymm_toMatrix) := rfl

/-- Underlying matrix `(subspaceLift U S).toMatrix = U * S.toMatrix * Uᵀ`. -/
@[simp, grind =] lemma toMatrix_subspaceLift {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (S : Matrix.SymmFrobenius r) :
    (subspaceLift U S).toMatrix = U * S.toMatrix * Uᵀ := rfl

/-- Contravariant composition identity
`subspaceCompress (U * V) X = subspaceCompress V (subspaceCompress U X)`. -/
theorem subspaceCompress_mul {n r k : Type*} [Fintype n] [Fintype r] [Fintype k]
    (U : Matrix n r ℝ) (V : Matrix r k ℝ) (X : Matrix.SymmFrobenius n) :
    subspaceCompress (U * V) X = subspaceCompress V (subspaceCompress U X) := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [toMatrix_subspaceCompress, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Covariant composition `subspaceLift (U * V) S = subspaceLift U (subspaceLift V S)`. -/
theorem subspaceLift_mul {n r k : Type*} [Fintype n] [Fintype r] [Fintype k]
    (U : Matrix n r ℝ) (V : Matrix r k ℝ) (S : Matrix.SymmFrobenius k) :
    subspaceLift (U * V) S = subspaceLift U (subspaceLift V S) := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [toMatrix_subspaceLift, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Compression along the identity matrix acts as the identity on `Matrix.SymmFrobenius n`. -/
@[simp] theorem subspaceCompress_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix.SymmFrobenius n) : subspaceCompress (1 : Matrix n n ℝ) X = X := by
  apply Matrix.SymmFrobenius.toMatrix_injective; simp

/-- Trace duality identity $\mathrm{Tr}((U^\top X U) S) = \mathrm{Tr}(X (U S U^\top))$. -/
theorem trace_subspaceCompress_mul {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (X : Matrix.SymmFrobenius n) (S : Matrix.SymmFrobenius r) :
    ((subspaceCompress U X).toMatrix * S.toMatrix).trace =
      (X.toMatrix * (subspaceLift U S).toMatrix).trace := by
  rw [toMatrix_subspaceCompress, toMatrix_subspaceLift, Matrix.mul_assoc Uᵀ X.toMatrix U,
    Matrix.mul_assoc Uᵀ (X.toMatrix * U) S.toMatrix, Matrix.trace_mul_comm Uᵀ]
  simp only [Matrix.mul_assoc]

/-- Frobenius inner-product duality between `subspaceCompress U` and `subspaceLift U`. -/
theorem inner_subspaceCompress_left {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (X : Matrix.SymmFrobenius n) (S : Matrix.SymmFrobenius r) :
    inner ℝ (subspaceCompress U X) S = inner ℝ X (subspaceLift U S) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    trace_subspaceCompress_mul]

/-- The Hilbert-space adjoint of `subspaceCompress U` is `subspaceLift U`. -/
@[simp] theorem adjoint_subspaceCompress {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) : (subspaceCompress U).adjoint = subspaceLift U := by
  apply ContinuousLinearMap.ext; intro S; apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, inner_subspaceCompress_left]

/-- The Hilbert-space adjoint of `subspaceLift U` is `subspaceCompress U`. -/
@[simp] theorem adjoint_subspaceLift {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) : (subspaceLift U).adjoint = subspaceCompress U := by
  rw [← adjoint_subspaceCompress, ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic-form pullback identity $\hat{v}^\top (U^\top X U) \hat{v} = (U \hat{v})^\top X
(U \hat{v})$. -/
theorem dotProduct_subspaceCompress_mulVec {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (X : Matrix.SymmFrobenius n) (vHat : r → ℝ) :
    dotProduct vHat ((subspaceCompress U X).toMatrix *ᵥ vHat) =
      dotProduct (U *ᵥ vHat) (X.toMatrix *ᵥ (U *ᵥ vHat)) := by
  rw [toMatrix_subspaceCompress, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Quadratic-form identity $v^\top (U S U^\top) v = (U^\top v)^\top S (U^\top v)$. -/
theorem dotProduct_subspaceLift_mulVec {n r : Type*} [Fintype n] [Fintype r]
    (U : Matrix n r ℝ) (S : Matrix.SymmFrobenius r) (v : n → ℝ) :
    dotProduct v ((subspaceLift U S).toMatrix *ᵥ v) =
      dotProduct (Uᵀ *ᵥ v) (S.toMatrix *ᵥ (Uᵀ *ᵥ v)) := by
  rw [toMatrix_subspaceLift, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Forward positive semidefiniteness preservation under compression: if $X \succeq 0$, then
$U^\top X U \succeq 0$. -/
theorem subspaceCompress_mem_psdCone {n r : Type*} [Fintype n] [Fintype r]
    {U : Matrix n r ℝ} {X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) :
    subspaceCompress U X ∈ ProperCone.psdCone r := by
  rw [ProperCone.mem_psdCone_iff] at hX ⊢
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (subspaceCompress U X).isHermitian_toMatrix fun vHat ↦ ?_
  rw [star_trivial, dotProduct_subspaceCompress_mulVec]
  simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (U *ᵥ vHat)

/-- Forward positive semidefiniteness preservation under outer-product lifting: if $S \succeq 0$,
then $U S U^\top \succeq 0$. -/
theorem subspaceLift_mem_psdCone {n r : Type*} [Fintype n] [Fintype r]
    {U : Matrix n r ℝ} {S : Matrix.SymmFrobenius r} (hS : S ∈ ProperCone.psdCone r) :
    subspaceLift U S ∈ ProperCone.psdCone n := by
  rw [ProperCone.mem_psdCone_iff] at hS ⊢
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (subspaceLift U S).isHermitian_toMatrix fun v ↦ ?_
  rw [star_trivial, dotProduct_subspaceLift_mulVec]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (Uᵀ *ᵥ v)

/-- Reverse indefiniteness projection witness: for nonempty `r`, if $v^\top X v < 0$, then there
exist $U \in \mathbb{R}^{n \times r}$ and $\hat{v} \in \mathbb{R}^r$ such that $U \hat{v} = v$ and
$\hat{v}^\top (U^\top X U) \hat{v} < 0$. -/
theorem exists_subspaceCompress_indefinite_of_neg_quadForm {n r : Type*} [Fintype n] [Fintype r]
    [Nonempty r] {X : Matrix.SymmFrobenius n} {v : n → ℝ}
    (hv : dotProduct v (X.toMatrix *ᵥ v) < 0) :
    ∃ (U : Matrix n r ℝ) (vHat : r → ℝ),
      U *ᵥ vHat = v ∧ dotProduct vHat ((subspaceCompress U X).toMatrix *ᵥ vHat) < 0 := by
  classical
  let k₀ : r := Classical.arbitrary r
  let U : Matrix n r ℝ := Matrix.of fun i k ↦ if k = k₀ then v i else 0
  let vHat : r → ℝ := Pi.single k₀ 1
  have hUv : U *ᵥ vHat = v := by ext i; simp [U, vHat]
  exact ⟨U, vHat, hUv, by rwa [dotProduct_subspaceCompress_mulVec, hUv]⟩

/-- If $v^\top X v < 0$ and `r` is nonempty, some projected matrix $U^\top X U$ fails to lie in
`ProperCone.psdCone r`. -/
theorem exists_subspaceCompress_not_mem_psdCone_of_neg_quadForm {n r : Type*}
    [Fintype n] [Fintype r] [Nonempty r] {X : Matrix.SymmFrobenius n} {v : n → ℝ}
    (hv : dotProduct v (X.toMatrix *ᵥ v) < 0) :
    ∃ U : Matrix n r ℝ, subspaceCompress U X ∉ ProperCone.psdCone r := by
  obtain ⟨U, vHat, _, hneg⟩ := exists_subspaceCompress_indefinite_of_neg_quadForm (r := r) hv
  refine ⟨U, fun hpsd ↦ ?_⟩
  have hnn := (ProperCone.mem_psdCone_iff.mp hpsd).dotProduct_mulVec_nonneg vHat
  rw [star_trivial] at hnn; linarith

/-- Orthonormal-subspace refinement of the indefiniteness projection witness: when `r` is nonempty
and $\mathrm{card}(r) \le \mathrm{card}(n)$, any negative curvature vector $v^\top X v < 0$ is
captured by an orthonormal-column matrix $U \in \mathbb{R}^{n \times r}$ ($U^\top U = I_r$) and
coordinate vector $\hat{v} \in \mathbb{R}^r$ satisfying $U \hat{v} = v$ and
$\hat{v}^\top (U^\top X U) \hat{v} < 0$. -/
theorem exists_orthonormal_subspaceCompress_indefinite_of_neg_quadForm {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Nonempty r]
    (hcard : Fintype.card r ≤ Fintype.card n) {X : Matrix.SymmFrobenius n} {v : n → ℝ}
    (hv : dotProduct v (X.toMatrix *ᵥ v) < 0) :
    ∃ (U : Matrix n r ℝ) (vHat : r → ℝ),
      Uᵀ * U = 1 ∧ U *ᵥ vHat = v ∧
        dotProduct vHat ((subspaceCompress U X).toMatrix *ᵥ vHat) < 0 := by
  classical
  have hv_ne : v ≠ 0 := by rintro rfl; simp at hv
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  let u₀ : EuclideanSpace ℝ n := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let k₀ : r := Classical.arbitrary r
  let i₀ : n := emb k₀
  let s : Set n := {i₀}
  have horth_s : Orthonormal ℝ (s.domRestrict fun _ : n ↦ u₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [hu₀_norm]
  obtain ⟨B, hB⟩ := horth_s.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  have hBi₀ : B i₀ = u₀ := hB i₀ (Set.mem_singleton i₀)
  let U : Matrix n r ℝ := Matrix.of fun j k ↦ (B (emb k)).ofLp j
  have hUtU : Uᵀ * U = 1 := by
    ext k₁ k₂
    have hsum : (∑ j : n, Uᵀ k₁ j * U j k₂) = inner ℝ (B (emb k₁)) (B (emb k₂)) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [U, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply,
          RCLike.conj_to_real, mul_comm]
    rw [Matrix.mul_apply, hsum, orthonormal_iff_ite.mp B.orthonormal (emb k₁) (emb k₂),
      Matrix.one_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, emb.injective.ne hk]
  let vHat : r → ℝ := Pi.single k₀ ‖u‖
  have hUv : U *ᵥ vHat = v := by
    ext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k₀]
    · simp only [U, vHat, Matrix.of_apply, Pi.single_eq_same]
      have hj : (B i₀).ofLp j * ‖u‖ = (‖u‖ • B i₀).ofLp j := by simp [mul_comm]
      rw [hj, hBi₀, smul_inv_smul₀ hu_pos.ne']
    · intro k _ hk; simp [vHat, hk]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  exact ⟨U, vHat, hUtU, hUv, by rwa [dotProduct_subspaceCompress_mulVec, hUv]⟩

/-- Exact subspace characterization of positive semidefiniteness: for nonempty `r`,
`X ∈ ProperCone.psdCone n` holds if and only if `subspaceCompress U X ∈ ProperCone.psdCone r` for
every $U \in \mathbb{R}^{n \times r}$. -/
theorem mem_psdCone_iff_forall_subspaceCompress {n r : Type*} [Fintype n] [Fintype r] [Nonempty r]
    {X : Matrix.SymmFrobenius n} :
    X ∈ ProperCone.psdCone n ↔ ∀ U : Matrix n r ℝ, subspaceCompress U X ∈ ProperCone.psdCone r := by
  refine ⟨fun hX U ↦ subspaceCompress_mem_psdCone hX, fun h ↦ ?_⟩
  by_contra hnot
  rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot X.isHermitian_toMatrix
  rw [star_trivial] at hv
  obtain ⟨U, hU⟩ := exists_subspaceCompress_not_mem_psdCone_of_neg_quadForm (r := r) hv
  exact hU (h U)

/-- Exact orthonormal-subspace characterization of positive semidefiniteness: when `r` is nonempty
and $\mathrm{card}(r) \le \mathrm{card}(n)$, `X ∈ ProperCone.psdCone n` holds if and only if
`subspaceCompress U X ∈ ProperCone.psdCone r` for every orthonormal-column matrix $U$
($U^\top U = I_r$). -/
theorem mem_psdCone_iff_forall_orthonormal_subspaceCompress {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Nonempty r]
    (hcard : Fintype.card r ≤ Fintype.card n) {X : Matrix.SymmFrobenius n} :
    X ∈ ProperCone.psdCone n ↔
      ∀ U : Matrix n r ℝ, Uᵀ * U = 1 → subspaceCompress U X ∈ ProperCone.psdCone r := by
  refine ⟨fun hX U _ ↦ subspaceCompress_mem_psdCone hX, fun h ↦ ?_⟩
  by_contra hnot
  rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot X.isHermitian_toMatrix
  rw [star_trivial] at hv
  obtain ⟨U, vHat, hUtU, _, hneg⟩ :=
    exists_orthonormal_subspaceCompress_indefinite_of_neg_quadForm hcard hv
  have hnn := (ProperCone.mem_psdCone_iff.mp (h U hUtU)).dotProduct_mulVec_nonneg vHat
  rw [star_trivial] at hnn; linarith

/-- Random `n × r` subspace matrix assembled from the first `r` random column vectors of
`col : ℕ → Ω → (n → ℝ)` at sample outcome `ω : Ω`. -/
def sampledSubspaceMatrix {Ω n : Type*} (col : ℕ → Ω → (n → ℝ)) (r : ℕ) (ω : Ω) :
    Matrix n (Fin r) ℝ :=
  Matrix.of fun j k ↦ col k.1 ω j

/-- Definitional formula for `sampledSubspaceMatrix`. -/
lemma sampledSubspaceMatrix_def {Ω n : Type*} (col : ℕ → Ω → (n → ℝ)) (r : ℕ) (ω : Ω) :
    sampledSubspaceMatrix col r ω = Matrix.of fun j k ↦ col k.1 ω j := rfl

/-- Entry `(j, k)` of `sampledSubspaceMatrix col r ω` equals `col k.1 ω j`. -/
@[simp, grind =] lemma sampledSubspaceMatrix_apply {Ω n : Type*} (col : ℕ → Ω → (n → ℝ))
    (r : ℕ) (ω : Ω) (j : n) (k : Fin r) :
    sampledSubspaceMatrix col r ω j k = col k.1 ω j := rfl

/-- Event inclusion for indefiniteness detection across nested random subspaces: for $r_1 \le r_2$,
any outcome $\omega$ at which the $r_1$-column projection detects indefiniteness of $X$ also detects
indefiniteness of $X$ at rank $r_2$. -/
theorem indefiniteDetection_subset_of_le {Ω n : Type*} [Fintype n]
    (col : ℕ → Ω → (n → ℝ)) (X : Matrix.SymmFrobenius n) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    {ω : Ω | subspaceCompress (sampledSubspaceMatrix col r₁ ω) X ∉ ProperCone.psdCone (Fin r₁)} ⊆
      {ω : Ω |
        subspaceCompress (sampledSubspaceMatrix col r₂ ω) X ∉ ProperCone.psdCone (Fin r₂)} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff,
    Matrix.posSemidef_iff_dotProduct_mulVec] at hω ⊢
  push Not at hω ⊢
  obtain ⟨vHat, hvHat⟩ :=
    hω (subspaceCompress (sampledSubspaceMatrix col r₁ ω) X).isHermitian_toMatrix
  rw [star_trivial] at hvHat
  intro _
  let wHat : Fin r₂ → ℝ := fun k ↦ if hk : k.1 < r₁ then vHat ⟨k.1, hk⟩ else 0
  have hmul : sampledSubspaceMatrix col r₂ ω *ᵥ wHat =
      sampledSubspaceMatrix col r₁ ω *ᵥ vHat := by
    ext j
    simp only [Matrix.mulVec, dotProduct, sampledSubspaceMatrix_apply, wHat]
    let S : Finset (Fin r₂) := Finset.univ.filter fun k : Fin r₂ ↦ k.1 < r₁
    have hsplit : (∑ k : Fin r₂, col k.1 ω j * (if hk : k.1 < r₁ then vHat ⟨k.1, hk⟩ else 0)) =
        ∑ k ∈ S, col k.1 ω j * (if hk : k.1 < r₁ then vHat ⟨k.1, hk⟩ else 0) :=
      (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
        have hnot : ¬ k.1 < r₁ := fun hk ↦ hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
        simp [hnot]).symm
    rw [hsplit]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin r₁ ↦ x.1) h))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun k hk ↦ ?_)
    have hk' : k.1 < r₁ := (Finset.mem_filter.mp hk).2
    simp [hk']
  refine ⟨wHat, ?_⟩
  rwa [star_trivial, dotProduct_subspaceCompress_mulVec, hmul, ← dotProduct_subspaceCompress_mulVec]

/-- Measure monotonicity of random-projection indefiniteness detection: as the projection rank $r$
increases ($r_1 \le r_2$), the measure of outcomes $\omega$ for which the projected matrix fails to
be positive semidefinite is nondecreasing. -/
theorem measure_indefiniteDetection_mono {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : MeasureTheory.Measure Ω) (col : ℕ → Ω → (n → ℝ)) (X : Matrix.SymmFrobenius n)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    μ {ω : Ω | subspaceCompress (sampledSubspaceMatrix col r₁ ω) X ∉ ProperCone.psdCone (Fin r₁)} ≤
      μ {ω : Ω |
        subspaceCompress (sampledSubspaceMatrix col r₂ ω) X ∉ ProperCone.psdCone (Fin r₂)} :=
  MeasureTheory.measure_mono (indefiniteDetection_subset_of_le col X hr)

end SubspaceOperators

/-! ### 3. Projected primal/dual proper cones, consensus SDP, and outer-product dual -/

section ProjectedConesAndCSDP

/-- Projected primal proper cone $\{X \in \mathbb{S}^n : \forall i,\, U_i^\top X U_i \succeq 0\}$
associated with a family of subspace matrices `U : ι → Matrix n r ℝ`. -/
noncomputable def projectedPrimalCone {ι n r : Type*} [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | ∀ i : ι, subspaceCompress (U i) X ∈ ProperCone.psdCone r}
  add_mem' {X Y} hX hY i := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢
    exact (ProperCone.psdCone r).add_mem (hX i) (hY i)
  zero_mem' i := by simp only [map_zero]; exact (ProperCone.psdCone r).zero_mem
  smul_mem' c {X} hX i := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change subspaceCompress (U i) ((c : ℝ) • X) ∈ ProperCone.psdCone r
    rw [map_smul]; exact (ProperCone.psdCone r).smul_mem (hX i) c.2
  isClosed' := by
    rw [show {X : Matrix.SymmFrobenius n |
        ∀ i : ι, subspaceCompress (U i) X ∈ ProperCone.psdCone r} =
        ⋂ i : ι, (subspaceCompress (U i)) ⁻¹' (ProperCone.psdCone r : Set _) by ext X; simp]
    exact isClosed_iInter fun i ↦
      (ProperCone.psdCone r).isClosed.preimage (subspaceCompress (U i)).continuous

/-- Definitional carrier equality for `projectedPrimalCone`. -/
lemma projectedPrimalCone_def {ι n r : Type*} [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ) :
    (projectedPrimalCone U : Set (Matrix.SymmFrobenius n)) =
      {X | ∀ i : ι, subspaceCompress (U i) X ∈ ProperCone.psdCone r} := rfl

/-- Membership in `projectedPrimalCone U` means `(subspaceCompress (U i) X).toMatrix.PosSemidef` for
every `i : ι`. -/
@[simp, grind =] lemma mem_projectedPrimalCone_iff {ι n r : Type*} [Fintype n] [Fintype r]
    {U : ι → Matrix n r ℝ} {X : Matrix.SymmFrobenius n} :
    X ∈ projectedPrimalCone U ↔ ∀ i : ι, (subspaceCompress (U i) X).toMatrix.PosSemidef := .rfl

/-- Outer cone inclusion `ProperCone.psdCone n ≤ projectedPrimalCone U`. -/
theorem psdCone_le_projectedPrimalCone {ι n r : Type*} [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) : ProperCone.psdCone n ≤ projectedPrimalCone U :=
  fun _ hX _ ↦ subspaceCompress_mem_psdCone hX

/-- Every positive definite interior point of `ProperCone.psdCone n` lies in the topological
interior of `projectedPrimalCone U`. -/
theorem interior_psdCone_subset_interior_projectedPrimalCone {ι n r : Type*}
    [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ) :
    interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ⊆
      interior (projectedPrimalCone U : Set (Matrix.SymmFrobenius n)) :=
  interior_mono (psdCone_le_projectedPrimalCone U)

/-- Bundled multi-subspace compression operator $X \mapsto (U_i^\top X U_i)_{i \in \iota}$ into the
$L^2$ product space `PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r)`. -/
noncomputable def multiSubspaceCompress {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    Matrix.SymmFrobenius n →L[ℝ] PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r) :=
  ({ toFun := fun X ↦ WithLp.toLp 2 fun i ↦ subspaceCompress (U i) X
     map_add' := fun X Y ↦ by ext i; simp [map_add]
     map_smul' := fun c X ↦ by ext i; simp [map_smul] } :
    Matrix.SymmFrobenius n →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r)).toContinuousLinearMap

/-- Definitional formula for `multiSubspaceCompress`. -/
lemma multiSubspaceCompress_def {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) (X : Matrix.SymmFrobenius n) :
    multiSubspaceCompress U X = WithLp.toLp 2 (fun i ↦ subspaceCompress (U i) X) := rfl

/-- Componentwise evaluation of `multiSubspaceCompress U X`. -/
@[simp, grind =] lemma multiSubspaceCompress_apply {ι n r : Type*}
    [Fintype ι] [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ) (X : Matrix.SymmFrobenius n)
    (i : ι) : (multiSubspaceCompress U X) i = subspaceCompress (U i) X := rfl

/-- Bundled multi-subspace outer-product sum operator $(S_i)_{i \in \iota} \mapsto \sum_i U_i S_i
U_i^\top$ from `PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r)` to `Matrix.SymmFrobenius n`. -/
noncomputable def multiSubspaceLift {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r) →L[ℝ] Matrix.SymmFrobenius n :=
  ({ toFun := fun S ↦ ∑ i : ι, subspaceLift (U i) (S i)
     map_add' := fun S₁ S₂ ↦ by simp [map_add, Finset.sum_add_distrib]
     map_smul' := fun c S ↦ by simp [map_smul, Finset.smul_sum] } :
    PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r) →ₗ[ℝ] Matrix.SymmFrobenius n).toContinuousLinearMap

/-- Definitional sum formula for `multiSubspaceLift`. -/
lemma multiSubspaceLift_def {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) (S : PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r)) :
    multiSubspaceLift U S = ∑ i : ι, subspaceLift (U i) (S i) := rfl

/-- Evaluation formula `multiSubspaceLift U S = ∑ i, subspaceLift (U i) (S i)`. -/
@[simp, grind =] lemma multiSubspaceLift_apply {ι n r : Type*}
    [Fintype ι] [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ)
    (S : PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius r)) :
    multiSubspaceLift U S = ∑ i : ι, subspaceLift (U i) (S i) := rfl

/-- The Hilbert adjoint of `multiSubspaceCompress U` is `multiSubspaceLift U`. -/
@[simp] theorem adjoint_multiSubspaceCompress {ι n r : Type*}
    [Fintype ι] [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ) :
    (multiSubspaceCompress U).adjoint = multiSubspaceLift U := by
  apply ContinuousLinearMap.ext; intro S; apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, multiSubspaceLift_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_subspaceCompress_left (U i) X (S i)

/-- The Hilbert adjoint of `multiSubspaceLift U` is `multiSubspaceCompress U`. -/
@[simp] theorem adjoint_multiSubspaceLift {ι n r : Type*}
    [Fintype ι] [Fintype n] [Fintype r] (U : ι → Matrix n r ℝ) :
    (multiSubspaceLift U).adjoint = multiSubspaceCompress U := by
  rw [← adjoint_multiSubspaceCompress, ContinuousLinearMap.adjoint_adjoint]

private lemma exists_generalized_inverse {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n r ℝ) : ∃ G : Matrix r n ℝ, M * G * M = M := by
  classical
  let R : Submodule ℝ (n → ℝ) := LinearMap.range M.mulVecLin
  obtain ⟨Q, hRQ⟩ := R.exists_isCompl
  let p : (n → ℝ) →ₗ[ℝ] R := R.projectionOnto Q hRQ
  let w : n → r → ℝ := fun i ↦ (p (Pi.single i 1)).2.choose
  have hw : ∀ i : n, M *ᵥ w i = (p (Pi.single i 1) : n → ℝ) :=
    fun i ↦ (p (Pi.single i 1)).2.choose_spec
  let G : Matrix r n ℝ := Matrix.of fun k i ↦ w i k
  have hMG_single : ∀ i : n, (M * G) *ᵥ Pi.single i 1 = (p (Pi.single i 1) : n → ℝ) := fun i ↦ by
    have hG : G *ᵥ Pi.single i 1 = w i := by ext k; simp [G]
    rw [← Matrix.mulVec_mulVec, hG, hw]
  have hMG_vec : ∀ y : n → ℝ, (M * G) *ᵥ y = (p y : n → ℝ) := fun y ↦ by
    have hy : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    change (M * G).mulVecLin (∑ i : n, y i • Pi.single i (1 : ℝ)) =
      (R.subtype ∘ₗ p) (∑ i : n, y i • Pi.single i (1 : ℝ))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul]; exact congrArg (y i • ·) (hMG_single i)
  refine ⟨G, Matrix.ext_of_mulVec_single fun k ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, hMG_vec]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left hRQ ⟨M *ᵥ Pi.single k 1, ⟨Pi.single k 1, rfl⟩⟩)

private lemma isClosed_image_subspaceLift_psdCone {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n r ℝ) :
    IsClosed (subspaceLift M '' (ProperCone.psdCone r : Set (Matrix.SymmFrobenius r))) := by
  obtain ⟨G, hMGM⟩ := exists_generalized_inverse M
  have himg : subspaceLift M '' (ProperCone.psdCone r : Set (Matrix.SymmFrobenius r)) =
      {Y : Matrix.SymmFrobenius n |
        subspaceCompress Gᵀ Y ∈ ProperCone.psdCone r ∧
          subspaceLift M (subspaceCompress Gᵀ Y) = Y} := by
    ext Y
    refine ⟨?_, fun ⟨hGY, hrec⟩ ↦ ⟨subspaceCompress Gᵀ Y, hGY, hrec⟩⟩
    rintro ⟨S, hS, rfl⟩
    have hcomp : subspaceCompress Gᵀ (subspaceLift M S) = subspaceCompress (G * M)ᵀ S := by
      apply Matrix.SymmFrobenius.toMatrix_injective
      simp only [toMatrix_subspaceCompress, toMatrix_subspaceLift, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.mul_assoc]
    refine ⟨hcomp ▸ subspaceCompress_mem_psdCone hS, ?_⟩
    rw [hcomp]; apply Matrix.SymmFrobenius.toMatrix_injective
    simp only [toMatrix_subspaceLift, toMatrix_subspaceCompress, Matrix.transpose_transpose]
    calc M * (G * M * S.toMatrix * (G * M)ᵀ) * Mᵀ
      _ = (M * G * M) * S.toMatrix * (M * G * M)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M * S.toMatrix * Mᵀ := by rw [hMGM]
  rw [himg]
  exact ((ProperCone.psdCone r).isClosed.preimage (subspaceCompress Gᵀ).continuous).inter
    (isClosed_eq ((subspaceLift M).continuous.comp (subspaceCompress Gᵀ).continuous) continuous_id)

private noncomputable def singleSubspaceDualCone {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n r ℝ) : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := subspaceLift M '' (ProperCone.psdCone r : Set (Matrix.SymmFrobenius r))
  add_mem' := by
    rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
    exact ⟨S₁ + S₂, (ProperCone.psdCone r).add_mem hS₁ hS₂, map_add (subspaceLift M) S₁ S₂⟩
  zero_mem' := ⟨0, (ProperCone.psdCone r).zero_mem, map_zero (subspaceLift M)⟩
  smul_mem' := by
    rintro c _ ⟨S, hS, rfl⟩
    exact ⟨c • S, (ProperCone.psdCone r).smul_mem hS c.2, map_smul (subspaceLift M) (c : ℝ) S⟩
  isClosed' := isClosed_image_subspaceLift_psdCone M

/-- For any finite family `U : ι → Matrix n r ℝ` (with no rank assumption), the outer-product sum
cone `{Y | ∃ S, (∀ i, S i ∈ ProperCone.psdCone r) ∧ ∑ i, subspaceLift (U i) (S i) = Y}` is closed
in `Matrix.SymmFrobenius n`. -/
theorem isClosed_projectedDualCone_set {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    IsClosed {Y : Matrix.SymmFrobenius n |
      ∃ S : ι → Matrix.SymmFrobenius r,
        (∀ i, S i ∈ ProperCone.psdCone r) ∧ ∑ i, subspaceLift (U i) (S i) = Y} := by
  classical
  let K : ProperCone ℝ (PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius n)) :=
    { carrier := {Z | ∀ i : ι, Z i ∈ singleSubspaceDualCone (U i)}
      add_mem' := fun {_ _} h₁ h₂ i ↦ (singleSubspaceDualCone (U i)).add_mem (h₁ i) (h₂ i)
      zero_mem' := fun i ↦ (singleSubspaceDualCone (U i)).zero_mem
      smul_mem' := fun c {_} hZ i ↦ (singleSubspaceDualCone (U i)).smul_mem (hZ i) c.2
      isClosed' := by
        rw [show {Z : PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius n) |
            ∀ i : ι, Z i ∈ singleSubspaceDualCone (U i)} =
            ⋂ i : ι, {Z | Z i ∈ singleSubspaceDualCone (U i)} by ext Z; simp]
        exact isClosed_iInter fun i ↦
          (singleSubspaceDualCone (U i)).isClosed.preimage (PiLp.continuous_apply 2 _ i) }
  let sumCLM : PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius n) →L[ℝ] Matrix.SymmFrobenius n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ ∑ i : ι, Z i
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, Finset.smul_sum, RingHom.id_apply] }
  let oneSymm : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  have hone_int : oneSymm ∈ interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    ProperCone.mem_interior_psdCone_iff.mpr Matrix.PosDef.one
  have hadj_int : sumCLM.adjoint oneSymm ∈
      interior (ProperCone.innerDual (K : Set (PiLp 2 (fun _ : ι ↦ Matrix.SymmFrobenius n))) :
        Set _) := by
    rw [ProperCone.mem_interior_iff_forall_innerDual_pos, K.innerDual_innerDual]
    intro Z hZK hZ0
    rw [ContinuousLinearMap.adjoint_inner_left]
    change 0 < inner ℝ oneSymm (∑ i : ι, Z i)
    rw [inner_sum]
    have hZ_psd : ∀ i : ι, Z i ∈ ProperCone.psdCone n := fun i ↦ by
      obtain ⟨S, hS, hZS⟩ := hZK i; exact hZS ▸ subspaceLift_mem_psdCone hS
    have hex : ∃ i₀ : ι, Z i₀ ≠ 0 := by by_contra! hall; exact hZ0 (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos'
      (fun i _ ↦ ProperCone.inner_nonneg_of_mem_psdCone (interior_subset hone_int) (hZ_psd i))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hone_int
      ((ProperCone.innerDual_psdCone n).symm ▸ hZ_psd i₀) hi₀
  have hclosed := ProperCone.isClosed_image_of_adjoint_mem_interior ⟨oneSymm, hadj_int⟩
  have heq : (sumCLM '' (K : Set _)) =
      {Y : Matrix.SymmFrobenius n |
        ∃ S : ι → Matrix.SymmFrobenius r,
          (∀ i, S i ∈ ProperCone.psdCone r) ∧ ∑ i, subspaceLift (U i) (S i) = Y} := by
    ext Y; refine ⟨?_, ?_⟩
    · rintro ⟨Z, hZK, rfl⟩
      choose S hS_psd hS_eq using hZK
      exact ⟨S, hS_psd, Finset.sum_congr rfl fun i _ ↦ hS_eq i⟩
    · rintro ⟨S, hS_psd, rfl⟩
      exact ⟨WithLp.toLp 2 (fun i ↦ subspaceLift (U i) (S i)),
        fun i ↦ ⟨S i, hS_psd i, rfl⟩, rfl⟩
  rwa [← heq]

/-- Projected dual proper cone $\left\{\sum_{i \in \iota} U_i S_i U_i^\top : S_i \in
\mathbb{S}_+^r\right\}$ in `Matrix.SymmFrobenius n`, closed unconditionally for every subspace
family `U : ι → Matrix n r ℝ`. -/
noncomputable def projectedDualCone {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {Y | ∃ S : ι → Matrix.SymmFrobenius r,
    (∀ i, S i ∈ ProperCone.psdCone r) ∧ ∑ i, subspaceLift (U i) (S i) = Y}
  add_mem' := by
    rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
    refine ⟨S₁ + S₂, fun i ↦ (ProperCone.psdCone r).add_mem (hS₁ i) (hS₂ i), ?_⟩
    simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
  zero_mem' := ⟨0, fun _ ↦ (ProperCone.psdCone r).zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨S, hS, rfl⟩
    refine ⟨(c : ℝ) • S, fun i ↦ (ProperCone.psdCone r).smul_mem (hS i) c.2, ?_⟩
    simp [Pi.smul_apply, Finset.smul_sum]
  isClosed' := isClosed_projectedDualCone_set U

/-- Definitional carrier equality for `projectedDualCone`. -/
lemma projectedDualCone_def {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    (projectedDualCone U : Set (Matrix.SymmFrobenius n)) =
      {Y | ∃ S : ι → Matrix.SymmFrobenius r,
        (∀ i, S i ∈ ProperCone.psdCone r) ∧ ∑ i, subspaceLift (U i) (S i) = Y} := rfl

/-- Membership in `projectedDualCone U` means decomposition as $\sum_i U_i S_i U_i^\top$ with
$S_i \succeq 0$. -/
@[simp, grind =] lemma mem_projectedDualCone_iff {ι n r : Type*}
    [Fintype ι] [Fintype n] [Fintype r] {U : ι → Matrix n r ℝ} {Y : Matrix.SymmFrobenius n} :
    Y ∈ projectedDualCone U ↔
      ∃ S : ι → Matrix.SymmFrobenius r,
        (∀ i, (S i).toMatrix.PosSemidef) ∧ ∑ i, subspaceLift (U i) (S i) = Y := .rfl

/-- Inner cone inclusion `projectedDualCone U ≤ ProperCone.psdCone n`: every sum of lifted positive
semidefinite matrices is positive semidefinite. -/
theorem projectedDualCone_le_psdCone {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) : projectedDualCone U ≤ ProperCone.psdCone n := by
  rintro _ ⟨S, hS, rfl⟩
  exact Submodule.sum_mem (ProperCone.psdCone n).toSubmodule
    fun i _ ↦ subspaceLift_mem_psdCone (hS i)

/-- The inner dual of `projectedDualCone U` is `projectedPrimalCone U`. -/
@[simp] theorem innerDual_projectedDualCone {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    ProperCone.innerDual (projectedDualCone U : Set (Matrix.SymmFrobenius n)) =
      projectedPrimalCone U := by
  classical
  ext X
  rw [ProperCone.mem_innerDual]
  change (∀ ⦃Y : Matrix.SymmFrobenius n⦄, Y ∈ projectedDualCone U → 0 ≤ inner ℝ Y X) ↔
    ∀ i : ι, subspaceCompress (U i) X ∈ ProperCone.psdCone r
  refine ⟨fun h i ↦ ?_, fun hX Y hY ↦ ?_⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro T hT
    let S : ι → Matrix.SymmFrobenius r := Pi.single i T
    have hS_psd : ∀ j : ι, S j ∈ ProperCone.psdCone r := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa [S] using hT
      · simp [S, hji]
    have hsum : ∑ j : ι, subspaceLift (U j) (S j) = subspaceLift (U i) T := by
      rw [Finset.sum_eq_single i]
      · simp [S]
      · intro j _ hji; simp [S, hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hnn : 0 ≤ inner ℝ (subspaceLift (U i) T) X := h ⟨S, hS_psd, hsum⟩
    rwa [real_inner_comm, ← inner_subspaceCompress_left] at hnn
  · obtain ⟨S, hS_psd, rfl⟩ := hY
    rw [real_inner_comm, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← inner_subspaceCompress_left]
    exact ProperCone.inner_nonneg_of_mem_psdCone (hX i) (hS_psd i)

/-- The inner dual of `projectedPrimalCone U` is `projectedDualCone U`. -/
@[simp] theorem innerDual_projectedPrimalCone {ι n r : Type*} [Fintype ι] [Fintype n] [Fintype r]
    (U : ι → Matrix n r ℝ) :
    ProperCone.innerDual (projectedPrimalCone U : Set (Matrix.SymmFrobenius n)) =
      projectedDualCone U := by
  rw [← innerDual_projectedDualCone U, (projectedDualCone U).innerDual_innerDual]

/-- Primal feasible set $\{X \in \mathbb{S}^n : (\forall i,\, U_i^\top X U_i \succeq 0) \wedge
\mathcal{A}(X) = b\}$ of the projected consensus semidefinite program. -/
noncomputable def csdpPrimalFeasible {ι n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι → Matrix n r ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) : Set (Matrix.SymmFrobenius n) :=
  (projectedPrimalCone U).primalFeasible A b

/-- Definitional conic-program formula for `csdpPrimalFeasible`. -/
lemma csdpPrimalFeasible_def {ι n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι → Matrix n r ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) :
    csdpPrimalFeasible U A b = (projectedPrimalCone U).primalFeasible A b := rfl

/-- Membership in `csdpPrimalFeasible U A b` means projected positive semidefiniteness for every
`i : ι` and linear feasibility `A X = b`. -/
@[simp, grind =] lemma mem_csdpPrimalFeasible_iff {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {X : Matrix.SymmFrobenius n} :
    X ∈ csdpPrimalFeasible U A b ↔
      (∀ i : ι, (subspaceCompress (U i) X).toMatrix.PosSemidef) ∧ A X = b := by
  rw [csdpPrimalFeasible_def, ProperCone.mem_primalFeasible_iff, mem_projectedPrimalCone_iff]

/-- Extended-real optimal value of the primal projected consensus semidefinite program. -/
noncomputable def csdpPrimalOptVal {ι n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι → Matrix n r ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) : EReal :=
  (projectedPrimalCone U).primalOptVal A b C

/-- Definitional conic-program formula for `csdpPrimalOptVal`. -/
lemma csdpPrimalOptVal_def {ι n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι → Matrix n r ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    csdpPrimalOptVal U A b C = (projectedPrimalCone U).primalOptVal A b C := rfl

/-- Explicit `sInf` trace-objective representation of `csdpPrimalOptVal`. -/
theorem csdpPrimalOptVal_eq_sInf {ι n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι → Matrix n r ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    csdpPrimalOptVal U A b C =
      sInf ((fun X : Matrix.SymmFrobenius n ↦ (sdpPrimalObj C X : EReal)) ''
        csdpPrimalFeasible U A b) := by
  simp only [csdpPrimalOptVal_def, ProperCone.primalOptVal_def, csdpPrimalFeasible_def,
    sdpPrimalObj_eq_inner]

/-- Every primal feasible solution of the full semidefinite program is primal feasible for the
projected consensus semidefinite program. -/
theorem sdpPrimalFeasible_subset_csdpPrimalFeasible {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m) :
    sdpPrimalFeasible A b ⊆ csdpPrimalFeasible U A b :=
  fun _ ⟨hX, hAX⟩ ↦ ⟨psdCone_le_projectedPrimalCone U hX, hAX⟩

/-- Outer-relaxation lower bound: the projected consensus primal optimal value never exceeds the
full semidefinite programming primal optimal value. -/
theorem csdpPrimalOptVal_le_sdpPrimalOptVal {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : csdpPrimalOptVal U A b C ≤ sdpPrimalOptVal A b C := by
  rw [csdpPrimalOptVal_eq_sInf, sdpPrimalOptVal_eq_sInf]
  exact sInf_le_sInf (Set.image_mono (sdpPrimalFeasible_subset_csdpPrimalFeasible U A b))

/-- Subsample monotonicity of `csdpPrimalOptVal`: restricting to a subfamily `U ∘ f` along any index
map `f : ι₁ → ι₂` enlarges the projected feasible set and therefore yields a no larger optimal
value. -/
theorem csdpPrimalOptVal_comp_le {ι₁ ι₂ n r m : Type*} [Fintype n] [Fintype r] [Fintype m]
    (U : ι₂ → Matrix n r ℝ) (f : ι₁ → ι₂)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : csdpPrimalOptVal (U ∘ f) A b C ≤ csdpPrimalOptVal U A b C := by
  rw [csdpPrimalOptVal_eq_sInf, csdpPrimalOptVal_eq_sInf]
  refine sInf_le_sInf (Set.image_mono fun X hX ↦ ?_)
  rw [mem_csdpPrimalFeasible_iff] at hX ⊢
  exact ⟨fun i ↦ hX.1 (f i), hX.2⟩

/-- Exactness of the projected consensus relaxation whenever `projectedPrimalCone U =
ProperCone.psdCone n`. -/
theorem csdpPrimalOptVal_eq_sdpPrimalOptVal_of_cone_eq {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] {U : ι → Matrix n r ℝ}
    (hU : projectedPrimalCone U = ProperCone.psdCone n)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : csdpPrimalOptVal U A b C = sdpPrimalOptVal A b C := by
  rw [csdpPrimalOptVal_def, sdpPrimalOptVal_def, hU]

/-- If every vector $v \in \mathbb{R}^n$ lies in the column space of at least one $U_i$, then
`projectedPrimalCone U = ProperCone.psdCone n`. -/
theorem projectedPrimalCone_eq_psdCone_of_forall_exists_mulVec {ι n r : Type*}
    [Fintype n] [Fintype r] {U : ι → Matrix n r ℝ}
    (hcov : ∀ v : n → ℝ, ∃ (i : ι) (vHat : r → ℝ), U i *ᵥ vHat = v) :
    projectedPrimalCone U = ProperCone.psdCone n := by
  refine le_antisymm (fun X hX ↦ ?_) (psdCone_le_projectedPrimalCone U)
  rw [ProperCone.mem_psdCone_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.isHermitian_toMatrix fun v ↦ ?_
  obtain ⟨i, vHat, rfl⟩ := hcov v
  rw [star_trivial, ← dotProduct_subspaceCompress_mulVec]
  simpa only [star_trivial] using
    (ProperCone.mem_psdCone_iff.mp (hX i)).dotProduct_mulVec_nonneg vHat

/-- When some subspace matrix `U i₀` admits a right inverse `W` (`U i₀ * W = 1`, i.e. `(U i₀)ᵀ` has
left inverse `Wᵀ`), `projectedPrimalCone U` equals `ProperCone.psdCone n`. -/
theorem projectedPrimalCone_eq_psdCone_of_mul_eq_one {ι n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] {U : ι → Matrix n r ℝ} {i₀ : ι} {W : Matrix r n ℝ}
    (hW : U i₀ * W = 1) : projectedPrimalCone U = ProperCone.psdCone n := by
  refine projectedPrimalCone_eq_psdCone_of_forall_exists_mulVec fun v ↦ ⟨i₀, W *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]

/-- When some subspace matrix `U i₀` admits a right inverse `W` (`U i₀ * W = 1`), the projected
consensus optimal value equals the exact SDP optimal value. -/
theorem csdpPrimalOptVal_eq_sdpPrimalOptVal_of_mul_eq_one {ι n r m : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] [Fintype m] {U : ι → Matrix n r ℝ} {i₀ : ι}
    {W : Matrix r n ℝ} (hW : U i₀ * W = 1) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    csdpPrimalOptVal U A b C = sdpPrimalOptVal A b C :=
  csdpPrimalOptVal_eq_sdpPrimalOptVal_of_cone_eq (projectedPrimalCone_eq_psdCone_of_mul_eq_one hW)
    A b C

/-- When a square projection matrix `U i₀ : Matrix n n ℝ` has a left inverse `V * U i₀ = 1`, the
projected consensus optimal value equals the exact SDP optimal value. -/
theorem csdpPrimalOptVal_eq_sdpPrimalOptVal_of_leftInverse {ι n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {U : ι → Matrix n n ℝ} {i₀ : ι} {V : Matrix n n ℝ}
    (hV : V * U i₀ = 1) (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    csdpPrimalOptVal U A b C = sdpPrimalOptVal A b C :=
  csdpPrimalOptVal_eq_sdpPrimalOptVal_of_mul_eq_one
    ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).mp hV) A b C

/-- Consensus consistency reformulation of `csdpPrimalFeasible`: $X$ is feasible for the projected
semidefinite program if and only if $\mathcal{A}(X) = b$ and there exist local positive semidefinite
blocks $Z_i \in \mathbb{S}_+^r$ satisfying the consensus equations $Z_i = U_i^\top X U_i$. -/
theorem mem_csdpPrimalFeasible_iff_consensus {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {X : Matrix.SymmFrobenius n} :
    X ∈ csdpPrimalFeasible U A b ↔
      A X = b ∧ ∃ Z : ι → Matrix.SymmFrobenius r,
        (∀ i, Z i ∈ ProperCone.psdCone r) ∧ ∀ i, Z i = subspaceCompress (U i) X := by
  rw [csdpPrimalFeasible_def, ProperCone.mem_primalFeasible_iff]
  change (∀ i : ι, subspaceCompress (U i) X ∈ ProperCone.psdCone r) ∧ A X = b ↔ _
  exact ⟨fun ⟨hU, hAX⟩ ↦ ⟨hAX, fun i ↦ subspaceCompress (U i) X, hU, fun _ ↦ rfl⟩,
    fun ⟨hAX, Z, hZ, heq⟩ ↦ ⟨fun i ↦ heq i ▸ hZ i, hAX⟩⟩

/-- Strict primal feasibility for the full semidefinite program is inherited by
`projectedPrimalCone U` for every subspace family `U`. -/
theorem hasPrimalSlater_projectedPrimalCone_of_posDef {ι n r m : Type*}
    [Fintype n] [Fintype r] [Fintype m] (U : ι → Matrix n r ℝ)
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    (hSlater : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b) :
    (projectedPrimalCone U).HasPrimalSlater A b := by
  obtain ⟨X, hX, hAX⟩ := hSlater
  exact ProperCone.hasPrimalSlater_iff.mpr
    ⟨X, interior_psdCone_subset_interior_projectedPrimalCone U
      (ProperCone.mem_interior_psdCone_iff.mpr hX), hAX⟩

section CSDPDual
variable {ι n r m : Type*} [Fintype ι] [Fintype n] [Fintype r] [Fintype m]

/-- Dual feasible set $\{(y, S) : (\forall i,\, S_i \succeq 0) \wedge \mathcal{A}^*(y) +
\sum_i U_i S_i U_i^\top = C\}$ of the projected consensus semidefinite program. -/
noncomputable def csdpDualPairFeasible (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    Set (EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r)) :=
  {p | (∀ i, p.2 i ∈ ProperCone.psdCone r) ∧ A.adjoint p.1 + ∑ i, subspaceLift (U i) (p.2 i) = C}

/-- Definitional set equality for `csdpDualPairFeasible`. -/
lemma csdpDualPairFeasible_def (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (C : Matrix.SymmFrobenius n) :
    csdpDualPairFeasible U A C =
      {p | (∀ i, p.2 i ∈ ProperCone.psdCone r) ∧
        A.adjoint p.1 + ∑ i, subspaceLift (U i) (p.2 i) = C} := rfl

/-- Membership in `csdpDualPairFeasible U A C` means blockwise positive semidefiniteness of `p.2`
and `A.adjoint p.1 + ∑ i, subspaceLift (U i) (p.2 i) = C`. -/
@[simp, grind =] lemma mem_csdpDualPairFeasible_iff {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {C : Matrix.SymmFrobenius n}
    {p : EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r)} :
    p ∈ csdpDualPairFeasible U A C ↔
      (∀ i, (p.2 i).toMatrix.PosSemidef) ∧
        A.adjoint p.1 + ∑ i, subspaceLift (U i) (p.2 i) = C := .rfl

/-- Extended-real optimal value $\sup \{b^\top y : (y, S) \in
\mathrm{csdpDualPairFeasible}(U, A, C)\}$ of the dual projected semidefinite program. -/
noncomputable def csdpDualOptVal (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : EReal :=
  sSup ((fun p : EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r) ↦
    (sdpDualObj b p.1 : EReal)) '' csdpDualPairFeasible U A C)

/-- Definitional `sSup` formula for `csdpDualOptVal`. -/
lemma csdpDualOptVal_def (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) :
    csdpDualOptVal U A b C =
      sSup ((fun p : EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r) ↦
        (sdpDualObj b p.1 : EReal)) '' csdpDualPairFeasible U A C) := rfl

/-- By `innerDual_projectedPrimalCone`, a multiplier `y` admits small-cone dual blocks `S i` with
`A.adjoint y + ∑ i, subspaceLift (U i) (S i) = C` if and only if `y` lies in the conic dual
feasible set `(projectedPrimalCone U).dualFeasible A C`. -/
theorem exists_mem_csdpDualPairFeasible_iff {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {C : Matrix.SymmFrobenius n}
    {y : EuclideanSpace ℝ m} :
    (∃ S, (y, S) ∈ csdpDualPairFeasible U A C) ↔ y ∈ (projectedPrimalCone U).dualFeasible A C := by
  rw [ProperCone.mem_dualFeasible_iff, innerDual_projectedPrimalCone, mem_projectedDualCone_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨S, hS_psd, hsum⟩ ↦ ⟨S, ?_⟩⟩
  · rw [mem_csdpDualPairFeasible_iff] at hS
    exact ⟨S, hS.1, (sub_eq_of_eq_add' hS.2.symm).symm⟩
  · rw [mem_csdpDualPairFeasible_iff, hsum, add_sub_cancel]; exact ⟨hS_psd, rfl⟩

/-- The outer-product dual optimal value `csdpDualOptVal U A b C` coincides with the conic dual
optimal value `(projectedPrimalCone U).dualOptVal A b C`. -/
theorem csdpDualOptVal_eq_projectedPrimalCone_dualOptVal (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) :
    csdpDualOptVal U A b C = (projectedPrimalCone U).dualOptVal A b C := by
  rw [csdpDualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v
  simp only [Set.mem_image, Prod.exists, sdpDualObj_apply]
  refine ⟨fun ⟨y, S, hS, hv⟩ ↦ ⟨y, exists_mem_csdpDualPairFeasible_iff.mp ⟨S, hS⟩, hv⟩,
    fun ⟨y, hy, hv⟩ ↦ let ⟨S, hS⟩ := exists_mem_csdpDualPairFeasible_iff.mpr hy; ⟨y, S, hS, hv⟩⟩

/-- Outer-product inner approximation of the full dual slack: every dual feasible pair `(y, S)` of
the projected SDP induces `(y, ∑ i, subspaceLift (U i) (S i)) ∈ sdpDualPairFeasible A C`. -/
theorem sdpDualPairFeasible_of_csdpDualPairFeasible {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {C : Matrix.SymmFrobenius n}
    {y : EuclideanSpace ℝ m} {S : ι → Matrix.SymmFrobenius r}
    (h : (y, S) ∈ csdpDualPairFeasible U A C) :
    (y, ∑ i, subspaceLift (U i) (S i)) ∈ sdpDualPairFeasible A C :=
  ⟨projectedDualCone_le_psdCone U ⟨S, h.1, rfl⟩, h.2⟩

/-- Inner-approximation inequality on the dual side:
`csdpDualOptVal U A b C ≤ sdpDualOptVal A b C`. -/
theorem csdpDualOptVal_le_sdpDualOptVal (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : csdpDualOptVal U A b C ≤ sdpDualOptVal A b C := by
  rw [csdpDualOptVal_def, sdpDualOptVal_def, sSup_le_iff]
  rintro _ ⟨⟨y, S⟩, hS, rfl⟩
  exact le_sSup ⟨(y, ∑ i, subspaceLift (U i) (S i)),
    sdpDualPairFeasible_of_csdpDualPairFeasible hS, rfl⟩

/-- Exact projected SDP duality gap identity $\mathrm{Tr}(C X) - b^\top y = \sum_i
\mathrm{Tr}(S_i (U_i^\top X U_i))$ for projected-primal feasible `X` and projected-dual feasible
`p = (y, S)`. -/
theorem csdp_duality_gap {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {C X : Matrix.SymmFrobenius n} {p : EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r)}
    (hX : X ∈ csdpPrimalFeasible U A b) (hp : p ∈ csdpDualPairFeasible U A C) :
    sdpPrimalObj C X - sdpDualObj b p.1 =
      ∑ i, ((p.2 i).toMatrix * (subspaceCompress (U i) X).toMatrix).trace := by
  rw [csdpPrimalFeasible_def] at hX; rw [mem_csdpDualPairFeasible_iff] at hp
  rw [sdpPrimalObj_eq_inner, sdpDualObj_apply, ProperCone.sub_inner_eq_inner_dualSlack hX,
    sub_eq_of_eq_add' hp.2.symm, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_subspaceCompress_left, real_inner_comm, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Unconditional weak duality for the projected consensus semidefinite program:
`csdpDualOptVal U A b C ≤ csdpPrimalOptVal U A b C`. -/
theorem csdpDualOptVal_le_csdpPrimalOptVal (U : ι → Matrix n r ℝ)
    (A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (C : Matrix.SymmFrobenius n) : csdpDualOptVal U A b C ≤ csdpPrimalOptVal U A b C := by
  rw [csdpDualOptVal_eq_projectedPrimalCone_dualOptVal, csdpPrimalOptVal_def]
  exact (projectedPrimalCone U).dualOptVal_le_primalOptVal A b C

/-- Blockwise complementary slackness for the projected consensus semidefinite program: for
projected-primal feasible `X` and projected-dual feasible `p = (y, S)`, zero duality gap holds if
and only if `(p.2 i).toMatrix * (subspaceCompress (U i) X).toMatrix = 0` for every `i : ι`. -/
theorem csdp_complementary_slackness_iff {U : ι → Matrix n r ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {C X : Matrix.SymmFrobenius n} {p : EuclideanSpace ℝ m × (ι → Matrix.SymmFrobenius r)}
    (hX : X ∈ csdpPrimalFeasible U A b) (hp : p ∈ csdpDualPairFeasible U A C) :
    sdpPrimalObj C X = sdpDualObj b p.1 ↔
      ∀ i, (p.2 i).toMatrix * (subspaceCompress (U i) X).toMatrix = 0 := by
  rw [← sub_eq_zero, csdp_duality_gap hX hp]
  have hX_psd := (mem_csdpPrimalFeasible_iff.mp hX).1
  have hp_psd := (mem_csdpDualPairFeasible_iff.mp hp).1
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (hp_psd i).trace_mul_nonneg (hX_psd i))]
  exact ⟨fun h i ↦ ((hp_psd i).trace_mul_eq_zero_iff (hX_psd i)).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ ((hp_psd i).trace_mul_eq_zero_iff (hX_psd i)).mpr (h i)⟩

/-- Inherited primal Slater strong duality: whenever the full semidefinite program admits a
positive definite feasible matrix `X` (`A X = b`), zero duality gap
`csdpDualOptVal U A b C = csdpPrimalOptVal U A b C` holds unconditionally for **every** subspace
family `U : ι → Matrix n r ℝ`. -/
theorem csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater (U : ι → Matrix n r ℝ)
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    (C : Matrix.SymmFrobenius n)
    (hSlater : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b) :
    csdpDualOptVal U A b C = csdpPrimalOptVal U A b C := by
  rw [csdpDualOptVal_eq_projectedPrimalCone_dualOptVal, csdpPrimalOptVal_def]
  exact (hasPrimalSlater_projectedPrimalCone_of_posDef U hSlater).dualOptVal_eq_primalOptVal

/-- Inherited primal Slater dual attainment: whenever the full semidefinite program admits a
positive definite feasible matrix `X` (`A X = b`) and `⊥ < csdpPrimalOptVal U A b C`, there exists
an optimal outer-product dual solution `(y, S) ∈ csdpDualPairFeasible U A C` attaining
`csdpPrimalOptVal U A b C` and `csdpDualOptVal U A b C`. -/
theorem exists_csdpDualPair_optimal_of_primalSlater (U : ι → Matrix n r ℝ)
    {A : Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
    {C : Matrix.SymmFrobenius n}
    (hSlater : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b)
    (hfin : ⊥ < csdpPrimalOptVal U A b C) :
    ∃ p ∈ csdpDualPairFeasible U A C,
      (sdpDualObj b p.1 : EReal) = csdpPrimalOptVal U A b C ∧
        (sdpDualObj b p.1 : EReal) = csdpDualOptVal U A b C := by
  have hP := hasPrimalSlater_projectedPrimalCone_of_posDef U hSlater
  rw [csdpPrimalOptVal_def] at hfin
  obtain ⟨y, hyOpt, hyEq⟩ := hP.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
  obtain ⟨hyFeas, hyDual⟩ := ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt
  obtain ⟨S, hS⟩ := exists_mem_csdpDualPairFeasible_iff.mpr hyFeas
  exact ⟨(y, S), hS, by simpa only [sdpDualObj_apply, csdpPrimalOptVal_def] using hyEq,
    by simpa only [sdpDualObj_apply, csdpDualOptVal_eq_projectedPrimalCone_dualOptVal] using
      hyDual.symm⟩

end CSDPDual

end ProjectedConesAndCSDP

/-! ### 4. Projected cone dimensions (Table 1) and `Fin 2` witnesses -/

section ConeDimensionsAndWitnesses

private def symmFrobeniusReindex {r₁ r₂ : Type*} (e : r₁ ≃ r₂) :
    Matrix.SymmFrobenius r₁ ≃ₗ[ℝ] Matrix.SymmFrobenius r₂ where
  toFun X := Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e.symm e.symm)
    (X.isSymm_toMatrix.submatrix e.symm)
  invFun Y := Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix e e)
    (Y.isSymm_toMatrix.submatrix e)
  map_add' _ _ := by apply Matrix.SymmFrobenius.toMatrix_injective; ext; simp
  map_smul' _ _ := by apply Matrix.SymmFrobenius.toMatrix_injective; ext; simp
  left_inv _ := by apply Matrix.SymmFrobenius.toMatrix_injective; ext; simp
  right_inv _ := by apply Matrix.SymmFrobenius.toMatrix_injective; ext; simp

/-- Exact real vector-space dimension $\dim_{\mathbb{R}} \mathbb{S}^r = \mathrm{card}(r)
(\mathrm{card}(r) + 1) / 2$ of the symmetric matrix space `Matrix.SymmFrobenius r`. -/
theorem finrank_symmFrobenius (r : Type*) [Fintype r] :
    Module.finrank ℝ (Matrix.SymmFrobenius r) =
      Fintype.card r * (Fintype.card r + 1) / 2 := by
  let k := Fintype.card r
  let e : Matrix.SymmFrobenius r ≃ₗ[ℝ] (Matrix.UpperTriIdx k → ℝ) :=
    (symmFrobeniusReindex (Fintype.equivFin r)).trans (Matrix.SymmFrobenius.svecLinearEquiv k)
  rw [e.finrank_eq, Module.finrank_pi, Matrix.card_upperTriIdx]

/-- Real dimension formula $\dim_{\mathbb{R}} \mathbb{S}^r = r(r+1)/2$ on `Fin r`. -/
@[simp] theorem finrank_symmFrobenius_fin (r : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin r)) = r * (r + 1) / 2 := by
  rw [finrank_symmFrobenius, Fintype.card_fin]

/-- Exact real vector-space dimensions $\dim_{\mathbb{R}} \mathbb{S}^r = r(r+1)/2$ of the
projected symmetric cones for projection ranks $r \in \{1, 3, 6, 9, 11, 14, 17, 19, 22, 25\}$. -/
theorem table1_cone_sizes :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin 1)) = 1 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 3)) = 6 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 6)) = 21 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 9)) = 45 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 11)) = 66 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 14)) = 105 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 17)) = 153 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 19)) = 190 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 22)) = 253 ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin 25)) = 325 := by
  simp only [finrank_symmFrobenius_fin]; norm_num

private noncomputable def fin2TopLeftCLM :
    Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ({ toFun := fun X ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X.toMatrix 0 0)
     map_add' := fun _ _ ↦ by ext; simp
     map_smul' := fun _ _ ↦ by ext; simp } :
    Matrix.SymmFrobenius (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap

private def fin2UnitRhs : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private noncomputable def fin2BottomRightCost : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 1 1

private def fin2SingleRankOneSubspace : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def fin2TwoRankOneSubspaces : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun k ↦ Matrix.of fun i _ ↦ if i = k then 1 else 0

/-- Concrete non-degenerate `Fin 2` semidefinite program witness:
1. Strict primal Slater feasibility holds (`∃ X, X.toMatrix.PosDef ∧ A X = b`).
2. The exact full SDP primal and dual optimal values both equal `0 : EReal`.
3. Under a single rank-one projection (`Fin 1 → Matrix (Fin 2) (Fin 1) ℝ`), both the projected
   primal and projected dual optimal values equal `⊥` ($-\infty$).
4. Under a consensus pair of two rank-one projections (`Fin 2 → Matrix (Fin 2) (Fin 1) ℝ`), both
   the projected primal and projected dual optimal values recover `0 : EReal`. -/
theorem fin2_rankOne_unbounded_and_consensus_exact :
    ∃ (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1)) (C : Matrix.SymmFrobenius (Fin 2))
      (U₁ : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (U₂ : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      (∃ X : Matrix.SymmFrobenius (Fin 2), X.toMatrix.PosDef ∧ A X = b) ∧
        sdpPrimalOptVal A b C = 0 ∧
        sdpDualOptVal A b C = 0 ∧
        csdpPrimalOptVal U₁ A b C = ⊥ ∧
        csdpDualOptVal U₁ A b C = ⊥ ∧
        csdpPrimalOptVal U₂ A b C = 0 ∧
        csdpDualOptVal U₂ A b C = 0 := by
  let A := fin2TopLeftCLM
  let b := fin2UnitRhs
  let C := fin2BottomRightCost
  let U₁ := fin2SingleRankOneSubspace
  let U₂ := fin2TwoRankOneSubspaces
  have hSlater : ∃ X : Matrix.SymmFrobenius (Fin 2), X.toMatrix.PosDef ∧ A X = b :=
    ⟨Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one, Matrix.PosDef.one, by ext; rfl⟩
  have hX₀_sdp : Matrix.SymmFrobenius.symmSingle 0 0 ∈ sdpPrimalFeasible A b := by
    rw [mem_sdpPrimalFeasible_iff]
    exact ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0,
      by ext; simp [A, fin2TopLeftCLM, b, fin2UnitRhs]⟩
  have hsdp_primal : sdpPrimalOptVal A b C = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := ProperCone.primalOptVal_le_of_mem (c := C) hX₀_sdp
      dsimp only [C, fin2BottomRightCost] at hle
      rw [← sdpPrimalOptVal_def, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl (by decide))
          (.inl (by decide))] at hle
      exact hle
    · rw [sdpPrimalOptVal_def, ProperCone.le_primalOptVal_iff]
      intro X hX
      rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff] at hX
      have h11 : 0 ≤ X.toMatrix 1 1 := by
        have hq := hX.1.dotProduct_mulVec_nonneg (Pi.single (1 : Fin 2) (1 : ℝ))
        simpa [Matrix.mulVec_single_one, single_dotProduct] using hq
      dsimp only [C, fin2BottomRightCost]
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
      exact EReal.coe_nonneg.mpr h11
  have hsdp_dual : sdpDualOptVal A b C = 0 :=
    (sdpDualOptVal_eq_sdpPrimalOptVal_of_primalSlater C hSlater).trans hsdp_primal
  have hcsdp1_primal : csdpPrimalOptVal U₁ A b C = ⊥ := by
    have hle_all : ∀ t : ℝ, csdpPrimalOptVal U₁ A b C ≤ (t : EReal) := fun t ↦ by
      let Xt : Matrix.SymmFrobenius (Fin 2) :=
        Matrix.SymmFrobenius.symmSingle 0 0 + t • Matrix.SymmFrobenius.symmSingle 1 1
      have hXt_feas : Xt ∈ csdpPrimalFeasible U₁ A b := by
        rw [mem_csdpPrimalFeasible_iff]
        refine ⟨fun idx ↦ ?_, by
          ext; simp [A, fin2TopLeftCLM, b, fin2UnitRhs, Xt,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply]⟩
        rw [Subsingleton.elim idx 0]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (subspaceCompress (U₁ 0) Xt).isHermitian_toMatrix fun vHat ↦ ?_
        rw [star_trivial, dotProduct_subspaceCompress_mulVec]
        have hUv : U₁ 0 *ᵥ vHat = fun i : Fin 2 ↦ if i = 0 then vHat 0 else 0 := by
          ext i; simp [U₁, fin2SingleRankOneSubspace, Matrix.mulVec, dotProduct]
        have hXt00 : Xt.toMatrix 0 0 = 1 := by
          simp [Xt, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        rw [hUv]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
          one_ne_zero, zero_mul, add_zero, hXt00, mul_zero, one_mul]
        exact mul_self_nonneg (vHat 0)
      have hval : inner ℝ C Xt = t := by
        dsimp only [C, fin2BottomRightCost]
        rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
        simp [Xt, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      have hle := ProperCone.primalOptVal_le_of_mem (c := C) hXt_feas
      rwa [← csdpPrimalOptVal_def, hval] at hle
    revert hle_all
    refine EReal.rec ?_ ?_ ?_ (csdpPrimalOptVal U₁ A b C)
    · intro _; rfl
    · intro val h
      have hbad := h (val - 1)
      rw [EReal.coe_le_coe_iff] at hbad; linarith
    · intro h
      exact False.elim (not_le_of_gt (EReal.coe_lt_top 0) (h 0))
  have hcsdp1_dual : csdpDualOptVal U₁ A b C = ⊥ :=
    (csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater U₁ C hSlater).trans hcsdp1_primal
  have hcsdp2_primal : csdpPrimalOptVal U₂ A b C = 0 := by
    refine le_antisymm ((csdpPrimalOptVal_le_sdpPrimalOptVal U₂ A b C).trans_eq hsdp_primal) ?_
    rw [csdpPrimalOptVal_def, ProperCone.le_primalOptVal_iff]
    intro X hX
    rw [ProperCone.mem_primalFeasible_iff, mem_projectedPrimalCone_iff] at hX
    have hq := (hX.1 1).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    rw [star_trivial, dotProduct_subspaceCompress_mulVec] at hq
    have hU21 : U₂ 1 *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [U₂, fin2TwoRankOneSubspaces, Matrix.mulVec, dotProduct]
    rw [hU21, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hq
    dsimp only [C, fin2BottomRightCost]
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    exact EReal.coe_nonneg.mpr hq
  have hcsdp2_dual : csdpDualOptVal U₂ A b C = 0 :=
    (csdpDualOptVal_eq_csdpPrimalOptVal_of_primalSlater U₂ C hSlater).trans hcsdp2_primal
  exact ⟨A, b, C, U₁, U₂, hSlater, hsdp_primal, hsdp_dual, hcsdp1_primal, hcsdp1_dual,
    hcsdp2_primal, hcsdp2_dual⟩

end ConeDimensionsAndWitnesses

end Papers.arxiv_2509_12859
