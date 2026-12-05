module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.Separable
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2506_07689.CanonicalForms
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.NowhereDense
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Analysis.Real.Cardinality

/-!
# Similarity Orbits, Preliminary Dimension Bounds, and Structure of Solution Sets

This module formalizes the Euclidean topology and preliminary dimension bounds of Section 1 and the
similarity orbit decomposition and structural corollaries of Section 3 for Vitalij A. Chatyrko and
Alexandre Karassev, *"Simple polynomial equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`,
2025-06-09).

## Main declarations

* `coveringDim_eq_zero_of_lt_continuum`: nonempty separable metric spaces of cardinality `< 𝔠` have
  `coveringDim = 0`.
* `matTwoHomeomorphFinFour`, `matTwoHomeomorphEuclideanFour`, `coveringDim_matTwo_real`,
  `mk_matTwo_real`: homeomorphisms with `Fin 4 → ℝ` and `EuclideanSpace ℝ (Fin 4)`.
* `unitCircleSymMat`, `unitCircleSymMat_sq_sub_one`, `injOn_unitCircleSymMat_Icc`,
  `mk_sq_sub_one_eq_zero_eq_continuum`, `mk_scalarPolySolSet_X_sq_sub_one`: continuum family
  solving $X^2 - I = O$.
* `isClosed_matrixPolySolSet`, `isClosed_scalarPolySolSet`, `coveringDim_matrixPolySolSet_le_four`,
  `coveringDim_scalarPolySolSet_le_four`, `interior_matrixPolySolSet_eq_empty`,
  `coveringDim_matrixPolySolSet_le_three`, `interior_scalarPolySolSet_eq_empty`,
  `coveringDim_scalarPolySolSet_le_three`: closedness, empty interior, and $\dim S \le 3$.
* `conjMap`, `similarityOrbit`, `continuous_conjMap`,
  `sigmaCompactSpace_generalLinearGroup_fin_two_real`, `isSigmaCompact_similarityOrbit`,
  `instSigmaCompactSpaceSimilarityOrbit`, `similarityOrbit_diagTwo_self`,
  `coveringDim_similarityOrbit_diagTwo_self`, `rotGLTwo`, `conjMap_diagTwo_rotGLTwo`,
  `conjMap_diagTwo_rotGLTwo_eq_iff`, `mk_similarityOrbit_diagTwo_eq_continuum`: conjugation map,
  $\sigma$-compactness, and rotational families in $S(D(p, q))$.
* `scalarPolySolSet_eq_biUnion_similarityOrbit`, `canonicalSolutionOrbits`,
  `sUnion_canonicalSolutionOrbits`, `finite_canonicalSolutionOrbits`,
  `pairwiseDisjoint_canonicalSolutionOrbits`, `isSigmaCompact_scalarPolySolSet`,
  `scalarPolySolSet_mul_eq_union_of_real_of_nonreal`,
  `disjoint_scalarPolySolSet_of_real_of_nonreal`, `scalarPolySolSet_prod_eq_iUnion_of_nonreal`,
  `pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_separable`,
  `pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_rootMultiplicity_le_one`,
  `scalarPolySolSet_pow_eq_of_nonreal`: orbit decomposition and factorizations of $S$.

## Source correspondence

* Section 1 (lines 87–153): `matTwoHomeomorphFinFour`, `matTwoHomeomorphEuclideanFour`,
  `coveringDim_matTwo_real`, `coveringDim_eq_zero_of_lt_continuum`, `unitCircleSymMat`,
  `unitCircleSymMat_sq_sub_one`, `injOn_unitCircleSymMat_Icc`, `mk_sq_sub_one_eq_zero_eq_continuum`,
  `mk_scalarPolySolSet_X_sq_sub_one`, `isClosed_matrixPolySolSet`, `isClosed_scalarPolySolSet`,
  `coveringDim_matrixPolySolSet_le_four`, `coveringDim_scalarPolySolSet_le_four`,
  `interior_matrixPolySolSet_eq_empty`, `coveringDim_matrixPolySolSet_le_three`,
  `interior_scalarPolySolSet_eq_empty`, `coveringDim_scalarPolySolSet_le_three`.
* Lemma 3.1 (`\label{fibres}`, lines 222–228): `conjMap`, `similarityOrbit`, `continuous_conjMap`,
  `sigmaCompactSpace_generalLinearGroup_fin_two_real`, `isSigmaCompact_similarityOrbit`,
  `instSigmaCompactSpaceSimilarityOrbit`.
* Remark 3.2 (lines 236–255): `similarityOrbit_diagTwo_self`,
  `coveringDim_similarityOrbit_diagTwo_self`, `rotGLTwo`, `conjMap_diagTwo_rotGLTwo`,
  `conjMap_diagTwo_rotGLTwo_eq_iff`, `mk_similarityOrbit_diagTwo_eq_continuum`.
* Theorem 3.4 (`\label{character_theorem}`, lines 265–270) & Corollary 3.5
  (`\label{cor_sigma_compact}`, line 272): `scalarPolySolSet_eq_biUnion_similarityOrbit`,
  `scalarPolySolSet_eq_biUnion_similarityOrbit_of_monic`, `canonicalSolutionOrbits`,
  `sUnion_canonicalSolutionOrbits`, `sUnion_canonicalSolutionOrbits_of_monic`,
  `finite_canonicalSolutionOrbits`, `pairwiseDisjoint_canonicalSolutionOrbits`,
  `isSigmaCompact_scalarPolySolSet`, `instSigmaCompactSpaceScalarPolySolSet`.
* Corollaries 3.6–3.8 (lines 274–286): `scalarPolySolSet_mul_eq_union_of_real_of_nonreal`,
  `disjoint_scalarPolySolSet_of_real_of_nonreal`, `scalarPolySolSet_prod_eq_iUnion_of_nonreal`,
  `pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_separable`,
  `scalarPolySolSet_prod_of_nonreal_of_separable`,
  `pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_rootMultiplicity_le_one`,
  `scalarPolySolSet_prod_of_nonreal_of_rootMultiplicity_le_one`,
  `scalarPolySolSet_pow_eq_of_nonreal`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

open TopologicalSpace

section LtContinuum
private theorem zeroDimensionalSpace_of_lt_continuum {X : Type*} [MetricSpace X]
    (hcard : Cardinal.mk X < Cardinal.continuum) : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]; intro x U hU hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hrange_lt : Cardinal.mk ↥(Set.range (dist x)) < Cardinal.continuum :=
    Cardinal.lift_lt_continuum.mp (Cardinal.mk_range_le_lift.trans_lt (by simpa using hcard))
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ Set.range (dist x) := fun hsub ↦
    hrange_lt.not_ge (Cardinal.mk_Ioo_real hε ▸ Cardinal.mk_le_mk_of_subset hsub)
  obtain ⟨r, hrIoo, hr_notMem⟩ := Set.not_subset.mp hnot_sub
  have heq : Metric.ball x r = Metric.closedBall x r :=
    Set.Subset.antisymm Metric.ball_subset_closedBall fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_comm] at hy; rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_ne hy fun hd ↦ hr_notMem ⟨y, hd⟩
  exact ⟨Metric.ball x r, ⟨heq ▸ Metric.isClosed_closedBall, Metric.isOpen_ball⟩,
    Metric.mem_ball_self hrIoo.1, (Metric.ball_subset_ball hrIoo.2.le).trans hball⟩

/-- Every nonempty separable metric space of cardinality strictly less than the continuum has
Lebesgue covering dimension `0`. -/
theorem coveringDim_eq_zero_of_lt_continuum {X : Type*} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (hcard : Cardinal.mk X < Cardinal.continuum) : coveringDim X = 0 :=
  let _ : ZeroDimensionalSpace X := zeroDimensionalSpace_of_lt_continuum hcard
  coveringDim_eq_zero_of_zeroDimensionalSpace X
end LtContinuum

/-! ### Euclidean topology and cardinality of `2 × 2` real matrices -/

section EuclideanTopology
/-- Canonical homeomorphism between `Matrix (Fin 2) (Fin 2) ℝ` and `Fin 4 → ℝ` flattening the four
matrix entries in row-major order. -/
def matTwoHomeomorphFinFour : Matrix (Fin 2) (Fin 2) ℝ ≃ₜ (Fin 4 → ℝ) where
  toFun A := ![A 0 0, A 0 1, A 1 0, A 1 1]
  invFun v := matTwo (v 0) (v 1) (v 2) (v 3)
  left_inv A := (eq_matTwo_self A).symm
  right_inv v := by ext k; fin_cases k <;> rfl
  continuous_toFun := continuous_pi fun k ↦ by fin_cases k <;> exact continuous_id.matrix_elem _ _
  continuous_invFun := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [continuous_apply 0, continuous_apply 1, continuous_apply 2, continuous_apply 3]
theorem matTwoHomeomorphFinFour_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matTwoHomeomorphFinFour A = ![A 0 0, A 0 1, A 1 0, A 1 1] := rfl
@[simp, grind =] theorem matTwoHomeomorphFinFour_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matTwoHomeomorphFinFour A = ![A 0 0, A 0 1, A 1 0, A 1 1] := rfl
@[simp, grind =] theorem matTwoHomeomorphFinFour_symm_apply (v : Fin 4 → ℝ) :
    matTwoHomeomorphFinFour.symm v = matTwo (v 0) (v 1) (v 2) (v 3) := rfl
/-- Canonical homeomorphism between `Matrix (Fin 2) (Fin 2) ℝ` and `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def matTwoHomeomorphEuclideanFour :
    Matrix (Fin 2) (Fin 2) ℝ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
  matTwoHomeomorphFinFour.trans (EuclideanSpace.equiv (Fin 4) ℝ).symm.toHomeomorph
theorem matTwoHomeomorphEuclideanFour_def :
    matTwoHomeomorphEuclideanFour =
      matTwoHomeomorphFinFour.trans (EuclideanSpace.equiv (Fin 4) ℝ).symm.toHomeomorph := rfl
@[simp, grind =] theorem matTwoHomeomorphEuclideanFour_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matTwoHomeomorphEuclideanFour A = WithLp.toLp 2 ![A 0 0, A 0 1, A 1 0, A 1 1] := rfl
@[simp, grind =] theorem matTwoHomeomorphEuclideanFour_symm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    matTwoHomeomorphEuclideanFour.symm x = matTwo (x 0) (x 1) (x 2) (x 3) := rfl
/-- The space of `2 × 2` real matrices has Lebesgue covering dimension `4`. -/
@[scoped simp] theorem coveringDim_matTwo_real : coveringDim (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [matTwoHomeomorphFinFour.coveringDim_congr, coveringDim_pi_real]; rfl
/-- The space of `2 × 2` real matrices has the cardinality of the continuum. -/
@[scoped simp] theorem mk_matTwo_real :
    Cardinal.mk (Matrix (Fin 2) (Fin 2) ℝ) = Cardinal.continuum := by
  let e : Matrix (Fin 2) (Fin 2) ℝ ≃ (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun A ↦ ((A 0 0, A 0 1), (A 1 0, A 1 1))
      invFun := fun p ↦ matTwo p.1.1 p.1.2 p.2.1 p.2.2
      left_inv := fun A ↦ (eq_matTwo_self A).symm, right_inv := fun _ ↦ rfl }
  simp [Cardinal.mk_congr e, Cardinal.mk_real, Cardinal.continuum_mul_self]
end EuclideanTopology

section ContinuumWitness
/-- The symmetric `2 × 2` real matrix $\begin{pmatrix} t & \sqrt{1-t^2} \\ \sqrt{1-t^2} & -t
\end{pmatrix}$ parametrizing reflection matrices for $t \in [-1, 1]$. -/
noncomputable def unitCircleSymMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matTwo t (Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) (-t)
theorem unitCircleSymMat_def (t : ℝ) :
    unitCircleSymMat t = matTwo t (Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) (-t) := rfl
@[simp, grind =] theorem unitCircleSymMat_zero_zero (t : ℝ) : unitCircleSymMat t 0 0 = t := rfl
@[simp, grind =] theorem unitCircleSymMat_zero_one (t : ℝ) :
    unitCircleSymMat t 0 1 = Real.sqrt (1 - t ^ 2) := rfl
@[simp, grind =] theorem unitCircleSymMat_one_zero (t : ℝ) :
    unitCircleSymMat t 1 0 = Real.sqrt (1 - t ^ 2) := rfl
@[simp, grind =] theorem unitCircleSymMat_one_one (t : ℝ) : unitCircleSymMat t 1 1 = -t := rfl
/-- The curve `unitCircleSymMat` is injective on `ℝ`. -/
theorem unitCircleSymMat_injective : Function.Injective unitCircleSymMat :=
  fun _ _ h ↦ congr_fun₂ h 0 0
/-- `unitCircleSymMat` is injective on `[-1, 1]`. -/
theorem injOn_unitCircleSymMat_Icc : Set.InjOn unitCircleSymMat (Set.Icc (-1) 1) :=
  unitCircleSymMat_injective.injOn
/-- For every `t ∈ [-1, 1]`, `unitCircleSymMat t` solves `X ^ 2 - 1 = 0`. -/
theorem unitCircleSymMat_sq_sub_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    unitCircleSymMat t ^ 2 - 1 = 0 := by
  have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [ht.1, ht.2])
  rw [unitCircleSymMat_def, sq_matTwo, one_eq_matTwo, sub_matTwo]; apply ext_fin_two <;> simp [hsq]
/-- The solution set `{X | X ^ 2 - 1 = 0}` has the cardinality of the continuum. -/
theorem mk_sq_sub_one_eq_zero_eq_continuum :
    Cardinal.mk ↥{X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = 0} = Cardinal.continuum := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_matTwo_real) ?_
  let f : Set.Icc (-1 : ℝ) 1 → {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = 0} :=
    fun t ↦ ⟨unitCircleSymMat t.1, unitCircleSymMat_sq_sub_one t.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (unitCircleSymMat_injective (congr_arg Subtype.val h))
  simpa [Cardinal.mk_Icc_real (by norm_num : (-1 : ℝ) < 1)] using Cardinal.mk_le_of_injective hf
/-- `scalarPolySolSet (X ^ 2 - 1)` has the cardinality of the continuum. -/
theorem mk_scalarPolySolSet_X_sq_sub_one :
    Cardinal.mk ↥(scalarPolySolSet (Polynomial.X ^ 2 - 1)) = Cardinal.continuum := by
  have heq : scalarPolySolSet (Polynomial.X ^ 2 - 1) =
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = 0} := by ext X; simp
  exact heq ▸ mk_sq_sub_one_eq_zero_eq_continuum
end ContinuumWitness

section PreliminaryDimensionBounds
/-- Evaluation of any monic `2 × 2` real matrix polynomial is continuous. -/
theorem continuous_evalMonicMatrixPoly (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (evalMonicMatrixPoly n A) := by
  rw [show evalMonicMatrixPoly n A = fun X ↦ X ^ n + ∑ i : Fin n, A i * X ^ (i : ℕ) from
    funext (evalMonicMatrixPoly_def n A)]
  exact (continuous_pow n).add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow (i : ℕ)))
/-- The solution set of any monic `2 × 2` real matrix polynomial equation is closed. -/
theorem isClosed_matrixPolySolSet (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    IsClosed (matrixPolySolSet n A) :=
  matrixPolySolSet_def n A ▸ isClosed_eq (continuous_evalMonicMatrixPoly n A) continuous_const
/-- Scalar-coefficient polynomial evaluation `X ↦ Polynomial.aeval X f` on `2 × 2` real matrices
is continuous. -/
theorem continuous_aeval_matrix (f : Polynomial ℝ) :
    Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ Polynomial.aeval X f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    exact continuous_const.mul (continuous_pow m)
/-- The solution set `scalarPolySolSet f` is closed in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isClosed_scalarPolySolSet (f : Polynomial ℝ) : IsClosed (scalarPolySolSet f) :=
  scalarPolySolSet_def f ▸ isClosed_eq (continuous_aeval_matrix f) continuous_const
/-- `matrixPolySolSet n A` has covering dimension at most `4`. -/
theorem coveringDim_matrixPolySolSet_le_four (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    coveringDim ↥(matrixPolySolSet n A) ≤ 4 :=
  (isClosed_matrixPolySolSet n A).coveringDim_le.trans_eq coveringDim_matTwo_real
/-- The solution set `scalarPolySolSet f` has covering dimension at most `4`. -/
theorem coveringDim_scalarPolySolSet_le_four (f : Polynomial ℝ) :
    coveringDim ↥(scalarPolySolSet f) ≤ 4 :=
  (isClosed_scalarPolySolSet f).coveringDim_le.trans_eq coveringDim_matTwo_real

private theorem degree_C_mul_le_self (c : ℝ) (Q : Polynomial ℝ) :
    (Polynomial.C c * Q).degree ≤ Q.degree :=
  (Polynomial.degree_mul_le _ _).trans (add_le_of_nonpos_left Polynomial.degree_C_le)

private theorem exists_monic_first_col_perturb_pow (B : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) :
    ∃ P Q : Polynomial ℝ, P.Monic ∧ P.degree = (m : WithBot ℕ) ∧ Q.degree < (m : WithBot ℕ) ∧
      ∀ t : ℝ, ((B + matTwo t 0 0 0) ^ m) 0 0 = P.eval t ∧
        ((B + matTwo t 0 0 0) ^ m) 1 0 = Q.eval t := by
  induction m with
  | zero => exact ⟨1, 0, Polynomial.monic_one, Polynomial.degree_one, by simp, fun _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨P, Q, hP_monic, hP_deg, hQ_deg, hPQ_eval⟩ := ih
    let P' := (Polynomial.X + Polynomial.C (B 0 0)) * P + Polynomial.C (B 0 1) * Q
    let Q' := Polynomial.C (B 1 0) * P + Polynomial.C (B 1 1) * Q
    have hXP_monic : ((Polynomial.X + Polynomial.C (B 0 0)) * P).Monic :=
      (Polynomial.monic_X_add_C (B 0 0)).mul hP_monic
    have hXP_deg :
        ((Polynomial.X + Polynomial.C (B 0 0)) * P).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X_add_C, hP_deg]; exact_mod_cast Nat.add_comm 1 m
    have hdeg_lt : (Polynomial.C (B 0 1) * Q).degree <
        ((Polynomial.X + Polynomial.C (B 0 0)) * P).degree :=
      hXP_deg ▸ (degree_C_mul_le_self _ _).trans_lt
        (hQ_deg.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
    refine ⟨P', Q', hXP_monic.add_of_left hdeg_lt,
      by rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt, hXP_deg], ?_, fun t ↦ ?_⟩
    · exact (Polynomial.degree_add_le _ _).trans_lt <| max_lt
        ((degree_C_mul_le_self _ _).trans_lt (hP_deg ▸ WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
        ((degree_C_mul_le_self _ _).trans_lt
          (hQ_deg.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))))
    · obtain ⟨h00, h10⟩ := hPQ_eval t; rw [pow_succ']; refine ⟨?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
          matTwo_zero_zero, matTwo_zero_one, add_zero, h00, h10, P', Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
          matTwo_one_zero, matTwo_one_one, add_zero, h00, h10, Q', Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C]

private theorem exists_monic_evalMonicMatrixPoly_perturb (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ S : Polynomial ℝ, S.Monic ∧ S.degree = (n : WithBot ℕ) ∧
      ∀ t : ℝ, evalMonicMatrixPoly n A (B + matTwo t 0 0 0) 0 0 = S.eval t := by
  obtain ⟨Pn, _, hPn_monic, hPn_deg, _, hPn_eval⟩ := exists_monic_first_col_perturb_pow B n
  choose P Q _ hP_deg hQ_deg hPQ_eval using
    fun i : Fin n ↦ exists_monic_first_col_perturb_pow B (i : ℕ)
  let R : Fin n → Polynomial ℝ := fun i ↦
    Polynomial.C (A i 0 0) * P i + Polynomial.C (A i 0 1) * Q i
  have hR_deg : ∀ i : Fin n, (R i).degree < (n : WithBot ℕ) := fun i ↦
    (Polynomial.degree_add_le _ _).trans_lt <| max_lt
      ((degree_C_mul_le_self _ _).trans_lt ((hP_deg i).trans_lt (WithBot.coe_lt_coe.mpr i.2)))
      ((degree_C_mul_le_self _ _).trans_lt ((hQ_deg i).trans (WithBot.coe_lt_coe.mpr i.2)))
  have hsum_lt_Pn : (∑ i : Fin n, R i).degree < Pn.degree :=
    hPn_deg ▸ (Polynomial.degree_sum_le Finset.univ R).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ hR_deg i)
  refine ⟨Pn + ∑ i : Fin n, R i, hPn_monic.add_of_left hsum_lt_Pn,
    by rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_lt_Pn, hPn_deg], fun t ↦ ?_⟩
  rw [evalMonicMatrixPoly_def, Matrix.add_apply, Matrix.sum_apply, (hPn_eval t).1,
    Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨h00, h10⟩ := hPQ_eval i t
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, h00, h10, R,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- The solution set of any monic `2 × 2` real matrix polynomial equation has empty interior in
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem interior_matrixPolySolSet_eq_empty (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    interior (matrixPolySolSet n A) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have h00 := congr_fun₂ ((mem_matrixPolySolSet_iff.mp (interior_subset hB)).trans rfl) 0 0
    rw [evalMonicMatrixPoly_def] at h00; simp at h00
  · obtain ⟨S, hS_monic, -, hS_eval⟩ := exists_monic_evalMonicMatrixPoly_perturb n A B
    let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ B + matTwo t 0 0 0
    have hγ_cont : Continuous γ := continuous_const.add <| continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j
      exacts [continuous_id', continuous_const, continuous_const, continuous_const]
    have hγ0 : γ 0 = B := by simp [γ, ← zero_eq_matTwo]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hγ_cont) 0
      (by simpa [Set.mem_preimage, hγ0] using hB)
    have hsub_roots : Set.Icc (0 : ℝ) (ε / 2) ⊆ (S.roots.toFinset : Set ℝ) := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
      have ht_sol : evalMonicMatrixPoly n A (γ t) = 0 :=
        mem_matrixPolySolSet_iff.mp (interior_subset (hball ht_ball))
      have hroot : S.IsRoot t := by rw [Polynomial.IsRoot, ← hS_eval t, ht_sol]; rfl
      exact Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hS_monic.ne_zero).mpr hroot))
    exact Set.Icc_infinite (half_pos hε) ((Finset.finite_toSet _).subset hsub_roots)

/-- The solution set of any monic `2 × 2` real matrix polynomial equation has Lebesgue covering
dimension at most `3`. -/
theorem coveringDim_matrixPolySolSet_le_three (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    coveringDim ↥(matrixPolySolSet n A) ≤ 3 := by
  let e := matTwoHomeomorphEuclideanFour; let S := matrixPolySolSet n A
  have hclosed_img : IsClosed (e '' S) := e.isClosedMap S (isClosed_matrixPolySolSet n A)
  have hint_img : interior (e '' S) = ∅ := by
    rw [← e.image_interior S, interior_matrixPolySolSet_eq_empty, Set.image_empty]
  exact coveringDim_le_iff.mpr (((e.image S).hasCoveringDimLE 3).mpr
    (hclosed_img.hasCoveringDimLT_iff_interior_eq_empty.mpr hint_img))

private theorem exists_monic_scalarPolySolSet_eq {f : Polynomial ℝ} (hf : f ≠ 0) :
    ∃ g : Polynomial ℝ, g.Monic ∧ scalarPolySolSet f = scalarPolySolSet g := by
  have hc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨Polynomial.C f.leadingCoeff⁻¹ * f, ?_, by
    ext X; simp [Algebra.algebraMap_eq_smul_one, inv_ne_zero hc]⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]

/-- For any nonzero real polynomial `f`, `scalarPolySolSet f` has empty interior. -/
theorem interior_scalarPolySolSet_eq_empty {f : Polynomial ℝ} (hf : f ≠ 0) :
    interior (scalarPolySolSet f) = ∅ := by
  obtain ⟨g, hg, hfg⟩ := exists_monic_scalarPolySolSet_eq hf
  rw [hfg, scalarPolySolSet_eq_matrixPolySolSet_of_monic hg]
  exact interior_matrixPolySolSet_eq_empty _ _
/-- For any monic real polynomial `f`, `scalarPolySolSet f` has empty interior. -/
theorem interior_scalarPolySolSet_eq_empty_of_monic {f : Polynomial ℝ} (hf : f.Monic) :
    interior (scalarPolySolSet f) = ∅ := interior_scalarPolySolSet_eq_empty hf.ne_zero

/-- For any nonzero real polynomial `f`, `scalarPolySolSet f` has covering dimension at most `3`. -/
theorem coveringDim_scalarPolySolSet_le_three {f : Polynomial ℝ} (hf : f ≠ 0) :
    coveringDim ↥(scalarPolySolSet f) ≤ 3 := by
  obtain ⟨g, hg, hfg⟩ := exists_monic_scalarPolySolSet_eq hf
  rw [hfg, scalarPolySolSet_eq_matrixPolySolSet_of_monic hg]
  exact coveringDim_matrixPolySolSet_le_three _ _
/-- For any monic real polynomial `f`, `scalarPolySolSet f` has covering dimension at most `3`. -/
theorem coveringDim_scalarPolySolSet_le_three_of_monic {f : Polynomial ℝ} (hf : f.Monic) :
    coveringDim ↥(scalarPolySolSet f) ≤ 3 := coveringDim_scalarPolySolSet_le_three hf.ne_zero
end PreliminaryDimensionBounds

/-! ### Conjugation map, similarity orbits, σ-compactness, and rotational families -/

section ConjugationAndOrbits
/-- The conjugation map $X \mapsto X^{-1} B X$ from `GL (Fin 2) R` into `Matrix (Fin 2) (Fin 2) R`.
-/
def conjMap {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (X : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  (X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) * B * (X : Matrix (Fin 2) (Fin 2) R)
theorem conjMap_def {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    conjMap B = fun X : Matrix.GeneralLinearGroup (Fin 2) R ↦
      (X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) * B * (X : Matrix (Fin 2) (Fin 2) R) := rfl
@[simp, grind =] theorem conjMap_apply {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (X : Matrix.GeneralLinearGroup (Fin 2) R) : conjMap B X =
      (X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) * B * (X : Matrix (Fin 2) (Fin 2) R) := rfl
/-- Conjugation by `1` fixes `B`. -/
theorem conjMap_one {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    conjMap B 1 = B := by simp
/-- Conjugation by a product in `GL (Fin 2) R` composes sequentially. -/
theorem conjMap_mul {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (X Y : Matrix.GeneralLinearGroup (Fin 2) R) :
    conjMap B (X * Y) = conjMap (conjMap B X) Y := by simp [Matrix.mul_assoc]

/-- The similarity orbit $S(B) = \{X^{-1} B X \mid X \in \mathrm{GL}_2(R)\}$ of `B`. -/
def similarityOrbit {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    Set (Matrix (Fin 2) (Fin 2) R) := Set.range (conjMap B)
theorem similarityOrbit_def {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    similarityOrbit B = Set.range (conjMap B) := rfl
@[simp, grind =] theorem mem_similarityOrbit_iff_isConj {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} : A ∈ similarityOrbit B ↔ IsConj B A := by
  rw [similarityOrbit_def, Set.mem_range, isConj_iff_exists_gl_inv_mul_mul]; simp [eq_comm]
/-- Every `2 × 2` matrix belongs to its own similarity orbit. -/
theorem self_mem_similarityOrbit {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    B ∈ similarityOrbit B := mem_similarityOrbit_iff_isConj.mpr (IsConj.refl B)
@[simp] theorem similarityOrbit_nonempty {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    (similarityOrbit B).Nonempty := ⟨B, self_mem_similarityOrbit B⟩
/-- Two `2 × 2` matrices have the same similarity orbit if and only if they are similar. -/
theorem similarityOrbit_eq_iff_isConj {R : Type*} [CommRing R]
    {B₁ B₂ : Matrix (Fin 2) (Fin 2) R} :
    similarityOrbit B₁ = similarityOrbit B₂ ↔ IsConj B₁ B₂ := by
  refine ⟨fun h ↦ mem_similarityOrbit_iff_isConj.mp (h ▸ self_mem_similarityOrbit B₂),
    fun h ↦ Set.ext fun A ↦ ?_⟩
  simp only [mem_similarityOrbit_iff_isConj]; exact ⟨h.symm.trans, h.trans⟩
/-- Two similarity orbits are disjoint iff their representatives are not similar. -/
theorem disjoint_similarityOrbit_iff_not_isConj {R : Type*} [CommRing R]
    {B₁ B₂ : Matrix (Fin 2) (Fin 2) R} :
    Disjoint (similarityOrbit B₁) (similarityOrbit B₂) ↔ ¬ IsConj B₁ B₂ := by
  refine ⟨fun hdisj hconj ↦ Set.disjoint_left.mp hdisj
      (mem_similarityOrbit_iff_isConj.mpr hconj) (self_mem_similarityOrbit B₂),
    fun hnot ↦ Set.disjoint_left.mpr fun A h1 h2 ↦ hnot ?_⟩
  rw [mem_similarityOrbit_iff_isConj] at h1 h2; exact h1.trans h2.symm
/-- Swapping the diagonal entries preserves `similarityOrbit (diagTwo p q)`. -/
theorem similarityOrbit_diagTwo_swap {R : Type*} [CommRing R] (p q : R) :
    similarityOrbit (diagTwo p q) = similarityOrbit (diagTwo q p) :=
  similarityOrbit_eq_iff_isConj.mpr (isConj_diagTwo_swap q p)
/-- Negating the off-diagonal parameter preserves `similarityOrbit (rotScaleTwo a b)`. -/
theorem similarityOrbit_rotScaleTwo_neg {R : Type*} [CommRing R] (a b : R) :
    similarityOrbit (rotScaleTwo a (-b)) = similarityOrbit (rotScaleTwo a b) :=
  similarityOrbit_eq_iff_isConj.mpr (isConj_rotScaleTwo_neg a b)

/-- For any `2 × 2` real matrix `B`, `conjMap B` is continuous on `GL (Fin 2) ℝ`. -/
theorem continuous_conjMap (B : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (conjMap B) := by
  rw [conjMap_def]; exact (Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val
/-- The real general linear group `GL (Fin 2) ℝ` is a σ-compact topological space. -/
theorem sigmaCompactSpace_generalLinearGroup_fin_two_real :
    SigmaCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℝ) := inferInstance
/-- Every similarity orbit `similarityOrbit B` in `Matrix (Fin 2) (Fin 2) ℝ` is σ-compact. -/
theorem isSigmaCompact_similarityOrbit (B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSigmaCompact (similarityOrbit B) :=
  similarityOrbit_def B ▸ isSigmaCompact_range (continuous_conjMap B)
/-- Scoped `SigmaCompactSpace` instance on the subtype `↥(similarityOrbit B)`. -/
scoped instance instSigmaCompactSpaceSimilarityOrbit (B : Matrix (Fin 2) (Fin 2) ℝ) :
    SigmaCompactSpace ↥(similarityOrbit B) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_similarityOrbit B)
/-- The similarity orbit of `diagTwo p p` is `{diagTwo p p}`. -/
@[simp] theorem similarityOrbit_diagTwo_self {R : Type*} [CommRing R] (p : R) :
    similarityOrbit (diagTwo p p) = {diagTwo p p} := by
  ext A; rw [mem_similarityOrbit_iff_isConj, Set.mem_singleton_iff, diagTwo_self_eq_smul_one,
    isConj_smul_one_iff]
/-- The similarity orbit of `diagTwo p p` in `Matrix (Fin 2) (Fin 2) ℝ` has covering dimension `0`.
-/
@[simp] theorem coveringDim_similarityOrbit_diagTwo_self (p : ℝ) :
    coveringDim ↥(similarityOrbit (diagTwo p p)) = 0 := by
  rw [similarityOrbit_diagTwo_self]; exact coveringDim_eq_zero_of_finite_of_t1Space _

/-- The `2 × 2` rotation matrix $\begin{pmatrix} \cos \varphi & \sin \varphi \\ -\sin \varphi &
\cos \varphi \end{pmatrix}$ as an element of `GL (Fin 2) ℝ`. -/
noncomputable def rotGLTwo (φ : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  have hmul : ∀ θ : ℝ,
      matTwo (Real.cos θ) (Real.sin θ) (-Real.sin θ) (Real.cos θ) *
        matTwo (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) = 1 := fun θ ↦ by
    rw [mul_matTwo, one_eq_matTwo]; apply ext_fin_two
    · simp only [matTwo_zero_zero]; linear_combination Real.cos_sq_add_sin_sq θ
    · simp only [matTwo_zero_one]; ring
    · simp only [matTwo_one_zero]; ring
    · simp only [matTwo_one_one]; linear_combination Real.cos_sq_add_sin_sq θ
  ⟨matTwo (Real.cos φ) (Real.sin φ) (-Real.sin φ) (Real.cos φ),
    matTwo (Real.cos φ) (-Real.sin φ) (Real.sin φ) (Real.cos φ),
    hmul φ, by simpa [Real.cos_neg, Real.sin_neg] using hmul (-φ)⟩
/-- Unfolding identity for the underlying matrix of `rotGLTwo`. -/
theorem rotGLTwo_def (φ : ℝ) : (rotGLTwo φ : Matrix (Fin 2) (Fin 2) ℝ) =
    matTwo (Real.cos φ) (Real.sin φ) (-Real.sin φ) (Real.cos φ) := rfl
@[simp, grind =] theorem val_rotGLTwo (φ : ℝ) : (rotGLTwo φ : Matrix (Fin 2) (Fin 2) ℝ) =
    matTwo (Real.cos φ) (Real.sin φ) (-Real.sin φ) (Real.cos φ) := rfl
@[simp, grind =] theorem val_inv_rotGLTwo (φ : ℝ) :
    ((rotGLTwo φ)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val =
      matTwo (Real.cos φ) (-Real.sin φ) (Real.sin φ) (Real.cos φ) := rfl

/-- Explicit entrywise formula for conjugating `diagTwo p q` by `rotGLTwo φ`. -/
theorem conjMap_diagTwo_rotGLTwo (p q φ : ℝ) :
    conjMap (diagTwo p q) (rotGLTwo φ) =
      matTwo (p * Real.cos φ ^ 2 + q * Real.sin φ ^ 2)
        ((p - q) / 2 * Real.sin (2 * φ)) ((p - q) / 2 * Real.sin (2 * φ))
        (q * Real.cos φ ^ 2 + p * Real.sin φ ^ 2) := by
  rw [conjMap_apply, val_inv_rotGLTwo, val_rotGLTwo, diagTwo_def, mul_matTwo, mul_matTwo,
    Real.sin_two_mul]
  apply ext_fin_two <;> simp <;> ring

/-- For `p ≠ q`, conjugating `diagTwo p q` by `rotGLTwo φ` is injective for `φ ∈ [0, π / 4]`. -/
theorem conjMap_diagTwo_rotGLTwo_eq_iff {p q : ℝ} (hpq : p ≠ q) {φ₁ φ₂ : ℝ}
    (h₁ : φ₁ ∈ Set.Icc 0 (Real.pi / 4)) (h₂ : φ₂ ∈ Set.Icc 0 (Real.pi / 4)) :
    conjMap (diagTwo p q) (rotGLTwo φ₁) = conjMap (diagTwo p q) (rotGLTwo φ₂) ↔ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h01 := congr_fun₂ h 0 1
  rw [conjMap_diagTwo_rotGLTwo, conjMap_diagTwo_rotGLTwo, matTwo_zero_one, matTwo_zero_one] at h01
  have hsin : Real.sin (2 * φ₁) = Real.sin (2 * φ₂) :=
    mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hpq) two_ne_zero) h01
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2eq : 2 * φ₁ = 2 * φ₂ := Real.injOn_sin
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hsin
  linarith

/-- Whenever `p ≠ q`, `similarityOrbit (diagTwo p q)` has the cardinality of the continuum. -/
theorem mk_similarityOrbit_diagTwo_eq_continuum {p q : ℝ} (hpq : p ≠ q) :
    Cardinal.mk ↥(similarityOrbit (diagTwo p q)) = Cardinal.continuum := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_matTwo_real) ?_
  let f : Set.Icc (0 : ℝ) (Real.pi / 4) → ↥(similarityOrbit (diagTwo p q)) :=
    fun φ ↦ ⟨conjMap (diagTwo p q) (rotGLTwo φ.1),
      similarityOrbit_def (diagTwo p q) ▸ Set.mem_range_self _⟩
  have hf : Function.Injective f := fun φ₁ φ₂ h ↦
    Subtype.ext ((conjMap_diagTwo_rotGLTwo_eq_iff hpq φ₁.2 φ₂.2).mp (congr_arg Subtype.val h))
  simpa [Cardinal.mk_Icc_real (div_pos Real.pi_pos (by norm_num) : (0 : ℝ) < Real.pi / 4)] using
    Cardinal.mk_le_of_injective hf
end ConjugationAndOrbits

/-! ### Non-similarity and orbit disjointness across canonical block families -/

section CanonicalBlockSeparation
/-- `diagTwo p p` and `jordanTwo q` are never similar over `ℝ`. -/
theorem not_isConj_diagTwo_self_jordanTwo (p q : ℝ) : ¬ IsConj (diagTwo p p) (jordanTwo q) := by
  rw [diagTwo_self_eq_smul_one, isConj_smul_one_iff, ← diagTwo_self_eq_smul_one]
  intro h; have h01 := congr_fun₂ h 0 1; simp at h01
/-- `diagTwo p₁ p₁` and `diagTwo p₂ q₂` with `p₂ ≠ q₂` are never similar over `ℝ`. -/
theorem not_isConj_diagTwo_self_diagTwo {p₁ p₂ q₂ : ℝ} (hpq : p₂ ≠ q₂) :
    ¬ IsConj (diagTwo p₁ p₁) (diagTwo p₂ q₂) := by
  rw [diagTwo_self_eq_smul_one, isConj_smul_one_iff, ← diagTwo_self_eq_smul_one, diagTwo_eq_iff]
  rintro ⟨rfl, rfl⟩; exact hpq rfl
/-- `diagTwo p p` and `rotScaleTwo a b` with `b ≠ 0` are never similar over `ℝ`. -/
theorem not_isConj_diagTwo_self_rotScaleTwo {p a b : ℝ} (hb : b ≠ 0) :
    ¬ IsConj (diagTwo p p) (rotScaleTwo a b) := by
  rw [diagTwo_self_eq_smul_one, isConj_smul_one_iff, ← diagTwo_self_eq_smul_one]
  exact fun h ↦ hb (by simpa using congr_fun₂ h 0 1)
/-- `jordanTwo p₁` and `diagTwo p₂ q₂` with `p₂ ≠ q₂` are never similar over `ℝ`. -/
theorem not_isConj_jordanTwo_diagTwo {p₁ p₂ q₂ : ℝ} (hpq : p₂ ≠ q₂) :
    ¬ IsConj (jordanTwo p₁) (diagTwo p₂ q₂) := by
  intro h; have htr := trace_eq_of_isConj_matrix h; have hdet := det_eq_of_isConj_matrix h
  rw [trace_jordanTwo, trace_diagTwo] at htr; rw [det_jordanTwo, det_diagTwo] at hdet
  have hsq : (p₂ - q₂) ^ 2 = 0 := by linear_combination -(p₁ + p₁ + p₂ + q₂) * htr + 4 * hdet
  exact hpq (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
/-- `jordanTwo p` and `rotScaleTwo a b` with `b ≠ 0` are never similar over `ℝ`. -/
theorem not_isConj_jordanTwo_rotScaleTwo {p a b : ℝ} (hb : b ≠ 0) :
    ¬ IsConj (jordanTwo p) (rotScaleTwo a b) := by
  intro h; have htr := trace_eq_of_isConj_matrix h; have hdet := det_eq_of_isConj_matrix h
  rw [trace_jordanTwo, trace_rotScaleTwo] at htr; rw [det_jordanTwo, det_rotScaleTwo] at hdet
  have hp : p = a := by linarith
  subst hp; exact hb (sq_eq_zero_iff.mp (by linarith : b ^ 2 = 0))
/-- `diagTwo p q` and `rotScaleTwo a b` with `b ≠ 0` are never similar over `ℝ`. -/
theorem not_isConj_diagTwo_rotScaleTwo (p q : ℝ) {a b : ℝ} (hb : b ≠ 0) :
    ¬ IsConj (diagTwo p q) (rotScaleTwo a b) := by
  intro h; have htr := trace_eq_of_isConj_matrix h; have hdet := det_eq_of_isConj_matrix h
  rw [trace_diagTwo, trace_rotScaleTwo] at htr; rw [det_diagTwo, det_rotScaleTwo] at hdet
  have hrel : (p - q) ^ 2 + 4 * b ^ 2 = 0 := by linear_combination (p + q + a + a) * htr - 4 * hdet
  linarith [sq_nonneg (p - q), sq_pos_of_ne_zero hb]

/-- The similarity orbits of `diagTwo p p` and `jordanTwo q` are disjoint. -/
theorem disjoint_similarityOrbit_diagTwo_self_jordanTwo (p q : ℝ) :
    Disjoint (similarityOrbit (diagTwo p p)) (similarityOrbit (jordanTwo q)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_diagTwo_self_jordanTwo p q)
/-- The similarity orbits of `diagTwo p₁ p₁` and `diagTwo p₂ q₂` (`p₂ ≠ q₂`) are disjoint. -/
theorem disjoint_similarityOrbit_diagTwo_self_diagTwo {p₁ p₂ q₂ : ℝ} (hpq : p₂ ≠ q₂) :
    Disjoint (similarityOrbit (diagTwo p₁ p₁)) (similarityOrbit (diagTwo p₂ q₂)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_diagTwo_self_diagTwo hpq)
/-- The similarity orbits of `diagTwo p p` and `rotScaleTwo a b` (`b ≠ 0`) are disjoint. -/
theorem disjoint_similarityOrbit_diagTwo_self_rotScaleTwo {p a b : ℝ} (hb : b ≠ 0) :
    Disjoint (similarityOrbit (diagTwo p p)) (similarityOrbit (rotScaleTwo a b)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_diagTwo_self_rotScaleTwo hb)
/-- The similarity orbits of `jordanTwo p₁` and `diagTwo p₂ q₂` (`p₂ ≠ q₂`) are disjoint. -/
theorem disjoint_similarityOrbit_jordanTwo_diagTwo {p₁ p₂ q₂ : ℝ} (hpq : p₂ ≠ q₂) :
    Disjoint (similarityOrbit (jordanTwo p₁)) (similarityOrbit (diagTwo p₂ q₂)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_jordanTwo_diagTwo hpq)
/-- The similarity orbits of `jordanTwo p` and `rotScaleTwo a b` (`b ≠ 0`) are disjoint. -/
theorem disjoint_similarityOrbit_jordanTwo_rotScaleTwo {p a b : ℝ} (hb : b ≠ 0) :
    Disjoint (similarityOrbit (jordanTwo p)) (similarityOrbit (rotScaleTwo a b)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_jordanTwo_rotScaleTwo hb)
/-- The similarity orbits of `diagTwo p q` and `rotScaleTwo a b` (`b ≠ 0`) are disjoint. -/
theorem disjoint_similarityOrbit_diagTwo_rotScaleTwo (p q : ℝ) {a b : ℝ} (hb : b ≠ 0) :
    Disjoint (similarityOrbit (diagTwo p q)) (similarityOrbit (rotScaleTwo a b)) :=
  disjoint_similarityOrbit_iff_not_isConj.mpr (not_isConj_diagTwo_rotScaleTwo p q hb)

@[simp] theorem isConj_diagTwo_self_iff {p₁ p₂ : ℝ} :
    IsConj (diagTwo p₁ p₁) (diagTwo p₂ p₂) ↔ p₁ = p₂ := by
  rw [diagTwo_self_eq_smul_one, isConj_smul_one_iff, ← diagTwo_self_eq_smul_one, diagTwo_eq_iff,
    and_self, eq_comm]
/-- Two scalar diagonal similarity orbits are disjoint iff their parameters are distinct. -/
theorem disjoint_similarityOrbit_diagTwo_self_iff {p₁ p₂ : ℝ} :
    Disjoint (similarityOrbit (diagTwo p₁ p₁)) (similarityOrbit (diagTwo p₂ p₂)) ↔ p₁ ≠ p₂ := by
  rw [disjoint_similarityOrbit_iff_not_isConj, isConj_diagTwo_self_iff]
@[simp] theorem isConj_jordanTwo_iff {p₁ p₂ : ℝ} :
    IsConj (jordanTwo p₁) (jordanTwo p₂) ↔ p₁ = p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  have htr := trace_eq_of_isConj_matrix h; rw [trace_jordanTwo, trace_jordanTwo] at htr; linarith
/-- Two Jordan similarity orbits are disjoint iff their eigenvalues are distinct. -/
theorem disjoint_similarityOrbit_jordanTwo_iff {p₁ p₂ : ℝ} :
    Disjoint (similarityOrbit (jordanTwo p₁)) (similarityOrbit (jordanTwo p₂)) ↔ p₁ ≠ p₂ := by
  rw [disjoint_similarityOrbit_iff_not_isConj, isConj_jordanTwo_iff]
/-- Ordered distinct diagonal blocks are similar over `ℝ` iff their parameter pairs agree. -/
theorem isConj_diagTwo_iff_of_lt {p₁ q₁ p₂ q₂ : ℝ} (h₁ : p₁ < q₁) (h₂ : p₂ < q₂) :
    IsConj (diagTwo p₁ q₁) (diagTwo p₂ q₂) ↔ (p₁, q₁) = (p₂, q₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by cases h; exact IsConj.refl _⟩
  have htr := trace_eq_of_isConj_matrix h; have hdet := det_eq_of_isConj_matrix h
  rw [trace_diagTwo, trace_diagTwo] at htr; rw [det_diagTwo, det_diagTwo] at hdet
  have hfac : (q₁ - p₁ - (q₂ - p₂)) * (q₁ - p₁ + (q₂ - p₂)) = 0 := by
    linear_combination (p₁ + q₁ + p₂ + q₂) * htr - 4 * hdet
  have hdiff : q₁ - p₁ - (q₂ - p₂) = 0 := (mul_eq_zero.mp hfac).resolve_right (by linarith)
  exact Prod.ext (by linarith) (by linarith)
/-- Ordered distinct diagonal similarity orbits are disjoint iff their parameter pairs differ. -/
theorem disjoint_similarityOrbit_diagTwo_iff_of_lt {p₁ q₁ p₂ q₂ : ℝ}
    (h₁ : p₁ < q₁) (h₂ : p₂ < q₂) :
    Disjoint (similarityOrbit (diagTwo p₁ q₁)) (similarityOrbit (diagTwo p₂ q₂)) ↔
      (p₁, q₁) ≠ (p₂, q₂) := by
  rw [disjoint_similarityOrbit_iff_not_isConj, isConj_diagTwo_iff_of_lt h₁ h₂]
/-- Rotation-scaling blocks with positive `b` are similar over `ℝ` iff their parameter pairs agree.
-/
theorem isConj_rotScaleTwo_iff_of_pos {a₁ b₁ a₂ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : 0 < b₂) :
    IsConj (rotScaleTwo a₁ b₁) (rotScaleTwo a₂ b₂) ↔ (a₁, b₁) = (a₂, b₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by cases h; exact IsConj.refl _⟩
  have htr := trace_eq_of_isConj_matrix h; have hdet := det_eq_of_isConj_matrix h
  rw [trace_rotScaleTwo, trace_rotScaleTwo] at htr; rw [det_rotScaleTwo, det_rotScaleTwo] at hdet
  have ha : a₁ = a₂ := by linarith
  subst ha
  have hfac : (b₁ - b₂) * (b₁ + b₂) = 0 := by linear_combination hdet
  have hb : b₁ - b₂ = 0 := (mul_eq_zero.mp hfac).resolve_right (by linarith)
  exact Prod.ext rfl (by linarith)
/-- Rotation-scaling similarity orbits (`0 < b`) are disjoint iff their parameter pairs differ. -/
theorem disjoint_similarityOrbit_rotScaleTwo_iff_of_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : 0 < b₁) (h₂ : 0 < b₂) :
    Disjoint (similarityOrbit (rotScaleTwo a₁ b₁)) (similarityOrbit (rotScaleTwo a₂ b₂)) ↔
      (a₁, b₁) ≠ (a₂, b₂) := by
  rw [disjoint_similarityOrbit_iff_not_isConj, isConj_rotScaleTwo_iff_of_pos h₁ h₂]
end CanonicalBlockSeparation

/-! ### Orbit decomposition of `scalarPolySolSet` and structural corollaries -/

section OrbitDecompositionAndCorollaries
/-- For any nonzero real polynomial `f`, `scalarPolySolSet f` decomposes as the union of the
similarity orbits of `diagTwo p p` over real roots `p` of `f`, `jordanTwo p` over real roots `p` of
multiplicity at least `2`, `diagTwo p q` over real roots `p < q`, and `rotScaleTwo a b` over
complex roots `a + ib` with `0 < b`. -/
theorem scalarPolySolSet_eq_biUnion_similarityOrbit {f : Polynomial ℝ} (hf : f ≠ 0) :
    scalarPolySolSet f =
      (⋃ (p : ℝ) (_ : f.IsRoot p), similarityOrbit (diagTwo p p)) ∪
        (⋃ (p : ℝ) (_ : 2 ≤ f.rootMultiplicity p), similarityOrbit (jordanTwo p)) ∪
        (⋃ (p : ℝ) (q : ℝ) (_ : p < q ∧ f.IsRoot p ∧ f.IsRoot q),
          similarityOrbit (diagTwo p q)) ∪
        (⋃ (a : ℝ) (b : ℝ) (_ : 0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0),
          similarityOrbit (rotScaleTwo a b)) := by
  ext A; constructor
  · intro hA
    rcases exists_refined_canonical_form_fin_two A with
      ⟨p, hconj⟩ | ⟨p, hconj⟩ | ⟨p, q, hpq, hconj⟩ | ⟨a, b, hb, hconj⟩
    · have hsol := mem_scalarPolySolSet_of_isConj hconj.symm hA
      have hp : f.IsRoot p := ((diagTwo_mem_scalarPolySolSet_iff f p p).mp hsol).1
      exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨p, hp,
        mem_similarityOrbit_iff_isConj.mpr hconj⟩)))
    · have hp : 2 ≤ f.rootMultiplicity p :=
        (jordanTwo_mem_scalarPolySolSet_iff hf p).mp (mem_scalarPolySolSet_of_isConj hconj.symm hA)
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp,
        mem_similarityOrbit_iff_isConj.mpr hconj⟩)))
    · obtain ⟨hp, hq⟩ :=
        (diagTwo_mem_scalarPolySolSet_iff f p q).mp (mem_scalarPolySolSet_of_isConj hconj.symm hA)
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion₂.mpr ⟨q, ⟨hpq, hp, hq⟩,
        mem_similarityOrbit_iff_isConj.mpr hconj⟩⟩))
    · have hab : Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0 :=
        (rotScaleTwo_mem_scalarPolySolSet_iff_left f a b).mp
          (mem_scalarPolySolSet_of_isConj hconj.symm hA)
      exact Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion₂.mpr ⟨b, ⟨hb, hab⟩,
        mem_similarityOrbit_iff_isConj.mpr hconj⟩⟩)
  · rintro (((hA | hA) | hA) | hA)
    · obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.mp hA
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hmem)
        ((diagTwo_mem_scalarPolySolSet_iff f p p).mpr ⟨hp, hp⟩)
    · obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.mp hA
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hmem)
        ((jordanTwo_mem_scalarPolySolSet_iff hf p).mpr hp)
    · obtain ⟨p, hA'⟩ := Set.mem_iUnion.mp hA
      obtain ⟨q, ⟨_, hp, hq⟩, hmem⟩ := Set.mem_iUnion₂.mp hA'
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hmem)
        ((diagTwo_mem_scalarPolySolSet_iff f p q).mpr ⟨hp, hq⟩)
    · obtain ⟨a, hA'⟩ := Set.mem_iUnion.mp hA
      obtain ⟨b, ⟨_, hab⟩, hmem⟩ := Set.mem_iUnion₂.mp hA'
      exact mem_scalarPolySolSet_of_isConj (mem_similarityOrbit_iff_isConj.mp hmem)
        ((rotScaleTwo_mem_scalarPolySolSet_iff_left f a b).mpr hab)

/-- Specialization of `scalarPolySolSet_eq_biUnion_similarityOrbit` to monic polynomials. -/
theorem scalarPolySolSet_eq_biUnion_similarityOrbit_of_monic {f : Polynomial ℝ} (hf : f.Monic) :
    scalarPolySolSet f =
      (⋃ (p : ℝ) (_ : f.IsRoot p), similarityOrbit (diagTwo p p)) ∪
        (⋃ (p : ℝ) (_ : 2 ≤ f.rootMultiplicity p), similarityOrbit (jordanTwo p)) ∪
        (⋃ (p : ℝ) (q : ℝ) (_ : p < q ∧ f.IsRoot p ∧ f.IsRoot q),
          similarityOrbit (diagTwo p q)) ∪
        (⋃ (a : ℝ) (b : ℝ) (_ : 0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0),
          similarityOrbit (rotScaleTwo a b)) :=
  scalarPolySolSet_eq_biUnion_similarityOrbit hf.ne_zero

/-- The collection of canonical similarity orbits making up `scalarPolySolSet f`. -/
def canonicalSolutionOrbits (f : Polynomial ℝ) : Set (Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
  {S | ∃ p : ℝ, f.IsRoot p ∧ S = similarityOrbit (diagTwo p p)} ∪
    {S | ∃ p : ℝ, 2 ≤ f.rootMultiplicity p ∧ S = similarityOrbit (jordanTwo p)} ∪
    {S | ∃ p q : ℝ, (p < q ∧ f.IsRoot p ∧ f.IsRoot q) ∧ S = similarityOrbit (diagTwo p q)} ∪
    {S | ∃ a b : ℝ,
      (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) ∧
        S = similarityOrbit (rotScaleTwo a b)}
theorem canonicalSolutionOrbits_def (f : Polynomial ℝ) :
    canonicalSolutionOrbits f =
      {S | ∃ p : ℝ, f.IsRoot p ∧ S = similarityOrbit (diagTwo p p)} ∪
        {S | ∃ p : ℝ, 2 ≤ f.rootMultiplicity p ∧ S = similarityOrbit (jordanTwo p)} ∪
        {S | ∃ p q : ℝ, (p < q ∧ f.IsRoot p ∧ f.IsRoot q) ∧ S = similarityOrbit (diagTwo p q)} ∪
        {S | ∃ a b : ℝ,
          (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) ∧
            S = similarityOrbit (rotScaleTwo a b)} := rfl
@[simp, grind =]
theorem mem_canonicalSolutionOrbits_iff {f : Polynomial ℝ} {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} :
    S ∈ canonicalSolutionOrbits f ↔
      (((∃ p : ℝ, f.IsRoot p ∧ S = similarityOrbit (diagTwo p p)) ∨
          (∃ p : ℝ, 2 ≤ f.rootMultiplicity p ∧ S = similarityOrbit (jordanTwo p))) ∨
        (∃ p q : ℝ, (p < q ∧ f.IsRoot p ∧ f.IsRoot q) ∧ S = similarityOrbit (diagTwo p q))) ∨
        (∃ a b : ℝ,
          (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) ∧
            S = similarityOrbit (rotScaleTwo a b)) := Iff.rfl
/-- For any nonzero real polynomial `f`, `⋃₀ canonicalSolutionOrbits f = scalarPolySolSet f`. -/
theorem sUnion_canonicalSolutionOrbits {f : Polynomial ℝ} (hf : f ≠ 0) :
    ⋃₀ canonicalSolutionOrbits f = scalarPolySolSet f := by
  rw [scalarPolySolSet_eq_biUnion_similarityOrbit hf]; ext A
  simp only [Set.mem_sUnion, mem_canonicalSolutionOrbits_iff, Set.mem_union, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨S, (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, q, hpq, rfl⟩) | ⟨a, b, hab, rfl⟩), hAS⟩
    exacts [Or.inl (Or.inl (Or.inl ⟨p, hp, hAS⟩)), Or.inl (Or.inl (Or.inr ⟨p, hp, hAS⟩)),
      Or.inl (Or.inr ⟨p, q, hpq, hAS⟩), Or.inr ⟨a, b, hab, hAS⟩]
  · rintro (((⟨p, hp, hAS⟩ | ⟨p, hp, hAS⟩) | ⟨p, q, hpq, hAS⟩) | ⟨a, b, hab, hAS⟩)
    exacts [⟨_, Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)), hAS⟩,
      ⟨_, Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)), hAS⟩,
      ⟨_, Or.inl (Or.inr ⟨p, q, hpq, rfl⟩), hAS⟩, ⟨_, Or.inr ⟨a, b, hab, rfl⟩, hAS⟩]
/-- For any monic real polynomial `f`, the union of `canonicalSolutionOrbits f` equals
`scalarPolySolSet f`. -/
theorem sUnion_canonicalSolutionOrbits_of_monic {f : Polynomial ℝ} (hf : f.Monic) :
    ⋃₀ canonicalSolutionOrbits f = scalarPolySolSet f := sUnion_canonicalSolutionOrbits hf.ne_zero

private theorem finite_setOf_isRoot {f : Polynomial ℝ} (hf : f ≠ 0) :
    {p : ℝ | f.IsRoot p}.Finite :=
  (Finset.finite_toSet f.roots.toFinset).subset fun _ hp ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hp))
private theorem finite_setOf_aeval_complex {f : Polynomial ℝ} (hf : f ≠ 0) :
    {z : ℝ × ℝ | Polynomial.aeval ((z.1 : ℂ) + Complex.I * z.2) f = 0}.Finite := by
  let fC : Polynomial ℂ := f.map (algebraMap ℝ ℂ)
  have hfC : fC ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hf
  have hroots : {w : ℂ | Polynomial.aeval w f = 0}.Finite :=
    (Finset.finite_toSet fC.roots.toFinset).subset fun w hw ↦ Finset.mem_coe.mpr <|
      Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hfC).mpr <| by
        rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact hw
  let φ : ℝ × ℝ → ℂ := fun z ↦ (z.1 : ℂ) + Complex.I * z.2
  have hφ_inj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
    Prod.ext (by simpa [φ] using congr_arg Complex.re h)
      (by simpa [φ] using congr_arg Complex.im h)
  exact hroots.preimage hφ_inj.injOn

/-- For any nonzero real polynomial `f`, `canonicalSolutionOrbits f` is finite. -/
theorem finite_canonicalSolutionOrbits {f : Polynomial ℝ} (hf : f ≠ 0) :
    (canonicalSolutionOrbits f).Finite := by
  rw [canonicalSolutionOrbits_def]
  have h1 : {S | ∃ p : ℝ, f.IsRoot p ∧ S = similarityOrbit (diagTwo p p)}.Finite :=
    ((finite_setOf_isRoot hf).image fun p ↦ similarityOrbit (diagTwo p p)).subset
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
  have h2 : {S | ∃ p : ℝ, 2 ≤ f.rootMultiplicity p ∧ S = similarityOrbit (jordanTwo p)}.Finite :=
    (((finite_setOf_isRoot hf).subset (t := {p : ℝ | 2 ≤ f.rootMultiplicity p}) fun p hp ↦
      (Polynomial.rootMultiplicity_pos hf).mp (Nat.lt_of_lt_of_le zero_lt_two hp)).image
        fun p ↦ similarityOrbit (jordanTwo p)).subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
  have h3 : {S | ∃ p q : ℝ, (p < q ∧ f.IsRoot p ∧ f.IsRoot q) ∧
      S = similarityOrbit (diagTwo p q)}.Finite :=
    (((finite_setOf_isRoot hf).prod (finite_setOf_isRoot hf)).image
      fun pq : ℝ × ℝ ↦ similarityOrbit (diagTwo pq.1 pq.2)).subset
      (by rintro _ ⟨p, q, ⟨_, hp, hq⟩, rfl⟩; exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩)
  have h4 : {S | ∃ a b : ℝ,
      (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) f = 0) ∧
        S = similarityOrbit (rotScaleTwo a b)}.Finite :=
    ((finite_setOf_aeval_complex hf).image
      fun ab : ℝ × ℝ ↦ similarityOrbit (rotScaleTwo ab.1 ab.2)).subset
      (by rintro _ ⟨a, b, ⟨_, hab⟩, rfl⟩; exact ⟨(a, b), hab, rfl⟩)
  exact ((h1.union h2).union h3).union h4

private theorem exists_similarityOrbit_of_mem_canonicalSolutionOrbits {f : Polynomial ℝ}
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hS : S ∈ canonicalSolutionOrbits f) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, S = similarityOrbit B := by
  rcases hS with (((⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨p, q, -, rfl⟩) | ⟨a, b, -, rfl⟩)
  exacts [⟨diagTwo p p, rfl⟩, ⟨jordanTwo p, rfl⟩, ⟨diagTwo p q, rfl⟩, ⟨rotScaleTwo a b, rfl⟩]
/-- Distinct orbits in `canonicalSolutionOrbits f` are pairwise disjoint. -/
theorem pairwiseDisjoint_canonicalSolutionOrbits (f : Polynomial ℝ) :
    (canonicalSolutionOrbits f).PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ hne
  obtain ⟨B₁, rfl⟩ := exists_similarityOrbit_of_mem_canonicalSolutionOrbits hS₁
  obtain ⟨B₂, rfl⟩ := exists_similarityOrbit_of_mem_canonicalSolutionOrbits hS₂
  exact disjoint_similarityOrbit_iff_not_isConj.mpr (mt similarityOrbit_eq_iff_isConj.mpr hne)
/-- For every real polynomial `f`, the solution set `scalarPolySolSet f` is σ-compact. -/
theorem isSigmaCompact_scalarPolySolSet (f : Polynomial ℝ) :
    IsSigmaCompact (scalarPolySolSet f) := by
  by_cases hf : f = 0
  · subst hf; rw [show scalarPolySolSet 0 = Set.univ by ext; simp]; exact isSigmaCompact_univ
  · rw [← sUnion_canonicalSolutionOrbits hf]
    refine isSigmaCompact_sUnion _ (finite_canonicalSolutionOrbits hf).countable fun S ↦ ?_
    obtain ⟨B, hB⟩ := exists_similarityOrbit_of_mem_canonicalSolutionOrbits S.2
    exact hB ▸ isSigmaCompact_similarityOrbit B
/-- Scoped `SigmaCompactSpace` instance on the subtype `↥(scalarPolySolSet f)`. -/
scoped instance instSigmaCompactSpaceScalarPolySolSet (f : Polynomial ℝ) :
    SigmaCompactSpace ↥(scalarPolySolSet f) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_scalarPolySolSet f)

private theorem ne_zero_of_forall_aeval_im_eq_zero {g : Polynomial ℝ}
    (hg : ∀ z : ℂ, Polynomial.aeval z g = 0 → z.im = 0) : g ≠ 0 := by
  rintro rfl; have hI : Complex.I.im = 0 := hg Complex.I (by simp); simp at hI
private theorem ne_zero_of_forall_aeval_im_ne_zero {h : Polynomial ℝ}
    (hh : ∀ z : ℂ, Polynomial.aeval z h = 0 → z.im ≠ 0) : h ≠ 0 := by
  rintro rfl; exact hh 0 (by simp) Complex.zero_im

private theorem not_isRoot_of_forall_aeval_im_ne_zero {h : Polynomial ℝ}
    (hh : ∀ z : ℂ, Polynomial.aeval z h = 0 → z.im ≠ 0) (p : ℝ) : ¬ h.IsRoot p := fun hp ↦ by
  have haeval := (Polynomial.aeval_algHom_apply (Algebra.ofId ℝ ℂ) p h).symm
  simp [hp.eq_zero] at haeval; exact hh (p : ℂ) haeval.symm (Complex.ofReal_im p)

private theorem scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal {h : Polynomial ℝ}
    (hh : ∀ z : ℂ, Polynomial.aeval z h = 0 → z.im ≠ 0) :
    scalarPolySolSet h =
      ⋃ (a : ℝ) (b : ℝ) (_ : 0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) h = 0),
        similarityOrbit (rotScaleTwo a b) := by
  have hh_ne : h ≠ 0 := ne_zero_of_forall_aeval_im_ne_zero hh
  have hno_real : ∀ p : ℝ, ¬ h.IsRoot p := not_isRoot_of_forall_aeval_im_ne_zero hh
  have hno_mult : ∀ p : ℝ, ¬ 2 ≤ h.rootMultiplicity p := fun p h2 ↦
    hno_real p ((Polynomial.rootMultiplicity_pos hh_ne).mp (Nat.lt_of_lt_of_le zero_lt_two h2))
  rw [scalarPolySolSet_eq_biUnion_similarityOrbit hh_ne]
  simp only [hno_real, hno_mult, and_false, Set.iUnion_false, Set.iUnion_empty, Set.empty_union]

private theorem scalarPolySolSet_eq_real_biUnion_of_real {g : Polynomial ℝ}
    (hg : ∀ z : ℂ, Polynomial.aeval z g = 0 → z.im = 0) :
    scalarPolySolSet g =
      (⋃ (p : ℝ) (_ : g.IsRoot p), similarityOrbit (diagTwo p p)) ∪
        (⋃ (p : ℝ) (_ : 2 ≤ g.rootMultiplicity p), similarityOrbit (jordanTwo p)) ∪
        (⋃ (p : ℝ) (q : ℝ) (_ : p < q ∧ g.IsRoot p ∧ g.IsRoot q),
          similarityOrbit (diagTwo p q)) := by
  have hg_ne : g ≠ 0 := ne_zero_of_forall_aeval_im_eq_zero hg
  have hno_complex : ∀ a b : ℝ, ¬ (0 < b ∧ Polynomial.aeval ((a : ℂ) + Complex.I * b) g = 0) :=
    fun a b ⟨hb, haeval⟩ ↦ hb.ne' (by simpa using hg ((a : ℂ) + Complex.I * b) haeval)
  rw [scalarPolySolSet_eq_biUnion_similarityOrbit hg_ne]
  simp only [hno_complex, Set.iUnion_false, Set.iUnion_empty, Set.union_empty]

/-- If every complex root of `g` is real and every complex root of `h` is non-real, then
`scalarPolySolSet (g * h)` equals `scalarPolySolSet g ∪ scalarPolySolSet h`. -/
theorem scalarPolySolSet_mul_eq_union_of_real_of_nonreal {g h : Polynomial ℝ}
    (hg : ∀ z : ℂ, Polynomial.aeval z g = 0 → z.im = 0)
    (hh : ∀ z : ℂ, Polynomial.aeval z h = 0 → z.im ≠ 0) :
    scalarPolySolSet (g * h) = scalarPolySolSet g ∪ scalarPolySolSet h := by
  have hg_ne : g ≠ 0 := ne_zero_of_forall_aeval_im_eq_zero hg
  have hh_ne : h ≠ 0 := ne_zero_of_forall_aeval_im_ne_zero hh
  have hgh_ne : g * h ≠ 0 := mul_ne_zero hg_ne hh_ne
  have hno_real : ∀ p : ℝ, ¬ h.IsRoot p := not_isRoot_of_forall_aeval_im_ne_zero hh
  have hroot_iff : ∀ p : ℝ, (g * h).IsRoot p ↔ g.IsRoot p := fun p ↦ by
    rw [Polynomial.IsRoot, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
    exact or_iff_left (hno_real p)
  have hmult_eq : ∀ p : ℝ, (g * h).rootMultiplicity p = g.rootMultiplicity p := fun p ↦ by
    rw [Polynomial.rootMultiplicity_mul hgh_ne, Polynomial.rootMultiplicity_eq_zero (hno_real p),
      add_zero]
  have haeval_iff : ∀ a b : ℝ, 0 < b →
      (Polynomial.aeval ((a : ℂ) + Complex.I * b) (g * h) = 0 ↔
        Polynomial.aeval ((a : ℂ) + Complex.I * b) h = 0) := fun a b hb ↦ by
    have hg_nz : Polynomial.aeval ((a : ℂ) + Complex.I * b) g ≠ 0 := fun hz ↦
      hb.ne' (by simpa using hg _ hz)
    rw [map_mul, mul_eq_zero]; exact ⟨fun h0 ↦ h0.resolve_left hg_nz, Or.inr⟩
  rw [scalarPolySolSet_eq_biUnion_similarityOrbit hgh_ne,
    scalarPolySolSet_eq_real_biUnion_of_real hg,
    scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal hh]
  simp only [hroot_iff, hmult_eq]; congr 1; ext A; simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun a ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
    and_congr_right fun hb ↦ haeval_iff a b hb

/-- If every complex root of `g` is real and every complex root of `h` is non-real, then
`scalarPolySolSet g` and `scalarPolySolSet h` are disjoint. -/
theorem disjoint_scalarPolySolSet_of_real_of_nonreal {g h : Polynomial ℝ}
    (hg : ∀ z : ℂ, Polynomial.aeval z g = 0 → z.im = 0)
    (hh : ∀ z : ℂ, Polynomial.aeval z h = 0 → z.im ≠ 0) :
    Disjoint (scalarPolySolSet g) (scalarPolySolSet h) := by
  rw [scalarPolySolSet_eq_real_biUnion_of_real hg,
    scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal hh]
  refine Set.disjoint_left.mpr fun A hAg hAh ↦ ?_
  obtain ⟨a, hAh'⟩ := Set.mem_iUnion.mp hAh
  obtain ⟨b, ⟨hb, -⟩, hArot⟩ := Set.mem_iUnion₂.mp hAh'
  rcases hAg with ((hAd1 | hAj) | hAd2)
  · obtain ⟨p, -, hAmem⟩ := Set.mem_iUnion₂.mp hAd1
    exact Set.disjoint_left.mp
      (disjoint_similarityOrbit_diagTwo_self_rotScaleTwo hb.ne') hAmem hArot
  · obtain ⟨p, -, hAmem⟩ := Set.mem_iUnion₂.mp hAj
    exact Set.disjoint_left.mp (disjoint_similarityOrbit_jordanTwo_rotScaleTwo hb.ne') hAmem hArot
  · obtain ⟨p, hAd2'⟩ := Set.mem_iUnion.mp hAd2
    obtain ⟨q, -, hAmem⟩ := Set.mem_iUnion₂.mp hAd2'
    exact Set.disjoint_left.mp
      (disjoint_similarityOrbit_diagTwo_rotScaleTwo p q hb.ne') hAmem hArot

/-- If every complex root of the finite product `∏ i, h i` is non-real, then
`scalarPolySolSet (∏ i, h i)` equals the union `⋃ i, scalarPolySolSet (h i)`. -/
theorem scalarPolySolSet_prod_eq_iUnion_of_nonreal {k : ℕ} {h : Fin k → Polynomial ℝ}
    (hh_nonreal : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 → z.im ≠ 0) :
    scalarPolySolSet (∏ i, h i) = ⋃ i, scalarPolySolSet (h i) := by
  have hi_nonreal : ∀ i : Fin k, ∀ z : ℂ, Polynomial.aeval z (h i) = 0 → z.im ≠ 0 :=
    fun i z hz ↦ hh_nonreal z (map_prod (Polynomial.aeval z) h Finset.univ ▸
      Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rw [scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal hh_nonreal]
  ext A; simp only [Set.mem_iUnion, exists_prop]; constructor
  · rintro ⟨a, b, ⟨hb, hprod⟩, hA⟩
    rw [map_prod, Finset.prod_eq_zero_iff] at hprod; obtain ⟨i, -, hi⟩ := hprod
    refine ⟨i, ?_⟩; rw [scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal (hi_nonreal i)]
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion₂.mpr ⟨b, ⟨hb, hi⟩, hA⟩⟩
  · rintro ⟨i, hAi⟩
    rw [scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal (hi_nonreal i)] at hAi
    obtain ⟨a, hAi'⟩ := Set.mem_iUnion.mp hAi
    obtain ⟨b, ⟨hb, hi⟩, hA⟩ := Set.mem_iUnion₂.mp hAi'
    exact ⟨a, b, ⟨hb, map_prod (Polynomial.aeval ((a : ℂ) + Complex.I * b)) h Finset.univ ▸
      Finset.prod_eq_zero (Finset.mem_univ i) hi⟩, hA⟩

/-- If every complex root of `∏ i, h i` is non-real and has multiplicity at most `1`, then the
solution sets `scalarPolySolSet (h i)` are pairwise disjoint. -/
theorem pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_rootMultiplicity_le_one {k : ℕ}
    {h : Fin k → Polynomial ℝ}
    (hh_nonreal : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 → z.im ≠ 0)
    (hh_simple : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 →
      ((∏ i, h i).map (algebraMap ℝ ℂ)).rootMultiplicity z ≤ 1) :
    Set.PairwiseDisjoint Set.univ (fun i ↦ scalarPolySolSet (h i)) := by
  have hi_nonreal : ∀ i : Fin k, ∀ z : ℂ, Polynomial.aeval z (h i) = 0 → z.im ≠ 0 :=
    fun i z hz ↦ hh_nonreal z (map_prod (Polynomial.aeval z) h Finset.univ ▸
      Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have hC_ne : ((∏ i, h i).map (algebraMap ℝ ℂ)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr
      (ne_zero_of_forall_aeval_im_ne_zero hh_nonreal)
  intro i _ j _ hij; change Disjoint (scalarPolySolSet (h i)) (scalarPolySolSet (h j))
  rw [scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal (hi_nonreal i),
    scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal (hi_nonreal j)]
  refine Set.disjoint_left.mpr fun A hAi hAj ↦ ?_
  obtain ⟨a₁, hAi'⟩ := Set.mem_iUnion.mp hAi
  obtain ⟨b₁, ⟨hb₁, hzi⟩, hA₁⟩ := Set.mem_iUnion₂.mp hAi'
  obtain ⟨a₂, hAj'⟩ := Set.mem_iUnion.mp hAj
  obtain ⟨b₂, ⟨hb₂, hzj⟩, hA₂⟩ := Set.mem_iUnion₂.mp hAj'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj <| (isConj_rotScaleTwo_iff_of_pos hb₁ hb₂).mp <|
    (mem_similarityOrbit_iff_isConj.mp hA₁).trans (mem_similarityOrbit_iff_isConj.mp hA₂).symm
  let z : ℂ := (a₁ : ℂ) + Complex.I * b₁
  let hC : Fin k → Polynomial ℂ := fun m ↦ (h m).map (algebraMap ℝ ℂ)
  have hprodC : (∏ m, h m).map (algebraMap ℝ ℂ) = ∏ m, hC m := Polynomial.map_prod _ _ _
  have hfac : ∏ m, hC m = hC i * (hC j * ∏ m ∈ (Finset.univ.erase i).erase j, hC m) := by
    rw [← Finset.mul_prod_erase Finset.univ hC (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) hC
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hfac_ne : hC i * (hC j * ∏ m ∈ (Finset.univ.erase i).erase j, hC m) ≠ 0 := by
    rwa [← hfac, ← hprodC]
  have htail_ne : hC j * ∏ m ∈ (Finset.univ.erase i).erase j, hC m ≠ 0 :=
    right_ne_zero_of_mul hfac_ne
  have hmi : 1 ≤ (hC i).rootMultiplicity z := (Polynomial.rootMultiplicity_pos
    (left_ne_zero_of_mul hfac_ne)).mpr (by rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap])
  have hmj : 1 ≤ (hC j).rootMultiplicity z := (Polynomial.rootMultiplicity_pos
    (left_ne_zero_of_mul htail_ne)).mpr (by rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap])
  have hz_prod : Polynomial.aeval z (∏ m, h m) = 0 :=
    map_prod (Polynomial.aeval z) h Finset.univ ▸ Finset.prod_eq_zero (Finset.mem_univ i) hzi
  have hle1 := hh_simple z hz_prod
  rw [hprodC, hfac, Polynomial.rootMultiplicity_mul hfac_ne,
    Polynomial.rootMultiplicity_mul htail_ne] at hle1
  omega

/-- Combined equality and pairwise disjointness for `scalarPolySolSet (∏ i, h i)` under root
multiplicity at most `1`. -/
theorem scalarPolySolSet_prod_of_nonreal_of_rootMultiplicity_le_one {k : ℕ}
    {h : Fin k → Polynomial ℝ}
    (hh_nonreal : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 → z.im ≠ 0)
    (hh_simple : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 →
      ((∏ i, h i).map (algebraMap ℝ ℂ)).rootMultiplicity z ≤ 1) :
    scalarPolySolSet (∏ i, h i) = (⋃ i, scalarPolySolSet (h i)) ∧
      Set.PairwiseDisjoint Set.univ (fun i ↦ scalarPolySolSet (h i)) :=
  ⟨scalarPolySolSet_prod_eq_iUnion_of_nonreal hh_nonreal,
    pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_rootMultiplicity_le_one hh_nonreal hh_simple⟩
private theorem rootMultiplicity_le_one_of_separable {F : Type*} [Field F] {P : Polynomial F}
    (hsep : P.Separable) (z : F) : P.rootMultiplicity z ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · by_contra! hgt; obtain ⟨hr1, hr2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).mp hgt
    exact Polynomial.not_isUnit_X_sub_C z
      (hsep.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hr1) (Polynomial.dvd_iff_isRoot.mpr hr2))
/-- If every complex root of `∏ i, h i` is non-real and `(∏ i, h i).map (algebraMap ℝ ℂ)` is
separable, then the solution sets `scalarPolySolSet (h i)` are pairwise disjoint. -/
theorem pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_separable {k : ℕ} {h : Fin k → Polynomial ℝ}
    (hh_nonreal : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 → z.im ≠ 0)
    (hh_simple : ((∏ i, h i).map (algebraMap ℝ ℂ)).Separable) :
    Set.PairwiseDisjoint Set.univ (fun i ↦ scalarPolySolSet (h i)) :=
  pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_rootMultiplicity_le_one hh_nonreal
    fun z _ ↦ rootMultiplicity_le_one_of_separable hh_simple z
/-- Combined equality and pairwise disjointness for `scalarPolySolSet (∏ i, h i)` under
separability. -/
theorem scalarPolySolSet_prod_of_nonreal_of_separable {k : ℕ} {h : Fin k → Polynomial ℝ}
    (hh_nonreal : ∀ z : ℂ, Polynomial.aeval z (∏ i, h i) = 0 → z.im ≠ 0)
    (hh_simple : ((∏ i, h i).map (algebraMap ℝ ℂ)).Separable) :
    scalarPolySolSet (∏ i, h i) = (⋃ i, scalarPolySolSet (h i)) ∧
      Set.PairwiseDisjoint Set.univ (fun i ↦ scalarPolySolSet (h i)) :=
  ⟨scalarPolySolSet_prod_eq_iUnion_of_nonreal hh_nonreal,
    pairwiseDisjoint_scalarPolySolSet_of_nonreal_of_separable hh_nonreal hh_simple⟩
/-- For `1 ≤ k` and `r : Polynomial ℝ` with only non-real complex roots,
`scalarPolySolSet (r ^ k) = scalarPolySolSet r`. -/
theorem scalarPolySolSet_pow_eq_of_nonreal {r : Polynomial ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hr : ∀ z : ℂ, Polynomial.aeval z r = 0 → z.im ≠ 0) :
    scalarPolySolSet (r ^ k) = scalarPolySolSet r := by
  have hrk : ∀ z : ℂ, Polynomial.aeval z (r ^ k) = 0 → z.im ≠ 0 := fun z hz ↦ by
    rw [map_pow, pow_eq_zero_iff (by omega : k ≠ 0)] at hz; exact hr z hz
  rw [scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal hrk,
    scalarPolySolSet_eq_rotScaleTwo_biUnion_of_nonreal hr]
  ext A; simp [pow_eq_zero_iff (by omega : k ≠ 0)]
end OrbitDecompositionAndCorollaries
end Papers.arxiv_2506_07689
