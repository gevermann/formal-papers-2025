module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2508_15348.OperatorSystemLifts

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Infinite-Dimensional Counterexample to Unrestricted Minimal Operator System Lifts

Constructs an explicit infinite-dimensional counterexample to two claims in Section 3 of Markus
Dannemüller and Tim Netzer, *Lifts of Operator Systems* (`arXiv:2508.15348v1`), when no
finite-dimensionality assumption is placed on either the domain cone or the target operator system:

1. **Failure of algebraic matrix-conic generation for `(C^min)_2`** (`line 174`): On the real
   polynomial space `Polynomial ℝ` with the proper cone `unitIntervalNonnegPolyCone` of polynomials
   nonnegative on `[0, 1]`, the $2 \times 2$ Hermitian moment matrix
   $$\begin{pmatrix} X^2 & X \\ X & 1 \end{pmatrix}$$
   lies in `(minimalOpSys unitIntervalNonnegPolyCone _).cone 2` (proved via Bernstein polynomial
   approximations), yet does not lie in the algebraic conic hull of pure positive tensors
   `c ⊗ₜ P` (`c ∈ C`, `P` PSD).
2. **Failure of the unrestricted minimal lift criterion** (`\label{cor:minlift}`, `lines 176–182`):
   Taking `T = minimalOpSys l1Cone isProperCone_l1Cone` on the `ℓ¹`-cone space
   `L1ConeSpace := ℝ × (unitIntervalPolyGen →₀ ℝ)`, all hypotheses of `\label{cor:minlift}` hold
   for the generating set `unitIntervalPolyGen` via `alphaGen` and `l1ToPoly`, yet
   `minimalOpSys unitIntervalNonnegPolyCone _` admits no `T`-lift over any real vector space `Z`.
   The obstruction combines finite-dimensional polyhedrality (via Minkowski–Weyl duality on the
   finite-dimensional span of the four matrix components of a putative lift of `momentTwoMatrix`)
   with the infinitude of `[0, 1]`.

## Main declarations

Inside `namespace Papers.arxiv_2508_15348.OperatorSystem`:

- **Polynomial cone on `[0, 1]`**: `unitIntervalNonnegPolyCone`,
  `isProperCone_unitIntervalNonnegPolyCone`, `unitIntervalPolyGen`, `hull_unitIntervalPolyGen`.
- **Refutation of algebraic generation at level 2**: `momentTwoMatrix`,
  `momentTwoMatrix_mem_minimalOpSys`, `momentTwoMatrix_notMem_algTensorCone`.
- **Infinite-dimensional `ℓ¹`-cone target**: `L1ConeSpace`, `l1Cone`, `isProperCone_l1Cone`,
  `l1ToPoly`, `l1ToPoly_maps_l1Cone`, `alphaGen`, `l1ToPoly_alphaGen`.
- **Refutation of unrestricted minimal lifts**: `cor_minlift_hypotheses_hold`,
  `not_exists_lift_unitIntervalPoly_to_l1Cone`,
  `not_exists_subspace_lift_unitIntervalPoly_to_l1Cone`,
  `not_hasOpSysLift_unitIntervalPoly_to_l1Cone`, `cor_minlift_unrestricted_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.15348v1`):

- Section 3 discussion of minimal operator system generation (`line 174`): refuted in infinite
  dimensions by `momentTwoMatrix_mem_minimalOpSys` and `momentTwoMatrix_notMem_algTensorCone`.
- `\label{cor:minlift}` (`lines 176–182`): refuted without finite-dimensionality hypotheses by
  `cor_minlift_hypotheses_hold`, `not_exists_lift_unitIntervalPoly_to_l1Cone`,
  `not_exists_subspace_lift_unitIntervalPoly_to_l1Cone`,
  `not_hasOpSysLift_unitIntervalPoly_to_l1Cone`, and `cor_minlift_unrestricted_counterexample`.

## Formalization Notes

In `arXiv:2508.15348v1`, `\label{cor:minlift}` and the preceding paragraph (`line 174`) are stated
without a finite-dimensionality hypothesis on the cone `C` or the target space `Y`. Both fail in
infinite dimensions in the finest locally convex topology, as established here on `Polynomial ℝ`
and `L1ConeSpace`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_15348.OperatorSystem

open Set Function Matrix OperatorSpace
open scoped TensorProduct ComplexOrder

/-! ### Section 1: Basis Coordinates, Polynomial Evaluation, and Rank-1 Congruences -/

section Helpers

private def polyEvalLinear (x : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ := (Polynomial.aeval x).toLinearMap

private lemma polyEvalLinear_apply (x : ℝ) (p : Polynomial ℝ) : polyEvalLinear x p = p.eval x := by
  rw [polyEvalLinear, AlgHom.toLinearMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]

private def matE00 : HermitianMat 2 :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def matE11 : HermitianMat 2 :=
  ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def matSym01 : HermitianMat 2 :=
  ⟨Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def matSkew01 : HermitianMat 2 :=
  ⟨Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def coord00 : HermitianMat 2 →ₗ[ℝ] ℝ where
  toFun A := (A.val 0 0).re
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def coord11 : HermitianMat 2 →ₗ[ℝ] ℝ where
  toFun A := (A.val 1 1).re
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def coordRe01 : HermitianMat 2 →ₗ[ℝ] ℝ where
  toFun A := (A.val 0 1).re
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def coordIm01 : HermitianMat 2 →ₗ[ℝ] ℝ where
  toFun A := (A.val 0 1).im
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma coord00_apply (A : HermitianMat 2) : coord00 A = (A.val 0 0).re := rfl
private lemma coord11_apply (A : HermitianMat 2) : coord11 A = (A.val 1 1).re := rfl
private lemma coordRe01_apply (A : HermitianMat 2) : coordRe01 A = (A.val 0 1).re := rfl
private lemma coordIm01_apply (A : HermitianMat 2) : coordIm01 A = (A.val 0 1).im := rfl

private lemma hermitianMat_two_im_diag (A : HermitianMat 2) (i : Fin 2) :
    (A.val i i).im = 0 := by
  have h := congr_arg Complex.im (show star (A.val i i) = A.val i i by
    simpa using congr_fun (congr_fun A.2.star_eq i) i)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

private lemma hermitianMat_two_decomp (A : HermitianMat 2) :
    A = coord00 A • matE00 + coord11 A • matE11 +
      coordRe01 A • matSym01 + coordIm01 A • matSkew01 := by
  have h10 : star (A.val 0 1) = A.val 1 0 := by
    simpa using congr_fun (congr_fun A.2.star_eq 1) 0
  have hre10 : (A.val 1 0).re = (A.val 0 1).re := by simpa using congr_arg Complex.re h10.symm
  have him10 : (A.val 1 0).im = -(A.val 0 1).im := by simpa using congr_arg Complex.im h10.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [matE00, matE11, matSym01, matSkew01, coord00_apply, coord11_apply, coordRe01_apply,
      coordIm01_apply, hermitianMat_two_im_diag A 0, hermitianMat_two_im_diag A 1, hre10, him10]

private def tensorCoord {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : HermitianMat 2 →ₗ[ℝ] ℝ) : (Z ⊗[ℝ] HermitianMat 2) →ₗ[ℝ] Z :=
  (TensorProduct.rid ℝ Z).toLinearMap.comp (LinearMap.lTensor Z f)

private lemma tensorCoord_tmul {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : HermitianMat 2 →ₗ[ℝ] ℝ) (z : Z) (A : HermitianMat 2) :
    tensorCoord f (z ⊗ₜ[ℝ] A) = f A • z := rfl

private lemma tensor_hermitianMat_two_decomp {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (B : Z ⊗[ℝ] HermitianMat 2) :
    B = tensorCoord coord00 B ⊗ₜ[ℝ] matE00 + tensorCoord coord11 B ⊗ₜ[ℝ] matE11 +
      tensorCoord coordRe01 B ⊗ₜ[ℝ] matSym01 + tensorCoord coordIm01 B ⊗ₜ[ℝ] matSkew01 := by
  induction B using TensorProduct.inductionOn with
  | tmul z A =>
    simp only [tensorCoord_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
    exact congrArg (z ⊗ₜ[ℝ] ·) (hermitianMat_two_decomp A)
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul]; conv_lhs => rw [hx, hy]
    abel

private def rankOneMat (r : ℝ) : HermitianMat 2 := r ^ 2 • matE00 + r • matSym01 + matE11

private lemma posSemidef_rankOneMat (r : ℝ) : (rankOneMat r).val.PosSemidef := by
  let u : Fin 2 → ℂ := fun i ↦ if i = 0 then (r : ℂ) else 1
  have hval : (rankOneMat r).val = Matrix.vecMulVec u (star u) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rankOneMat, matE00, matSym01, matE11, Matrix.vecMulVec_apply, u, sq, Complex.real_smul]
  rw [hval]; exact Matrix.posSemidef_vecMulVec_self_star u

private def congrVec (x : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else -(x : ℂ)

private lemma hermitianMatOneEquiv_congrVec (x : ℝ) (A : HermitianMat 2) :
    hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) A) =
      (A.val 0 0).re - 2 * (A.val 0 1).re * x + (A.val 1 1).re * x ^ 2 := by
  have h10 : (A.val 1 0).re = (A.val 0 1).re := by
    simpa using congr_arg Complex.re (show A.val 1 0 = star (A.val 0 1) by
      simpa using (congr_fun (congr_fun A.2.star_eq 1) 0).symm)
  simp only [hermitianMatOneEquiv_apply, Matrix.hermitianCongr_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, congrVec, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, mul_one, Complex.star_def, map_one, map_neg,
    Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    neg_zero, h10]
  ring

private lemma levelOneEquiv_matrixAmplify {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (a : U ⊗[ℝ] HermitianMat 1) :
    levelOneEquiv V (matrixAmplify f 1 a) = f (levelOneEquiv U a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x A => simp
  | add x y hx hy => simp [map_add, hx, hy]

end Helpers

/-! ### Section 2: Nonnegative Polynomial Cone on `[0, 1]` and Bounded Generating Set -/

section UnitIntervalPolyCone

/-- The pointed convex cone of real polynomials nonnegative on `[0, 1]`. -/
def unitIntervalNonnegPolyCone : PointedCone ℝ (Polynomial ℝ) where
  carrier := {p | ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x}
  zero_mem' x _ := by simp
  add_mem' hp hq x hx := by rw [Polynomial.eval_add]; exact add_nonneg (hp x hx) (hq x hx)
  smul_mem' c p hp x hx := by
    change 0 ≤ ((c : ℝ) • p).eval x
    rw [Polynomial.eval_smul, smul_eq_mul]; exact mul_nonneg c.2 (hp x hx)

lemma unitIntervalNonnegPolyCone_def :
    (unitIntervalNonnegPolyCone : Set (Polynomial ℝ)) =
      {p | ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x} := rfl

@[simp, grind =] lemma mem_unitIntervalNonnegPolyCone {p : Polynomial ℝ} :
    p ∈ unitIntervalNonnegPolyCone ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := Iff.rfl

/-- `unitIntervalNonnegPolyCone` is a proper convex cone in `Polynomial ℝ` equipped with
`TauCeti.finestLocallyConvexTopology`. -/
theorem isProperCone_unitIntervalNonnegPolyCone : unitIntervalNonnegPolyCone.IsProperCone := by
  rw [PointedCone.isProperCone_iff]
  refine ⟨fun p hp hnp ↦ ?_, ?_, ⟨(1 : Polynomial ℝ), ?_⟩⟩
  · refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).mono fun x hx ↦ ?_)
    have h1 : 0 ≤ p.eval x := hp x hx
    have h2 : 0 ≤ (-p).eval x := hnp x hx
    rw [Polynomial.eval_neg] at h2; exact le_antisymm (neg_nonneg.mp h2) h1
  · let _ : TopologicalSpace (Polynomial ℝ) := TauCeti.finestLocallyConvexTopology (Polynomial ℝ)
    have hset : (unitIntervalNonnegPolyCone : Set (Polynomial ℝ)) =
        ⋂ x : Set.Icc (0 : ℝ) 1, (polyEvalLinear x.1) ⁻¹' Set.Ici 0 := by
      ext p
      simp only [SetLike.mem_coe, mem_unitIntervalNonnegPolyCone, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ici, polyEvalLinear_apply, Subtype.forall]
    rw [hset]
    exact isClosed_iInter fun x ↦
      isClosed_Ici.preimage (continuous_linearMap_finestLocallyConvexTopology (polyEvalLinear x.1))
  · rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore
      unitIntervalNonnegPolyCone.convex]
    intro p
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr zero_le_one) p.continuous.continuousOn
    let M : ℝ := |p.eval x₀| + 1
    have hM : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hM, fun x hx ↦ ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]
    have hmul : 0 ≤ M * (1 + M⁻¹ * p.eval x) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      have hle : p.eval x₀ ≤ p.eval x := hmin hx
      dsimp only [M]; linarith [hle, neg_abs_le (p.eval x₀)]
    exact nonneg_of_mul_nonneg_right hmul hM

/-- The bounded generating set `{p ∈ C | ∀ x ∈ [0, 1], p(x) ≤ 1}` for
`unitIntervalNonnegPolyCone`. -/
def unitIntervalPolyGen : Set (Polynomial ℝ) :=
  {p | p ∈ unitIntervalNonnegPolyCone ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ≤ 1}

lemma unitIntervalPolyGen_def :
    unitIntervalPolyGen =
      {p | p ∈ unitIntervalNonnegPolyCone ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ≤ 1} := rfl

@[simp, grind =] lemma mem_unitIntervalPolyGen {p : Polynomial ℝ} :
    p ∈ unitIntervalPolyGen ↔
      p ∈ unitIntervalNonnegPolyCone ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ≤ 1 := Iff.rfl

/-- `unitIntervalPolyGen` generates `unitIntervalNonnegPolyCone` as a pointed convex cone. -/
theorem hull_unitIntervalPolyGen :
    PointedCone.hull ℝ unitIntervalPolyGen = unitIntervalNonnegPolyCone := by
  refine le_antisymm (Submodule.span_le.mpr fun p hp ↦ hp.1) fun p hp ↦ ?_
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) p.continuous.continuousOn
  let M : ℝ := p.eval x₀ + 1
  have hM : 0 < M := by linarith [hp x₀ hx₀]
  have hq : M⁻¹ • p ∈ unitIntervalPolyGen := by
    refine ⟨unitIntervalNonnegPolyCone.smul_mem (inv_pos.mpr hM).le hp, fun x hx ↦ ?_⟩
    rw [Polynomial.eval_smul, smul_eq_mul, inv_mul_le_iff₀ hM, mul_one]
    have hle : p.eval x ≤ p.eval x₀ := hmax hx
    dsimp only [M]; linarith [hle]
  rw [show p = M • (M⁻¹ • p) by rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]]
  exact PointedCone.smul_mem _ hM.le (PointedCone.subset_hull hq)

end UnitIntervalPolyCone

/-! ### Section 3: Refutation of Algebraic Matrix-Conic Generation at Level 2 -/

section MomentTwoMatrix

/-- The $2 \times 2$ Hermitian polynomial matrix
$\begin{pmatrix} X^2 & X \\ X & 1 \end{pmatrix}$ in `Polynomial ℝ ⊗[ℝ] HermitianMat 2`. -/
def momentTwoMatrix : Polynomial ℝ ⊗[ℝ] HermitianMat 2 :=
  (Polynomial.X ^ 2) ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0, by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩ +
  Polynomial.X ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0, by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩ +
  (1 : Polynomial ℝ) ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0, by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩

lemma momentTwoMatrix_def :
    momentTwoMatrix =
      (Polynomial.X ^ 2) ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0, by
          ext i j; fin_cases i <;> fin_cases j <;> simp⟩ +
      Polynomial.X ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0, by
          ext i j; fin_cases i <;> fin_cases j <;> simp⟩ +
      (1 : Polynomial ℝ) ⊗ₜ[ℝ] ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0, by
          ext i j; fin_cases i <;> fin_cases j <;> simp⟩ := rfl

private lemma momentTwoMatrix_eq_basis :
    momentTwoMatrix =
      (Polynomial.X ^ 2) ⊗ₜ[ℝ] matE00 + Polynomial.X ⊗ₜ[ℝ] matSym01 +
        (1 : Polynomial ℝ) ⊗ₜ[ℝ] matE11 := rfl

private lemma levelOneEquiv_congrVec_momentTwoMatrix (x : ℝ) :
    levelOneEquiv (Polynomial ℝ)
        (LinearMap.lTensor (Polynomial ℝ) (Matrix.hermitianCongr (congrVec x)) momentTwoMatrix) =
      (Polynomial.X - Polynomial.C x) ^ 2 := by
  rw [momentTwoMatrix_eq_basis, map_add, map_add, map_add, map_add,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  have h00 : hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matE00) = 1 := by
    rw [hermitianMatOneEquiv_congrVec]; simp [matE00]
  have h01 : hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matSym01) = -2 * x := by
    rw [hermitianMatOneEquiv_congrVec]; simp [matSym01]
  have h11 : hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matE11) = x ^ 2 := by
    rw [hermitianMatOneEquiv_congrVec]; simp [matE11]
  change hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matE00) • Polynomial.X ^ 2 +
      hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matSym01) • Polynomial.X +
      hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) matE11) • (1 : Polynomial ℝ) = _
  rw [h00, h01, h11]
  simp only [one_smul, Polynomial.smul_eq_C_mul, mul_one, map_mul, map_neg, map_ofNat, map_pow]
  ring

private lemma bernsteinPolynomial_mem_cone (m j : ℕ) :
    bernsteinPolynomial ℝ m j ∈ unitIntervalNonnegPolyCone := by
  intro x hx
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 j))
    (pow_nonneg (sub_nonneg.mpr hx.2) (m - j))

private lemma bernstein_approx_eq (n : ℕ) :
    let m : ℕ := n + 1
    (∑ j ∈ Finset.range (m + 1),
        bernsteinPolynomial ℝ m j ⊗ₜ[ℝ] rankOneMat ((j : ℝ) / (m : ℝ))) =
      momentTwoMatrix +
        ((m : ℝ)⁻¹) • ((Polynomial.X * (1 - Polynomial.X)) ⊗ₜ[ℝ] matE00) := by
  intro m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h0 : (∑ j ∈ Finset.range (m + 1), bernsteinPolynomial ℝ m j) = 1 :=
    bernsteinPolynomial.sum ℝ m
  have h1 : (∑ j ∈ Finset.range (m + 1),
      ((j : ℝ) / (m : ℝ)) • bernsteinPolynomial ℝ m j) = Polynomial.X := by
    calc
      (∑ j ∈ Finset.range (m + 1), ((j : ℝ) / (m : ℝ)) • bernsteinPolynomial ℝ m j)
          = (m : ℝ)⁻¹ • ∑ j ∈ Finset.range (m + 1), j • bernsteinPolynomial ℝ m j := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul]
      _ = (m : ℝ)⁻¹ • (m • Polynomial.X) := by rw [bernsteinPolynomial.sum_smul]
      _ = Polynomial.X := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have h2 : (∑ j ∈ Finset.range (m + 1),
      (((j : ℝ) / (m : ℝ)) ^ 2) • bernsteinPolynomial ℝ m j) =
      Polynomial.X ^ 2 + (m : ℝ)⁻¹ • (Polynomial.X * (1 - Polynomial.X)) := by
    have hsq : ∀ j : ℕ, ((j : ℝ) ^ 2) • bernsteinPolynomial ℝ m j =
        (j * (j - 1)) • bernsteinPolynomial ℝ m j + j • bernsteinPolynomial ℝ m j := fun j ↦ by
      rw [← add_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; congr 1
      cases j with
      | zero => simp
      | succ k => push_cast; ring
    have hsum_sq : (∑ j ∈ Finset.range (m + 1), ((j : ℝ) ^ 2) • bernsteinPolynomial ℝ m j) =
        (m * (m - 1)) • Polynomial.X ^ 2 + m • Polynomial.X := by
      simp_rw [hsq, Finset.sum_add_distrib, bernsteinPolynomial.sum_mul_smul,
        bernsteinPolynomial.sum_smul]
    have hdiv : (∑ j ∈ Finset.range (m + 1),
        (((j : ℝ) / (m : ℝ)) ^ 2) • bernsteinPolynomial ℝ m j) =
        ((m : ℝ) ^ 2)⁻¹ •
          ∑ j ∈ Finset.range (m + 1), ((j : ℝ) ^ 2) • bernsteinPolynomial ℝ m j := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, div_pow, div_eq_inv_mul]
    rw [hdiv, hsum_sq, smul_add, ← Nat.cast_smul_eq_nsmul ℝ (m * (m - 1)),
      ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, smul_smul]
    have hcoeff1 : ((m : ℝ) ^ 2)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) = 1 - (m : ℝ)⁻¹ := by
      have hm_sub : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by simp [m]
      rw [hm_sub]; field_simp [hm_ne]
    have hcoeff2 : ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) = (m : ℝ)⁻¹ := by field_simp [hm_ne]
    rw [hcoeff1, hcoeff2, sub_smul, one_smul, mul_sub, mul_one, smul_sub, ← sq]; abel
  have hexpand : ∀ j : ℕ,
      bernsteinPolynomial ℝ m j ⊗ₜ[ℝ] rankOneMat ((j : ℝ) / (m : ℝ)) =
        (((j : ℝ) / (m : ℝ)) ^ 2 • bernsteinPolynomial ℝ m j) ⊗ₜ[ℝ] matE00 +
        (((j : ℝ) / (m : ℝ)) • bernsteinPolynomial ℝ m j) ⊗ₜ[ℝ] matSym01 +
        bernsteinPolynomial ℝ m j ⊗ₜ[ℝ] matE11 := fun j ↦ by
    simp only [rankOneMat, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  simp_rw [hexpand, Finset.sum_add_distrib, ← TensorProduct.sum_tmul, h2, h1, h0]
  rw [TensorProduct.add_tmul, TensorProduct.smul_tmul', momentTwoMatrix_eq_basis]; abel

/-- The moment matrix `momentTwoMatrix` lies in the level-2 cone of the minimal operator system
over `unitIntervalNonnegPolyCone`. -/
theorem momentTwoMatrix_mem_minimalOpSys :
    momentTwoMatrix ∈
      (minimalOpSys unitIntervalNonnegPolyCone isProperCone_unitIntervalNonnegPolyCone).cone 2 := by
  rw [mem_minimalOpSys_cone]; intro φ hφ
  set a₀ : ℝ := (dualTensorEquiv (Polynomial ℝ) 2).symm φ momentTwoMatrix
  set b₀ : ℝ := (dualTensorEquiv (Polynomial ℝ) 2).symm φ
    ((Polynomial.X * (1 - Polynomial.X)) ⊗ₜ[ℝ] matE00)
  have happrox : ∀ n : ℕ, 0 ≤ a₀ + ((n + 1 : ℕ) : ℝ)⁻¹ * b₀ := fun n ↦ by
    have hsum_nonneg : 0 ≤ (dualTensorEquiv (Polynomial ℝ) 2).symm φ
        (∑ j ∈ Finset.range ((n + 1) + 1),
          bernsteinPolynomial ℝ (n + 1) j ⊗ₜ[ℝ] rankOneMat ((j : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
      rw [map_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [dualTensorEquiv_symm_tmul]
      exact (hermitianMat_posSemidef_iff_forall_pairing _).mp
        (hφ _ (bernsteinPolynomial_mem_cone (n + 1) j)) _ (posSemidef_rankOneMat _)
    rw [bernstein_approx_eq n, map_add, map_smul, smul_eq_mul] at hsum_nonneg
    exact hsum_nonneg
  by_contra hlt; push Not at hlt
  have hpos : 0 < -a₀ := neg_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((|b₀| + 1) / (-a₀))
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn' : (|b₀| + 1) / (-a₀) < ((n + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    linarith
  have hmul : |b₀| + 1 < ((n + 1 : ℕ) : ℝ) * (-a₀) := (div_lt_iff₀ hpos).mp hn'
  have hstep : ((n + 1 : ℕ) : ℝ)⁻¹ * b₀ < -a₀ := by
    rw [inv_mul_lt_iff₀ hm_pos]; linarith [le_abs_self b₀]
  linarith [happrox n]

/-- `momentTwoMatrix` does not belong to the algebraic conic hull of pure positive tensors
`c ⊗ₜ P` (`c ∈ unitIntervalNonnegPolyCone`, `P` PSD). -/
theorem momentTwoMatrix_notMem_algTensorCone :
    momentTwoMatrix ∉ PointedCone.hull ℝ {a : Polynomial ℝ ⊗[ℝ] HermitianMat 2 |
      ∃ c ∈ unitIntervalNonnegPolyCone, ∃ P : HermitianMat 2,
        P.val.PosSemidef ∧ a = c ⊗ₜ[ℝ] P} := by
  intro hmem; rw [PointedCone.mem_hull_set] at hmem
  obtain ⟨f, hf_supp, hf_nonneg, hf_sum⟩ := hmem
  have hterm_zero : ∀ a ∈ f.support, a = 0 := by
    intro a ha; obtain ⟨c, hcC, P, hP, rfl⟩ := hf_supp ha
    by_cases hc0 : c = 0
    · simp [hc0]
    · suffices hP0 : P = 0 by simp [hP0]
      let Q : Polynomial ℝ :=
        Polynomial.C (P.val 0 0).re - Polynomial.C (2 * (P.val 0 1).re) * Polynomial.X +
          Polynomial.C (P.val 1 1).re * Polynomial.X ^ 2
      have hQ_eval : ∀ x : ℝ,
          Q.eval x = hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) P) := fun x ↦ by
        rw [hermitianMatOneEquiv_congrVec]; simp [Q]
      have hprod_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, c.eval x * Q.eval x = 0 := fun x hx ↦ by
        let E : (Polynomial ℝ ⊗[ℝ] HermitianMat 2) →ₗ[ℝ] ℝ :=
          (polyEvalLinear x).comp ((levelOneEquiv (Polynomial ℝ)).toLinearMap.comp
            (LinearMap.lTensor (Polynomial ℝ) (Matrix.hermitianCongr (congrVec x))))
        have hE_moment : E momentTwoMatrix = 0 := by
          change polyEvalLinear x (levelOneEquiv (Polynomial ℝ)
            (LinearMap.lTensor (Polynomial ℝ) (Matrix.hermitianCongr (congrVec x))
              momentTwoMatrix)) = 0
          rw [levelOneEquiv_congrVec_momentTwoMatrix, polyEvalLinear_apply]; simp
        have hE_tmul : ∀ (p : Polynomial ℝ) (A : HermitianMat 2),
            E (p ⊗ₜ[ℝ] A) =
              p.eval x * hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) A) := fun p A ↦ by
          change polyEvalLinear x (levelOneEquiv (Polynomial ℝ)
            (p ⊗ₜ[ℝ] Matrix.hermitianCongr (congrVec x) A)) = _
          simp [levelOneEquiv_tmul, polyEvalLinear_apply, mul_comm]
        have hE_nonneg : ∀ b ∈ f.support, 0 ≤ f b * E b := fun b hb ↦ by
          obtain ⟨cb, hcb, Pb, hPb, rfl⟩ := hf_supp hb; rw [hE_tmul]
          have hPb1 : 0 ≤ hermitianMatOneEquiv (Matrix.hermitianCongr (congrVec x) Pb) :=
            (Complex.nonneg_iff.mp
              ((Matrix.hermitianCongr_mem_psdCone (congrVec x) hPb).diag_nonneg (i := 0))).1
          exact mul_nonneg (hf_nonneg _) (mul_nonneg (hcb x hx) hPb1)
        have hE_sum : ∑ b ∈ f.support, f b * E b = 0 := by
          have h1 := congrArg E hf_sum; rw [hE_moment, Finsupp.sum, map_sum] at h1
          simpa [map_smul, smul_eq_mul] using h1
        have hfa := (Finset.sum_eq_zero_iff_of_nonneg hE_nonneg).mp hE_sum (c ⊗ₜ[ℝ] P) ha
        have hEa : E (c ⊗ₜ[ℝ] P) = 0 :=
          (mul_eq_zero.mp hfa).resolve_left (Finsupp.mem_support_iff.mp ha)
        rwa [hE_tmul, ← hQ_eval x] at hEa
      have hdiff : (Set.Icc (0 : ℝ) 1 \ {x : ℝ | c.IsRoot x}).Infinite :=
        (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).sdiff
          (Polynomial.finite_setOfPred_isRoot hc0)
      have hQ0 : Q = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot Q (hdiff.mono fun x hx ↦ ?_)
        exact (mul_eq_zero.mp (hprod_zero x hx.1)).resolve_left hx.2
      have h00_re : (P.val 0 0).re = 0 := by simpa [Q] using congrArg (Polynomial.eval (0 : ℝ)) hQ0
      have h11_re : (P.val 1 1).re = 0 := by
        have h1 := congrArg (Polynomial.eval (1 : ℝ)) hQ0
        have hm1 := congrArg (Polynomial.eval (-1 : ℝ)) hQ0
        simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
          mul_one, one_pow, mul_neg, neg_sq] at h1 hm1
        linarith
      have h00 : P.val 0 0 = 0 := Complex.ext h00_re (hermitianMat_two_im_diag P 0)
      have h11 : P.val 1 1 = 0 := Complex.ext h11_re (hermitianMat_two_im_diag P 1)
      have htr : P.val.trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11]
      exact Subtype.ext ((Matrix.PosSemidef.trace_eq_zero_iff hP).mp htr)
  have hmoment0 : momentTwoMatrix = 0 := by
    rw [← hf_sum, Finsupp.sum]
    exact Finset.sum_eq_zero fun a ha ↦ by rw [hterm_zero a ha, smul_zero]
  have h := congrArg (tensorCoord coord11) hmoment0
  rw [momentTwoMatrix_eq_basis, map_add, map_add, map_zero,
    tensorCoord_tmul, tensorCoord_tmul, tensorCoord_tmul] at h
  have hc00 : coord11 matE00 = 0 := by simp [coord11_apply, matE00]
  have hc01 : coord11 matSym01 = 0 := by simp [coord11_apply, matSym01]
  have hc11 : coord11 matE11 = 1 := by simp [coord11_apply, matE11]
  rw [hc00, hc01, hc11] at h
  simp at h

end MomentTwoMatrix

/-! ### Section 4: The Infinite-Dimensional `ℓ¹`-Cone Target Operator System -/

section L1ConeTarget

/-- The real vector space `ℝ × (unitIntervalPolyGen →₀ ℝ)` carrying the `ℓ¹`-cone. -/
abbrev L1ConeSpace := ℝ × (unitIntervalPolyGen →₀ ℝ)

/-- The `ℓ¹`-cone `{(r, v) | ∑ i ∈ v.support, |v i| ≤ r}` inside `L1ConeSpace`. -/
def l1Cone : PointedCone ℝ L1ConeSpace where
  carrier := {y | ∑ i ∈ y.2.support, |y.2 i| ≤ y.1}
  zero_mem' := by simp
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    classical
    change ∑ i ∈ (y₁.2 + y₂.2).support, |(y₁.2 + y₂.2) i| ≤ y₁.1 + y₂.1
    rw [Finset.sum_subset Finsupp.support_add fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
    have hs1 : ∑ i ∈ y₁.2.support ∪ y₂.2.support, |y₁.2 i| = ∑ i ∈ y₁.2.support, |y₁.2 i| :=
      (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]).symm
    have hs2 : ∑ i ∈ y₁.2.support ∪ y₂.2.support, |y₂.2 i| = ∑ i ∈ y₂.2.support, |y₂.2 i| :=
      (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]).symm
    calc
      ∑ i ∈ y₁.2.support ∪ y₂.2.support, |(y₁.2 + y₂.2) i|
          ≤ ∑ i ∈ y₁.2.support ∪ y₂.2.support, (|y₁.2 i| + |y₂.2 i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_add_le (y₁.2 i) (y₂.2 i)
      _ = (∑ i ∈ y₁.2.support, |y₁.2 i|) + (∑ i ∈ y₂.2.support, |y₂.2 i|) := by
            rw [Finset.sum_add_distrib, hs1, hs2]
      _ ≤ y₁.1 + y₂.1 := add_le_add hy₁ hy₂
  smul_mem' c y hy := by
    change ∑ i ∈ ((c : ℝ) • y.2).support, |((c : ℝ) • y.2) i| ≤ (c : ℝ) * y.1
    rw [Finset.sum_subset Finsupp.support_smul fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, abs_zero]]
    have h1 : ∑ i ∈ y.2.support, |((c : ℝ) • y.2) i| = (c : ℝ) * ∑ i ∈ y.2.support, |y.2 i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg c.2]
    rw [h1]; exact mul_le_mul_of_nonneg_left hy c.2

lemma l1Cone_def :
    (l1Cone : Set L1ConeSpace) = {y | ∑ i ∈ y.2.support, |y.2 i| ≤ y.1} := rfl

@[simp, grind =] lemma mem_l1Cone {y : L1ConeSpace} :
    y ∈ l1Cone ↔ ∑ i ∈ y.2.support, |y.2 i| ≤ y.1 := Iff.rfl

/-- `l1Cone` is a proper convex cone in `L1ConeSpace` equipped with
`TauCeti.finestLocallyConvexTopology`. -/
theorem isProperCone_l1Cone : l1Cone.IsProperCone := by
  rw [PointedCone.isProperCone_iff]
  refine ⟨fun y hy hny ↦ ?_, ?_, ⟨((1 : ℝ), (0 : unitIntervalPolyGen →₀ ℝ)), ?_⟩⟩
  · rw [mem_l1Cone] at hy hny; simp only [Prod.fst_neg, Prod.snd_neg] at hny
    have hpos : 0 ≤ ∑ i ∈ y.2.support, |y.2 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hneg : 0 ≤ ∑ i ∈ (-y.2).support, |(-y.2) i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hy1 : y.1 = 0 := le_antisymm (by linarith) (hpos.trans hy)
    have hsum0 : ∑ i ∈ y.2.support, |y.2 i| = 0 := le_antisymm (hy.trans_eq hy1) hpos
    refine Prod.ext hy1 (Finsupp.ext fun i ↦ ?_)
    by_cases hi : i ∈ y.2.support
    · exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  · let _ : TopologicalSpace L1ConeSpace := TauCeti.finestLocallyConvexTopology L1ConeSpace
    let signFunc (ε : unitIntervalPolyGen → Bool) : L1ConeSpace →ₗ[ℝ] ℝ :=
      LinearMap.fst ℝ ℝ (unitIntervalPolyGen →₀ ℝ) -
        (Finsupp.linearCombination ℝ fun i : unitIntervalPolyGen ↦
          if ε i then (1 : ℝ) else -1).comp (LinearMap.snd ℝ ℝ (unitIntervalPolyGen →₀ ℝ))
    have hset : (l1Cone : Set L1ConeSpace) =
        ⋂ ε : unitIntervalPolyGen → Bool, (signFunc ε) ⁻¹' Set.Ici 0 := by
      classical
      ext y
      simp only [SetLike.mem_coe, mem_l1Cone, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
        signFunc, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.comp_apply,
        LinearMap.snd_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, sub_nonneg]
      refine ⟨fun hy ε ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans hy, fun h ↦ ?_⟩
      · split_ifs
        · simpa using le_abs_self (y.2 i)
        · simpa using neg_le_abs (y.2 i)
      · let ε₀ : unitIntervalPolyGen → Bool := fun i ↦ decide (0 ≤ y.2 i)
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (h ε₀)
        by_cases hi : 0 ≤ y.2 i
        · simp [ε₀, hi, abs_of_nonneg hi]
        · simp [ε₀, hi, abs_of_neg (lt_of_not_ge hi)]
    rw [hset]
    exact isClosed_iInter fun ε ↦
      isClosed_Ici.preimage (continuous_linearMap_finestLocallyConvexTopology (signFunc ε))
  · rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore l1Cone.convex]
    intro y
    let M : ℝ := |y.1| + (∑ i ∈ y.2.support, |y.2 i|) + 1
    have hM : 0 < M := by
      linarith [Finset.sum_nonneg (s := y.2.support) (f := fun i ↦ |y.2 i|) fun _ _ ↦ abs_nonneg _,
        abs_nonneg y.1]
    refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
    change ∑ i ∈ (0 + M⁻¹ • y.2).support, |(0 + M⁻¹ • y.2) i| ≤ 1 + M⁻¹ * y.1
    rw [zero_add, Finset.sum_subset Finsupp.support_smul fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, abs_zero]]
    have hsum : ∑ i ∈ y.2.support, |(M⁻¹ • y.2) i| = M⁻¹ * ∑ i ∈ y.2.support, |y.2 i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM)]
    rw [hsum]
    have hmul : M * (M⁻¹ * ∑ i ∈ y.2.support, |y.2 i|) ≤ M * (1 + M⁻¹ * y.1) := by
      rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul, mul_add, mul_one, ← mul_assoc,
        mul_inv_cancel₀ hM.ne', one_mul]
      dsimp only [M]; linarith [neg_abs_le y.1]
    exact le_of_mul_le_mul_left hmul hM

/-- Linear map `L1ConeSpace →ₗ[ℝ] Polynomial ℝ` sending `(r, v)` to
`(r / 2) • 1 + ∑ c, v c • (c - (1 / 2) • 1)`. -/
def l1ToPoly : L1ConeSpace →ₗ[ℝ] Polynomial ℝ :=
  (LinearMap.fst ℝ ℝ (unitIntervalPolyGen →₀ ℝ)).smulRight ((1 / 2 : ℝ) • (1 : Polynomial ℝ)) +
    (Finsupp.linearCombination ℝ fun c : unitIntervalPolyGen ↦
      c.1 - (1 / 2 : ℝ) • (1 : Polynomial ℝ)).comp (LinearMap.snd ℝ ℝ (unitIntervalPolyGen →₀ ℝ))

lemma l1ToPoly_def (y : L1ConeSpace) :
    l1ToPoly y = (1 / 2 * y.1) • (1 : Polynomial ℝ) +
      ∑ c ∈ y.2.support, y.2 c • (c.1 - (1 / 2 : ℝ) • (1 : Polynomial ℝ)) := by
  simp only [l1ToPoly, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_smul, mul_comm]

@[simp, grind =] lemma l1ToPoly_apply (y : L1ConeSpace) :
    l1ToPoly y = (1 / 2 * y.1) • (1 : Polynomial ℝ) +
      ∑ c ∈ y.2.support, y.2 c • (c.1 - (1 / 2 : ℝ) • (1 : Polynomial ℝ)) :=
  l1ToPoly_def y

/-- `l1ToPoly` maps `l1Cone` into `unitIntervalNonnegPolyCone`. -/
theorem l1ToPoly_maps_l1Cone (y : L1ConeSpace) (hy : y ∈ l1Cone) :
    l1ToPoly y ∈ unitIntervalNonnegPolyCone := by
  intro x hx
  rw [l1ToPoly_apply, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul,
    mul_one, ← polyEvalLinear_apply, map_sum]
  have hterm : ∀ c ∈ y.2.support,
      -(1 / 2 : ℝ) * |y.2 c| ≤
        polyEvalLinear x (y.2 c • (c.1 - (1 / 2 : ℝ) • (1 : Polynomial ℝ))) := fun c _ ↦ by
    rw [polyEvalLinear_apply, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_smul,
      Polynomial.eval_one, smul_eq_mul, smul_eq_mul, mul_one]
    have habs : |c.1.eval x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [c.2.1 x hx],
      by linarith [c.2.2 x hx]⟩
    have hprod : |y.2 c * (c.1.eval x - 1 / 2)| ≤ |y.2 c| * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    linarith [neg_abs_le (y.2 c * (c.1.eval x - 1 / 2))]
  have hsum : -(1 / 2 : ℝ) * ∑ c ∈ y.2.support, |y.2 c| ≤
      ∑ c ∈ y.2.support, polyEvalLinear x (y.2 c • (c.1 - (1 / 2 : ℝ) • (1 : Polynomial ℝ))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hhy : ∑ c ∈ y.2.support, |y.2 c| ≤ y.1 := hy
  linarith

/-- Generator embedding `α : unitIntervalPolyGen → l1Cone` sending `c` to `(1, δ_c)`. -/
def alphaGen (c : unitIntervalPolyGen) : l1Cone :=
  ⟨((1 : ℝ), Finsupp.single c (1 : ℝ)), by
    change ∑ i ∈ (Finsupp.single c (1 : ℝ)).support, |(Finsupp.single c (1 : ℝ)) i| ≤ 1; simp⟩

lemma alphaGen_def (c : unitIntervalPolyGen) :
    (alphaGen c).1 = ((1 : ℝ), Finsupp.single c (1 : ℝ)) := rfl

@[simp, grind =] lemma alphaGen_val (c : unitIntervalPolyGen) :
    (alphaGen c).1 = ((1 : ℝ), Finsupp.single c (1 : ℝ)) := rfl

/-- `l1ToPoly` is a left inverse to `alphaGen` on `unitIntervalPolyGen`. -/
theorem l1ToPoly_alphaGen (c : unitIntervalPolyGen) : l1ToPoly (alphaGen c).1 = c.1 := by
  rw [alphaGen_val, l1ToPoly_apply, Finsupp.support_single c one_ne_zero]
  simp only [mul_one, Finset.sum_singleton, Finsupp.single_eq_same, one_smul]
  abel

end L1ConeTarget

/-! ### Section 5: Counterexample to Unrestricted Minimal Operator System Lifts -/

section MinLiftRefutation

private lemma l1Cone_comap_fg_of_support_subset {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (γ : Z →ₗ[ℝ] L1ConeSpace) (W₀ : Submodule ℝ Z) [Module.Finite ℝ W₀]
    (F : Finset unitIntervalPolyGen) (hsupp : ∀ z ∈ W₀, (γ z).2.support ⊆ F) :
    (l1Cone.comap (γ.comp W₀.subtype)).FG := by
  classical
  let signDual (ε : F → Bool) : Module.Dual ℝ W₀ :=
    { toFun := fun w ↦ (γ w.1).1 - ∑ i : F, (γ w.1).2 i.1 * (if ε i then (1 : ℝ) else -1)
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, map_add, Prod.fst_add, Prod.snd_add, Finsupp.coe_add,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r u ↦ by
        simp only [SetLike.val_smul, map_smul, Prod.smul_fst, Prod.smul_snd, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_sub] }
  refine (PointedCone.fg_iff_dualFG).mpr ⟨Finset.univ.image signDual, ?_⟩
  ext w
  simp only [PointedCone.mem_dual, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.id_apply, PointedCone.mem_comap,
    LinearMap.comp_apply, Submodule.coe_subtype, mem_l1Cone, signDual, LinearMap.coe_mk,
    AddHom.coe_mk, sub_nonneg]
  have hsum_F : ∑ i : F, |(γ w.1).2 i.1| = ∑ i ∈ (γ w.1).2.support, |(γ w.1).2 i| := by
    rw [Finset.sum_coe_sort F (fun i ↦ |(γ w.1).2 i|)]
    exact (Finset.sum_subset (hsupp w.1 w.2) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  refine ⟨fun h ↦ ?_, fun h ε ↦ ?_⟩
  · let ε₀ : F → Bool := fun i ↦ decide (0 ≤ (γ w.1).2 i.1)
    rw [← hsum_F]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (h ε₀)
    by_cases hi : 0 ≤ (γ w.1).2 i.1
    · simp [ε₀, hi, abs_of_nonneg hi]
    · simp [ε₀, hi, abs_of_neg (lt_of_not_ge hi)]
  · rw [← hsum_F] at h; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h
    split_ifs
    · simpa using le_abs_self ((γ w.1).2 i.1)
    · simpa using neg_le_abs ((γ w.1).2 i.1)

/-- Every hypothesis of the generator-level minimal lift criterion holds for
`C = unitIntervalNonnegPolyCone`, `χ(C) = unitIntervalPolyGen`,
`T = minimalOpSys l1Cone isProperCone_l1Cone`, and `α = alphaGen`. -/
theorem cor_minlift_hypotheses_hold :
    ∀ (t : ℕ) (φ : Polynomial ℝ →ₗ[ℝ] HermitianMat t),
      (∀ c ∈ unitIntervalNonnegPolyCone, (φ c).val.PosSemidef) →
        ∃ ψ : L1ConeSpace →ₗ[ℝ] HermitianMat t,
          (minimalOpSys l1Cone isProperCone_l1Cone).IsCompletelyPositive (matrixOpSys t) ψ ∧
            ∀ c : unitIntervalPolyGen, φ c.1 = ψ (alphaGen c).1 := by
  intro t φ hφ
  refine ⟨φ.comp l1ToPoly, ?_, fun c ↦ by rw [LinearMap.comp_apply, l1ToPoly_alphaGen]⟩
  rw [isCompletelyPositive_minimalOpSys_iff]
  exact fun y hy ↦ hφ _ (l1ToPoly_maps_l1Cone y hy)

/-- **Counterexample to unrestricted minimal operator system lifts**:
`minimalOpSys unitIntervalNonnegPolyCone isProperCone_unitIntervalNonnegPolyCone` admits no
`(minimalOpSys l1Cone isProperCone_l1Cone)`-lift over any real vector space `Z`. -/
theorem not_exists_lift_unitIntervalPoly_to_l1Cone
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (π : Z →ₗ[ℝ] Polynomial ℝ) (γ : Z →ₗ[ℝ] L1ConeSpace) :
    ¬ (∀ s : ℕ,
        (minimalOpSys unitIntervalNonnegPolyCone
          isProperCone_unitIntervalNonnegPolyCone).cone s =
        (((minimalOpSys l1Cone isProperCone_l1Cone).cone s).comap
          (matrixAmplify γ s)).map (matrixAmplify π s)) := by
  classical
  intro hlift
  have hmem2 : momentTwoMatrix ∈
      (((minimalOpSys l1Cone isProperCone_l1Cone).cone 2).comap
        (matrixAmplify γ 2)).map (matrixAmplify π 2) := by
    rw [← hlift 2]; exact momentTwoMatrix_mem_minimalOpSys
  obtain ⟨B, hBγ, hBπ⟩ := hmem2
  have hBγ' : matrixAmplify γ 2 B ∈ (minimalOpSys l1Cone isProperCone_l1Cone).cone 2 := hBγ
  have hBπ' : matrixAmplify π 2 B = momentTwoMatrix := hBπ
  let z₀ : Z := tensorCoord coord00 B; let z₁ : Z := tensorCoord coord11 B
  let z₂ : Z := tensorCoord coordRe01 B; let z₃ : Z := tensorCoord coordIm01 B
  have hB_decomp : B = z₀ ⊗ₜ[ℝ] matE00 + z₁ ⊗ₜ[ℝ] matE11 +
      z₂ ⊗ₜ[ℝ] matSym01 + z₃ ⊗ₜ[ℝ] matSkew01 := tensor_hermitianMat_two_decomp B
  let W₀ : Submodule ℝ Z := Submodule.span ℝ ({z₀, z₁, z₂, z₃} : Set Z)
  have : Module.Finite ℝ W₀ := Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))
  let F : Finset unitIntervalPolyGen :=
    (γ z₀).2.support ∪ (γ z₁).2.support ∪ (γ z₂).2.support ∪ (γ z₃).2.support
  have hsupp_W₀ : ∀ z ∈ W₀, (γ z).2.support ⊆ F := by
    let SF : Submodule ℝ Z :=
      { carrier := {z | (γ z).2.support ⊆ F}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ by
          change (γ (x + y)).2.support ⊆ F; rw [map_add, Prod.snd_add]
          exact Finsupp.support_add.trans (Finset.union_subset hx hy)
        smul_mem' := fun r x hx ↦ by
          change (γ (r • x)).2.support ⊆ F; rw [map_smul, Prod.smul_snd]
          exact Finsupp.support_smul.trans hx }
    have hle : W₀ ≤ SF := Submodule.span_le.mpr fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact Finset.subset_union_right
    exact fun z hz ↦ hle hz
  let K_W : PointedCone ℝ W₀ := l1Cone.comap (γ.comp W₀.subtype)
  obtain ⟨S, hS⟩ := l1Cone_comap_fg_of_support_subset γ W₀ F hsupp_W₀
  have hS_pos : ∀ w ∈ S, π w.1 ∈ unitIntervalNonnegPolyCone := fun w hw ↦ by
    have hwK : w ∈ K_W := by dsimp only [K_W]; rw [← hS]; exact Submodule.subset_span hw
    have hγw1 : matrixAmplify γ 1 (w.1 ⊗ₜ[ℝ] HermitianMat.one 1) ∈
        (minimalOpSys l1Cone isProperCone_l1Cone).cone 1 := by
      rw [matrixAmplify_tmul, ← MatrixOrder.mem_baseCone, baseCone_minimalOpSys]; exact hwK
    have hπw1 : matrixAmplify π 1 (w.1 ⊗ₜ[ℝ] HermitianMat.one 1) ∈
        (minimalOpSys unitIntervalNonnegPolyCone
          isProperCone_unitIntervalNonnegPolyCone).cone 1 := by
      rw [hlift 1]; exact ⟨w.1 ⊗ₜ[ℝ] HermitianMat.one 1, hγw1, rfl⟩
    rwa [matrixAmplify_tmul, ← MatrixOrder.mem_baseCone, baseCone_minimalOpSys] at hπw1
  let Snz : Finset W₀ := S.filter fun w ↦ π w.1 ≠ 0
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ w ∈ (Snz : Set W₀), {u : ℝ | (π w.1).IsRoot u} := by
    intro u hu
    let wu : Z := levelOneEquiv Z (LinearMap.lTensor Z (Matrix.hermitianCongr (congrVec u)) B)
    have hwu_W₀ : wu ∈ W₀ := by
      dsimp only [wu]
      rw [hB_decomp, map_add, map_add, map_add, map_add, map_add, map_add,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, levelOneEquiv_tmul, levelOneEquiv_tmul,
        levelOneEquiv_tmul, levelOneEquiv_tmul]
      exact W₀.add_mem (W₀.add_mem (W₀.add_mem
        (W₀.smul_mem _ (Submodule.subset_span (by simp)))
        (W₀.smul_mem _ (Submodule.subset_span (by simp))))
        (W₀.smul_mem _ (Submodule.subset_span (by simp))))
        (W₀.smul_mem _ (Submodule.subset_span (by simp)))
    have hwu_KW : (⟨wu, hwu_W₀⟩ : W₀) ∈ K_W := by
      change γ wu ∈ l1Cone
      rw [← baseCone_minimalOpSys l1Cone isProperCone_l1Cone, MatrixOrder.mem_baseCone]
      have hcomm : γ wu ⊗ₜ[ℝ] HermitianMat.one 1 =
          LinearMap.lTensor L1ConeSpace (Matrix.hermitianCongr (congrVec u))
            (matrixAmplify γ 2 B) := by
        rw [← levelOneEquiv_symm_apply, ← levelOneEquiv_matrixAmplify γ,
          LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun (matrixAmplify_comp_lTensor_congr γ (congrVec u)) B
      rw [hcomm]; exact (minimalOpSys l1Cone isProperCone_l1Cone).congr_mem (congrVec u) hBγ'
    have hwu_π : π wu = (Polynomial.X - Polynomial.C u) ^ 2 := by
      have hcomm := LinearMap.congr_fun (matrixAmplify_comp_lTensor_congr π (congrVec u)) B
      simp only [LinearMap.comp_apply] at hcomm
      dsimp only [wu]
      rw [← levelOneEquiv_matrixAmplify π, hcomm, hBπ', levelOneEquiv_congrVec_momentTwoMatrix]
    have hwu_hull : (⟨wu, hwu_W₀⟩ : W₀) ∈ PointedCone.hull ℝ (S : Set W₀) := by
      rw [PointedCone.hull, hS]; exact hwu_KW
    obtain ⟨f, hf_supp, hf_nonneg, hf_sum⟩ := PointedCone.mem_hull_set.mp hwu_hull
    have hpoly_sum : ∑ w ∈ f.support, f w • π w.1 = (Polynomial.X - Polynomial.C u) ^ 2 := by
      simpa only [Finsupp.sum, map_sum, LinearMap.comp_apply, Submodule.coe_subtype,
        map_smul, hwu_π] using congrArg (π.comp W₀.subtype) hf_sum
    have hsq_ne : (Polynomial.X - Polynomial.C u) ^ 2 ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval (u + 1)) h0; simp at this
    have hex : ∃ w ∈ f.support, f w • π w.1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsq_ne (hpoly_sum.symm.trans (Finset.sum_eq_zero hall))
    obtain ⟨w, hw_supp, hw_term_ne⟩ := hex
    have heval_sum : ∑ v ∈ f.support, f v * (π v.1).eval u = 0 := by
      have h1 := congrArg (polyEvalLinear u) hpoly_sum
      rw [map_sum, polyEvalLinear_apply] at h1
      simpa only [map_smul, polyEvalLinear_apply, smul_eq_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      mul_nonneg (hf_nonneg v) (hS_pos v (hf_supp hv) u hu)).mp heval_sum w hw_supp
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hf_supp hw_supp,
      fun h0 ↦ hw_term_ne (by simp [h0])⟩)
      ((mul_eq_zero.mp hzero).resolve_left (Finsupp.mem_support_iff.mp hw_supp))
  have hfin : (⋃ w ∈ (Snz : Set W₀), {u : ℝ | (π w.1).IsRoot u}).Finite :=
    Snz.finite_toSet.biUnion fun w hw ↦
      Polynomial.finite_setOfPred_isRoot (Finset.mem_filter.mp hw).2
  exact (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)) (hfin.subset hIcc_sub)

/-- Subspace formulation of `not_exists_lift_unitIntervalPoly_to_l1Cone`: no subspace
`H : Submodule ℝ L1ConeSpace` and linear map `π : H →ₗ[ℝ] Polynomial ℝ` realizes a
`(minimalOpSys l1Cone isProperCone_l1Cone)`-lift of
`minimalOpSys unitIntervalNonnegPolyCone isProperCone_unitIntervalNonnegPolyCone`. -/
theorem not_exists_subspace_lift_unitIntervalPoly_to_l1Cone :
    ¬ ∃ (H : Submodule ℝ L1ConeSpace) (π : H →ₗ[ℝ] Polynomial ℝ),
        ∀ s : ℕ,
          (minimalOpSys unitIntervalNonnegPolyCone
            isProperCone_unitIntervalNonnegPolyCone).cone s =
          (((minimalOpSys l1Cone isProperCone_l1Cone).cone s).comap
            (matrixAmplify H.subtype s)).map (matrixAmplify π s) :=
  fun ⟨H, π, h⟩ ↦ not_exists_lift_unitIntervalPoly_to_l1Cone π H.subtype h

/-- Direct `HasOpSysLift` formulation of `not_exists_subspace_lift_unitIntervalPoly_to_l1Cone`. -/
theorem not_hasOpSysLift_unitIntervalPoly_to_l1Cone :
    ¬ HasOpSysLift
        (minimalOpSys unitIntervalNonnegPolyCone isProperCone_unitIntervalNonnegPolyCone)
        (minimalOpSys l1Cone isProperCone_l1Cone) :=
  fun ⟨H, π, h⟩ ↦ not_exists_subspace_lift_unitIntervalPoly_to_l1Cone ⟨H, π, h.2⟩

/-- Explicit counterexample to the unrestricted generator-level minimal lift criterion: on `X =
Polynomial ℝ` with `C = unitIntervalNonnegPolyCone`,
`χ = unitIntervalPolyGen`, and `T = minimalOpSys l1Cone isProperCone_l1Cone`, all hypotheses of
the finite-dimensional criterion hold (via `alphaGen` extended by `0` off `χ`), yet `C^min`
admits no `T`-lift. -/
theorem cor_minlift_unrestricted_counterexample :
    ∃ (α : Polynomial ℝ → L1ConeSpace),
      (∀ c ∈ unitIntervalPolyGen,
        α c ∈ (minimalOpSys l1Cone isProperCone_l1Cone).baseCone) ∧
      (∀ (t : ℕ) (φ : Polynomial ℝ →ₗ[ℝ] HermitianMat t),
        (∀ c ∈ unitIntervalNonnegPolyCone, (φ c).val.PosSemidef) →
          ∃ ψ : L1ConeSpace →ₗ[ℝ] HermitianMat t,
            (minimalOpSys l1Cone isProperCone_l1Cone).IsCompletelyPositive (matrixOpSys t) ψ ∧
              ∀ c ∈ unitIntervalPolyGen, φ c = ψ (α c)) ∧
      ¬ HasOpSysLift
          (minimalOpSys unitIntervalNonnegPolyCone isProperCone_unitIntervalNonnegPolyCone)
          (minimalOpSys l1Cone isProperCone_l1Cone) := by
  classical
  let α : Polynomial ℝ → L1ConeSpace := fun c ↦
    if hc : c ∈ unitIntervalPolyGen then (alphaGen ⟨c, hc⟩).1 else 0
  refine ⟨α, fun c hc ↦ ?_, fun t φ hφ ↦ ?_, not_hasOpSysLift_unitIntervalPoly_to_l1Cone⟩
  · rw [baseCone_minimalOpSys, mem_l1Cone]
    simp only [α, dite_eq_left hc]
    exact (alphaGen ⟨c, hc⟩).2
  · obtain ⟨ψ, hψ_cp, hψ_eq⟩ := cor_minlift_hypotheses_hold t φ hφ
    refine ⟨ψ, hψ_cp, fun c hc ↦ ?_⟩
    simp only [α, dite_eq_left hc]
    exact hψ_eq ⟨c, hc⟩

end MinLiftRefutation

end Papers.arxiv_2508_15348.OperatorSystem
