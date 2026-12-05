module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2501_05804.IntrinsicallyLipschitz
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Topology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

import TauCeti.Topology.Instances.Matrix

/-!
# Concrete Quotient Examples and the Compact Euclidean Tent-Wave Benchmark

This module formalizes the concrete quotient-map and section examples from Section 2.1 of
`arXiv:2501.05804v1` (matrix determinant open quotient surjection with special-linear kernel
and topological quotient isomorphism `GL(n, R) / ker(det) ≃ₜ* Rˣ` / `GL(n, R) / SL(n, R) ≃ₜ Rˣ`,
the orthogonal coset quotient `GL(n, ℝ) / O(n, ℝ)` homeomorphic to positive-diagonal
upper-triangular matrices via Cholesky factorization, and the Euclidean coordinate-sum quotient
with alternating sections), together with the compact Euclidean cube tent-wave quotient benchmark
used to instantiate the intrinsic Hopf–Lax and Hamilton–Jacobi subsolution theorems on a
non-degenerate compact domain.

## Main declarations

* **Determinant quotient example**: `detSection` (`detSection_apply_zero_zero`,
  `detSection_apply_of_ne`, `continuous_detSection`, `isSectionOf_detSection`,
  `isSectionOf_det_detSection`, `surjective_unitsMap_detMonoidHom`,
  `mem_ker_unitsMap_detMonoidHom_iff`, `ker_unitsMap_detMonoidHom_eq_range_toGL`,
  `isOpenMap_glDet`, `isOpenQuotientMap_glDet`, `isOpenQuotientMap_unitsMap_detMonoidHom`,
  `glDetKerQuotientMulEquiv`, `glDetKerQuotientContinuousMulEquiv`, `glDetQuotientHomeomorph`,
  `det_not_additive_fin_two`).
* **Orthogonal coset quotient example (`GL(n, ℝ) / O(n, ℝ)`)**:
  `PosDiagUpperTriangular`, `revMatrix`, `glGramPosDef`, `glRevGramPosDef`, `upperCholeskyFactor`,
  `upperCholeskyFactor_mul_transpose`, `posDiagUpperTriangular_det_ne_zero`, `posDiagUpperToGL`,
  `posDiagUpperToGL_mem_upperTriangularGroup`, `quotient_glOrthogonal_eq_iff`,
  `isOpenQuotientMap_glOrthogonal_mk`, `glOrthogonalQuotientHomeomorph`, `glOrthogonalSection`,
  `continuous_glOrthogonalSection`, `isSectionOf_glOrthogonalSection`.
* **Euclidean coordinate-sum example**: `coordSumQuotient` (`coordSumQuotient_def`,
  `coordSumQuotient_apply`, `isOpenQuotientMap_coordSumQuotient`,
  `infDist_preimage_coordSumQuotient`), `alternatingSumSection` (`alternatingSumSection_def`,
  `alternatingSumSection_ofLp_zero`, `alternatingSumSection_ofLp_two_mul_of_ne`,
  `alternatingSumSection_ofLp_two_mul_add_one`, `continuous_alternatingSumSection`,
  `isSectionOf_alternatingSumSection`, `alternatingSumLipschitzConst`,
  `isIntrinsicallyLipschitzSection_alternatingSumSection`).
* **Compact Euclidean tent-wave quotient benchmark**: `euclideanCube` (`euclideanCube_def`,
  `mem_euclideanCube_iff`, `isCompact_euclideanCube`, `nonempty_euclideanCube`,
  `compactSpace_euclideanCube`), `tentUnitVal` (`tentUnitVal_def`), `tentIntervalVal`,
  `tentInterval` (`tentInterval_def`, `coe_tentInterval`, `lipschitzWith_tentInterval`,
  `continuous_tentInterval`, `tentInterval_of_mem_Icc`, `isSectionOf_val_tentInterval`,
  `tentInterval_add_two_mul_sub`, `isOpenQuotientMap_tentInterval`), and `tentCube`
  (`tentCube_def`, `ofLp_coe_tentCube`, `lipschitzWith_tentCube`, `continuous_tentCube`,
  `isSectionOf_val_tentCube`, `isOpenQuotientMap_tentCube`, `infDist_preimage_tentCube`,
  `isIntrinsicallyLipschitzSection_val_tentCube`, `isSublinearSection_val_tentCube`,
  `intrinsicSectionBound_tentCube`, `intrinsicSectionBound_tentCube_one`).

## Source correspondence

* `main.tex` (`arXiv:2501.05804v1`, Section 2.1):
  * Example (1) (line 228): `detSection`, `continuous_detSection`, `isSectionOf_detSection`,
    `surjective_unitsMap_detMonoidHom`, `mem_ker_unitsMap_detMonoidHom_iff`,
    `ker_unitsMap_detMonoidHom_eq_range_toGL`, `isOpenQuotientMap_glDet`,
    `isOpenQuotientMap_unitsMap_detMonoidHom`, `glDetKerQuotientMulEquiv`,
    `glDetKerQuotientContinuousMulEquiv`, `glDetQuotientHomeomorph`.
  * Example (2) (line 229): `PosDiagUpperTriangular`, `upperCholeskyFactor`,
    `quotient_glOrthogonal_eq_iff`, `isOpenQuotientMap_glOrthogonal_mk`,
    `glOrthogonalQuotientHomeomorph` (topological homeomorphism `≃ₜ` rather than smooth
    diffeomorphism), `glOrthogonalSection`, `isSectionOf_glOrthogonalSection`.
  * Example (3) (line 230): `coordSumQuotient`, `isOpenQuotientMap_coordSumQuotient`,
    `infDist_preimage_coordSumQuotient`, `alternatingSumSection`,
    `continuous_alternatingSumSection`, `isSectionOf_alternatingSumSection`,
    `isIntrinsicallyLipschitzSection_alternatingSumSection`.
  * Compact Euclidean tent-wave quotient benchmark (instantiating Definition 2.1, Eq. (4),
    Proposition 2.6, and Theorem 3.2): `euclideanCube`, `tentInterval`, `tentCube`,
    `isOpenQuotientMap_tentCube`, `isIntrinsicallyLipschitzSection_val_tentCube`,
    `isSublinearSection_val_tentCube`, `intrinsicSectionBound_tentCube`,
    `intrinsicSectionBound_tentCube_one`.

## Formalization notes

* In `main.tex` lines 228–229, the prose describes `det : GL(n, ℝ) → ℝˣ` and the quotient
  projection `GL(n, ℝ) → GL(n, ℝ) / O(n, ℝ)` as "linear" maps; `GL(n, ℝ)` is a Lie group (open
  matrix group, not closed under addition), `det` is a multiplicative homomorphism rather than a
  linear map (`det_not_additive_fin_two` verifies `det (I₂ + I₂) ≠ det I₂ + det I₂`), and
  `QuotientGroup.mk` is an open quotient map (`isOpenQuotientMap_glOrthogonal_mk`).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2501_05804

section DeterminantExample

/-- Explicit multiplicative section `Rˣ →* GL(Fin n, R)` of the determinant homomorphism obtained by
replacing the `(0, 0)` diagonal entry of the identity matrix by `r`. -/
def detSection {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun r :=
    { val := Matrix.diagonal fun j : Fin n ↦ if j = 0 then (r : R) else 1
      inv := Matrix.diagonal fun j : Fin n ↦ if j = 0 then ((r⁻¹ : Rˣ) : R) else 1
      val_inv := by
        simp only [Matrix.diagonal_mul_diagonal, mul_ite, ite_mul, Units.mul_inv, one_mul, mul_one,
          Matrix.diagonal_eq_one]
        funext j
        split_ifs <;> simp
      inv_val := by
        simp only [Matrix.diagonal_mul_diagonal, mul_ite, ite_mul, Units.inv_mul, one_mul, mul_one,
          Matrix.diagonal_eq_one]
        funext j
        split_ifs <;> simp }
  map_one' := Units.ext <| by simp
  map_mul' r s := Units.ext <| by
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    split_ifs <;> simp

/-- Entry `(0, 0)` of `detSection r` equals `r`. -/
@[simp]
theorem detSection_apply_zero_zero {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (r : Rˣ) :
    (detSection (n := n) r : Matrix (Fin n) (Fin n) R) 0 0 = (r : R) := by
  simp [detSection]

/-- Every entry `(i, j) ≠ (0, 0)` of `detSection r` agrees with the identity matrix. -/
theorem detSection_apply_of_ne {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (r : Rˣ)
    {i j : Fin n} (hij : (i, j) ≠ (0, 0)) :
    (detSection (n := n) r : Matrix (Fin n) (Fin n) R) i j =
      (1 : Matrix (Fin n) (Fin n) R) i j := by
  by_cases hdiag : i = j
  · subst hdiag
    have hi : i ≠ 0 := fun h0 ↦ hij (by simp [h0])
    simp [detSection, hi]
  · simp [detSection, Matrix.diagonal_apply_ne _ hdiag, Matrix.one_apply_ne hdiag]

/-- `detSection` is a section of `Units.map Matrix.detMonoidHom : GL(Fin n, R) →* Rˣ`. -/
theorem isSectionOf_detSection {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    IsSectionOf (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R))
      (detSection (n := n) (R := R)) := by
  intro r
  ext
  simp [detSection]

/-- `detSection` is a section of `Matrix.GeneralLinearGroup.det : GL(Fin n, R) →* Rˣ`. -/
theorem isSectionOf_det_detSection {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    IsSectionOf (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ)
      (detSection (n := n) (R := R)) :=
  isSectionOf_detSection

/-- Surjectivity of `Units.map Matrix.detMonoidHom : GL(Fin n, R) →* Rˣ` for `n ≠ 0`. -/
theorem surjective_unitsMap_detMonoidHom {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    Function.Surjective (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)) :=
  (isSectionOf_detSection (n := n) (R := R)).surjective

/-- Kernel characterization: an invertible matrix lies in the kernel of
`Units.map Matrix.detMonoidHom` if and only if its determinant equals `1`. -/
theorem mem_ker_unitsMap_detMonoidHom_iff {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    A ∈ (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)).ker ↔
      (A : Matrix (Fin n) (Fin n) R).det = 1 := by
  simp [MonoidHom.mem_ker, Units.ext_iff]

/-- The kernel of `Units.map Matrix.detMonoidHom` on `GL(Fin n, R)` coincides with the image of
`SL(Fin n, R)` under `Matrix.SpecialLinearGroup.toGL`. -/
theorem ker_unitsMap_detMonoidHom_eq_range_toGL {n : ℕ} {R : Type*} [CommRing R] :
    (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)).ker =
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R).range :=
  Matrix.SpecialLinearGroup.range_toGL_eq_ker_det.symm

/-- Continuity of the determinant section `detSection : Rˣ →* GL(Fin n, R)` over any topological
commutative ring `R`. -/
@[continuity, fun_prop]
theorem continuous_detSection {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (detSection (n := n) (R := R)) := by
  have hval : Continuous (fun r : Rˣ ↦ (detSection (n := n) r : Matrix (Fin n) (Fin n) R)) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hdiag : i = j
    · subst hdiag
      by_cases hi : i = 0
      · subst hi
        simpa [detSection] using Units.continuous_val
      · simp [detSection, hi, continuous_const]
    · simp [detSection, Matrix.diagonal_apply_ne _ hdiag, continuous_const]
  rw [Units.continuous_iff]
  refine ⟨hval, ?_⟩
  have hinv_cont : Continuous (fun r : Rˣ ↦ r⁻¹) :=
    Units.continuous_iff.mpr ⟨(Units.continuous_iff.mp continuous_id).2, Units.continuous_val⟩
  have hinv_eq :
      (fun r : Rˣ ↦ ((detSection (n := n) r)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val) =
      (fun r : Rˣ ↦ (detSection (n := n) r⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val) :=
    funext fun r ↦ congrArg Units.val (map_inv (detSection (n := n) (R := R)) r)
  change Continuous (fun x : Rˣ ↦ ((detSection (n := n) x)⁻¹ :
    Matrix.GeneralLinearGroup (Fin n) R).val)
  rw [hinv_eq]
  exact hval.comp hinv_cont

/-- The determinant homomorphism `Matrix.GeneralLinearGroup.det : GL(Fin n, R) → Rˣ` is an open
map over any topological commutative ring `R` (`n ≠ 0`). -/
theorem isOpenMap_glDet {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    IsOpenMap (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R → Rˣ) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro h₀ ⟨g₀, hg₀U, rfl⟩
  let det₀ := Matrix.GeneralLinearGroup.det g₀
  let ψ : Rˣ → Matrix.GeneralLinearGroup (Fin n) R := fun h ↦ g₀ * detSection (n := n) (det₀⁻¹ * h)
  have hψ_cont : Continuous ψ := by
    refine continuous_const.mul ((continuous_detSection (n := n) (R := R)).comp ?_)
    exact continuous_const.mul continuous_id
  have hψ_mem : det₀ ∈ ψ ⁻¹' U := by
    change g₀ * detSection (n := n) (det₀⁻¹ * det₀) ∈ U
    simpa [ψ, det₀] using hg₀U
  refine mem_of_superset ((hU.preimage hψ_cont).mem_nhds hψ_mem) fun h hh ↦ ?_
  refine ⟨ψ h, hh, ?_⟩
  have hdet : Matrix.GeneralLinearGroup.det (detSection (n := n) (det₀⁻¹ * h)) = det₀⁻¹ * h :=
    isSectionOf_det_detSection (n := n) (R := R) (det₀⁻¹ * h)
  change Matrix.GeneralLinearGroup.det (g₀ * detSection (n := n) (det₀⁻¹ * h)) = h
  rw [map_mul, hdet]
  change det₀ * (det₀⁻¹ * h) = h
  simp

/-- **Example (1) (`main.tex` line 228)**: over any topological commutative ring `R` (e.g. `ℝ` or
`ℂ`), `Matrix.GeneralLinearGroup.det : GL(Fin n, R) → Rˣ` is an open quotient map when `n ≠ 0`. -/
theorem isOpenQuotientMap_glDet {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    _root_.IsOpenQuotientMap
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R → Rˣ) :=
  ⟨isSectionOf_det_detSection.surjective, Matrix.GeneralLinearGroup.continuous_det,
    isOpenMap_glDet⟩

/-- **Example (1) (`main.tex` line 228)**: over any topological commutative ring `R`,
`Units.map Matrix.detMonoidHom : GL(Fin n, R) → Rˣ` is an open quotient map when `n ≠ 0`. -/
theorem isOpenQuotientMap_unitsMap_detMonoidHom {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    _root_.IsOpenQuotientMap
      (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)) :=
  isOpenQuotientMap_glDet

/-- Algebraic quotient-group isomorphism `GL(Fin n, R) / ker(det) ≃* Rˣ` (where
`ker(det) = SL(Fin n, R).toGL.range` by `ker_unitsMap_detMonoidHom_eq_range_toGL`) for `n ≠ 0`.
-/
noncomputable def glDetKerQuotientMulEquiv {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R ⧸
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker ≃*
      Rˣ :=
  QuotientGroup.quotientKerEquivOfSurjective
    (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ)
    isSectionOf_det_detSection.surjective

/-- **Example (1) (`main.tex` line 228)**: topological group isomorphism
`GL(Fin n, R) / ker(det) ≃ₜ* Rˣ` over any topological commutative ring `R` (`n ≠ 0`),
specialized in particular to `R = ℝ` and `R = ℂ` (with `ker(det) = SL(Fin n, R).toGL.range`). -/
noncomputable def glDetKerQuotientContinuousMulEquiv {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Matrix.GeneralLinearGroup (Fin n) R ⧸
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker ≃ₜ*
      Rˣ :=
  ContinuousMulEquiv.quotientKerEquivOfSurjective
    (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ)
    (isOpenMap_glDet.isStrictMap Matrix.GeneralLinearGroup.continuous_det)
    isSectionOf_det_detSection.surjective

/-- Homeomorphism `GL(Fin n, R) / SL(Fin n, R) ≃ₜ Rˣ` induced by
`glDetKerQuotientContinuousMulEquiv` and `ker_unitsMap_detMonoidHom_eq_range_toGL`
(`main.tex` line 228). -/
noncomputable def glDetQuotientHomeomorph {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Matrix.GeneralLinearGroup (Fin n) R ⧸
        (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R).range ≃ₜ
      Rˣ := by
  let hEq :
      (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R).range =
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker :=
    Matrix.SpecialLinearGroup.range_toGL_eq_ker_det
  let eSet : Matrix.GeneralLinearGroup (Fin n) R ⧸
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R).range ≃
      Matrix.GeneralLinearGroup (Fin n) R ⧸
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker :=
    { toFun := Quotient.lift (QuotientGroup.mk :
        Matrix.GeneralLinearGroup (Fin n) R →
          Matrix.GeneralLinearGroup (Fin n) R ⧸
            (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker)
        fun a b hab ↦ QuotientGroup.eq.mpr
          (hEq ▸ QuotientGroup.leftRel_apply.mp hab)
      invFun := Quotient.lift (QuotientGroup.mk :
        Matrix.GeneralLinearGroup (Fin n) R →
          Matrix.GeneralLinearGroup (Fin n) R ⧸
            (Matrix.SpecialLinearGroup.toGL :
              Matrix.SpecialLinearGroup (Fin n) R →*
                Matrix.GeneralLinearGroup (Fin n) R).range)
        fun a b hab ↦ QuotientGroup.eq.mpr
          (hEq.symm ▸ QuotientGroup.leftRel_apply.mp hab)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  let eHomeo : Matrix.GeneralLinearGroup (Fin n) R ⧸
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R).range ≃ₜ
      Matrix.GeneralLinearGroup (Fin n) R ⧸
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker :=
    { eSet with
      continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
      continuous_invFun := continuous_quot_lift _ continuous_quotient_mk' }
  exact eHomeo.trans (glDetKerQuotientContinuousMulEquiv (n := n) (R := R)).toHomeomorph

/-- `Matrix.det` is multiplicative rather than additive on invertible real matrices (`main.tex`
line 228 loosely calls `det` "linear"): `(1 + 1 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 ≠ 2`. -/
theorem det_not_additive_fin_two :
    ((1 + 1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det + (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have h2 : (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← two_smul ℝ]
  rw [h2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  norm_num

end DeterminantExample

section OrthogonalQuotientExample

/-- Upper-triangular real matrices of size `n` with strictly positive diagonal entries. -/
abbrev PosDiagUpperTriangular (n : ℕ) : Type :=
  {U : Matrix (Fin n) (Fin n) ℝ // U.IsUpperTriangular ∧ ∀ i, 0 < U i i}

/-- Index-order reversal conjugation `M ↦ (fun i j ↦ M (Fin.rev i) (Fin.rev j))`. -/
def revMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Fin.rev Fin.rev

/-- Entrywise evaluation of `revMatrix`. -/
@[simp]
theorem revMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    revMatrix M i j = M (Fin.rev i) (Fin.rev j) := rfl

/-- `revMatrix` is an involution. -/
@[simp]
theorem revMatrix_revMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    revMatrix (revMatrix M) = M := by
  ext i j
  simp [Fin.rev_rev]

/-- Continuity of `revMatrix`. -/
@[continuity, fun_prop]
theorem continuous_revMatrix {n : ℕ} : Continuous (revMatrix (n := n)) :=
  continuous_matrix fun i j ↦ continuous_id.matrix_elem (Fin.rev i) (Fin.rev j)

/-- `revMatrix` preserves matrix multiplication. -/
theorem revMatrix_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    revMatrix M * revMatrix N = revMatrix (M * N) := by
  let e : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Matrix.submatrix_mul_equiv M N e e e

/-- `revMatrix` commutes with matrix transposition. -/
theorem revMatrix_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (revMatrix M)ᵀ = revMatrix Mᵀ := by
  ext i j; rfl

/-- Index-order reversal swaps upper- and lower-triangularity. -/
theorem revMatrix_isUpperTriangular_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (revMatrix M).IsUpperTriangular ↔ M.IsLowerTriangular := by
  constructor
  · intro h i j hij
    have hlt : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    simpa [revMatrix_apply, Fin.rev_rev] using @h (Fin.rev i) (Fin.rev j) hlt
  · intro h i j hij
    have hlt : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.mpr hij
    exact h hlt

/-- Index-order reversal turns upper-triangular matrices into lower-triangular ones. -/
theorem revMatrix_isLowerTriangular_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (revMatrix M).IsLowerTriangular ↔ M.IsUpperTriangular := by
  simpa using (revMatrix_isUpperTriangular_iff (revMatrix M)).symm

/-- Positive-definite Gram matrix `A * Aᵀ` associated to `A : GL(Fin n, ℝ)`. -/
noncomputable def glGramPosDef {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    TauCeti.PosDefMatrix n := by
  refine ⟨⟨(A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ, ?_⟩, ?_⟩
  · have h := Matrix.isHermitian_mul_conjTranspose_self (A : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.isHermitian_iff_isSelfAdjoint.mp h
  · have h := Matrix.PosDef.mul_conjTranspose_self (A : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.vecMul_injective_of_isUnit A.isUnit)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Entry-order-reversed positive-definite Gram matrix `(A * Aᵀ).submatrix Fin.rev Fin.rev`. -/
noncomputable def glRevGramPosDef {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    TauCeti.PosDefMatrix n := by
  refine ⟨⟨revMatrix (glGramPosDef A).1.1, ?_⟩, ?_⟩
  · have h : (revMatrix (glGramPosDef A).1.1).IsHermitian := (glGramPosDef A).2.1.submatrix Fin.rev
    exact Matrix.isHermitian_iff_isSelfAdjoint.mp h
  · exact (glGramPosDef A).2.submatrix Fin.rev_injective

/-- Positive-diagonal upper-triangular factor `U` associated to `A : GL(Fin n, ℝ)` via order
reversal and `TauCeti.cholesky`, satisfying `U * Uᵀ = A * Aᵀ`. -/
noncomputable def upperCholeskyFactor {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    PosDiagUpperTriangular n :=
  ⟨revMatrix (TauCeti.cholesky (glRevGramPosDef A)).1,
    (revMatrix_isUpperTriangular_iff _).mpr (TauCeti.cholesky (glRevGramPosDef A)).2.1,
    fun i ↦ (TauCeti.cholesky (glRevGramPosDef A)).2.2 (Fin.rev i)⟩

/-- Reconstruction identity: `(upperCholeskyFactor A).1 * (upperCholeskyFactor A).1ᵀ = A * Aᵀ`. -/
@[simp]
theorem upperCholeskyFactor_mul_transpose {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (upperCholeskyFactor A).1 * (upperCholeskyFactor A).1ᵀ =
      (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [upperCholeskyFactor, revMatrix_transpose, revMatrix_mul,
    TauCeti.cholesky_mul_transpose (glRevGramPosDef A)]
  change revMatrix (revMatrix (glGramPosDef A).1.1) = _
  rw [revMatrix_revMatrix]
  rfl

/-- Every `U : PosDiagUpperTriangular n` has nonzero (strictly positive) determinant. -/
theorem posDiagUpperTriangular_det_ne_zero {n : ℕ} (U : PosDiagUpperTriangular n) :
    U.1.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular U.2.1]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (U.2.2 i).ne'

/-- Inclusion of `PosDiagUpperTriangular n` into `GL(Fin n, ℝ)`. -/
noncomputable def posDiagUpperToGL {n : ℕ} (U : PosDiagUpperTriangular n) :
    Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero U.1 (posDiagUpperTriangular_det_ne_zero U)

/-- Every `posDiagUpperToGL U` lies in `TauCeti.upperTriangularGroup (Fin n) ℝ`. -/
theorem posDiagUpperToGL_mem_upperTriangularGroup {n : ℕ} (U : PosDiagUpperTriangular n) :
    posDiagUpperToGL U ∈ TauCeti.upperTriangularGroup (Fin n) ℝ :=
  TauCeti.UpperTriangularGroup.mem_iff.mpr U.2.1

/-- Left-coset equality in `GL(Fin n, ℝ) / O(n, ℝ)` is characterized by the Gram matrix
`A * Aᵀ`: `mk A = mk B ↔ A * Aᵀ = B * Bᵀ`. -/
theorem quotient_glOrthogonal_eq_iff {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (QuotientGroup.mk A :
        Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) =
      QuotientGroup.mk B ↔
      (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        (B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [QuotientGroup.eq, TauCeti.GLOrthogonal.mem_iff']
  constructor
  · intro h
    have hmul :
        ((A : Matrix (Fin n) (Fin n) ℝ) *
          (((A⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            ((A⁻¹ * B : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ)) *
          (A : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        (A : Matrix (Fin n) (Fin n) ℝ) * 1 * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [h]
    simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.transpose_mul, Matrix.mul_one] at hmul
    have hleft :
        (A : Matrix (Fin n) (Fin n) ℝ) *
            ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (B : Matrix (Fin n) (Fin n) ℝ) *
              ((B : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ)) *
            (A : Matrix (Fin n) (Fin n) ℝ)ᵀ =
          (B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      have hAA : (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by
        rw [← Matrix.coe_units_inv]
        exact Units.mul_inv A
      have hAAT : ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one]
      calc
        (A : Matrix (Fin n) (Fin n) ℝ) *
            ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (B : Matrix (Fin n) (Fin n) ℝ) *
              ((B : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ)) *
            (A : Matrix (Fin n) (Fin n) ℝ)ᵀ =
          ((A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)⁻¹) *
            ((B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]
        _ = (B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hAA, hAAT, Matrix.one_mul, Matrix.mul_one]
    rw [hleft] at hmul
    exact hmul.symm
  · intro h
    simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.transpose_mul]
    have hAA : (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Matrix.coe_units_inv]
      exact Units.inv_mul A
    have hAAT : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one]
    calc
      (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (B : Matrix (Fin n) (Fin n) ℝ) *
          ((B : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ) =
        (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
          ((B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
          ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (A : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
            ((A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ := by rw [h]
      _ = ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (A : Matrix (Fin n) (Fin n) ℝ)) *
            ((A : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((A : Matrix (Fin n) (Fin n) ℝ)⁻¹)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA, hAAT, Matrix.one_mul]

/-- The natural quotient projection `GL(Fin n, ℝ) → GL(Fin n, ℝ) / O(n, ℝ)` is an open
quotient map (`QuotientGroup.isOpenQuotientMap_mk`). -/
theorem isOpenQuotientMap_glOrthogonal_mk (n : ℕ) :
    IsOpenQuotientMap (QuotientGroup.mk :
      Matrix.GeneralLinearGroup (Fin n) ℝ →
        Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- Continuity of the inclusion `posDiagUpperToGL : PosDiagUpperTriangular n → GL(Fin n, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_posDiagUpperToGL {n : ℕ} :
    Continuous (posDiagUpperToGL (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_subtype_val, ?_⟩
  rw [continuous_iff_continuousAt]
  intro U
  have heq : (fun V : PosDiagUpperTriangular n ↦
      (((posDiagUpperToGL V)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)) =
      fun V ↦ V.1⁻¹ := by
    ext V i j
    rw [Matrix.coe_units_inv]
    rfl
  rw [heq]
  exact ContinuousAt.matrix_inv continuous_subtype_val.continuousAt
    (posDiagUpperTriangular_det_ne_zero U)

/-- Continuity of the upper-triangular Cholesky map `upperCholeskyFactor`. -/
@[continuity, fun_prop]
theorem continuous_upperCholeskyFactor {n : ℕ} :
    Continuous (upperCholeskyFactor (n := n)) := by
  have hrev_gram : Continuous (glRevGramPosDef (n := n)) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_revMatrix.comp
      ((Units.continuous_val).matrix_mul (Units.continuous_val.matrix_transpose)))
  exact Continuous.subtype_mk
    (continuous_revMatrix.comp
      (continuous_subtype_val.comp (TauCeti.continuous_cholesky.comp hrev_gram))) _

/-- Explicit homeomorphism (`Example 2`, `main.tex` line 229) between the homogeneous space
`GL(Fin n, ℝ) / O(n, ℝ)` and the space `PosDiagUpperTriangular n` of upper-triangular real
matrices with strictly positive diagonal entries. -/
noncomputable def glOrthogonalQuotientHomeomorph (n : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) ≃ₜ
      PosDiagUpperTriangular n := by
  have hwell : ∀ A B : Matrix.GeneralLinearGroup (Fin n) ℝ,
      (QuotientGroup.mk A :
        Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) =
        QuotientGroup.mk B → upperCholeskyFactor A = upperCholeskyFactor B := by
    intro A B hAB
    rw [quotient_glOrthogonal_eq_iff] at hAB
    have hgram : glRevGramPosDef A = glRevGramPosDef B := by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg revMatrix hAB
    apply Subtype.ext
    exact congrArg (fun M ↦ revMatrix (TauCeti.cholesky M).1) hgram
  let fwd :
      (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) →
        PosDiagUpperTriangular n :=
    Quotient.lift upperCholeskyFactor fun A B hAB ↦ hwell A B (Quotient.sound hAB)
  let inv :
      PosDiagUpperTriangular n →
        Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ :=
    fun U ↦ QuotientGroup.mk (posDiagUpperToGL U)
  have hleft : Function.LeftInverse inv fwd := by
    intro q
    induction q using Quotient.inductionOn with
    | h A =>
      dsimp only [fwd, inv]
      change QuotientGroup.mk (posDiagUpperToGL (upperCholeskyFactor A)) = QuotientGroup.mk A
      rw [quotient_glOrthogonal_eq_iff]
      exact upperCholeskyFactor_mul_transpose A
  have hright : Function.RightInverse inv fwd := by
    intro U
    dsimp only [fwd, inv]
    change upperCholeskyFactor (posDiagUpperToGL U) = U
    let L : TauCeti.PosDiagLowerTriangular n :=
      ⟨revMatrix U.1, (revMatrix_isLowerTriangular_iff U.1).mpr U.2.1, fun i ↦ U.2.2 (Fin.rev i)⟩
    have hUcoe : (posDiagUpperToGL U : Matrix (Fin n) (Fin n) ℝ) = U.1 := rfl
    have hgram : glRevGramPosDef (posDiagUpperToGL U) = TauCeti.choleskyReconstruction L := by
      apply Subtype.ext; apply Subtype.ext
      rw [TauCeti.choleskyReconstruction_coe]
      dsimp only [glRevGramPosDef, glGramPosDef, L]
      rw [hUcoe, revMatrix_transpose, revMatrix_mul]
    apply Subtype.ext
    change revMatrix (TauCeti.cholesky (glRevGramPosDef (posDiagUpperToGL U))).1 = U.1
    rw [hgram, TauCeti.cholesky_choleskyReconstruction L]
    exact revMatrix_revMatrix U.1
  refine
    { toFun := fwd
      invFun := inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := ?_
      continuous_invFun :=
        (isOpenQuotientMap_glOrthogonal_mk n).continuous.comp continuous_posDiagUpperToGL }
  rw [(isOpenQuotientMap_glOrthogonal_mk n).isQuotientMap.continuous_iff]
  exact continuous_upperCholeskyFactor

/-- Global continuous section `(GL(Fin n, ℝ) / O(n, ℝ)) → GL(Fin n, ℝ)` of the quotient map
`QuotientGroup.mk`, mapping each coset to its positive-diagonal upper-triangular representative. -/
noncomputable def glOrthogonalSection (n : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ) →
      Matrix.GeneralLinearGroup (Fin n) ℝ :=
  fun q ↦ posDiagUpperToGL (glOrthogonalQuotientHomeomorph n q)

/-- Continuity of `glOrthogonalSection`. -/
@[continuity, fun_prop]
theorem continuous_glOrthogonalSection (n : ℕ) : Continuous (glOrthogonalSection n) :=
  continuous_posDiagUpperToGL.comp (glOrthogonalQuotientHomeomorph n).continuous

/-- `glOrthogonalSection n` is a section of
`QuotientGroup.mk : GL(Fin n, ℝ) → GL(Fin n, ℝ) / O(n, ℝ)`. -/
theorem isSectionOf_glOrthogonalSection (n : ℕ) :
    IsSectionOf (QuotientGroup.mk :
      Matrix.GeneralLinearGroup (Fin n) ℝ →
        Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ TauCeti.GLOrthogonal (Fin n) ℝ)
      (glOrthogonalSection n) := by
  intro q
  exact (glOrthogonalQuotientHomeomorph n).symm_apply_apply q

end OrthogonalQuotientExample

section CoordSumExample

/-- The Euclidean coordinate-sum map `π(x) = ∑ i, x_i` from `EuclideanSpace ℝ (Fin n)` to `ℝ`. -/
def coordSumQuotient {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x.ofLp i

/-- Unfolding identity for `coordSumQuotient`. -/
theorem coordSumQuotient_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordSumQuotient x = ∑ i : Fin n, x.ofLp i := rfl

/-- Pointwise evaluation of `coordSumQuotient`. -/
@[simp, grind =]
theorem coordSumQuotient_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordSumQuotient x = ∑ i : Fin n, x.ofLp i := rfl

private theorem continuous_coordSumQuotient {n : ℕ} :
    Continuous (coordSumQuotient (n := n)) := by
  unfold coordSumQuotient
  fun_prop

/-- For `n ≠ 0`, `coordSumQuotient : EuclideanSpace ℝ (Fin n) → ℝ` is an open quotient map. -/
theorem isOpenQuotientMap_coordSumQuotient {n : ℕ} [NeZero n] :
    IsOpenQuotientMap (coordSumQuotient (n := n)) := by
  refine ⟨?_, continuous_coordSumQuotient, ?_⟩
  · intro y
    refine ⟨EuclideanSpace.single (0 : Fin n) y, ?_⟩
    simp [coordSumQuotient_apply, PiLp.single_apply]
  · intro U hU
    rw [Metric.isOpen_iff] at hU ⊢
    rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨ε, hε, hball⟩ := hU x hxU
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    let v : EuclideanSpace ℝ (Fin n) :=
      x + EuclideanSpace.single (0 : Fin n) (y - coordSumQuotient x)
    refine ⟨v, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [PiLp.norm_single, Real.norm_eq_abs]
      exact hy
    · simp only [v, coordSumQuotient_apply, PiLp.add_apply, PiLp.single_apply,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

/-- Exact Euclidean fiber distance for `coordSumQuotient`: for `n ≠ 0`,
`Metric.infDist x (coordSumQuotient ⁻¹' {z}) = |coordSumQuotient x - z| / √n`. -/
theorem infDist_preimage_coordSumQuotient {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    Metric.infDist x (coordSumQuotient ⁻¹' {z}) = |coordSumQuotient x - z| / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have hones_norm : ‖ones‖ = Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp [ones]
  let a : EuclideanSpace ℝ (Fin n) := x - ((coordSumQuotient x - z) / n) • ones
  have ha_mem : a ∈ coordSumQuotient ⁻¹' {z} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, a, coordSumQuotient_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem ha_mem).trans_eq ?_
    have hxa : x - a = ((coordSumQuotient x - z) / n) • ones := sub_sub_cancel x _
    rw [dist_eq_norm, hxa, norm_smul, hones_norm, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    apply mul_right_cancel₀ hsqrt_pos.ne'
    rw [mul_assoc, Real.mul_self_sqrt hn_pos.le, div_mul_cancel₀ _ hn_pos.ne',
      div_mul_cancel₀ _ hsqrt_pos.ne']
  · rw [Metric.le_infDist ⟨a, ha_mem⟩]
    intro b hb
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
    rw [div_le_iff₀ hsqrt_pos]
    have hinner : ⟪ones, x - b⟫ = coordSumQuotient x - z := by
      rw [← hb]
      simp [PiLp.inner_apply, ones, coordSumQuotient_apply, Finset.sum_sub_distrib]
    calc
      |coordSumQuotient x - z| = |⟪ones, x - b⟫| := by rw [hinner]
      _ ≤ ‖ones‖ * ‖x - b‖ := abs_real_inner_le_norm ones (x - b)
      _ = dist x b * Real.sqrt n := by rw [hones_norm, dist_eq_norm, mul_comm]

/-- Alternating section `φ : ℝ → EuclideanSpace ℝ (Fin (2 * κ))` of `coordSumQuotient`
sending `y` to `(y + a₀ f₀(y), -a₀ f₀(y), a₁ f₁(y), -a₁ f₁(y), …)`. -/
def alternatingSumSection {κ : ℕ} (a : Fin κ → ℝ) (f : Fin κ → ℝ → ℝ) (y : ℝ) :
    EuclideanSpace ℝ (Fin (2 * κ)) :=
  WithLp.toLp 2 fun i : Fin (2 * κ) ↦
    (if (i : ℕ) = 0 then y else 0) +
      (if (i : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
        (a ⟨(i : ℕ) / 2, by omega⟩ * f ⟨(i : ℕ) / 2, by omega⟩ y)

/-- Unfolding identity for `alternatingSumSection`. -/
theorem alternatingSumSection_def {κ : ℕ} (a : Fin κ → ℝ) (f : Fin κ → ℝ → ℝ) (y : ℝ) :
    alternatingSumSection a f y =
      WithLp.toLp 2 fun i : Fin (2 * κ) ↦
        (if (i : ℕ) = 0 then y else 0) +
          (if (i : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
            (a ⟨(i : ℕ) / 2, by omega⟩ * f ⟨(i : ℕ) / 2, by omega⟩ y) := rfl

/-- Coordinate `0` of `alternatingSumSection` equals `y + a 0 * f 0 y`. -/
@[simp]
theorem alternatingSumSection_ofLp_zero {κ : ℕ} [NeZero κ]
    (a : Fin κ → ℝ) (f : Fin κ → ℝ → ℝ) (y : ℝ) :
    (alternatingSumSection a f y).ofLp 0 = y + a 0 * f 0 y := by
  have h0 : (⟨0 / 2, by have := NeZero.pos κ; omega⟩ : Fin κ) = 0 := rfl
  simp [alternatingSumSection, h0]

/-- Even nonzero coordinate `2 * k` (`k ≠ 0`) of `alternatingSumSection` equals `a k * f k y`. -/
@[simp]
theorem alternatingSumSection_ofLp_two_mul_of_ne {κ : ℕ} [NeZero κ] (a : Fin κ → ℝ)
    (f : Fin κ → ℝ → ℝ) (y : ℝ) {k : Fin κ} (hk : k ≠ 0) :
    (alternatingSumSection a f y).ofLp ⟨2 * (k : ℕ), by omega⟩ = a k * f k y := by
  have hk_val : 2 * (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext (by dsimp; omega))
  have hdiv : (⟨(2 * (k : ℕ)) / 2, by omega⟩ : Fin κ) = k := Fin.ext (by dsimp; omega)
  change (if 2 * (k : ℕ) = 0 then y else 0) +
    (if (2 * (k : ℕ)) % 2 = 0 then (1 : ℝ) else -1) *
      (a ⟨(2 * (k : ℕ)) / 2, by omega⟩ * f ⟨(2 * (k : ℕ)) / 2, by omega⟩ y) = a k * f k y
  rw [hdiv]
  simp [hk_val]

/-- Odd coordinate `2 * k + 1` of `alternatingSumSection` equals `-(a k * f k y)`. -/
@[simp]
theorem alternatingSumSection_ofLp_two_mul_add_one {κ : ℕ} (a : Fin κ → ℝ) (f : Fin κ → ℝ → ℝ)
    (y : ℝ) (k : Fin κ) :
    (alternatingSumSection a f y).ofLp ⟨2 * (k : ℕ) + 1, by omega⟩ = -(a k * f k y) := by
  have hdiv : (⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ : Fin κ) = k := Fin.ext (by dsimp; omega)
  have hmod : (2 * (k : ℕ) + 1) % 2 = 1 := by omega
  change (if 2 * (k : ℕ) + 1 = 0 then y else 0) +
    (if (2 * (k : ℕ) + 1) % 2 = 0 then (1 : ℝ) else -1) *
      (a ⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ * f ⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ y) =
    -(a k * f k y)
  rw [hdiv, hmod]
  norm_num

/-- Continuity of `alternatingSumSection a f` when every component `f k` is continuous. -/
theorem continuous_alternatingSumSection {κ : ℕ} (a : Fin κ → ℝ) {f : Fin κ → ℝ → ℝ}
    (hf : ∀ k : Fin κ, Continuous (f k)) :
    Continuous (alternatingSumSection a f) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * κ) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Continuous.add ?_ (continuous_const.mul (continuous_const.mul (hf _)))
  by_cases hi : (i : ℕ) = 0 <;> simp only [hi, ↓reduceIte]
  · exact continuous_id
  · exact continuous_const

private def finProdTwoEquivFinTwoMul (κ : ℕ) : Fin κ × Fin 2 ≃ Fin (2 * κ) where
  toFun p := ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
  invFun i := (⟨(i : ℕ) / 2, by omega⟩, ⟨(i : ℕ) % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨k, r⟩
    ext <;> dsimp <;> omega
  right_inv i := Fin.ext (by dsimp; omega)

/-- For `κ ≠ 0`, `alternatingSumSection a f` is a section of `coordSumQuotient`. -/
theorem isSectionOf_alternatingSumSection {κ : ℕ} [NeZero κ]
    (a : Fin κ → ℝ) (f : Fin κ → ℝ → ℝ) :
    IsSectionOf (coordSumQuotient (n := 2 * κ)) (alternatingSumSection a f) := by
  intro y
  have h2k : 0 < 2 * κ := by have := NeZero.pos κ; omega
  rw [coordSumQuotient_apply]
  have hsplit : (∑ i : Fin (2 * κ), (alternatingSumSection a f y).ofLp i) =
      (∑ i : Fin (2 * κ), if (i : ℕ) = 0 then y else 0) +
        ∑ i : Fin (2 * κ), (if (i : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
          (a ⟨(i : ℕ) / 2, by omega⟩ * f ⟨(i : ℕ) / 2, by omega⟩ y) := by
    rw [← Finset.sum_add_distrib]; rfl
  have hfirst : (∑ i : Fin (2 * κ), if (i : ℕ) = 0 then y else 0) = y := by
    rw [Finset.sum_eq_single ⟨0, h2k⟩]
    · simp
    · intro b _ hb; simp [show (b : ℕ) ≠ 0 from fun h0 ↦ hb (Fin.ext h0)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsecond : (∑ i : Fin (2 * κ), (if (i : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
      (a ⟨(i : ℕ) / 2, by omega⟩ * f ⟨(i : ℕ) / 2, by omega⟩ y)) = 0 := by
    rw [← (finProdTwoEquivFinTwoMul κ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    change (if (2 * (k : ℕ) + 0) % 2 = 0 then (1 : ℝ) else -1) *
        (a ⟨(2 * (k : ℕ) + 0) / 2, by omega⟩ * f ⟨(2 * (k : ℕ) + 0) / 2, by omega⟩ y) +
      (if (2 * (k : ℕ) + 1) % 2 = 0 then (1 : ℝ) else -1) *
        (a ⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ * f ⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ y) = 0
    have hdiv0 : (⟨(2 * (k : ℕ) + 0) / 2, by omega⟩ : Fin κ) = k := Fin.ext (by dsimp; omega)
    have hdiv1 : (⟨(2 * (k : ℕ) + 1) / 2, by omega⟩ : Fin κ) = k := Fin.ext (by dsimp; omega)
    rw [hdiv0, hdiv1, show (2 * (k : ℕ) + 0) % 2 = 0 by omega,
      show (2 * (k : ℕ) + 1) % 2 = 1 by omega]
    norm_num
  rw [hsplit, hfirst, hsecond, add_zero]

/-- Explicit intrinsic Lipschitz constant associated with `alternatingSumSection a f` when
each `f k` is `K k`-Lipschitz. -/
noncomputable def alternatingSumLipschitzConst {κ : ℕ} (a : Fin κ → ℝ) (K : Fin κ → ℝ≥0) : ℝ :=
  (1 + 2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * Real.sqrt (2 * κ : ℕ)

/-- When each component map `f k` is `K k`-Lipschitz (`κ ≠ 0`), `alternatingSumSection a f`
is an intrinsically Lipschitz section of `coordSumQuotient` with constant
`alternatingSumLipschitzConst a K`. -/
theorem isIntrinsicallyLipschitzSection_alternatingSumSection {κ : ℕ} [NeZero κ]
    (a : Fin κ → ℝ) {f : Fin κ → ℝ → ℝ} {K : Fin κ → ℝ≥0}
    (hf : ∀ k : Fin κ, LipschitzWith (K k) (f k)) :
    IsIntrinsicallyLipschitzSection (coordSumQuotient (n := 2 * κ))
      (alternatingSumLipschitzConst a K) (alternatingSumSection a f) := by
  have hk_pos : 0 < κ := NeZero.pos κ
  have h2k_ge_one : (1 : ℝ) ≤ (2 * κ : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * κ)
  have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * κ : ℕ) := by simpa using Real.sqrt_le_sqrt h2k_ge_one
  have hsum_nonneg : 0 ≤ 2 * ∑ k : Fin κ, |a k| * (K k : ℝ) :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ by positivity)
  refine ⟨?_, isSectionOf_alternatingSumSection a f, fun y₁ y₂ ↦ ?_⟩
  · unfold alternatingSumLipschitzConst
    nlinarith
  · rw [infDist_preimage_coordSumQuotient, isSectionOf_alternatingSumSection a f y₁]
    have hsqrt_pos : 0 < Real.sqrt (2 * κ : ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * κ))
    have hrhs :
        alternatingSumLipschitzConst a K * (|y₁ - y₂| / Real.sqrt (2 * κ : ℕ)) =
          (1 + 2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * |y₁ - y₂| := by
      unfold alternatingSumLipschitzConst
      field_simp [hsqrt_pos.ne']
    rw [hrhs, dist_eq_norm]
    let e₀ : EuclideanSpace ℝ (Fin (2 * κ)) := EuclideanSpace.single (0 : Fin (2 * κ)) (y₁ - y₂)
    let ψ : EuclideanSpace ℝ (Fin (2 * κ)) :=
      WithLp.toLp 2 fun i : Fin (2 * κ) ↦
        (if (i : ℕ) % 2 = 0 then (1 : ℝ) else -1) *
          (a ⟨(i : ℕ) / 2, by omega⟩ *
            (f ⟨(i : ℕ) / 2, by omega⟩ y₁ - f ⟨(i : ℕ) / 2, by omega⟩ y₂))
    have hdecomp : alternatingSumSection a f y₁ - alternatingSumSection a f y₂ = e₀ + ψ := by
      ext i
      simp only [alternatingSumSection, PiLp.sub_apply, PiLp.add_apply, e₀, ψ, PiLp.single_apply]
      by_cases hi : i = 0
      · subst hi
        simp only [Fin.val_zero, ↓reduceIte]
        ring
      · have hi_val : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp only [hi, hi_val, ↓reduceIte]
        ring
    have he₀_norm : ‖e₀‖ = |y₁ - y₂| := by simp [e₀, PiLp.norm_single, Real.norm_eq_abs]
    have hψ_norm : ‖ψ‖ ≤ (2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * |y₁ - y₂| := by
      have hψ_l1 : ‖ψ‖ ≤ ∑ i : Fin (2 * κ), |ψ.ofLp i| := by
        have hsq : ‖ψ‖ ^ 2 ≤ (∑ i : Fin (2 * κ), |ψ.ofLp i|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc
            (∑ i : Fin (2 * κ), (ψ.ofLp i) ^ 2) = ∑ i : Fin (2 * κ), |ψ.ofLp i| ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
            _ ≤ (∑ i : Fin (2 * κ), |ψ.ofLp i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        exact (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2
      refine hψ_l1.trans ?_
      rw [← (finProdTwoEquivFinTwoMul κ).sum_comp, Fintype.sum_prod_type]
      have hcoord :
          ∀ k : Fin κ, ∀ r : Fin 2,
            |ψ.ofLp (finProdTwoEquivFinTwoMul κ (k, r))| ≤ |a k| * (K k : ℝ) * |y₁ - y₂| := by
        intro k r
        have hsign :
            |if (2 * (k : ℕ) + (r : ℕ)) % 2 = 0 then (1 : ℝ) else -1| = 1 := by
          split_ifs <;> norm_num
        have hdiv : (⟨(2 * (k : ℕ) + (r : ℕ)) / 2, by omega⟩ : Fin κ) = k :=
          Fin.ext (by dsimp; omega)
        change |(if (2 * (k : ℕ) + (r : ℕ)) % 2 = 0 then (1 : ℝ) else -1) *
          (a ⟨(2 * (k : ℕ) + (r : ℕ)) / 2, by omega⟩ *
            (f ⟨(2 * (k : ℕ) + (r : ℕ)) / 2, by omega⟩ y₁ -
              f ⟨(2 * (k : ℕ) + (r : ℕ)) / 2, by omega⟩ y₂))| ≤ |a k| * (K k : ℝ) * |y₁ - y₂|
        rw [abs_mul, hsign, one_mul, hdiv, abs_mul]
        have hlip_k : |f k y₁ - f k y₂| ≤ (K k : ℝ) * |y₁ - y₂| := by
          simpa [Real.dist_eq] using (hf k).dist_le_mul y₁ y₂
        calc
          |a k| * |f k y₁ - f k y₂| ≤ |a k| * ((K k : ℝ) * |y₁ - y₂|) :=
            mul_le_mul_of_nonneg_left hlip_k (abs_nonneg _)
          _ = |a k| * (K k : ℝ) * |y₁ - y₂| := by ring
      calc
        (∑ k : Fin κ, ∑ r : Fin 2, |ψ.ofLp (finProdTwoEquivFinTwoMul κ (k, r))|) ≤
            ∑ k : Fin κ, ∑ _r : Fin 2, |a k| * (K k : ℝ) * |y₁ - y₂| :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦ hcoord k r
        _ = (2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * |y₁ - y₂| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
    rw [hdecomp]
    calc
      ‖e₀ + ψ‖ ≤ ‖e₀‖ + ‖ψ‖ := norm_add_le e₀ ψ
      _ ≤ |y₁ - y₂| + (2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * |y₁ - y₂| := by linarith
      _ = (1 + 2 * ∑ k : Fin κ, |a k| * (K k : ℝ)) * |y₁ - y₂| := by ring

end CoordSumExample

section TentCubeBenchmark

/-- The closed axis-aligned Euclidean box `[a, b]^κ` in `EuclideanSpace ℝ (Fin κ)`. -/
def euclideanCube (κ : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin κ)) :=
  {v : EuclideanSpace ℝ (Fin κ) | ∀ i : Fin κ, v.ofLp i ∈ Set.Icc a b}

/-- Unfolding identity for `euclideanCube`. -/
theorem euclideanCube_def (κ : ℕ) (a b : ℝ) :
    euclideanCube κ a b = {v : EuclideanSpace ℝ (Fin κ) | ∀ i : Fin κ, v.ofLp i ∈ Set.Icc a b} :=
  rfl

/-- Membership characterization for `euclideanCube`. -/
@[simp, grind =]
theorem mem_euclideanCube_iff {κ : ℕ} {a b : ℝ} {v : EuclideanSpace ℝ (Fin κ)} :
    v ∈ euclideanCube κ a b ↔ ∀ i : Fin κ, v.ofLp i ∈ Set.Icc a b := Iff.rfl

/-- Compactness of `euclideanCube κ a b`. -/
theorem isCompact_euclideanCube (κ : ℕ) (a b : ℝ) :
    IsCompact (euclideanCube κ a b) := by
  have heq :
      euclideanCube κ a b =
        (EuclideanSpace.equiv (Fin κ) ℝ).toHomeomorph ⁻¹'
          Set.Icc (fun _ : Fin κ ↦ a) (fun _ : Fin κ ↦ b) := by
    ext v
    change (∀ i, a ≤ v.ofLp i ∧ v.ofLp i ≤ b) ↔ (∀ i, a ≤ v.ofLp i) ∧ (∀ i, v.ofLp i ≤ b)
    exact forall_and
  rw [heq]
  exact (EuclideanSpace.equiv (Fin κ) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- Compact-space instance for the subtype `euclideanCube κ a b`. -/
instance compactSpace_euclideanCube (κ : ℕ) (a b : ℝ) :
    CompactSpace (euclideanCube κ a b) :=
  isCompact_iff_compactSpace.mp (isCompact_euclideanCube κ a b)

/-- Nonemptiness of `euclideanCube κ a b` when `a ≤ b`. -/
theorem nonempty_euclideanCube (κ : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (euclideanCube κ a b).Nonempty :=
  ⟨WithLp.toLp 2 fun _ : Fin κ ↦ a, fun _ ↦ Set.left_mem_Icc.mpr hab⟩

/-- Unit-interval period-`2` triangle wave `t ↦ infDist t (2ℤ)` taking values in `[0, 1]`. -/
noncomputable def tentUnitVal (t : ℝ) : ℝ :=
  Metric.infDist t (Set.range fun k : ℤ ↦ (2 * (k : ℝ)))

/-- Unfolding identity for `tentUnitVal`. -/
theorem tentUnitVal_def (t : ℝ) :
    tentUnitVal t = Metric.infDist t (Set.range fun k : ℤ ↦ (2 * (k : ℝ))) :=
  rfl

private theorem tentUnitVal_nonneg (t : ℝ) : 0 ≤ tentUnitVal t :=
  Metric.infDist_nonneg

private theorem tentUnitVal_le_one (t : ℝ) : tentUnitVal t ≤ 1 := by
  unfold tentUnitVal
  let k : ℤ := ⌊(t + 1) / 2⌋
  have hk_lo : (k : ℝ) ≤ (t + 1) / 2 := Int.floor_le _
  have hk_hi : (t + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : dist t (2 * (k : ℝ)) ≤ 1 := by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ habs
  exact Metric.infDist_le_dist_of_mem ⟨k, rfl⟩

private theorem lipschitzWith_tentUnitVal : LipschitzWith 1 tentUnitVal :=
  Metric.lipschitz_infDist_pt _

private theorem tentUnitVal_eq_abs_sub_of_abs_le {t : ℝ} {k : ℤ}
    (hk : |t - 2 * (k : ℝ)| ≤ 1) :
    tentUnitVal t = |t - 2 * (k : ℝ)| := by
  unfold tentUnitVal
  apply le_antisymm
  · rw [← Real.dist_eq]; exact Metric.infDist_le_dist_of_mem ⟨k, rfl⟩
  · have hne : (Set.range fun m : ℤ ↦ (2 * (m : ℝ))).Nonempty := ⟨0, 0, by simp⟩
    rw [Metric.le_infDist hne]
    rintro _ ⟨m, rfl⟩
    rw [Real.dist_eq]
    by_cases hmk : m = k
    · subst hmk; exact le_rfl
    · have hdiff_int : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hmk)
        simpa [Int.cast_abs, Int.cast_sub] using (Int.cast_le.mpr h1 : ((1 : ℤ) : ℝ) ≤ _)
      have hdiff2 : 2 ≤ |2 * (m : ℝ) - 2 * (k : ℝ)| := by
        have heq : 2 * (m : ℝ) - 2 * (k : ℝ) = (2 : ℝ) * ((m : ℝ) - (k : ℝ)) := by ring
        rw [heq, abs_mul, abs_of_pos zero_lt_two]; linarith
      have htri : |2 * (m : ℝ) - 2 * (k : ℝ)| ≤ |t - 2 * (m : ℝ)| + |t - 2 * (k : ℝ)| := by
        have heq : 2 * (m : ℝ) - 2 * (k : ℝ) = (t - 2 * (k : ℝ)) - (t - 2 * (m : ℝ)) := by ring
        rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith

private theorem tentUnitVal_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tentUnitVal t = t := by
  have habs : |t - 2 * ((0 : ℤ) : ℝ)| ≤ 1 := by
    simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_nonneg ht.1]; exact ht.2
  rw [tentUnitVal_eq_abs_sub_of_abs_le habs]
  simp [abs_of_nonneg ht.1]

private theorem tentUnitVal_add_two (t : ℝ) : tentUnitVal (t + 2) = tentUnitVal t := by
  let S : Set ℝ := Set.range fun k : ℤ ↦ (2 * (k : ℝ))
  have hS : (fun x : ℝ ↦ x + 2) '' S = S := by
    ext x
    simp only [S, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k + 1, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨2 * ((k - 1 : ℤ) : ℝ), ⟨k - 1, rfl⟩, by push_cast; ring⟩
  have hiso : Isometry (fun x : ℝ ↦ x + 2) := Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
  change Metric.infDist (t + 2) S = Metric.infDist t S
  nth_rw 1 [← hS]
  exact Metric.infDist_image hiso

private noncomputable def tentUnit (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨tentUnitVal t, tentUnitVal_nonneg t, tentUnitVal_le_one t⟩

private theorem isOpenQuotientMap_tentUnit : _root_.IsOpenQuotientMap tentUnit := by
  refine ⟨fun y ↦ ⟨y.1, Subtype.ext (tentUnitVal_of_mem_Icc y.2)⟩,
    Continuous.subtype_mk lipschitzWith_tentUnitVal.continuous _, ?_⟩
  intro U hU
  rw [Metric.isOpen_iff] at hU ⊢
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := hU x hxU
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  let k : ℤ := ⌊(x + 1) / 2⌋
  have hk_lo : 2 * (k : ℝ) - 1 ≤ x := by linarith [Int.floor_le ((x + 1) / 2)]
  have hk_hi : x ≤ 2 * (k : ℝ) + 1 := by linarith [(Int.lt_floor_add_one ((x + 1) / 2)).le]
  have hx_val : (tentUnit x : ℝ) = |x - 2 * (k : ℝ)| :=
    tentUnitVal_eq_abs_sub_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx_val] at hz
  by_cases hxp : 0 ≤ x - 2 * (k : ℝ)
  · rw [abs_of_nonneg hxp] at hz
    refine ⟨2 * (k : ℝ) + z.1, hball ?_, Subtype.ext ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have heq : (2 * (k : ℝ) + z.1) - x = z.1 - (x - 2 * (k : ℝ)) := by ring
      rwa [heq]
    · change tentUnitVal (2 * (k : ℝ) + z.1) = z.1
      rw [tentUnitVal_eq_abs_sub_of_abs_le (k := k)]
      · simp [abs_of_nonneg z.2.1]
      · simp [abs_of_nonneg z.2.1, z.2.2]
  · rw [abs_of_neg (not_le.mp hxp)] at hz
    refine ⟨2 * (k : ℝ) - z.1, hball ?_, Subtype.ext ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have heq : (2 * (k : ℝ) - z.1) - x = -(z.1 - -(x - 2 * (k : ℝ))) := by ring
      rwa [heq, abs_neg]
    · change tentUnitVal (2 * (k : ℝ) - z.1) = z.1
      have heq : (2 * (k : ℝ) - z.1) - 2 * (k : ℝ) = -z.1 := by ring
      rw [tentUnitVal_eq_abs_sub_of_abs_le (k := k)]
      · rw [heq, abs_neg, abs_of_nonneg z.2.1]
      · rw [heq, abs_neg, abs_of_nonneg z.2.1]
        exact z.2.2

/-- Real-valued period-`2(b - a)` triangle wave onto `[a, b]`. -/
noncomputable def tentIntervalVal (a b x : ℝ) : ℝ :=
  a + (b - a) * tentUnitVal ((x - a) / (b - a))

/-- Period-`2(b - a)` triangle-wave retraction `ℝ → Set.Icc a b` for `a ≤ b`. -/
noncomputable def tentInterval (a b : ℝ) (hab : a ≤ b) (x : ℝ) : Set.Icc a b :=
  ⟨tentIntervalVal a b x,
    by
      have h0 := mul_nonneg (sub_nonneg.mpr hab) (tentUnitVal_nonneg ((x - a) / (b - a)))
      unfold tentIntervalVal; linarith,
    by
      have h1 :=
        mul_le_mul_of_nonneg_left (tentUnitVal_le_one ((x - a) / (b - a))) (sub_nonneg.mpr hab)
      unfold tentIntervalVal; linarith⟩

/-- Unfolding identity for `tentInterval`. -/
theorem tentInterval_def (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    (tentInterval a b hab x : ℝ) = tentIntervalVal a b x := rfl

/-- Coercion of `tentInterval a b hab x` to `ℝ`. -/
@[simp, grind =]
theorem coe_tentInterval (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    (tentInterval a b hab x : ℝ) = a + (b - a) * tentUnitVal ((x - a) / (b - a)) := rfl

/-- `tentInterval a b hab` is `1`-Lipschitz for all `a ≤ b`. -/
theorem lipschitzWith_tentInterval (a b : ℝ) (hab : a ≤ b) :
    LipschitzWith 1 (tentInterval a b hab) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    coe_tentInterval, coe_tentInterval]
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    have heq :
        (a + (b - a) * tentUnitVal ((x - a) / (b - a))) -
            (a + (b - a) * tentUnitVal ((y - a) / (b - a))) =
          (b - a) * (tentUnitVal ((x - a) / (b - a)) - tentUnitVal ((y - a) / (b - a))) := by
      ring
    rw [heq, abs_mul, abs_of_pos hba]
    have hlip :
        |tentUnitVal ((x - a) / (b - a)) - tentUnitVal ((y - a) / (b - a))| ≤
          |(x - a) / (b - a) - (y - a) / (b - a)| := by
      simpa [Real.dist_eq] using
        lipschitzWith_tentUnitVal.dist_le_mul ((x - a) / (b - a)) ((y - a) / (b - a))
    calc
      (b - a) * |tentUnitVal ((x - a) / (b - a)) - tentUnitVal ((y - a) / (b - a))| ≤
          (b - a) * |(x - a) / (b - a) - (y - a) / (b - a)| :=
        mul_le_mul_of_nonneg_left hlip hba.le
      _ = |x - y| := by
        have hdiv : (x - a) / (b - a) - (y - a) / (b - a) = (x - y) / (b - a) := by ring
        rw [hdiv, abs_div, abs_of_pos hba, mul_div_cancel₀ _ hba.ne']

/-- Continuity of `tentInterval a b hab`. -/
@[continuity, fun_prop]
theorem continuous_tentInterval (a b : ℝ) (hab : a ≤ b) :
    Continuous (tentInterval a b hab) :=
  (lipschitzWith_tentInterval a b hab).continuous

/-- `tentInterval a b hab` fixes `[a, b]` pointwise. -/
@[simp]
theorem tentInterval_of_mem_Icc (a b : ℝ) (hab : a ≤ b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    tentInterval a b hab x = ⟨x, hx⟩ := by
  ext
  rw [coe_tentInterval]
  rcases hab.eq_or_lt with rfl | hab_lt
  · linarith [hx.1, hx.2]
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hunit : (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
    rw [tentUnitVal_of_mem_Icc hunit, mul_div_cancel₀ _ hba.ne']
    ring

/-- The canonical inclusion `Subtype.val : Set.Icc a b → ℝ` is a section of
`tentInterval a b hab`. -/
theorem isSectionOf_val_tentInterval (a b : ℝ) (hab : a ≤ b) :
    IsSectionOf (tentInterval a b hab) (Subtype.val : Set.Icc a b → ℝ) :=
  fun y ↦ tentInterval_of_mem_Icc a b hab y.2

/-- Periodicity of `tentInterval a b hab` with period `2 * (b - a)`. -/
@[simp]
theorem tentInterval_add_two_mul_sub (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    tentInterval a b hab (x + 2 * (b - a)) = tentInterval a b hab x := by
  ext
  rw [coe_tentInterval, coe_tentInterval]
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · have hba : (b - a) ≠ 0 := (sub_pos.mpr hab_lt).ne'
    have hdiv : (x + 2 * (b - a) - a) / (b - a) = (x - a) / (b - a) + 2 := by
      field_simp [hba]; ring
    rw [hdiv, tentUnitVal_add_two]

private noncomputable def affineHomeoReal {a b : ℝ} (hab : a < b) : ℝ ≃ₜ ℝ where
  toFun x := (x - a) / (b - a)
  invFun t := a + (b - a) * t
  left_inv x := by have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba]; ring
  right_inv t := by have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba]; ring
  continuous_toFun := (continuous_id.sub continuous_const).div_const (b - a)
  continuous_invFun := continuous_const.add (continuous_const.mul continuous_id)

private noncomputable def affineHomeoIcc {a b : ℝ} (hab : a < b) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc a b where
  toFun t :=
    ⟨a + (b - a) * t.1,
      by linarith [mul_nonneg (sub_nonneg.mpr hab.le) t.2.1],
      by linarith [mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr hab.le)]⟩
  invFun y :=
    ⟨(y.1 - a) / (b - a),
      div_nonneg (sub_nonneg.mpr y.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right y.2.2 a)⟩
  left_inv t := by
    ext; dsimp
    have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba]; ring
  right_inv y := by
    ext; dsimp
    have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba]; ring
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) _
  continuous_invFun :=
    Continuous.subtype_mk
      ((continuous_subtype_val.sub continuous_const).div_const (b - a)) _

private theorem homeomorph_isOpenQuotientMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) : IsOpenQuotientMap e :=
  ⟨e.surjective, e.continuous, e.isOpenMap⟩

/-- `tentInterval a b hab : ℝ → Set.Icc a b` is an open quotient map for all `a ≤ b`
(in particular for `a < b`). -/
theorem isOpenQuotientMap_tentInterval (a b : ℝ) (hab : a ≤ b) :
    IsOpenQuotientMap (tentInterval a b hab) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hsub : Subsingleton (Set.Icc a a) :=
      ⟨fun u v ↦ Subtype.ext (by linarith [u.2.1, u.2.2, v.2.1, v.2.2])⟩
    refine ⟨(isSectionOf_val_tentInterval a a le_rfl).surjective,
      continuous_tentInterval a a le_rfl, fun U _ ↦ ?_⟩
    rcases (tentInterval a a le_rfl '' U).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · rw [he]; exact isOpen_empty
    · rw [show tentInterval a a le_rfl '' U = Set.univ by ext z; simp [Subsingleton.elim z y, hy]]
      exact isOpen_univ
  · have hcomp : tentInterval a b hab =
        (affineHomeoIcc hab_lt ∘ tentUnit) ∘ affineHomeoReal hab_lt := by ext x; rfl
    rw [hcomp]
    exact ((homeomorph_isOpenQuotientMap (affineHomeoIcc hab_lt)).comp
      isOpenQuotientMap_tentUnit).comp (homeomorph_isOpenQuotientMap (affineHomeoReal hab_lt))

/-- Coordinatewise period-`2(b - a)` tent-wave retraction
`EuclideanSpace ℝ (Fin κ) → euclideanCube κ a b` for `a ≤ b`. -/
noncomputable def tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin κ)) : euclideanCube κ a b :=
  ⟨WithLp.toLp 2 fun i : Fin κ ↦ (tentInterval a b hab (v.ofLp i) : ℝ),
    fun i ↦ (tentInterval a b hab (v.ofLp i)).2⟩

/-- Unfolding identity for `tentCube`. -/
theorem tentCube_def (κ : ℕ) (a b : ℝ) (hab : a ≤ b) (v : EuclideanSpace ℝ (Fin κ)) :
    (tentCube κ a b hab v : EuclideanSpace ℝ (Fin κ)) =
      WithLp.toLp 2 fun i : Fin κ ↦ (tentInterval a b hab (v.ofLp i) : ℝ) := rfl

/-- Coordinatewise evaluation of `tentCube`. -/
@[simp, grind =]
theorem ofLp_coe_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin κ)) (i : Fin κ) :
    (tentCube κ a b hab v : EuclideanSpace ℝ (Fin κ)).ofLp i =
      (tentInterval a b hab (v.ofLp i) : ℝ) := rfl

/-- `tentCube κ a b hab` is `1`-Lipschitz in the Euclidean `L²` metric. -/
theorem lipschitzWith_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    LipschitzWith 1 (tentCube κ a b hab) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
  simpa [Subtype.dist_eq, Real.dist_eq] using
    (lipschitzWith_tentInterval a b hab).dist_le_mul (u.ofLp i) (v.ofLp i)

/-- Continuity of `tentCube κ a b hab`. -/
@[continuity, fun_prop]
theorem continuous_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    Continuous (tentCube κ a b hab) :=
  (lipschitzWith_tentCube κ a b hab).continuous

/-- The canonical inclusion `Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)` is a
section of `tentCube κ a b hab`. -/
theorem isSectionOf_val_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    IsSectionOf (tentCube κ a b hab)
      (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) := by
  intro x; ext i
  change (tentInterval a b hab (x.1.ofLp i) : ℝ) = x.1.ofLp i
  rw [tentInterval_of_mem_Icc a b hab (x.2 i)]

private def cubeHomeoPi (κ : ℕ) (a b : ℝ) :
    (Fin κ → Set.Icc a b) ≃ₜ euclideanCube κ a b where
  toFun u := ⟨WithLp.toLp 2 fun i : Fin κ ↦ (u i).1, fun i ↦ (u i).2⟩
  invFun v i := ⟨v.1.ofLp i, v.2 i⟩
  left_inv u := by ext i; rfl
  right_inv v := by ext i; rfl
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin κ ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _
  continuous_invFun := continuous_pi fun i ↦ Continuous.subtype_mk
    ((PiLp.continuous_apply 2 (fun _ : Fin κ ↦ ℝ) i).comp continuous_subtype_val) _

/-- `tentCube κ a b hab` is an open quotient map for all `a ≤ b`
(in particular for `a < b`). -/
theorem isOpenQuotientMap_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    IsOpenQuotientMap (tentCube κ a b hab) := by
  have hcomp : tentCube κ a b hab =
      (cubeHomeoPi κ a b ∘ Pi.map (fun _ : Fin κ ↦ tentInterval a b hab)) ∘
        (EuclideanSpace.equiv (Fin κ) ℝ).toHomeomorph := by ext v i; rfl
  rw [hcomp]
  exact ((homeomorph_isOpenQuotientMap (cubeHomeoPi κ a b)).comp
    (IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_tentInterval a b hab)).comp
    (homeomorph_isOpenQuotientMap (EuclideanSpace.equiv (Fin κ) ℝ).toHomeomorph)

/-- Exact fiber distance on `euclideanCube κ a b`: for all `x, z : euclideanCube κ a b`,
the distance from `x` to `tentCube κ a b hab ⁻¹' {z}` equals `‖(x : _) - (z : _)‖`. -/
@[simp]
theorem infDist_preimage_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (x z : euclideanCube κ a b) :
    Metric.infDist (x : EuclideanSpace ℝ (Fin κ)) (tentCube κ a b hab ⁻¹' {z}) =
      ‖(x : EuclideanSpace ℝ (Fin κ)) - (z : EuclideanSpace ℝ (Fin κ))‖ := by
  have hsec := isSectionOf_val_tentCube κ a b hab
  apply le_antisymm
  · simpa [dist_eq_norm] using hsec.infDist_le_dist (x : EuclideanSpace ℝ (Fin κ)) z
  · rw [Metric.le_infDist (hsec.preimage_singleton_nonempty z)]
    intro w hw
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
    have hlip := (lipschitzWith_tentCube κ a b hab).dist_le_mul (x : EuclideanSpace ℝ (Fin κ)) w
    rw [NNReal.coe_one, one_mul, hsec x, hw, Subtype.dist_eq, dist_eq_norm] at hlip
    exact hlip

/-- The canonical inclusion `Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)` is an
intrinsically `1`-Lipschitz section of `tentCube κ a b hab`. -/
theorem isIntrinsicallyLipschitzSection_val_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    IsIntrinsicallyLipschitzSection (tentCube κ a b hab) 1
      (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) := by
  refine ⟨le_rfl, isSectionOf_val_tentCube κ a b hab, fun x z ↦ ?_⟩
  rw [one_mul, infDist_preimage_tentCube, dist_eq_norm]

/-- The canonical inclusion `Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)`
satisfies `IsSublinearSection`. -/
theorem isSublinearSection_val_tentCube (κ : ℕ) (a b : ℝ) :
    IsSublinearSection (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) :=
  isSublinearSection_subtypeVal

/-- Exact value `√κ * (b - a)` of `intrinsicSectionBound` for `tentCube κ a b hab`
and `Subtype.val`. -/
theorem intrinsicSectionBound_tentCube (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    intrinsicSectionBound (tentCube κ a b hab)
        (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) =
      Real.sqrt κ * (b - a) := by
  have : Nonempty (euclideanCube κ a b) := (nonempty_euclideanCube κ hab).to_subtype
  have hsec := isSectionOf_val_tentCube κ a b hab
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let ca : euclideanCube κ a b :=
    ⟨WithLp.toLp 2 fun _ : Fin κ ↦ a, fun _ ↦ Set.left_mem_Icc.mpr hab⟩
  let cb : euclideanCube κ a b :=
    ⟨WithLp.toLp 2 fun _ : Fin κ ↦ b, fun _ ↦ Set.right_mem_Icc.mpr hab⟩
  apply le_antisymm
  · rw [intrinsicSectionBound_le_iff hsec continuous_subtype_val]
    intro x z
    rw [infDist_preimage_tentCube]
    have h0 : 0 ≤ Real.sqrt κ * (b - a) := mul_nonneg (Real.sqrt_nonneg _) hba
    rw [← sq_le_sq₀ (norm_nonneg _) h0, EuclideanSpace.real_norm_sq_eq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg κ)]
    calc
      (∑ i : Fin κ, ((x.1 - z.1).ofLp i) ^ 2) ≤ ∑ _i : Fin κ, (b - a) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := x.2 i
        have hzi := z.2 i
        have habs : |(x.1 - z.1).ofLp i| ≤ b - a := by
          change |x.1.ofLp i - z.1.ofLp i| ≤ b - a
          exact abs_le.mpr ⟨by linarith [hxi.1, hzi.2], by linarith [hxi.2, hzi.1]⟩
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
      _ = (κ : ℝ) * (b - a) ^ 2 := by simp
  · refine (infDist_le_intrinsicSectionBound hsec continuous_subtype_val cb ca).trans_eq' ?_
    rw [infDist_preimage_tentCube, EuclideanSpace.norm_eq]
    have hsum :
        (∑ i : Fin κ, ‖(cb.1 - ca.1) i‖ ^ 2) = (κ : ℝ) * (b - a) ^ 2 := by
      simp [cb, ca, Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg κ), Real.sqrt_sq hba]

/-- Exact value `b - a` of `intrinsicSectionBound` on the one-dimensional interval cube
`euclideanCube 1 a b`. -/
@[simp]
theorem intrinsicSectionBound_tentCube_one (a b : ℝ) (hab : a ≤ b) :
    intrinsicSectionBound (tentCube 1 a b hab)
        (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) =
      b - a := by
  simp [intrinsicSectionBound_tentCube]

end TentCubeBenchmark

end Papers.arxiv_2501_05804
