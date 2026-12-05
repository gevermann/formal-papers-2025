module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Biderivation.Commuting
public import PaperLib.RingTheory.Derivation.JordanDerivation.Defs
public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Basic
public import PaperLib.LinearAlgebra.Matrix.Persymmetric
public import PaperLib.RingTheory.Nilpotent.HeisenbergAlgebra

import Mathlib.Tactic.FinCases

/-!
# Foundations for Commuting Maps on the Heisenberg Algebra

Foundational definitions, subspaces, sufficiency results, basis decompositions, and
coordinate-functional lemmas for Jordan Bounds and Ellis Edinkrah, *Commuting maps on the
Heisenberg algebra* (`arXiv:2511.16638`), built on canonical carriers from `PaperLib` and
`TauCeti`, formalized in Lean with standard axioms.

## Main declarations

- **Standard forms & commuting maps**: `HasUnitalCentralStandardForm`,
  `HasUnitalAbstractStandardForm`, `hasUnitalAbstractStandardForm_and_isCommutingMap_iff`,
  `HasStandardForm`, `HasLinearStandardForm`, `hasStandardForm_toAddMonoidHom_iff`,
  `isCommutingMap_iff_addMonoidHom_isCommutingMap`, `leftMulMap`
- **Boundary-zero & hollow skew-persymmetric subspaces**: `IsOuterBoundaryZero`,
  `outerZeroSubmodule`, `outerZeroEquivInnerMatrix`, `IsHollowSkewPersymmetric`,
  `hollowSkewPersymSubmodule`, `hollowSkewPersymSubmodule_le_outerZeroSubmodule`,
  `hollowSkewPersymSubmodule_three_eq_bot`
- **Sufficiency & counterexample**: `mul_outerZero_eq_zero`, `outerZero_mul_eq_zero`,
  `mul_outerZero`, `outerZero_mul`, `anticommutator_outerZero`, `mul_mul_outerZero_eq_zero`,
  `outerZero_mul_mul_eq_zero`, `anticommutator_commute`,
  `antiTranspose_mul_hollowSkewPersym_mul_eq_zero`,
  `hollowSkewPersym_mul_antiTranspose_mul_eq_zero`, `heisenbergDecompAddMap`,
  `heisenbergModelMap`, `isCommutingMap_heisenbergDecompAddMap`,
  `isCommutingMap_heisenbergModelMap`, `exists_hollow_persymmetric_outerZero_not_commuting_rat`
- **Basis & coordinate functionals on `Matrix.heisenbergSubalgebra`**: `heisenbergAlgebra_ext_iff`,
  `eq_sum_heisenberg_basis`, `coordRow`, `coordCol`, `apply_eq_sum_coord`, `coordRow_eCol_eq_zero`,
  `coordCol_eRow_eq_zero`, `coordCol_eRow_skew`, `coordRow_eRow_eq_coordCol_eCol`,
  `coordRow_eCol_skew`, `coordCol_apply_eq_sum`, `coordRow_apply_eq_sum`

## Source correspondence

- `heisenberg3.tex`:
  - Abstract & Section 1 (`\label{standard form}`, lines 42–91) — `HasUnitalCentralStandardForm`,
    `HasUnitalAbstractStandardForm`, `HasStandardForm`, `HasLinearStandardForm`
  - Section 2 (`\label{prelim}`, lines 101–112) — `outerZeroSubmodule`,
    `hollowSkewPersymSubmodule`, `leftMulMap`
  - Section 2 (`\label{l0}`, Eqs. `\label{e4}`, lines 176–234) — `coordRow`,
    `coordCol`, `coordRow_eCol_eq_zero`, `coordCol_eRow_eq_zero`, `coordCol_eRow_skew`,
    `coordRow_eRow_eq_coordCol_eCol`, `coordRow_eCol_skew`, `coordCol_apply_eq_sum`,
    `coordRow_apply_eq_sum`

## Formalization notes

- Section 1 (line 90) describes $\mathcal{P}_n$ in prose as hollow *persymmetric* matrices inside
  $\mathcal{C}_n$, whereas Section 2 (line 106) and Section 3 (lines 286, 295) define and use
  $\mathcal{P}_n$ as hollow *skew-persymmetric* matrices ($A = -A^\tau$ with zero anti-diagonal);
  `exists_hollow_persymmetric_outerZero_not_commuting_rat` gives a concrete counterexample over
  $\mathbb{Q}$ at $n = 4$ showing skew-persymmetry is required.
- Section 2 (line 104) writes $A' \in M_{n-1}$ in the block display for $\mathcal{C}_n(F)$, where
  removing the first and $n$-th rows and columns leaves $A' \in M_{n-2}(F)$
  (`outerZeroEquivInnerMatrix`).
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

section CommutingMapsAndStandardForms

/-- Bridge between `NonAssocRing.IsCommutingMap` and `AddMonoidHom.IsCommutingMap`. -/
theorem isCommutingMap_iff_addMonoidHom_isCommutingMap {R A : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {f : A →ₗ[R] A} :
    NonAssocRing.IsCommutingMap f ↔ f.toAddMonoidHom.IsCommutingMap := by
  rw [NonAssocRing.isCommutingMap_iff, AddMonoidHom.isCommutingMap_iff_mul_eq]; rfl

/-- Unital central standard form: `f x = c * x + μ x` with `c ∈ Z(R)` and `μ : R →+ Z(R)`. -/
def HasUnitalCentralStandardForm {R : Type*} [NonAssocSemiring R] (f : R →+ R) : Prop :=
  ∃ (c : Subsemiring.center R) (μ : R →+ Subsemiring.center R),
    ∀ x : R, f x = (c : R) * x + (μ x : R)
theorem hasUnitalCentralStandardForm_def {R : Type*} [NonAssocSemiring R] (f : R →+ R) :
    HasUnitalCentralStandardForm f =
      ∃ (c : Subsemiring.center R) (μ : R →+ Subsemiring.center R),
        ∀ x : R, f x = (c : R) * x + (μ x : R) := by
  unfold HasUnitalCentralStandardForm; rfl
@[simp, grind =]
theorem hasUnitalCentralStandardForm_iff {R : Type*} [NonAssocSemiring R] {f : R →+ R} :
    HasUnitalCentralStandardForm f ↔
      ∃ (c : Subsemiring.center R) (μ : R →+ Subsemiring.center R),
        ∀ x : R, f x = (c : R) * x + (μ x : R) := by
  rw [hasUnitalCentralStandardForm_def]

/-- Unital abstract standard form: `f x = c * x + μ x` with `c : R` and `μ : R →+ Z(R)`. -/
def HasUnitalAbstractStandardForm {R : Type*} [NonAssocSemiring R] (f : R →+ R) : Prop :=
  ∃ (c : R) (μ : R →+ Subsemiring.center R), ∀ x : R, f x = c * x + (μ x : R)
theorem hasUnitalAbstractStandardForm_def {R : Type*} [NonAssocSemiring R] (f : R →+ R) :
    HasUnitalAbstractStandardForm f =
      ∃ (c : R) (μ : R →+ Subsemiring.center R), ∀ x : R, f x = c * x + (μ x : R) := by
  unfold HasUnitalAbstractStandardForm; rfl
@[simp, grind =]
theorem hasUnitalAbstractStandardForm_iff {R : Type*} [NonAssocSemiring R] {f : R →+ R} :
    HasUnitalAbstractStandardForm f ↔
      ∃ (c : R) (μ : R →+ Subsemiring.center R), ∀ x : R, f x = c * x + (μ x : R) := by
  rw [hasUnitalAbstractStandardForm_def]

/-- Every map in unital central standard form on an associative semiring is commuting. -/
theorem HasUnitalCentralStandardForm.isCommutingMap {R : Type*} [Semiring R]
    {f : R →+ R} (hf : HasUnitalCentralStandardForm f) : f.IsCommutingMap := by
  rcases hasUnitalCentralStandardForm_iff.mp hf with ⟨c, μ, h⟩
  rw [AddMonoidHom.isCommutingMap_iff_mul_eq]; intro x
  rw [h x, add_mul, mul_add, ← mul_assoc, Subsemiring.mem_center_iff.mp c.2 x,
    Subsemiring.mem_center_iff.mp (μ x).2 x]

/-- Every map in unital central standard form also has unital abstract standard form. -/
theorem HasUnitalCentralStandardForm.hasUnitalAbstractStandardForm {R : Type*}
    [NonAssocSemiring R] {f : R →+ R} (hf : HasUnitalCentralStandardForm f) :
    HasUnitalAbstractStandardForm f :=
  let ⟨c, μ, h⟩ := hasUnitalCentralStandardForm_iff.mp hf
  hasUnitalAbstractStandardForm_iff.mpr ⟨c.1, μ, h⟩

/-- Equivalence between commuting unital abstract standard form and unital central standard
form. -/
theorem hasUnitalAbstractStandardForm_and_isCommutingMap_iff {R : Type*} [Ring R]
    {f : R →+ R} :
    HasUnitalAbstractStandardForm f ∧ f.IsCommutingMap ↔ HasUnitalCentralStandardForm f := by
  refine ⟨fun ⟨habs, hf⟩ ↦ ?_,
    fun hf ↦ ⟨hf.hasUnitalAbstractStandardForm, hf.isCommutingMap⟩⟩
  rcases hasUnitalAbstractStandardForm_iff.mp habs with ⟨c, μ, h⟩
  let μ' : R →+ R := (Subsemiring.center R).subtype.toAddMonoidHom.comp μ
  have hμ' : μ'.IsCommutingMap := AddMonoidHom.isCommutingMap_iff_mul_eq.mpr fun x ↦
    (Subsemiring.mem_center_iff.mp (μ x).2 x).symm
  have hc1 : (f - μ') 1 = c := by
    change f 1 - (μ 1 : R) = c; rw [h 1, mul_one, add_sub_cancel_right]
  exact hasUnitalCentralStandardForm_iff.mpr ⟨⟨c, Subsemiring.mem_center_iff.mpr <|
    Subring.mem_center_iff.mp (hc1 ▸ (hf.sub hμ').map_one_mem_center)⟩, μ, h⟩

/-- Module/algebra standard form over `R`: `f x = c • x + μ x` with `c : R` and additive
`μ : A →+ NonUnitalSubsemiring.center A`. -/
def HasStandardForm (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (f : A →+ A) : Prop :=
  ∃ (c : R) (μ : A →+ NonUnitalSubsemiring.center A), ∀ x : A, f x = c • x + (μ x : A)
theorem hasStandardForm_def (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (f : A →+ A) :
    HasStandardForm R f = ∃ (c : R) (μ : A →+ NonUnitalSubsemiring.center A),
      ∀ x : A, f x = c • x + (μ x : A) := by
  unfold HasStandardForm; rfl
@[simp, grind =]
theorem hasStandardForm_iff (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {f : A →+ A} :
    HasStandardForm R f ↔ ∃ (c : R) (μ : A →+ NonUnitalSubsemiring.center A),
      ∀ x : A, f x = c • x + (μ x : A) := by
  rw [hasStandardForm_def]

/-- Every additive map in `R`-standard form on an associative `R`-algebra is commuting. -/
theorem HasStandardForm.isCommutingMap {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {f : A →+ A} (hf : HasStandardForm R f) : f.IsCommutingMap := by
  rcases (hasStandardForm_iff R).mp hf with ⟨c, μ, h⟩
  rw [AddMonoidHom.isCommutingMap_iff_mul_eq]; intro x
  rw [h x, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    NonUnitalSubsemiring.mem_center_iff.mp (μ x).2 x]

/-- On a unital associative `R`-algebra, `HasStandardForm R f` implies
`HasUnitalCentralStandardForm f`. -/
theorem HasStandardForm.hasUnitalCentralStandardForm {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {f : A →+ A} (hf : HasStandardForm R f) : HasUnitalCentralStandardForm f := by
  rcases (hasStandardForm_iff R).mp hf with ⟨c, μ, h⟩
  refine hasUnitalCentralStandardForm_iff.mpr
    ⟨⟨algebraMap R A c, Subsemiring.mem_center_iff.mpr fun x ↦ (Algebra.commutes c x).symm⟩,
      { toFun := fun x ↦ ⟨(μ x : A), Subsemiring.mem_center_iff.mpr
          (NonUnitalSubsemiring.mem_center_iff.mp (μ x).2)⟩
        map_zero' := Subtype.ext (congrArg Subtype.val (map_zero μ))
        map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add μ x y)) }, fun x ↦ ?_⟩
  rw [h x, Algebra.smul_def]; rfl

/-- `R`-linear standard form: `f x = c • x + μ x` with `c : R` and `R`-linear
`μ : A →ₗ[R] NonUnitalSubalgebra.center R A`. -/
def HasLinearStandardForm {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (f : A →ₗ[R] A) : Prop :=
  ∃ (c : R) (μ : A →ₗ[R] NonUnitalSubalgebra.center R A), ∀ x : A, f x = c • x + (μ x : A)
theorem hasLinearStandardForm_def {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (f : A →ₗ[R] A) :
    HasLinearStandardForm f = ∃ (c : R) (μ : A →ₗ[R] NonUnitalSubalgebra.center R A),
      ∀ x : A, f x = c • x + (μ x : A) := by
  unfold HasLinearStandardForm; rfl
@[simp, grind =]
theorem hasLinearStandardForm_iff {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {f : A →ₗ[R] A} :
    HasLinearStandardForm f ↔ ∃ (c : R) (μ : A →ₗ[R] NonUnitalSubalgebra.center R A),
      ∀ x : A, f x = c • x + (μ x : A) := by
  rw [hasLinearStandardForm_def]

/-- For an `R`-linear map `f`, `HasStandardForm R f.toAddMonoidHom ↔ HasLinearStandardForm f`. -/
theorem hasStandardForm_toAddMonoidHom_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {f : A →ₗ[R] A} : HasStandardForm R f.toAddMonoidHom ↔ HasLinearStandardForm f := by
  rw [hasStandardForm_iff, hasLinearStandardForm_iff]
  refine ⟨fun ⟨c, μ, h⟩ ↦ ?_, fun ⟨c, μ, h⟩ ↦ ?_⟩
  · have hval : ∀ x : A, (μ x : A) = f x - c • x := fun x ↦ eq_sub_of_add_eq' (h x).symm
    exact ⟨c, { toFun := fun x ↦ ⟨(μ x : A), (μ x).2⟩
                map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add μ x y))
                map_smul' := fun r x ↦ Subtype.ext <| by
                  change (μ (r • x) : A) = r • (μ x : A)
                  rw [hval (r • x), hval x, map_smul, smul_sub, smul_comm r c x] }, h⟩
  · exact ⟨c, { toFun := fun x ↦ ⟨(μ x : A), (μ x).2⟩
                map_zero' := Subtype.ext (congrArg Subtype.val (map_zero μ))
                map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add μ x y)) }, h⟩

/-- Every `R`-linear map in linear standard form on an associative `R`-algebra is commuting. -/
theorem HasLinearStandardForm.isCommutingMap {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {f : A →ₗ[R] A} (hf : HasLinearStandardForm f) : NonAssocRing.IsCommutingMap f := by
  rcases hasLinearStandardForm_iff.mp hf with ⟨c, μ, h⟩
  rw [isCommutingMap_iff_addMonoidHom_isCommutingMap]
  exact HasStandardForm.isCommutingMap (R := R) <| (hasStandardForm_iff R).mpr
    ⟨c, { toFun := fun x ↦ ⟨(μ x : A), (μ x).2⟩
          map_zero' := Subtype.ext (congrArg Subtype.val (map_zero μ))
          map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add μ x y)) }, h⟩

end CommutingMapsAndStandardForms

section LeftMulAndBoundarySubmodules

/-- Left multiplication $f_A(X) = A X$ on `Matrix.heisenbergSubalgebra n F` as an `F`-linear
endomorphism. -/
def leftMulMap {n : ℕ} {F : Type*} [CommRing F] (A : Matrix.heisenbergSubalgebra n F) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F :=
  LinearMap.mulLeft F A
theorem leftMulMap_def {n : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.heisenbergSubalgebra n F) : leftMulMap A = LinearMap.mulLeft F A := by
  unfold leftMulMap; rfl
@[simp, grind =]
theorem leftMulMap_apply {n : ℕ} {F : Type*} [CommRing F]
    (A X : Matrix.heisenbergSubalgebra n F) : leftMulMap A X = A * X := by
  rw [leftMulMap_def]; rfl

/-- The image of `leftMulMap A` lies in the center $Z(\mathcal{H}_n(F))$. -/
theorem leftMulMap_apply_mem_center {n : ℕ} {F : Type*} [CommRing F]
    (A X : Matrix.heisenbergSubalgebra n F) :
    leftMulMap A X ∈ NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F) := by
  rw [leftMulMap_apply, NonUnitalSubalgebra.mem_center_iff]
  intro Z
  rw [Matrix.heisenbergSubalgebra_mul_mul_right_eq_zero,
    Matrix.heisenbergSubalgebra_mul_mul_eq_zero]

/-- Left multiplication `leftMulMap A` has linear standard form with scalar `0`. -/
theorem hasLinearStandardForm_leftMulMap {n : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.heisenbergSubalgebra n F) : HasLinearStandardForm (leftMulMap A) :=
  hasLinearStandardForm_iff.mpr
    ⟨0, { toFun := fun X ↦ ⟨A * X, leftMulMap_apply_mem_center A X⟩
          map_add' := fun X Y ↦ Subtype.ext (mul_add A X Y)
          map_smul' := fun r X ↦ Subtype.ext (mul_smul_comm r A X) }, fun X ↦ by simp⟩

/-- Left multiplication `leftMulMap A` has additive standard form over `F` with scalar `0`. -/
theorem hasStandardForm_leftMulMap {n : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.heisenbergSubalgebra n F) : HasStandardForm F (leftMulMap A).toAddMonoidHom :=
  hasStandardForm_toAddMonoidHom_iff.mpr (hasLinearStandardForm_leftMulMap A)

/-- Left multiplication `leftMulMap A` is a commuting linear map on
`Matrix.heisenbergSubalgebra n F`. -/
theorem isCommutingMap_leftMulMap {n : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.heisenbergSubalgebra n F) : NonAssocRing.IsCommutingMap (leftMulMap A) :=
  (hasLinearStandardForm_leftMulMap A).isCommutingMap

/-- An $n \times n$ matrix `A` has *zero outer boundary* if its first row, last row, first column,
and last column vanish. -/
def IsOuterBoundaryZero {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n) → A i j = 0
theorem isOuterBoundaryZero_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    IsOuterBoundaryZero A =
      ∀ i j : Fin n, (i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n) → A i j = 0 := by
  unfold IsOuterBoundaryZero; rfl
@[simp, grind =]
theorem isOuterBoundaryZero_iff {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    IsOuterBoundaryZero A ↔
      ∀ i j : Fin n, (i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n) → A i j = 0 := by
  rw [isOuterBoundaryZero_def]

/-- The `F`-submodule $\mathcal{C}_n(F)$ of $n \times n$ matrices with zero outer boundary. -/
def outerZeroSubmodule (n : ℕ) (F : Type*) [Semiring F] :
    Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | IsOuterBoundaryZero A}
  zero_mem' _ _ _ := rfl
  add_mem' hA hB i j h := by simp [hA i j h, hB i j h]
  smul_mem' c _ hA i j h := by simp [hA i j h]
@[simp, grind =]
theorem mem_outerZeroSubmodule_iff {n : ℕ} {F : Type*} [Semiring F]
    {A : Matrix (Fin n) (Fin n) F} : A ∈ outerZeroSubmodule n F ↔ IsOuterBoundaryZero A := by
  unfold outerZeroSubmodule; rfl

/-- Linear isomorphism `outerZeroSubmodule n F ≃ₗ[F] Matrix (Fin (n - 2)) (Fin (n - 2)) F`
(`2 ≤ n`). -/
def outerZeroEquivInnerMatrix {n : ℕ} {F : Type*} [Semiring F] (hn : 2 ≤ n) :
    outerZeroSubmodule n F ≃ₗ[F] Matrix (Fin (n - 2)) (Fin (n - 2)) F where
  toFun A := Matrix.of fun p q ↦ A.1 ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩
  invFun M := ⟨Matrix.of fun i j ↦
    if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
      M ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
    else 0, mem_outerZeroSubmodule_iff.mpr <|
      isOuterBoundaryZero_iff.mpr fun i j hbd ↦ by
        simp only [Matrix.of_apply, dite_eq_right_iff]; intro; omega⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]; split_ifs with hint
    · rcases hint with ⟨hi0, _, hj0, _⟩
      rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by simp; omega),
        show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by simp; omega)]
    · exact ((isOuterBoundaryZero_iff.mp (mem_outerZeroSubmodule_iff.mp A.2)) i j
        (by have := i.isLt; have := j.isLt; omega)).symm
  right_inv M := Matrix.ext fun p q ↦ by
    simp only [Matrix.of_apply]; have := p.isLt; have := q.isLt; split_ifs with h
    · rw [show (⟨p.1 + 1 - 1, by omega⟩ : Fin (n - 2)) = p from Fin.ext (by simp),
        show (⟨q.1 + 1 - 1, by omega⟩ : Fin (n - 2)) = q from Fin.ext (by simp)]
    · exfalso; exact h ⟨by omega, by omega, by omega, by omega⟩
  map_add' _ _ := Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := Matrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem outerZeroEquivInnerMatrix_apply {n : ℕ} {F : Type*} [Semiring F] (hn : 2 ≤ n)
    (A : outerZeroSubmodule n F) (p q : Fin (n - 2)) :
    outerZeroEquivInnerMatrix hn A p q = A.1 ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ := by
  unfold outerZeroEquivInnerMatrix; rfl

/-- Hollow skew-persymmetric matrices (`A ∈ 𝒞_n`, `A = -A^\tau`, and zero anti-diagonal). -/
def IsHollowSkewPersymmetric {n : ℕ} {R : Type*} [AddGroup R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsOuterBoundaryZero A ∧ A.IsSkewPersymmetric ∧ A.IsAntidiagHollow
theorem isHollowSkewPersymmetric_def {n : ℕ} {R : Type*} [AddGroup R]
    (A : Matrix (Fin n) (Fin n) R) : IsHollowSkewPersymmetric A =
      (IsOuterBoundaryZero A ∧ A.IsSkewPersymmetric ∧ A.IsAntidiagHollow) := by
  unfold IsHollowSkewPersymmetric; rfl
@[simp, grind =]
theorem isHollowSkewPersymmetric_iff {n : ℕ} {R : Type*} [AddGroup R]
    {A : Matrix (Fin n) (Fin n) R} : IsHollowSkewPersymmetric A ↔
      IsOuterBoundaryZero A ∧ A.IsSkewPersymmetric ∧ A.IsAntidiagHollow := by
  rw [isHollowSkewPersymmetric_def]

/-- The `F`-submodule $\mathcal{P}_n(F)$ of hollow skew-persymmetric outer-boundary-zero
matrices. -/
def hollowSkewPersymSubmodule (n : ℕ) (F : Type*) [Ring F] :
    Submodule F (Matrix (Fin n) (Fin n) F) :=
  outerZeroSubmodule n F ⊓ Matrix.skewPersymmetricSubmodule n F ⊓
    Matrix.antidiagHollowSubmodule n F
theorem hollowSkewPersymSubmodule_def (n : ℕ) (F : Type*) [Ring F] :
    hollowSkewPersymSubmodule n F =
      outerZeroSubmodule n F ⊓ Matrix.skewPersymmetricSubmodule n F ⊓
        Matrix.antidiagHollowSubmodule n F := by
  unfold hollowSkewPersymSubmodule; rfl
@[simp, grind =]
theorem mem_hollowSkewPersymSubmodule_iff {n : ℕ} {F : Type*} [Ring F]
    {A : Matrix (Fin n) (Fin n) F} :
    A ∈ hollowSkewPersymSubmodule n F ↔ IsHollowSkewPersymmetric A := by
  simp only [hollowSkewPersymSubmodule_def, Submodule.mem_inf, mem_outerZeroSubmodule_iff,
    Matrix.mem_skewPersymmetricSubmodule_iff, Matrix.mem_antidiagHollowSubmodule_iff,
    isHollowSkewPersymmetric_iff, and_assoc]

/-- Inclusion $\mathcal{P}_n(F) \le \mathcal{C}_n(F)$. -/
theorem hollowSkewPersymSubmodule_le_outerZeroSubmodule (n : ℕ) (F : Type*) [Ring F] :
    hollowSkewPersymSubmodule n F ≤ outerZeroSubmodule n F := by
  rw [hollowSkewPersymSubmodule_def]; exact inf_le_left.trans inf_le_left

/-- When $n = 3$, $\mathcal{P}_3(F) = \{0\}$. -/
theorem hollowSkewPersymSubmodule_three_eq_bot (F : Type*) [Ring F] :
    hollowSkewPersymSubmodule 3 F = ⊥ := by
  rw [eq_bot_iff]; intro A hA
  rw [mem_hollowSkewPersymSubmodule_iff, isHollowSkewPersymmetric_iff] at hA
  have hbd := isOuterBoundaryZero_iff.mp hA.1
  have hhol := (Matrix.isAntidiagHollow_iff A).mp hA.2.2
  rw [Submodule.mem_bot]; ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact hhol _ | exact hbd _ _ (by decide)

end LeftMulAndBoundarySubmodules

section SufficiencyAndCounterexample

/-- If `X` is Heisenberg and `A ∈ 𝒞_n`, `X * A` vanishes outside interior row `0`. -/
theorem mul_outerZero_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A)
    {i j : Fin n} (h : ¬(i.1 = 0 ∧ 0 < j.1 ∧ j.1 + 1 < n)) : (X * A) i j = 0 := by
  have hbd := isOuterBoundaryZero_iff.mp hA
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := j.isLt; have := k.isLt
  by_cases hj_bd : j.1 = 0 ∨ j.1 + 1 = n
  · rw [hbd k j (Or.inr (Or.inr hj_bd)), mul_zero]
  · by_cases hk : k.1 + 1 = n
    · rw [hbd k j (Or.inr (Or.inl hk)), mul_zero]
    · rw [hX.apply_interior_eq_zero (by omega) (by omega), zero_mul]

/-- If `A ∈ 𝒞_n` and `X` is Heisenberg, `A * X` vanishes outside interior column `n - 1`. -/
theorem outerZero_mul_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A)
    {i j : Fin n} (h : ¬(0 < i.1 ∧ i.1 + 1 < n ∧ j.1 + 1 = n)) : (A * X) i j = 0 := by
  have hbd := isOuterBoundaryZero_iff.mp hA
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := i.isLt; have := j.isLt
  by_cases hi_bd : i.1 = 0 ∨ i.1 + 1 = n
  · rw [hbd i k (by tauto), zero_mul]
  · by_cases hk : k.1 = 0
    · rw [hbd i k (Or.inr (Or.inr (Or.inl hk))), zero_mul]
    · rw [hX.apply_interior_eq_zero (by omega) (by omega), mul_zero]

/-- `X * A` is Heisenberg whenever `X` is Heisenberg and `A` has zero outer boundary. -/
theorem mul_outerZero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A) :
    (X * A).IsHeisenbergMatrix :=
  ⟨Matrix.isStrictlyUpperTriangular_iff_le.mpr fun i j hij ↦
    mul_outerZero_eq_zero hX hA (by have := Fin.le_def.mp hij; omega), fun i j hi hj ↦
    mul_outerZero_eq_zero hX hA (by omega)⟩

/-- `A * X` is Heisenberg whenever `X` is Heisenberg and `A` has zero outer boundary. -/
theorem outerZero_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A) :
    (A * X).IsHeisenbergMatrix :=
  ⟨Matrix.isStrictlyUpperTriangular_iff_le.mpr fun i j hij ↦
    outerZero_mul_eq_zero hX hA (by have := Fin.le_def.mp hij; omega), fun i j hi hj ↦
    outerZero_mul_eq_zero hX hA (by omega)⟩

/-- `{X, A}` is Heisenberg whenever `X` is Heisenberg and `A` has zero outer boundary. -/
theorem anticommutator_outerZero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A) :
    (Ring.anticommutator X A).IsHeisenbergMatrix := by
  rw [Ring.anticommutator_def]; exact (mul_outerZero hX hA).add (outerZero_mul hX hA)

/-- Left multiplication by any Heisenberg matrix `Y` annihilates `X * A` when `A ∈ 𝒞_n`. -/
theorem mul_mul_outerZero_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X Y A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix)
    (hA : IsOuterBoundaryZero A) : Y * (X * A) = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 = 0
  · rw [hY.apply_of_le (Fin.le_def.mpr (by omega)), zero_mul]
  · rw [mul_outerZero_eq_zero hX hA (by omega), mul_zero]

/-- Right multiplication by any Heisenberg matrix `Y` annihilates `A * X` when `A ∈ 𝒞_n`. -/
theorem outerZero_mul_mul_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X Y A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix)
    (hA : IsOuterBoundaryZero A) : (A * X) * Y = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 + 1 = n
  · rw [hY.apply_of_le (Fin.le_def.mpr (by have := j.isLt; omega)), mul_zero]
  · rw [outerZero_mul_eq_zero hX hA (by omega), zero_mul]

/-- For any Heisenberg matrix `X` and outer-boundary-zero matrix `A`, `[{X, A}, X] = 0`. -/
theorem anticommutator_commute {n : ℕ} {R : Type*} [NonUnitalSemiring R]
    {X A : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hA : IsOuterBoundaryZero A) :
    Ring.anticommutator X A * X = X * Ring.anticommutator X A := by
  simp only [Ring.anticommutator_def, add_mul, mul_add, outerZero_mul_mul_eq_zero hX hX hA,
    mul_mul_outerZero_eq_zero hX hX hA, add_zero, zero_add, mul_assoc]

private theorem sum_sum_eq_zero_of_skew {n : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin n → Fin n → G) (hdiag : ∀ p : Fin n, g p p = 0)
    (hskew : ∀ p q : Fin n, g q p = -g p q) : (∑ p : Fin n, ∑ q : Fin n, g p q) = 0 := by
  let upper : Fin n → Fin n → G := fun p q ↦ if p < q then g p q else 0
  let lower : Fin n → Fin n → G := fun p q ↦ if q < p then g p q else 0
  have hsplit : (∑ p : Fin n, ∑ q : Fin n, g p q) =
      (∑ p : Fin n, ∑ q : Fin n, upper p q) + (∑ p : Fin n, ∑ q : Fin n, lower p q) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [upper, lower]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (add_zero _).symm
    · exact (zero_add _).symm
    · rw [le_antisymm (not_lt.mp h2) (not_lt.mp h1), hdiag q, add_zero]
  have hswap : (∑ p : Fin n, ∑ q : Fin n, lower p q) = -(∑ p : Fin n, ∑ q : Fin n, upper p q) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [upper, lower]; split_ifs with hpq
    · exact hskew p q
    · exact neg_zero.symm
  rw [hsplit, hswap, add_neg_cancel]

/-- General sufficiency for `X^\tau * B` when `B ∈ 𝒫_n(F)`: `(X^\tau * B) * X = 0` and
`X * (X^\tau * B) = 0`. -/
theorem antiTranspose_mul_hollowSkewPersym_mul_eq_zero {n : ℕ} {F : Type*} [CommRing F]
    {X B : Matrix (Fin n) (Fin n) F} (hX : X.IsHeisenbergMatrix)
    (hB : IsHollowSkewPersymmetric B) :
    (X.antitranspose * B) * X = 0 ∧ X * (X.antitranspose * B) = 0 := by
  have hB' := isHollowSkewPersymmetric_iff.mp hB
  refine ⟨Matrix.ext fun i j ↦ ?_, mul_mul_outerZero_eq_zero hX.antitranspose hX hB'.1⟩
  rw [Matrix.zero_apply]
  by_cases hc : i.1 = 0 ∧ j.1 + 1 = n
  · rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]; simp only [Fin.revPerm_apply]
    have hgi : Fin.rev i = j := Fin.ext (by simp [Fin.val_rev, hc.1]; omega)
    let g : Fin n → Fin n → F := fun p q ↦ X p j * B (Fin.rev p) q * X q j
    have hcongr : (∑ p : Fin n, ∑ q : Fin n,
        X.antitranspose i (Fin.rev p) * B (Fin.rev p) q * X q j) =
        ∑ p : Fin n, ∑ q : Fin n, g p q :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        simp only [Matrix.antitranspose_apply, Fin.rev_rev, hgi, g]
    rw [hcongr]; refine sum_sum_eq_zero_of_skew g (fun p ↦ ?_) (fun p q ↦ ?_)
    · have h0 := (Matrix.isAntidiagHollow_iff B).mp hB'.2.2 (Fin.rev p)
      rw [Fin.rev_rev] at h0; simp [g, h0]
    · have hskewB := hB'.2.1.apply_eq_neg (Fin.rev q) p
      rw [Fin.rev_rev] at hskewB; simp only [g, hskewB]; ring
  · exact (mul_outerZero hX.antitranspose hB'.1).mul_apply_eq_zero_of_not_corner hX (by omega)

/-- General sufficiency for `C * X^\tau` when `C ∈ 𝒫_n(F)`: `(C * X^\tau) * X = 0` and
`X * (C * X^\tau) = 0`. -/
theorem hollowSkewPersym_mul_antiTranspose_mul_eq_zero {n : ℕ} {F : Type*} [CommRing F]
    {X C : Matrix (Fin n) (Fin n) F} (hX : X.IsHeisenbergMatrix)
    (hC : IsHollowSkewPersymmetric C) :
    (C * X.antitranspose) * X = 0 ∧ X * (C * X.antitranspose) = 0 := by
  have hC' := isHollowSkewPersymmetric_iff.mp hC
  refine ⟨outerZero_mul_mul_eq_zero hX.antitranspose hX hC'.1, ?_⟩
  have hnegC : IsHollowSkewPersymmetric (-C) := isHollowSkewPersymmetric_iff.mpr
    ⟨isOuterBoundaryZero_iff.mpr fun i j h ↦ by simp [isOuterBoundaryZero_iff.mp hC'.1 i j h],
      hC'.2.1.neg, hC'.2.2.neg⟩
  have key := (antiTranspose_mul_hollowSkewPersym_mul_eq_zero hX.antitranspose hnegC).1
  rw [Matrix.antitranspose_antitranspose] at key
  have htau : (X * (C * X.antitranspose)).antitranspose = 0 := by
    rw [Matrix.antitranspose_mul, Matrix.antitranspose_mul, Matrix.antitranspose_antitranspose,
      (Matrix.isSkewPersymmetric_iff_antitranspose_eq_neg C).mp hC'.2.1]
    exact key
  simpa only [Matrix.antitranspose_antitranspose, Matrix.antitranspose_zero] using
    congrArg Matrix.antitranspose htau

/-- Additive map `X ↦ {X, A} + X^\tau * B + C * X^\tau + ζ X` on
`Matrix.heisenbergSubalgebra n F`. -/
def heisenbergDecompAddMap {n : ℕ} {F : Type*} [CommRing F] (A : outerZeroSubmodule n F)
    (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →+
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →+ Matrix.heisenbergSubalgebra n F where
  toFun X :=
    ⟨Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) A.1 +
        (X : Matrix (Fin n) (Fin n) F).antitranspose * B.1 +
        C.1 * (X : Matrix (Fin n) (Fin n) F).antitranspose +
        ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F),
      Matrix.mem_heisenbergSubalgebra_iff.mpr <|
        (((anticommutator_outerZero (Matrix.mem_heisenbergSubalgebra_iff.mp X.2)
          (mem_outerZeroSubmodule_iff.mp A.2)).add
          (mul_outerZero (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
            (isHollowSkewPersymmetric_iff.mp (mem_hollowSkewPersymSubmodule_iff.mp B.2)).1)).add
          (outerZero_mul (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
            (isHollowSkewPersymmetric_iff.mp
              (mem_hollowSkewPersymSubmodule_iff.mp C.2)).1)).add
          (Matrix.mem_heisenbergSubalgebra_iff.mp (ζ X).1.2)⟩
  map_zero' := Subtype.ext <| by simp [map_zero, Ring.anticommutator_zero_left]
  map_add' X Y := Subtype.ext <| by
    simp only [NonUnitalSubalgebra.coe_add, Ring.anticommutator_add_left, Matrix.antitranspose_add,
      add_mul, mul_add, map_add]; abel

@[simp, grind =]
theorem coe_heisenbergDecompAddMap_apply {n : ℕ} {F : Type*} [CommRing F]
    (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →+
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))
    (X : Matrix.heisenbergSubalgebra n F) :
    (heisenbergDecompAddMap A B C ζ X : Matrix (Fin n) (Fin n) F) =
      Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) A.1 +
        (X : Matrix (Fin n) (Fin n) F).antitranspose * B.1 +
        C.1 * (X : Matrix (Fin n) (Fin n) F).antitranspose +
        ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) := by
  unfold heisenbergDecompAddMap; rfl

/-- General sufficiency: every `heisenbergDecompAddMap A B C ζ` is an additive commuting map. -/
theorem isCommutingMap_heisenbergDecompAddMap {n : ℕ} {F : Type*} [CommRing F]
    (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →+
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)) :
    (heisenbergDecompAddMap A B C ζ).IsCommutingMap := by
  rw [AddMonoidHom.isCommutingMap_iff_mul_eq]; intro X
  have hX := Matrix.mem_heisenbergSubalgebra_iff.mp X.2
  have hζ : ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) *
        (X : Matrix (Fin n) (Fin n) F) =
      (X : Matrix (Fin n) (Fin n) F) *
        ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) :=
    congrArg Subtype.val (NonUnitalSubalgebra.mem_center_iff.mp (ζ X).2 X).symm
  have hB := antiTranspose_mul_hollowSkewPersym_mul_eq_zero hX
    (mem_hollowSkewPersymSubmodule_iff.mp B.2)
  have hC := hollowSkewPersym_mul_antiTranspose_mul_eq_zero hX
    (mem_hollowSkewPersymSubmodule_iff.mp C.2)
  apply Subtype.ext
  rw [NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_mul, coe_heisenbergDecompAddMap_apply]
  simp only [add_mul, mul_add, anticommutator_commute hX (mem_outerZeroSubmodule_iff.mp A.2),
    hB.1, hB.2, hC.1, hC.2, hζ, add_zero]

/-- `F`-linear endomorphism `X ↦ {X, A} + X^\tau * B + C * X^\tau + ζ X` on
`Matrix.heisenbergSubalgebra n F`. -/
def heisenbergModelMap {n : ℕ} {F : Type*} [CommRing F] (A : outerZeroSubmodule n F)
    (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X := heisenbergDecompAddMap A B C ζ.toAddMonoidHom X
  map_add' X Y := map_add (heisenbergDecompAddMap A B C ζ.toAddMonoidHom) X Y
  map_smul' r X := Subtype.ext <| by
    have hζ : ((ζ (r • X) : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) =
        r • ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) := by
      rw [map_smul]; rfl
    change (heisenbergDecompAddMap A B C ζ.toAddMonoidHom (r • X) :
        Matrix (Fin n) (Fin n) F) =
      r • (heisenbergDecompAddMap A B C ζ.toAddMonoidHom X : Matrix (Fin n) (Fin n) F)
    simp only [coe_heisenbergDecompAddMap_apply, NonUnitalSubalgebra.coe_smul,
      Ring.anticommutator_def, Matrix.antitranspose_smul, smul_mul_assoc, mul_smul_comm, smul_add]
    exact congrArg _ hζ

@[simp, grind =]
theorem coe_heisenbergModelMap_apply {n : ℕ} {F : Type*} [CommRing F]
    (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))
    (X : Matrix.heisenbergSubalgebra n F) :
    (heisenbergModelMap A B C ζ X : Matrix (Fin n) (Fin n) F) =
      Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) A.1 +
        (X : Matrix (Fin n) (Fin n) F).antitranspose * B.1 +
        C.1 * (X : Matrix (Fin n) (Fin n) F).antitranspose +
        ((ζ X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) := by
  unfold heisenbergModelMap; exact coe_heisenbergDecompAddMap_apply A B C ζ.toAddMonoidHom X

/-- Every `heisenbergModelMap A B C ζ` is a commuting `F`-linear map on
`Matrix.heisenbergSubalgebra n F`. -/
theorem isCommutingMap_heisenbergModelMap {n : ℕ} {F : Type*} [CommRing F]
    (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
    (ζ : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)) :
    NonAssocRing.IsCommutingMap (heisenbergModelMap A B C ζ) := by
  rw [isCommutingMap_iff_addMonoidHom_isCommutingMap]
  exact isCommutingMap_heisenbergDecompAddMap A B C ζ.toAddMonoidHom

/-- Concrete counterexample over `ℚ` at $n = 4$: there exist a nonzero hollow *persymmetric* matrix
`B₀ ∈ outerZeroSubmodule 4 ℚ` and `X₀ ∈ Matrix.heisenbergSubalgebra 4 ℚ` such that
`(X₀^\tau * B₀) * X₀ ≠ X₀ * (X₀^\tau * B₀)`. -/
theorem exists_hollow_persymmetric_outerZero_not_commuting_rat :
    ∃ (B₀ : Matrix (Fin 4) (Fin 4) ℚ) (X₀ : Matrix.heisenbergSubalgebra 4 ℚ),
      IsOuterBoundaryZero B₀ ∧ B₀.IsPersymmetric ∧ B₀.IsAntidiagHollow ∧ B₀ ≠ 0 ∧
        ((X₀ : Matrix (Fin 4) (Fin 4) ℚ).antitranspose * B₀) * (X₀ : Matrix (Fin 4) (Fin 4) ℚ) ≠
          (X₀ : Matrix (Fin 4) (Fin 4) ℚ) *
            ((X₀ : Matrix (Fin 4) (Fin 4) ℚ).antitranspose * B₀) := by
  let B₀ : Matrix (Fin 4) (Fin 4) ℚ := Matrix.single 1 1 1 + Matrix.single 2 2 1
  let X₀ : Matrix.heisenbergSubalgebra 4 ℚ :=
    Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr (by decide :
      0 < (1 : Fin 4).val ∧ (1 : Fin 4).val + 1 < 4)) +
      Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr (by decide :
        0 < (2 : Fin 4).val ∧ (2 : Fin 4).val + 1 < 4))
  refine ⟨B₀, X₀, isOuterBoundaryZero_iff.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [B₀] at h ⊢
  · rw [Matrix.isPersymmetric_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [B₀, Fin.rev]
  · rw [Matrix.isAntidiagHollow_iff]; intro i; fin_cases i <;> simp [B₀, Fin.rev]
  · intro h0; have h11 := congrFun (congrFun h0 1) 1; simp [B₀] at h11
  · intro heq; have h03 := congrFun (congrFun heq 0) 3
    simp only [X₀, NonUnitalSubalgebra.coe_add, Matrix.coe_heisenbergColUnit, B₀,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.antitranspose_apply, Fin.rev,
      Matrix.add_apply, Matrix.single_apply] at h03
    norm_num at h03

end SufficiencyAndCounterexample

section BasisAndCoordinateFunctionals

/-- Matrix-entry extensionality criterion on `Matrix.heisenbergSubalgebra n F` (`2 ≤ n`). -/
theorem heisenbergAlgebra_ext_iff {n : ℕ} {F : Type*} [CommRing F] (hn : 2 ≤ n)
    {X Y : Matrix.heisenbergSubalgebra n F} : X = Y ↔
      (∀ i ∈ Matrix.heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ i =
          (Y : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ i) ∧
      (∀ i ∈ Matrix.heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) F) i ⟨n - 1, by omega⟩ =
          (Y : Matrix (Fin n) (Fin n) F) i ⟨n - 1, by omega⟩) ∧
      (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        (Y : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  refine ⟨fun h ↦ by subst h; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩,
    fun ⟨hrow, hcol, hcor⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
  have hX := Matrix.mem_heisenbergSubalgebra_iff.mp X.2
  have hY := Matrix.mem_heisenbergSubalgebra_iff.mp Y.2
  by_cases hlt : i < j
  · by_cases hi0 : i.1 = 0
    · rw [show i = z0 from Fin.ext hi0]
      by_cases hjn : j.1 + 1 < n
      · exact hrow j (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          ⟨by simp only [Fin.lt_def] at hlt; omega, hjn⟩)
      · have := j.isLt; rw [show j = zn from Fin.ext (by simp [zn]; omega)]; exact hcor
    · by_cases hjn : j.1 + 1 = n
      · rw [show j = zn from Fin.ext (by simp [zn]; omega)]
        exact hcol i (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          ⟨by omega, by simp only [Fin.lt_def] at hlt; omega⟩)
      · rw [hX.apply_interior_eq_zero hi0 hjn, hY.apply_interior_eq_zero hi0 hjn]
  · have hle : j ≤ i := not_lt.mp hlt; rw [hX.apply_of_le hle, hY.apply_of_le hle]

/-- Canonical basis expansion of `X : Matrix.heisenbergSubalgebra n F` (`2 ≤ n`) into
`Matrix.heisenbergRowUnit`, `Matrix.heisenbergColUnit`, and `Matrix.heisenbergCornerUnit`. -/
theorem eq_sum_heisenberg_basis {n : ℕ} {F : Type*} [CommRing F] (hn : 2 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) :
    X = (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ i.1 • Matrix.heisenbergRowUnit i.2) +
        (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) i.1 ⟨n - 1, by omega⟩ • Matrix.heisenbergColUnit i.2) +
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ •
          Matrix.heisenbergCornerUnit hn := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  rw [heisenbergAlgebra_ext_iff hn]
  have hc1 : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (X : Matrix (Fin n) (Fin n) F) z0 i.1 • Matrix.heisenbergRowUnit i.2 :
        Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) =
      ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) z0 i.1 • Matrix.single z0 i.1 (1 : F) := by
    change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergRowUnit, z0]
  have hc2 : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (X : Matrix (Fin n) (Fin n) F) i.1 zn • Matrix.heisenbergColUnit i.2 :
        Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) =
      ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) i.1 zn • Matrix.single i.1 zn (1 : F) := by
    change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergColUnit, zn]
  have heval (a b : Fin n) :
      (((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) z0 i.1 • Matrix.heisenbergRowUnit i.2) +
        (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) i.1 zn • Matrix.heisenbergColUnit i.2) +
        (X : Matrix (Fin n) (Fin n) F) z0 zn • Matrix.heisenbergCornerUnit hn :
          Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F) a b =
        (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) z0 x.1 * Matrix.single z0 x.1 (1 : F) a b) +
        (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) x.1 zn * Matrix.single x.1 zn (1 : F) a b) +
        (X : Matrix (Fin n) (Fin n) F) z0 zn * Matrix.single z0 zn (1 : F) a b := by
    simp only [NonUnitalSubalgebra.coe_add, SetLike.val_smul, hc1, hc2,
      Matrix.coe_heisenbergCornerUnit, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]; rfl
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [heval z0 i]; have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
    have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) z0 x.1 * Matrix.single z0 x.1 (1 : F) z0 i) =
        (X : Matrix (Fin n) (Fin n) F) z0 i := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro x _ hx; rw [Matrix.single_apply_of_col_ne _ _ (fun h ↦ hx (Subtype.ext h)), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_attach _ _) h
    have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) x.1 zn * Matrix.single x.1 zn (1 : F) z0 i) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Matrix.single_apply_of_row_ne (fun h ↦
          ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)),
          mul_zero]
    have hiz : zn ≠ i := fun h ↦ by
      have := hi'.2; have hv := congrArg Fin.val h; simp [zn] at hv; omega
    rw [hs1, hs2, Matrix.single_apply_of_col_ne _ _ hiz, mul_zero, add_zero, add_zero]
  · rw [heval i zn]; have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
    have hiz : z0 ≠ i := fun h ↦ ne_of_lt hi'.1 (congrArg Fin.val h)
    have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) z0 x.1 * Matrix.single z0 x.1 (1 : F) i zn) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [Matrix.single_apply_of_row_ne hiz, mul_zero]
    have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) x.1 zn * Matrix.single x.1 zn (1 : F) i zn) =
        (X : Matrix (Fin n) (Fin n) F) i zn := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro x _ hx; rw [Matrix.single_apply_of_row_ne (fun h ↦ hx (Subtype.ext h)), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_attach _ _) h
    rw [hs1, hs2, Matrix.single_apply_of_row_ne hiz, zero_add, mul_zero, add_zero]
  · rw [heval z0 zn, Matrix.single_apply_same, mul_one]
    have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) z0 x.1 * Matrix.single z0 x.1 (1 : F) z0 zn) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hxn : x.1 ≠ zn := fun h ↦ by
          have := (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).2
          have hv := congrArg Fin.val h; simp [zn] at hv; omega
        rw [Matrix.single_apply_of_col_ne _ _ hxn, mul_zero]
    have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) x.1 zn * Matrix.single x.1 zn (1 : F) z0 zn) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Matrix.single_apply_of_row_ne (fun h ↦
          ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)),
          mul_zero]
    rw [hs1, hs2, add_zero, zero_add]

/-- First-row coordinate functional $f_{1, i} : \mathcal{H}_n(F) \to_F F$
(`X ↦ (f X)_{0, i}`). -/
def coordRow {n : ℕ} {F : Type*} [CommRing F]
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (i : Fin n) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] F where
  toFun X := (f X : Matrix (Fin n) (Fin n) F) ⟨0, by have := i.isLt; omega⟩ i
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Last-column coordinate functional $f_{i, n} : \mathcal{H}_n(F) \to_F F$
(`X ↦ (f X)_{i, n - 1}`). -/
def coordCol {n : ℕ} {F : Type*} [CommRing F]
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (i : Fin n) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] F where
  toFun X := (f X : Matrix (Fin n) (Fin n) F) i ⟨n - 1, by have := i.isLt; omega⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem coordRow_apply {n : ℕ} {F : Type*} [CommRing F]
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (i : Fin n)
    (X : Matrix.heisenbergSubalgebra n F) :
    coordRow f i X = (f X : Matrix (Fin n) (Fin n) F) ⟨0, by have := i.isLt; omega⟩ i := by
  unfold coordRow; rfl

@[simp, grind =]
theorem coordCol_apply {n : ℕ} {F : Type*} [CommRing F]
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (i : Fin n)
    (X : Matrix.heisenbergSubalgebra n F) :
    coordCol f i X = (f X : Matrix (Fin n) (Fin n) F) i ⟨n - 1, by have := i.isLt; omega⟩ := by
  unfold coordCol; rfl

/-- Reconstruction of `f X` from `coordRow` and `coordCol` (`2 ≤ n`). -/
theorem apply_eq_sum_coord {n : ℕ} {F : Type*} [CommRing F] (hn : 2 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (X : Matrix.heisenbergSubalgebra n F) :
    f X = (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
            coordRow f i.1 X • Matrix.heisenbergRowUnit i.2) +
          (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
            coordCol f i.1 X • Matrix.heisenbergColUnit i.2) +
          coordRow f ⟨n - 1, by omega⟩ X • Matrix.heisenbergCornerUnit hn := by
  simpa only [coordRow_apply, coordCol_apply] using eq_sum_heisenberg_basis hn (f X)

/-- Vanishing $f_{1, i}(e_{i, n}) = 0$ for any commuting linear map `f` and interior index `i`. -/
theorem coordRow_eCol_eq_zero {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n) :
    coordRow f i (Matrix.heisenbergColUnit hi) = 0 := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := NonAssocRing.isCommutingMap_iff.mp hf (Matrix.heisenbergColUnit hi)
  rw [Matrix.mul_heisenbergColUnit_eq_smul_corner hi (f (Matrix.heisenbergColUnit hi)),
    Matrix.heisenbergColUnit_mul_eq_zero hi (f (Matrix.heisenbergColUnit hi)),
    ← zero_smul F (Matrix.heisenbergCornerUnit hn)] at h
  exact Matrix.smul_heisenbergCornerUnit_injective hn h

/-- Vanishing $f_{i, n}(e_{1, i}) = 0$ for any commuting linear map `f` and interior index `i`. -/
theorem coordCol_eRow_eq_zero {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n) :
    coordCol f i (Matrix.heisenbergRowUnit hi) = 0 := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := NonAssocRing.isCommutingMap_iff.mp hf (Matrix.heisenbergRowUnit hi)
  rw [Matrix.mul_heisenbergRowUnit_eq_zero hi (f (Matrix.heisenbergRowUnit hi)),
    Matrix.heisenbergRowUnit_mul_eq_smul_corner hi (f (Matrix.heisenbergRowUnit hi)),
    ← zero_smul F (Matrix.heisenbergCornerUnit hn)] at h
  exact Matrix.smul_heisenbergCornerUnit_injective hn h.symm

/-- Skew-symmetry $f_{j, n}(e_{1, i}) = -f_{i, n}(e_{1, j})$ for interior indices `i, j`. -/
theorem coordCol_eRow_skew {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i j : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n)
    (hj : j ∈ Matrix.heisenbergInteriorFinset n) :
    coordCol f j (Matrix.heisenbergRowUnit hi) = -coordCol f i (Matrix.heisenbergRowUnit hj) := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := hf.linearize (Matrix.heisenbergRowUnit hi) (Matrix.heisenbergRowUnit hj)
  rw [Matrix.mul_heisenbergRowUnit_eq_zero, Matrix.mul_heisenbergRowUnit_eq_zero, add_zero,
    Matrix.heisenbergRowUnit_mul_eq_smul_corner hi,
    Matrix.heisenbergRowUnit_mul_eq_smul_corner hj, ← add_smul,
    ← zero_smul F (Matrix.heisenbergCornerUnit hn)] at h
  exact eq_neg_of_add_eq_zero_right (Matrix.smul_heisenbergCornerUnit_injective hn h.symm)

/-- Cross-symmetry $f_{1, j}(e_{1, i}) = f_{i, n}(e_{j, n})$ for interior indices `i, j`. -/
theorem coordRow_eRow_eq_coordCol_eCol {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i j : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n)
    (hj : j ∈ Matrix.heisenbergInteriorFinset n) :
    coordRow f j (Matrix.heisenbergRowUnit hi) = coordCol f i (Matrix.heisenbergColUnit hj) := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := hf.linearize (Matrix.heisenbergRowUnit hi) (Matrix.heisenbergColUnit hj)
  rw [Matrix.mul_heisenbergColUnit_eq_smul_corner hj, Matrix.mul_heisenbergRowUnit_eq_zero,
    add_zero, Matrix.heisenbergRowUnit_mul_eq_smul_corner hi,
    Matrix.heisenbergColUnit_mul_eq_zero hj, add_zero] at h
  exact Matrix.smul_heisenbergCornerUnit_injective hn h

/-- Skew-symmetry $f_{1, j}(e_{i, n}) = -f_{1, i}(e_{j, n})$ for interior indices `i, j`. -/
theorem coordRow_eCol_skew {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i j : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n)
    (hj : j ∈ Matrix.heisenbergInteriorFinset n) :
    coordRow f j (Matrix.heisenbergColUnit hi) = -coordRow f i (Matrix.heisenbergColUnit hj) := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := hf.linearize (Matrix.heisenbergColUnit hi) (Matrix.heisenbergColUnit hj)
  rw [Matrix.mul_heisenbergColUnit_eq_smul_corner hj,
    Matrix.mul_heisenbergColUnit_eq_smul_corner hi, Matrix.heisenbergColUnit_mul_eq_zero hj,
    Matrix.heisenbergColUnit_mul_eq_zero hi, add_zero, ← add_smul,
    ← zero_smul F (Matrix.heisenbergCornerUnit hn)] at h
  exact eq_neg_of_add_eq_zero_left (Matrix.smul_heisenbergCornerUnit_injective hn h)

/-- Expansion of $f_{i, n}(X)$ for any commuting linear map `f` and interior index `i`. -/
theorem coordCol_apply_eq_sum {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n)
    (X : Matrix.heisenbergSubalgebra n F) :
    coordCol f i X = ∑ j ∈ Matrix.heisenbergInteriorFinset n,
      (coordRow f j (Matrix.heisenbergRowUnit hi) *
          (X : Matrix (Fin n) (Fin n) F) j ⟨n - 1, by have := i.isLt; omega⟩ -
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by have := i.isLt; omega⟩ j *
          coordCol f j (Matrix.heisenbergRowUnit hi)) := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := hf.linearize X (Matrix.heisenbergRowUnit hi)
  rw [Matrix.mul_heisenbergRowUnit_eq_zero, zero_add,
    Matrix.heisenbergSubalgebra_mul_eq_smul_corner hn (f (Matrix.heisenbergRowUnit hi)) X,
    Matrix.heisenbergSubalgebra_mul_eq_smul_corner hn X (f (Matrix.heisenbergRowUnit hi)),
    Matrix.heisenbergRowUnit_mul_eq_smul_corner hi (f X), ← add_smul] at h
  have hscalar := Matrix.smul_heisenbergCornerUnit_injective hn h
  simp only [coordRow_apply, coordCol_apply, Finset.sum_sub_distrib]
  exact eq_sub_of_add_eq' hscalar.symm

/-- Expansion of $f_{1, i}(X)$ for any commuting linear map `f` and interior index `i`. -/
theorem coordRow_apply_eq_sum {n : ℕ} {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    {i : Fin n} (hi : i ∈ Matrix.heisenbergInteriorFinset n)
    (X : Matrix.heisenbergSubalgebra n F) :
    coordRow f i X = ∑ j ∈ Matrix.heisenbergInteriorFinset n,
      ((X : Matrix (Fin n) (Fin n) F) ⟨0, by have := i.isLt; omega⟩ j *
          coordCol f j (Matrix.heisenbergColUnit hi) -
        coordRow f j (Matrix.heisenbergColUnit hi) *
          (X : Matrix (Fin n) (Fin n) F) j ⟨n - 1, by have := i.isLt; omega⟩) := by
  have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
  have hn : 2 ≤ n := by omega
  have h := hf.linearize X (Matrix.heisenbergColUnit hi)
  rw [Matrix.mul_heisenbergColUnit_eq_smul_corner hi (f X),
    Matrix.heisenbergSubalgebra_mul_eq_smul_corner hn (f (Matrix.heisenbergColUnit hi)) X,
    Matrix.heisenbergSubalgebra_mul_eq_smul_corner hn X (f (Matrix.heisenbergColUnit hi)),
    Matrix.heisenbergColUnit_mul_eq_zero hi (f X), add_zero, ← add_smul] at h
  have hscalar := Matrix.smul_heisenbergCornerUnit_injective hn h
  simp only [coordRow_apply, coordCol_apply, Finset.sum_sub_distrib]
  exact eq_sub_of_add_eq hscalar

end BasisAndCoordinateFunctionals
end Papers.arxiv_2511_16638
end
