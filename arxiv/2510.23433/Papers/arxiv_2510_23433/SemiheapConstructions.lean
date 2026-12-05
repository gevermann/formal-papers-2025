module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiheap.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2510_23433.Defs

/-!
# Construction of Semiheaps and Associative Ternary Algebras

Complete formalization of Section 4 of `arXiv:2510.23433v1` under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers:
- Operator ternary multiplication (`operatorTernar`, `transposeOp`), operator-composition
  equivalences, `operatorSemiheap`, and `operatorFirstKindAssoc`.
- Binary relations semiheap (`relAlpha`, `relOperator`, `relSemiheap`) on `SetRel A B`, equal to
  `@Semiheap.rev (SetRel A B) (SetRel.semiheap A B)` and isomorphic via `relSemiheapInvEquiv` to
  `SetRel.semiheap B A`.
- Left and right module ternary multiplications (`leftModuleTernar`, `rightModuleTernar`),
  sufficiency for `IsFirstKindAssoc` and `Semiheap`, equivalence under `FaithfulSMul`, and
  `ComplexTernaryAlgebra` / `ConjLinearTernaryAlgebra` constructors over `ℂ`-algebras.
- Rectangular matrix ternary algebras (`rectMatrixMul`, `rectMatrixConjMul`) on `Matrix m n ℂ`
  and cubic matrix ternary algebras on `CubicMatrix n` (linear map chain, slices, right module
  action, matrix trace forms, transpose/adjoint and factorization identities, and all six
  second-kind associative cubic matrix ternary algebras via `@[instance_reducible] def`s).

## Main declarations

- `Papers.arxiv_2510_23433.operatorTernar`, `Papers.arxiv_2510_23433.operatorSemiheap`,
  `Papers.arxiv_2510_23433.relSemiheap`, `Papers.arxiv_2510_23433.leftModuleSemiheap`,
  `Papers.arxiv_2510_23433.rightModuleSemiheap`, `Papers.arxiv_2510_23433.rectMatrixMul`,
  `Papers.arxiv_2510_23433.rectMatrixConjMul`, `Papers.arxiv_2510_23433.CubicMatrix`,
  `Papers.arxiv_2510_23433.cubicMul`, `Papers.arxiv_2510_23433.cubicMatrixForm`

## Source correspondence

`preprint.tex` (`arXiv:2510.23433v1`, Section 4, lines 346-520,
and Section 5, lines 548-555):
- Lines 349-394 (`\label{general ternary multiplication}`,
  `\label{propostion_1_I}`-`\label{propostion_1_III}`): `operatorTernar`, `transposeOp`,
  `operator_assoc_outer_iff`, `operator_assoc_firstKind_mid_iff`,
  `operator_assoc_secondKind_mid_iff`, `operatorSemiheap`, `operatorFirstKindAssoc`,
  `operatorTernar_isFirstKindAssoc_iff`, `operatorTernar_isSecondKindAssoc_iff`.
- Lines 395-421: `relAlpha`, `relOperator`, `relOperator_assoc_outer`,
  `relOperator_assoc_secondKind_mid`, `relSemiheap`, `relSemiheap_eq_rev_setRelSemiheap`,
  `relSemiheapInvEquiv`.
- Lines 422-460:
  `faithfulSMul_iff_zero_annihilator`, `leftModuleTernar`, `leftModuleFirstKindAssoc`,
  `leftModuleSemiheap`, `leftModuleTernar_isFirstKindAssoc_iff`,
  `leftModuleTernar_isSecondKindAssoc_iff`, `leftModuleComplexTernaryAlgebra`,
  `leftModuleConjLinearTernaryAlgebra`, `rightModuleTernar`, `rightModuleFirstKindAssoc`,
  `rightModuleSemiheap`, `rightModuleTernar_isFirstKindAssoc_iff`,
  `rightModuleTernar_isSecondKindAssoc_iff`, `rightModuleComplexTernaryAlgebra`,
  `rightModuleConjLinearTernaryAlgebra`.
- Lines 461-470, 548-555: `rectMatrixAlpha`, `rectMatrixConjAlpha`, `rectMatrixMul`,
  `rectMatrixConjMul`, `rectMatrixComplexTernaryAlgebra`, `rectMatrixSemiheap`,
  `rectMatrixConjLinearTernaryAlgebra`, `rectMatrixConjSemiheap`,
  `rectMatrixSemiheap_eq_leftModule`.
- Lines 471-520: `CubicMatrix`,
  `cubicMul`, `cubicMulAlt`, `cubicConjMul`, `cubicConjMulAlt`, `cubicVecToMat`, `cubicMatToVec`,
  `cubicMatToVecAlt`, `cubicVecToMat_comp_cubicMatToVec`, `cubicVecToMat_comp_cubicMatToVecAlt`,
  `cubicSlice`, `cubicSliceConj`, `cubicRightAction`, `cubicRightModule`, `cubicMatrixForm`,
  `cubicMatrixConjForm`, `cubicMul_eq_rightAction`, `cubicConjMulAlt_eq_rightAction`,
  `cubicScalarTraceMul`, `cubicScalarConjTraceMul`, `cubicMatrixForm_transpose`,
  `cubicMatrixForm_assoc_right`, `cubicMatrixForm_assoc_left`, `cubicMulSemiheap`,
  `cubicMulAltSemiheap`, `cubicConjMulSemiheap`, `cubicConjMulAltSemiheap`,
  `cubicScalarTraceSemiheap`, `cubicScalarConjTraceSemiheap`.
-/

public section

namespace Papers.arxiv_2510_23433

/-! ### Operator Ternary Multiplication and Associativity Criteria -/

section OperatorTernar
variable {M : Type*}

/-- Ternary multiplication `u · v · w = α u v w` induced by `α : M → M → (M → M)`. -/
@[instance_reducible] def operatorTernar (α : M → M → M → M) : Ternar M where br u v w := α u v w

theorem operatorTernar_def (α : M → M → M → M) : @Ternar.br M (operatorTernar α) = α := by rfl

/-- Pointwise evaluation of `operatorTernar`. -/
theorem operatorTernar_br (α : M → M → M → M) (u v w : M) :
    @Ternar.br M (operatorTernar α) u v w = α u v w := by rfl

/-- Transposed binary mapping `(u, v) ↦ α v u`. -/
def transposeOp {β : Type*} (α : M → M → β) (u v : M) : β := α v u

theorem transposeOp_def {β : Type*} (α : M → M → β) : transposeOp α = fun u v ↦ α v u := by rfl

@[simp] theorem transposeOp_apply {β : Type*} (α : M → M → β) (u v : M) :
    transposeOp α u v = α v u := by rfl

@[simp] theorem transposeOp_transposeOp {β : Type*} (α : M → M → β) :
    transposeOp (transposeOp α) = α := by rfl

/-- Operator-composition criterion for outer associativity. -/
theorem operator_assoc_outer_iff (α : M → M → M → M) :
    (∀ u v w s t : M, α (α u v w) s t = α u v (α w s t)) ↔
      ∀ u v w s : M, α (α u v w) s = α u v ∘ α w s :=
  ⟨fun h u v w s ↦ funext (h u v w s), fun h u v w s t ↦ congrFun (h u v w s) t⟩

/-- Operator-composition criterion for first-kind middle associativity. -/
theorem operator_assoc_firstKind_mid_iff (α : M → M → M → M) :
    (∀ u v w s t : M, α u (α v w s) t = α u v (α w s t)) ↔
      ∀ u v w s : M, α u (α v w s) = α u v ∘ α w s :=
  ⟨fun h u v w s ↦ funext (h u v w s), fun h u v w s t ↦ congrFun (h u v w s) t⟩

/-- Operator-composition criterion for second-kind middle associativity. -/
theorem operator_assoc_secondKind_mid_iff (α : M → M → M → M) :
    (∀ u v w s t : M, α u (α v w s) t = α u s (α w v t)) ↔
      ∀ u v w s : M, α u (α v w s) = α u s ∘ transposeOp α v w :=
  ⟨fun h u v w s ↦ funext (h u v w s), fun h u v w s t ↦ congrFun (h u v w s) t⟩

/-- Semiheap structure on `M` induced by an operator-valued pairing `α`. -/
@[instance_reducible] def operatorSemiheap (α : M → M → M → M)
    (h₁ : ∀ u v w s : M, α (α u v w) s = α u v ∘ α w s)
    (h₂ : ∀ u v w s : M, α u (α v w s) = α u s ∘ transposeOp α v w) : Semiheap M where
  toTernar := operatorTernar α
  br_assoc_left u v w s t :=
    ((operator_assoc_outer_iff α).mpr h₁ u v w s t).trans
      ((operator_assoc_secondKind_mid_iff α).mpr h₂ u s w v t).symm
  br_assoc_right := (operator_assoc_outer_iff α).mpr h₁

/-- Evaluation of the ternary product on `operatorSemiheap`. -/
theorem operatorSemiheap_br (α : M → M → M → M)
    (h₁ : ∀ u v w s : M, α (α u v w) s = α u v ∘ α w s)
    (h₂ : ∀ u v w s : M, α u (α v w s) = α u s ∘ transposeOp α v w) (u v w : M) :
    @Ternar.br M (operatorSemiheap α h₁ h₂).toTernar u v w = α u v w := by rfl

/-- First-kind ternary associativity of `operatorTernar α` from operator composition laws. -/
theorem operatorFirstKindAssoc (α : M → M → M → M)
    (h₁ : ∀ u v w s : M, α (α u v w) s = α u v ∘ α w s)
    (h₂ : ∀ u v w s : M, α u (α v w s) = α u v ∘ α w s) :
    @IsFirstKindAssoc M (operatorTernar α) :=
  let _ : Ternar M := operatorTernar α
  { br_assoc_mid := fun u v w s t ↦
      ((operator_assoc_outer_iff α).mpr h₁ u v w s t).trans
        ((operator_assoc_firstKind_mid_iff α).mpr h₂ u v w s t).symm
    br_assoc_right := (operator_assoc_outer_iff α).mpr h₁ }

/-- Full characterization of first-kind ternary associativity on `operatorTernar α`. -/
theorem operatorTernar_isFirstKindAssoc_iff (α : M → M → M → M) :
    @IsFirstKindAssoc M (operatorTernar α) ↔
      (∀ u v w s : M, α (α u v w) s = α u v ∘ α w s) ∧
        (∀ u v w s : M, α u (α v w s) = α u v ∘ α w s) := by
  let _ : Ternar M := operatorTernar α
  refine ⟨fun h ↦ ⟨(operator_assoc_outer_iff α).mp h.br_assoc_right,
    (operator_assoc_firstKind_mid_iff α).mp fun u v w s t ↦
      (h.br_assoc_mid u v w s t).symm.trans (h.br_assoc_right u v w s t)⟩,
    fun ⟨h₁, h₂⟩ ↦ operatorFirstKindAssoc α h₁ h₂⟩

/-- Full characterization of second-kind ternary associativity on `operatorTernar α`. -/
theorem operatorTernar_isSecondKindAssoc_iff (α : M → M → M → M) :
    @IsSecondKindAssoc M (operatorTernar α) ↔
      (∀ u v w s : M, α (α u v w) s = α u v ∘ α w s) ∧
        (∀ u v w s : M, α u (α v w s) = α u s ∘ transposeOp α v w) := by
  let _ : Ternar M := operatorTernar α
  refine ⟨fun h ↦ ⟨(operator_assoc_outer_iff α).mp h.br_assoc_right,
    (operator_assoc_secondKind_mid_iff α).mp fun u v w s t ↦
      (h.br_assoc_left u s w v t).symm.trans (h.br_assoc_right u s w v t)⟩,
    fun ⟨h₁, h₂⟩ ↦ @instIsSecondKindAssocOfSemiheap M (operatorSemiheap α h₁ h₂)⟩
end OperatorTernar

/-! ### Binary Relations Semiheap -/

section BinaryRelations
open scoped SetRel

/-- Relational pairing `α(R, S) = R ○ S.inv` sending `SetRel A B × SetRel A B` to `SetRel A A`. -/
def relAlpha {A B : Type*} (R S : SetRel A B) : SetRel A A := R.comp S.inv

theorem relAlpha_def {A B : Type*} :
    (relAlpha : SetRel A B → SetRel A B → SetRel A A) = fun R S ↦ R.comp S.inv := by rfl

@[simp] theorem relAlpha_apply {A B : Type*} (R S : SetRel A B) : relAlpha R S = R ○ S.inv := by
  rfl

/-- Membership characterization of `relAlpha R S`. -/
theorem mem_relAlpha {A B : Type*} (R S : SetRel A B) (a₁ a₂ : A) :
    (a₁, a₂) ∈ relAlpha R S ↔ ∃ b : B, (a₁, b) ∈ R ∧ (a₂, b) ∈ S := by simp [relAlpha]

/-- Operator-induced ternary relational product `R · S · T = (R ○ S.inv) ○ T` on `SetRel A B`. -/
def relOperator {A B : Type*} (R S T : SetRel A B) : SetRel A B := (relAlpha R S).comp T

theorem relOperator_def {A B : Type*} :
    (relOperator : SetRel A B → SetRel A B → SetRel A B → SetRel A B) =
      fun R S T ↦ (relAlpha R S).comp T := by rfl

@[simp] theorem relOperator_apply {A B : Type*} (R S T : SetRel A B) :
    relOperator R S T = R ○ S.inv ○ T := by rfl

/-- Outer operator-composition law for `relOperator` on `SetRel A B`. -/
theorem relOperator_assoc_outer {A B : Type*} (R S T U : SetRel A B) :
    relOperator (relOperator R S T) U = relOperator R S ∘ relOperator T U := by
  funext V; simp only [relOperator_apply, Function.comp_apply, SetRel.comp_assoc]

/-- Transposed middle operator-composition law for `relOperator` on `SetRel A B`. -/
theorem relOperator_assoc_secondKind_mid {A B : Type*} (R S T U : SetRel A B) :
    relOperator R (relOperator S T U) = relOperator R U ∘ transposeOp relOperator S T := by
  funext V; simp only [relOperator_apply, transposeOp_apply, Function.comp_apply, SetRel.inv_comp,
    SetRel.inv_inv, SetRel.comp_assoc]

/-- Semiheap of binary relations `SetRel A B` constructed via `operatorSemiheap relOperator`. -/
@[instance_reducible] def relSemiheap (A B : Type*) : Semiheap (SetRel A B) :=
  operatorSemiheap relOperator relOperator_assoc_outer relOperator_assoc_secondKind_mid

@[simp] theorem relSemiheap_br {A B : Type*} (R S T : SetRel A B) :
    @Ternar.br (SetRel A B) (relSemiheap A B).toTernar R S T = R ○ S.inv ○ T := by rfl

/-- `relSemiheap A B` equals `@Semiheap.rev (SetRel A B) (SetRel.semiheap A B)`. -/
theorem relSemiheap_eq_rev_setRelSemiheap (A B : Type*) :
    relSemiheap A B = @Semiheap.rev (SetRel A B) (SetRel.semiheap A B) :=
  Semiheap.ext fun _ _ _ ↦ rfl

/-- Relational inversion `R ↦ R.inv` gives a `TernarEquiv` to `SetRel.semiheap B A`. -/
def relSemiheapInvEquiv (A B : Type*) :
    @TernarEquiv (SetRel A B) (SetRel B A) (relSemiheap A B).toTernar
      (SetRel.semiheap B A).toTernar :=
  @TernarEquiv.mk (SetRel A B) (SetRel B A) (relSemiheap A B).toTernar
    (SetRel.semiheap B A).toTernar ⟨SetRel.inv, SetRel.inv, fun _ ↦ SetRel.inv_inv,
      fun _ ↦ SetRel.inv_inv⟩ fun R S T ↦ by
      change (R ○ S.inv ○ T).inv = T.inv ○ S.inv.inv ○ R.inv
      simp only [SetRel.inv_comp, SetRel.inv_inv, SetRel.comp_assoc]
end BinaryRelations

/-! ### Left and Right Module Ternary Multiplications -/

section LeftModule
variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- A left `A`-module `M` satisfies `FaithfulSMul A M` iff its annihilator in `A` is `{0}`. -/
theorem faithfulSMul_iff_zero_annihilator :
    FaithfulSMul A M ↔ ∀ a : A, (∀ m : M, a • m = 0) → a = 0 :=
  ⟨fun h a ha ↦ h.eq_of_smul_eq_smul fun m : M ↦ by rw [ha m, zero_smul],
    fun h ↦ ⟨fun {a₁ a₂} hm ↦ sub_eq_zero.mp <| h (a₁ - a₂) fun m ↦ by
      rw [sub_smul, hm m, sub_self]⟩⟩

/-- Ternary multiplication `u · v · w = α u v • w` on a left `A`-module `M`. -/
@[instance_reducible] def leftModuleTernar (α : M →+ M →+ A) : Ternar M :=
  operatorTernar fun u v w ↦ α u v • w

theorem leftModuleTernar_def (α : M →+ M →+ A) :
    @Ternar.br M (leftModuleTernar α) = fun u v w ↦ α u v • w := by rfl

@[simp] theorem leftModuleTernar_br (α : M →+ M →+ A) (u v w : M) :
    @Ternar.br M (leftModuleTernar α) u v w = α u v • w := by rfl

theorem leftModuleTernar_add_left (α : M →+ M →+ A) (u₁ u₂ v w : M) :
    @Ternar.br M (leftModuleTernar α) (u₁ + u₂) v w =
      @Ternar.br M (leftModuleTernar α) u₁ v w + @Ternar.br M (leftModuleTernar α) u₂ v w := by
  simp [add_smul]

theorem leftModuleTernar_add_mid (α : M →+ M →+ A) (u v₁ v₂ w : M) :
    @Ternar.br M (leftModuleTernar α) u (v₁ + v₂) w =
      @Ternar.br M (leftModuleTernar α) u v₁ w + @Ternar.br M (leftModuleTernar α) u v₂ w := by
  simp [add_smul]

theorem leftModuleTernar_add_right (α : M →+ M →+ A) (u v w₁ w₂ : M) :
    @Ternar.br M (leftModuleTernar α) u v (w₁ + w₂) =
      @Ternar.br M (leftModuleTernar α) u v w₁ + @Ternar.br M (leftModuleTernar α) u v w₂ := by
  simp [smul_add]

/-- Sufficiency of the ring-valued compatibility equations for `IsFirstKindAssoc`. -/
theorem leftModuleFirstKindAssoc (α : M →+ M →+ A)
    (h₁ : ∀ u v w s : M, α (α u v • w) s = α u v * α w s)
    (h₂ : ∀ u v w s : M, α u (α v w • s) = α u v * α w s) :
    @IsFirstKindAssoc M (leftModuleTernar α) :=
  operatorFirstKindAssoc (fun u v w ↦ α u v • w)
    (fun u v w s ↦ funext fun t ↦ by rw [Function.comp_apply, h₁, mul_smul])
    (fun u v w s ↦ funext fun t ↦ by rw [Function.comp_apply, h₂, mul_smul])

/-- Semiheap structure on a left `A`-module `M` induced by `α : M →+ M →+ A`. -/
@[instance_reducible] def leftModuleSemiheap (α : M →+ M →+ A)
    (h₁ : ∀ u v w s : M, α (α u v • w) s = α u v * α w s)
    (h₂ : ∀ u v w s : M, α u (α s w • v) = α u v * α w s) : Semiheap M :=
  operatorSemiheap (fun u v w ↦ α u v • w)
    (fun u v w s ↦ funext fun t ↦ by rw [Function.comp_apply, h₁, mul_smul])
    (fun u v w s ↦ funext fun t ↦ by
      rw [Function.comp_apply, transposeOp_apply, h₂ u s w v, mul_smul])

/-- Evaluation of the ternary product on `leftModuleSemiheap`. -/
theorem leftModuleSemiheap_br (α : M →+ M →+ A)
    (h₁ : ∀ u v w s : M, α (α u v • w) s = α u v * α w s)
    (h₂ : ∀ u v w s : M, α u (α s w • v) = α u v * α w s) (u v w : M) :
    @Ternar.br M (leftModuleSemiheap α h₁ h₂).toTernar u v w = α u v • w := by rfl

/-- Equivalence of `IsFirstKindAssoc` on a faithful left `A`-module `M`. -/
theorem leftModuleTernar_isFirstKindAssoc_iff [FaithfulSMul A M] (α : M →+ M →+ A) :
    @IsFirstKindAssoc M (leftModuleTernar α) ↔
      (∀ u v w s : M, α (α u v • w) s = α u v * α w s) ∧
        (∀ u v w s : M, α u (α v w • s) = α u v * α w s) := by
  rw [leftModuleTernar, operatorTernar_isFirstKindAssoc_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v w s ↦ eq_of_smul_eq_smul fun t : M ↦
      (congrFun (h₁ u v w s) t).trans (mul_smul (α u v) (α w s) t).symm,
    fun u v w s ↦ eq_of_smul_eq_smul fun t : M ↦
      (congrFun (h₂ u v w s) t).trans (mul_smul (α u v) (α w s) t).symm⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun u v w s ↦ funext fun t ↦ by simp [h₁, mul_smul],
      fun u v w s ↦ funext fun t ↦ by simp [h₂, mul_smul]⟩⟩

/-- Equivalence of `IsSecondKindAssoc` on a faithful left `A`-module `M`. -/
theorem leftModuleTernar_isSecondKindAssoc_iff [FaithfulSMul A M] (α : M →+ M →+ A) :
    @IsSecondKindAssoc M (leftModuleTernar α) ↔
      (∀ u v w s : M, α (α u v • w) s = α u v * α w s) ∧
        (∀ u v w s : M, α u (α s w • v) = α u v * α w s) := by
  rw [leftModuleTernar, operatorTernar_isSecondKindAssoc_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v w s ↦ eq_of_smul_eq_smul fun t : M ↦
      (congrFun (h₁ u v w s) t).trans (mul_smul (α u v) (α w s) t).symm,
    fun u v w s ↦ eq_of_smul_eq_smul fun t : M ↦
      (congrFun (h₂ u s w v) t).trans (mul_smul (α u v) (α w s) t).symm⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun u v w s ↦ funext fun t ↦ by simp [h₁, mul_smul],
      fun u v w s ↦ funext fun t ↦ by simp [h₂ u s w v, mul_smul]⟩⟩

private theorem algebra_smul_comm [Algebra ℂ A] [Module ℂ M] [IsScalarTower ℂ A M]
    (a : A) (c : ℂ) (w : M) : a • (c • w) = c • (a • w) := by
  rw [← algebraMap_smul A c w, ← mul_smul, ← Algebra.commutes c a, mul_smul, algebraMap_smul]

/-- Complex-trilinear ternary algebra `(M, α, A)` on a left module `M` over a `ℂ`-algebra `A`. -/
@[instance_reducible] def leftModuleComplexTernaryAlgebra [Algebra ℂ A] [Module ℂ M]
    [IsScalarTower ℂ A M] (α : M →+ M →+ A)
    (h₁ : ∀ (c : ℂ) (u v : M), α (c • u) v = c • α u v)
    (h₂ : ∀ (c : ℂ) (u v : M), α u (c • v) = c • α u v) : ComplexTernaryAlgebra M where
  toTernar := leftModuleTernar α
  mul_add_left := leftModuleTernar_add_left α; mul_add_mid := leftModuleTernar_add_mid α
  mul_add_right := leftModuleTernar_add_right α
  mul_smul_left c u v w := by simp [h₁, smul_assoc]
  mul_smul_mid c u v w := by simp [h₂, smul_assoc]
  mul_smul_right c u v w := algebra_smul_comm (α u v) c w

/-- Conjugate-linear ternary algebra `(M, α, A)` on a left module `M` over a `ℂ`-algebra `A`. -/
@[instance_reducible] def leftModuleConjLinearTernaryAlgebra [Algebra ℂ A] [Module ℂ M]
    [IsScalarTower ℂ A M] (α : M →+ M →+ A)
    (h₁ : ∀ (c : ℂ) (u v : M), α (c • u) v = c • α u v)
    (h₂ : ∀ (c : ℂ) (u v : M), α u (c • v) = star c • α u v) : ConjLinearTernaryAlgebra M where
  toTernar := leftModuleTernar α
  mul_add_left := leftModuleTernar_add_left α; mul_add_mid := leftModuleTernar_add_mid α
  mul_add_right := leftModuleTernar_add_right α
  mul_smul_left c u v w := by simp [h₁, smul_assoc]
  mul_smul_mid c u v w := by simp [h₂, smul_assoc]
  mul_smul_right c u v w := algebra_smul_comm (α u v) c w
end LeftModule

section RightModule
variable {B M : Type*} [Ring B] [AddCommGroup M] [Module Bᵐᵒᵖ M]

/-- Ternary multiplication `u · v · w = MulOpposite.op (β v w) • u` on a right `B`-module `M`. -/
@[instance_reducible] def rightModuleTernar (β : M →+ M →+ B) : Ternar M :=
  operatorTernar fun u v w ↦ MulOpposite.op (β v w) • u

theorem rightModuleTernar_def (β : M →+ M →+ B) :
    @Ternar.br M (rightModuleTernar β) = fun u v w ↦ MulOpposite.op (β v w) • u := by rfl

@[simp] theorem rightModuleTernar_br (β : M →+ M →+ B) (u v w : M) :
    @Ternar.br M (rightModuleTernar β) u v w = MulOpposite.op (β v w) • u := by rfl

theorem rightModuleTernar_add_left (β : M →+ M →+ B) (u₁ u₂ v w : M) :
    @Ternar.br M (rightModuleTernar β) (u₁ + u₂) v w =
      @Ternar.br M (rightModuleTernar β) u₁ v w + @Ternar.br M (rightModuleTernar β) u₂ v w := by
  simp [smul_add]

theorem rightModuleTernar_add_mid (β : M →+ M →+ B) (u v₁ v₂ w : M) :
    @Ternar.br M (rightModuleTernar β) u (v₁ + v₂) w =
      @Ternar.br M (rightModuleTernar β) u v₁ w + @Ternar.br M (rightModuleTernar β) u v₂ w := by
  simp [MulOpposite.op_add, add_smul]

theorem rightModuleTernar_add_right (β : M →+ M →+ B) (u v w₁ w₂ : M) :
    @Ternar.br M (rightModuleTernar β) u v (w₁ + w₂) =
      @Ternar.br M (rightModuleTernar β) u v w₁ + @Ternar.br M (rightModuleTernar β) u v w₂ := by
  simp [MulOpposite.op_add, add_smul]

/-- Sufficiency of the right-module compatibility equations for `IsFirstKindAssoc`. -/
theorem rightModuleFirstKindAssoc (β : M →+ M →+ B)
    (h₁ : ∀ v w s t : M, β v (MulOpposite.op (β s t) • w) = β v w * β s t)
    (h₂ : ∀ v w s t : M, β (MulOpposite.op (β w s) • v) t = β v w * β s t) :
    @IsFirstKindAssoc M (rightModuleTernar β) := by
  let _ : Ternar M := rightModuleTernar β
  refine { br_assoc_mid := fun u v w s t ↦ ?_, br_assoc_right := fun u v w s t ↦ ?_ }
  · change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β (MulOpposite.op (β w s) • v) t) • u
    rw [smul_smul, ← MulOpposite.op_mul, h₂ v w s t]
  · change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β v (MulOpposite.op (β s t) • w)) • u
    rw [smul_smul, ← MulOpposite.op_mul, h₁ v w s t]

/-- Semiheap structure on a right `B`-module `M` induced by `β : M →+ M →+ B`. -/
@[instance_reducible] def rightModuleSemiheap (β : M →+ M →+ B)
    (h₁ : ∀ v w s t : M, β v (MulOpposite.op (β s t) • w) = β v w * β s t)
    (h₂ : ∀ v w s t : M, β (MulOpposite.op (β w v) • s) t = β v w * β s t) : Semiheap M where
  toTernar := rightModuleTernar β
  br_assoc_left u v w s t := by
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β (MulOpposite.op (β w v) • s) t) • u
    rw [smul_smul, ← MulOpposite.op_mul, h₂ v w s t]
  br_assoc_right u v w s t := by
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β v (MulOpposite.op (β s t) • w)) • u
    rw [smul_smul, ← MulOpposite.op_mul, h₁ v w s t]

/-- Evaluation of the ternary product on `rightModuleSemiheap`. -/
theorem rightModuleSemiheap_br (β : M →+ M →+ B)
    (h₁ : ∀ v w s t : M, β v (MulOpposite.op (β s t) • w) = β v w * β s t)
    (h₂ : ∀ v w s t : M, β (MulOpposite.op (β w v) • s) t = β v w * β s t) (u v w : M) :
    @Ternar.br M (rightModuleSemiheap β h₁ h₂).toTernar u v w = MulOpposite.op (β v w) • u := by
  rfl

/-- Equivalence of `IsFirstKindAssoc` on a faithful right `B`-module `M`. -/
theorem rightModuleTernar_isFirstKindAssoc_iff [FaithfulSMul Bᵐᵒᵖ M] (β : M →+ M →+ B) :
    @IsFirstKindAssoc M (rightModuleTernar β) ↔
      (∀ v w s t : M, β v (MulOpposite.op (β s t) • w) = β v w * β s t) ∧
        (∀ v w s t : M, β (MulOpposite.op (β w s) • v) t = β v w * β s t) := by
  let _ : Ternar M := rightModuleTernar β
  refine ⟨fun h ↦ ⟨fun v w s t ↦ MulOpposite.op_injective <| eq_of_smul_eq_smul fun u : M ↦ ?_,
    fun v w s t ↦ MulOpposite.op_injective <| eq_of_smul_eq_smul fun u : M ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ rightModuleFirstKindAssoc β h₁ h₂⟩
  · have hrt := h.br_assoc_right u v w s t
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β v (MulOpposite.op (β s t) • w)) • u at hrt
    rwa [smul_smul, ← MulOpposite.op_mul, eq_comm] at hrt
  · have hmd := h.br_assoc_mid u v w s t
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β (MulOpposite.op (β w s) • v) t) • u at hmd
    rwa [smul_smul, ← MulOpposite.op_mul, eq_comm] at hmd

/-- Equivalence of `IsSecondKindAssoc` on a faithful right `B`-module `M`. -/
theorem rightModuleTernar_isSecondKindAssoc_iff [FaithfulSMul Bᵐᵒᵖ M] (β : M →+ M →+ B) :
    @IsSecondKindAssoc M (rightModuleTernar β) ↔
      (∀ v w s t : M, β v (MulOpposite.op (β s t) • w) = β v w * β s t) ∧
        (∀ v w s t : M, β (MulOpposite.op (β w v) • s) t = β v w * β s t) := by
  let _ : Ternar M := rightModuleTernar β
  refine ⟨fun h ↦ ⟨fun v w s t ↦ MulOpposite.op_injective <| eq_of_smul_eq_smul fun u : M ↦ ?_,
    fun v w s t ↦ MulOpposite.op_injective <| eq_of_smul_eq_smul fun u : M ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ @instIsSecondKindAssocOfSemiheap M (rightModuleSemiheap β h₁ h₂)⟩
  · have hrt := h.br_assoc_right u v w s t
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β v (MulOpposite.op (β s t) • w)) • u at hrt
    rwa [smul_smul, ← MulOpposite.op_mul, eq_comm] at hrt
  · have hlf := h.br_assoc_left u v w s t
    change MulOpposite.op (β s t) • (MulOpposite.op (β v w) • u) =
      MulOpposite.op (β (MulOpposite.op (β w v) • s) t) • u at hlf
    rwa [smul_smul, ← MulOpposite.op_mul, eq_comm] at hlf

private theorem algebra_op_smul_comm [Algebra ℂ B] [Module ℂ M] [IsScalarTower ℂ Bᵐᵒᵖ M]
    (b : B) (c : ℂ) (u : M) : MulOpposite.op b • (c • u) = c • (MulOpposite.op b • u) := by
  have hc : c • (1 : Bᵐᵒᵖ) = MulOpposite.op (algebraMap ℂ B c) := by
    rw [← MulOpposite.op_one, ← MulOpposite.op_smul, Algebra.smul_def, mul_one]
  calc
    MulOpposite.op b • (c • u) = MulOpposite.op b • ((c • (1 : Bᵐᵒᵖ)) • u) := by
      rw [smul_assoc, one_smul]
    _ = (MulOpposite.op (algebraMap ℂ B c) * MulOpposite.op b) • u := by
      rw [hc, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, Algebra.commutes]
    _ = c • (MulOpposite.op b • u) := by rw [← hc, mul_smul, smul_assoc, one_smul]

/-- Complex-trilinear ternary algebra `(M, β, B)` on a right module `M` over a `ℂ`-algebra `B`. -/
@[instance_reducible] def rightModuleComplexTernaryAlgebra [Algebra ℂ B] [Module ℂ M]
    [IsScalarTower ℂ Bᵐᵒᵖ M] (β : M →+ M →+ B)
    (h₁ : ∀ (c : ℂ) (v w : M), β (c • v) w = c • β v w)
    (h₂ : ∀ (c : ℂ) (v w : M), β v (c • w) = c • β v w) : ComplexTernaryAlgebra M where
  toTernar := rightModuleTernar β
  mul_add_left := rightModuleTernar_add_left β; mul_add_mid := rightModuleTernar_add_mid β
  mul_add_right := rightModuleTernar_add_right β
  mul_smul_left c u v w := algebra_op_smul_comm (β v w) c u
  mul_smul_mid c u v w := by
    change MulOpposite.op (β (c • v) w) • u = c • (MulOpposite.op (β v w) • u)
    rw [h₁, MulOpposite.op_smul, smul_assoc]
  mul_smul_right c u v w := by
    change MulOpposite.op (β v (c • w)) • u = c • (MulOpposite.op (β v w) • u)
    rw [h₂, MulOpposite.op_smul, smul_assoc]

/-- Conjugate-linear ternary algebra `(M, β, B)` on a right module `M` over a `ℂ`-algebra `B`. -/
@[instance_reducible] def rightModuleConjLinearTernaryAlgebra [Algebra ℂ B] [Module ℂ M]
    [IsScalarTower ℂ Bᵐᵒᵖ M] (β : M →+ M →+ B)
    (h₁ : ∀ (c : ℂ) (v w : M), β (c • v) w = star c • β v w)
    (h₂ : ∀ (c : ℂ) (v w : M), β v (c • w) = c • β v w) : ConjLinearTernaryAlgebra M where
  toTernar := rightModuleTernar β
  mul_add_left := rightModuleTernar_add_left β; mul_add_mid := rightModuleTernar_add_mid β
  mul_add_right := rightModuleTernar_add_right β
  mul_smul_left c u v w := algebra_op_smul_comm (β v w) c u
  mul_smul_mid c u v w := by
    change MulOpposite.op (β (c • v) w) • u = star c • (MulOpposite.op (β v w) • u)
    rw [h₁, MulOpposite.op_smul, smul_assoc]
  mul_smul_right c u v w := by
    change MulOpposite.op (β v (c • w)) • u = c • (MulOpposite.op (β v w) • u)
    rw [h₂, MulOpposite.op_smul, smul_assoc]
end RightModule

/-! ### Rectangular Matrix Ternary Algebras -/

section RectangularMatrices

/-- Bilinear `Matrix m m ℂ`-valued pairing `α(X, Y) = X * Yᵀ` on `Matrix m n ℂ`. -/
def rectMatrixAlpha {m n : Type*} [Fintype n] : Matrix m n ℂ →+ Matrix m n ℂ →+ Matrix m m ℂ :=
  AddMonoidHom.mk' (fun X ↦ AddMonoidHom.mk' (fun Y ↦ X * Y.transpose) fun _ _ ↦ by
    rw [Matrix.transpose_add, Matrix.mul_add]) fun X₁ X₂ ↦
    AddMonoidHom.ext fun Y ↦ Matrix.add_mul X₁ X₂ Y.transpose

@[simp] theorem rectMatrixAlpha_apply {m n : Type*} [Fintype n] (X Y : Matrix m n ℂ) :
    rectMatrixAlpha X Y = X * Y.transpose := by rfl

/-- Sesquilinear `Matrix m m ℂ`-valued pairing `αᶜ(X, Y) = X * Yᴴ` on `Matrix m n ℂ`. -/
def rectMatrixConjAlpha {m n : Type*} [Fintype n] :
    Matrix m n ℂ →+ Matrix m n ℂ →+ Matrix m m ℂ :=
  AddMonoidHom.mk' (fun X ↦ AddMonoidHom.mk' (fun Y ↦ X * Y.conjTranspose) fun _ _ ↦ by
    rw [Matrix.conjTranspose_add, Matrix.mul_add]) fun X₁ X₂ ↦
    AddMonoidHom.ext fun Y ↦ Matrix.add_mul X₁ X₂ Y.conjTranspose

@[simp] theorem rectMatrixConjAlpha_apply {m n : Type*} [Fintype n] (X Y : Matrix m n ℂ) :
    rectMatrixConjAlpha X Y = X * Y.conjTranspose := by rfl

section FintypeMN
variable {m n : Type*} [Fintype m] [Fintype n]

theorem rectMatrixAlpha_mul_outer (X Y Z S : Matrix m n ℂ) :
    rectMatrixAlpha (rectMatrixAlpha X Y * Z) S = rectMatrixAlpha X Y * rectMatrixAlpha Z S := by
  simp only [rectMatrixAlpha_apply, Matrix.mul_assoc]

theorem rectMatrixAlpha_mul_secondKind (X Y Z S : Matrix m n ℂ) :
    rectMatrixAlpha X (rectMatrixAlpha S Z * Y) = rectMatrixAlpha X Y * rectMatrixAlpha Z S := by
  simp only [rectMatrixAlpha_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

theorem rectMatrixConjAlpha_mul_outer (X Y Z S : Matrix m n ℂ) :
    rectMatrixConjAlpha (rectMatrixConjAlpha X Y * Z) S =
      rectMatrixConjAlpha X Y * rectMatrixConjAlpha Z S := by
  simp only [rectMatrixConjAlpha_apply, Matrix.mul_assoc]

theorem rectMatrixConjAlpha_mul_secondKind (X Y Z S : Matrix m n ℂ) :
    rectMatrixConjAlpha X (rectMatrixConjAlpha S Z * Y) =
      rectMatrixConjAlpha X Y * rectMatrixConjAlpha Z S := by
  simp only [rectMatrixConjAlpha_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Complex-trilinear ternary product `X · Y · Z = X * Yᵀ * Z` on `Matrix m n ℂ`. -/
def rectMatrixMul (X Y Z : Matrix m n ℂ) : Matrix m n ℂ := X * Y.transpose * Z

theorem rectMatrixMul_def :
    (rectMatrixMul : Matrix m n ℂ → Matrix m n ℂ → Matrix m n ℂ → Matrix m n ℂ) =
      fun X Y Z ↦ X * Y.transpose * Z := by rfl

@[simp] theorem rectMatrixMul_apply (X Y Z : Matrix m n ℂ) :
    rectMatrixMul X Y Z = X * Y.transpose * Z := by rfl

/-- Conjugate-linear ternary product `X · Y · Z = X * Yᴴ * Z` on `Matrix m n ℂ`. -/
def rectMatrixConjMul (X Y Z : Matrix m n ℂ) : Matrix m n ℂ := X * Y.conjTranspose * Z

theorem rectMatrixConjMul_def :
    (rectMatrixConjMul : Matrix m n ℂ → Matrix m n ℂ → Matrix m n ℂ → Matrix m n ℂ) =
      fun X Y Z ↦ X * Y.conjTranspose * Z := by rfl

@[simp] theorem rectMatrixConjMul_apply (X Y Z : Matrix m n ℂ) :
    rectMatrixConjMul X Y Z = X * Y.conjTranspose * Z := by rfl
end FintypeMN

/-- `Ternar` structure on `Matrix m n ℂ` given by `rectMatrixMul` (`X * Yᵀ * Z`). -/
@[instance_reducible] def rectMatrixTernar (m n : Type*) [Fintype m] [Fintype n] :
    Ternar (Matrix m n ℂ) where br := rectMatrixMul

@[simp] theorem rectMatrixTernar_br {m n : Type*} [Fintype m] [Fintype n] (X Y Z : Matrix m n ℂ) :
    @Ternar.br (Matrix m n ℂ) (rectMatrixTernar m n) X Y Z = X * Y.transpose * Z := by rfl

/-- `ComplexTernaryAlgebra` structure on `Matrix m n ℂ` under `X * Yᵀ * Z`. -/
@[instance_reducible] def rectMatrixComplexTernaryAlgebra (m n : Type*) [Fintype m] [Fintype n] :
    ComplexTernaryAlgebra (Matrix m n ℂ) where
  toTernar := rectMatrixTernar m n
  mul_add_left _ _ _ _ := by simp [Matrix.add_mul]
  mul_add_mid _ _ _ _ := by
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  mul_add_right _ _ _ _ := by simp [Matrix.mul_add]
  mul_smul_left _ _ _ _ := by simp
  mul_smul_mid _ _ _ _ := by simp
  mul_smul_right _ _ _ _ := by simp

/-- Second-kind associative `Semiheap` structure on `Matrix m n ℂ` under `X * Yᵀ * Z`. -/
@[instance_reducible] def rectMatrixSemiheap (m n : Type*) [Fintype m] [Fintype n] :
    Semiheap (Matrix m n ℂ) where
  toTernar := rectMatrixTernar m n
  br_assoc_left X Y Z S T := by
    change rectMatrixAlpha (rectMatrixAlpha X Y * Z) S * T =
      rectMatrixAlpha X (rectMatrixAlpha S Z * Y) * T
    rw [rectMatrixAlpha_mul_outer, rectMatrixAlpha_mul_secondKind]
  br_assoc_right X Y Z S T := by
    change rectMatrixAlpha (rectMatrixAlpha X Y * Z) S * T =
      rectMatrixAlpha X Y * (rectMatrixAlpha Z S * T)
    rw [rectMatrixAlpha_mul_outer, Matrix.mul_assoc]

/-- Evaluation of the ternary product on `rectMatrixSemiheap`. -/
theorem rectMatrixSemiheap_br {m n : Type*} [Fintype m] [Fintype n]
    (X Y Z : Matrix m n ℂ) :
    @Ternar.br (Matrix m n ℂ) (rectMatrixSemiheap m n).toTernar X Y Z = X * Y.transpose * Z := by
  rfl

/-- `Ternar` structure on `Matrix m n ℂ` given by `rectMatrixConjMul` (`X * Yᴴ * Z`). -/
@[instance_reducible] def rectMatrixConjTernar (m n : Type*) [Fintype m] [Fintype n] :
    Ternar (Matrix m n ℂ) where
  br := rectMatrixConjMul

@[simp] theorem rectMatrixConjTernar_br {m n : Type*} [Fintype m] [Fintype n]
    (X Y Z : Matrix m n ℂ) :
    @Ternar.br (Matrix m n ℂ) (rectMatrixConjTernar m n) X Y Z = X * Y.conjTranspose * Z := by rfl

/-- `ConjLinearTernaryAlgebra` structure on `Matrix m n ℂ` under `X * Yᴴ * Z`. -/
@[instance_reducible] def rectMatrixConjLinearTernaryAlgebra (m n : Type*) [Fintype m]
    [Fintype n] : ConjLinearTernaryAlgebra (Matrix m n ℂ) where
  toTernar := rectMatrixConjTernar m n
  mul_add_left _ _ _ _ := by simp [Matrix.add_mul]
  mul_add_mid _ _ _ _ := by
    simp [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  mul_add_right _ _ _ _ := by simp [Matrix.mul_add]
  mul_smul_left _ _ _ _ := by simp
  mul_smul_mid _ _ _ _ := by simp
  mul_smul_right _ _ _ _ := by simp

/-- Second-kind associative `Semiheap` structure on `Matrix m n ℂ` under `X * Yᴴ * Z`. -/
@[instance_reducible] def rectMatrixConjSemiheap (m n : Type*) [Fintype m] [Fintype n] :
    Semiheap (Matrix m n ℂ) where
  toTernar := rectMatrixConjTernar m n
  br_assoc_left X Y Z S T := by
    change rectMatrixConjAlpha (rectMatrixConjAlpha X Y * Z) S * T =
      rectMatrixConjAlpha X (rectMatrixConjAlpha S Z * Y) * T
    rw [rectMatrixConjAlpha_mul_outer, rectMatrixConjAlpha_mul_secondKind]
  br_assoc_right X Y Z S T := by
    change rectMatrixConjAlpha (rectMatrixConjAlpha X Y * Z) S * T =
      rectMatrixConjAlpha X Y * (rectMatrixConjAlpha Z S * T)
    rw [rectMatrixConjAlpha_mul_outer, Matrix.mul_assoc]

/-- Evaluation of the ternary product on `rectMatrixConjSemiheap`. -/
theorem rectMatrixConjSemiheap_br {m n : Type*} [Fintype m] [Fintype n]
    (X Y Z : Matrix m n ℂ) :
    @Ternar.br (Matrix m n ℂ) (rectMatrixConjSemiheap m n).toTernar X Y Z =
      X * Y.conjTranspose * Z := by rfl

/-- Left `Matrix m m ℂ`-module structure on `Matrix m n ℂ` given by matrix multiplication. -/
@[instance_reducible] def rectMatrixLeftModule (m n : Type*) [Fintype m] [DecidableEq m] :
    Module (Matrix m m ℂ) (Matrix m n ℂ) where
  smul A X := A * X; one_smul := Matrix.one_mul; mul_smul := Matrix.mul_assoc
  smul_zero := Matrix.mul_zero; smul_add := Matrix.mul_add
  add_smul := Matrix.add_mul; zero_smul := Matrix.zero_mul

/-- Equality of `rectMatrixSemiheap m n` and `leftModuleSemiheap` on `rectMatrixLeftModule`. -/
theorem rectMatrixSemiheap_eq_leftModule (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] :
    rectMatrixSemiheap m n =
      @leftModuleSemiheap (Matrix m m ℂ) (Matrix m n ℂ) _ _ (rectMatrixLeftModule m n)
        rectMatrixAlpha (fun u v w s ↦ by exact rectMatrixAlpha_mul_outer u v w s)
        (fun u v w s ↦ by exact rectMatrixAlpha_mul_secondKind u v w s) :=
  Semiheap.ext fun _ _ _ ↦ rfl
end RectangularMatrices

/-! ### Cubic Matrix Ternary Algebras -/

/-- A complex cubic matrix of order `n`, represented as `Fin n → Fin n → Fin n → ℂ`. -/
abbrev CubicMatrix (n : ℕ) : Type := Fin n → Fin n → Fin n → ℂ

section CubicMatrices
variable {n : ℕ}

/-- Primary `ℂ`-trilinear cubic matrix product `(X · Y · Z)_{ijk} = ∑ X_{ijp} Y_{rsp} Z_{srk}`. -/
def cubicMul (X Y Z : CubicMatrix n) : CubicMatrix n :=
  fun i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z s r k

theorem cubicMul_def : (cubicMul (n := n)) =
    fun X Y Z i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z s r k := by rfl

@[simp] theorem cubicMul_apply (X Y Z : CubicMatrix n) (i j k : Fin n) :
    cubicMul X Y Z i j k = ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z s r k := by rfl

/-- Alternative `ℂ`-trilinear cubic product `(X · Y · Z)_{ijk} = ∑ X_{ijp} Y_{rsp} Z_{rsk}`. -/
def cubicMulAlt (X Y Z : CubicMatrix n) : CubicMatrix n :=
  fun i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z r s k

theorem cubicMulAlt_def : (cubicMulAlt (n := n)) =
    fun X Y Z i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z r s k := by rfl

@[simp] theorem cubicMulAlt_apply (X Y Z : CubicMatrix n) (i j k : Fin n) :
    cubicMulAlt X Y Z i j k = ∑ p, ∑ r, ∑ s, X i j p * Y r s p * Z r s k := by rfl

/-- First conjugate-linear cubic product `(X · Y · Z)_{ijk} = ∑ X_{ijp} star(Y_{rsp}) Z_{srk}`. -/
def cubicConjMul (X Y Z : CubicMatrix n) : CubicMatrix n :=
  fun i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z s r k

theorem cubicConjMul_def : (cubicConjMul (n := n)) =
    fun X Y Z i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z s r k := by rfl

@[simp] theorem cubicConjMul_apply (X Y Z : CubicMatrix n) (i j k : Fin n) :
    cubicConjMul X Y Z i j k = ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z s r k := by rfl

/-- Second conjugate-linear product `(X · Y · Z)_{ijk} = ∑ X_{ijp} star(Y_{rsp}) Z_{rsk}`. -/
def cubicConjMulAlt (X Y Z : CubicMatrix n) : CubicMatrix n :=
  fun i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z r s k

theorem cubicConjMulAlt_def : (cubicConjMulAlt (n := n)) =
    fun X Y Z i j k ↦ ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z r s k := by rfl

@[simp] theorem cubicConjMulAlt_apply (X Y Z : CubicMatrix n) (i j k : Fin n) :
    cubicConjMulAlt X Y Z i j k = ∑ p, ∑ r, ∑ s, X i j p * star (Y r s p) * Z r s k := by rfl

/-- Linear map `(Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ` sending `a` to `∑_k Z_{srk} a_k`. -/
def cubicVecToMat (Z : CubicMatrix n) : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun a := Matrix.of fun s r ↦ ∑ k, Z s r k * a k
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem cubicVecToMat_apply (Z : CubicMatrix n) (a : Fin n → ℂ) (s r : Fin n) :
    cubicVecToMat Z a s r = ∑ k, Z s r k * a k := by rfl

/-- Linear map `Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ)` sending `A` to `∑ Y_{rsp} A_{sr}`. -/
def cubicMatToVec (Y : CubicMatrix n) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun A p := ∑ r, ∑ s, Y r s p * A s r
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem cubicMatToVec_apply (Y : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n) : cubicMatToVec Y A p = ∑ r, ∑ s, Y r s p * A s r := by rfl

/-- Alternative linear map `Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ)` via `∑ Y_{rsp} A_{rs}`. -/
def cubicMatToVecAlt (Y : CubicMatrix n) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun A p := ∑ r, ∑ s, Y r s p * A r s
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem cubicMatToVecAlt_apply (Y : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n) : cubicMatToVecAlt Y A p = ∑ r, ∑ s, Y r s p * A r s := by rfl

private theorem sum4_comm (F : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ p, ∑ r, ∑ s, ∑ k, F p r s k) = ∑ k, ∑ p, ∑ r, ∑ s, F p r s k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Three-stage linear map composition `ℂⁿ → 𝔐ₙ → ℂⁿ → 𝔐ₙ` realizes `cubicMul X Y Z`. -/
theorem cubicVecToMat_comp_cubicMatToVec (X Y Z : CubicMatrix n) :
    cubicVecToMat X ∘ₗ cubicMatToVec Y ∘ₗ cubicVecToMat Z = cubicVecToMat (cubicMul X Y Z) :=
  LinearMap.ext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [LinearMap.comp_apply, cubicVecToMat_apply, cubicMatToVec_apply, cubicMul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact sum4_comm _

/-- Three-stage linear map composition with `cubicMatToVecAlt` realizes `cubicMulAlt X Y Z`. -/
theorem cubicVecToMat_comp_cubicMatToVecAlt (X Y Z : CubicMatrix n) :
    cubicVecToMat X ∘ₗ cubicMatToVecAlt Y ∘ₗ cubicVecToMat Z =
      cubicVecToMat (cubicMulAlt X Y Z) :=
  LinearMap.ext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [LinearMap.comp_apply, cubicVecToMat_apply, cubicMatToVecAlt_apply,
      cubicMulAlt_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact sum4_comm _

/-- The `k`th square matrix slice `X_{(k)}` of a cubic matrix `X`. -/
def cubicSlice (X : CubicMatrix n) (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ X i j k

theorem cubicSlice_def (X : CubicMatrix n) (k : Fin n) :
    cubicSlice X k = Matrix.of fun i j ↦ X i j k := by rfl

@[simp] theorem cubicSlice_apply (X : CubicMatrix n) (k i j : Fin n) :
    cubicSlice X k i j = X i j k := by rfl

@[simp] private theorem cubicSlice_add (X Y : CubicMatrix n) (k : Fin n) :
    cubicSlice (X + Y) k = cubicSlice X k + cubicSlice Y k := Matrix.ext fun _ _ ↦ rfl

@[simp] private theorem cubicSlice_smul (c : ℂ) (X : CubicMatrix n) (k : Fin n) :
    cubicSlice (c • X) k = c • cubicSlice X k := Matrix.ext fun _ _ ↦ rfl

/-- Conjugate-transposed `k`th square matrix slice `X_{(k)}ᴴ` of a cubic matrix `X`. -/
def cubicSliceConj (X : CubicMatrix n) (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (cubicSlice X k).conjTranspose

theorem cubicSliceConj_def (X : CubicMatrix n) (k : Fin n) :
    cubicSliceConj X k = (cubicSlice X k).conjTranspose := by rfl

@[simp] theorem cubicSliceConj_apply (X : CubicMatrix n) (k i j : Fin n) :
    cubicSliceConj X k i j = star (X j i k) := by rfl

@[simp] private theorem cubicSliceConj_add (X Y : CubicMatrix n) (k : Fin n) :
    cubicSliceConj (X + Y) k = cubicSliceConj X k + cubicSliceConj Y k :=
  Matrix.ext fun _ _ ↦ by simp

@[simp] private theorem cubicSliceConj_smul (c : ℂ) (X : CubicMatrix n) (k : Fin n) :
    cubicSliceConj (c • X) k = star c • cubicSliceConj X k := Matrix.ext fun _ _ ↦ by simp

/-- Right action `X ▷ A` of `A : Matrix (Fin n) (Fin n) ℂ` on `X : CubicMatrix n`. -/
def cubicRightAction (X : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) : CubicMatrix n :=
  fun i j r ↦ ∑ k, X i j k * A k r

theorem cubicRightAction_def : (cubicRightAction (n := n)) =
    fun X A i j r ↦ ∑ k, X i j k * A k r := by rfl

@[simp] theorem cubicRightAction_apply (X : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j r : Fin n) : cubicRightAction X A i j r = ∑ k, X i j k * A k r := by rfl

/-- Slice decomposition `(X ▷ A)_{(r)} = ∑_k A_{kr} • X_{(k)}`. -/
theorem cubicSlice_cubicRightAction (X : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n) : cubicSlice (cubicRightAction X A) r = ∑ k, A k r • cubicSlice X k :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.sum_apply, mul_comm]

@[simp] theorem cubicRightAction_one (X : CubicMatrix n) : cubicRightAction X 1 = X := by
  ext i j r; simp [Matrix.one_apply]

/-- Right action associativity `(X ▷ A) ▷ B = X ▷ (A * B)`. -/
theorem cubicRightAction_mul (X : CubicMatrix n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    cubicRightAction (cubicRightAction X A) B = cubicRightAction X (A * B) := by
  ext i j r
  simp only [cubicRightAction_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Right `Matrix (Fin n) (Fin n) ℂ`-module structure on `CubicMatrix n`. -/
@[instance_reducible] def cubicRightModule (n : ℕ) :
    Module (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ (CubicMatrix n) where
  smul a X := cubicRightAction X (MulOpposite.unop a)
  one_smul := cubicRightAction_one
  mul_smul a b X := (cubicRightAction_mul X (MulOpposite.unop b) (MulOpposite.unop a)).symm
  smul_zero a := by ext i j r; change cubicRightAction 0 (MulOpposite.unop a) i j r = 0; simp
  smul_add a X Y := by
    ext i j r
    change cubicRightAction (X + Y) (MulOpposite.unop a) i j r =
      cubicRightAction X (MulOpposite.unop a) i j r +
        cubicRightAction Y (MulOpposite.unop a) i j r
    simp [add_mul, Finset.sum_add_distrib]
  add_smul a b X := by
    ext i j r
    change cubicRightAction X (MulOpposite.unop (a + b)) i j r =
      cubicRightAction X (MulOpposite.unop a) i j r +
        cubicRightAction X (MulOpposite.unop b) i j r
    simp [mul_add, Finset.sum_add_distrib]
  zero_smul X := by ext i j r; change cubicRightAction X 0 i j r = 0; simp

/-- Matrix-valued bilinear trace form `Tr(Y⃗ Z⃗)` with `(p, k)`-entry `Tr(Y_{(p)} * Z_{(k)})`. -/
def cubicMatrixForm (Y Z : CubicMatrix n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p k ↦ (cubicSlice Y p * cubicSlice Z k).trace

theorem cubicMatrixForm_def : (cubicMatrixForm (n := n)) =
    fun Y Z ↦ Matrix.of fun p k ↦ (cubicSlice Y p * cubicSlice Z k).trace := by rfl

@[simp] theorem cubicMatrixForm_apply (Y Z : CubicMatrix n) (p k : Fin n) :
    cubicMatrixForm Y Z p k = (cubicSlice Y p * cubicSlice Z k).trace := by rfl

theorem cubicMatrixForm_apply_sum (Y Z : CubicMatrix n) (p k : Fin n) :
    cubicMatrixForm Y Z p k = ∑ r, ∑ s, Y r s p * Z s r k := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Biadditive `Matrix (Fin n) (Fin n) ℂ`-valued homomorphism bundling `cubicMatrixForm`. -/
def cubicMatrixFormHom : CubicMatrix n →+ CubicMatrix n →+ Matrix (Fin n) (Fin n) ℂ :=
  AddMonoidHom.mk' (fun Y ↦ AddMonoidHom.mk' (cubicMatrixForm Y) fun _ _ ↦
    Matrix.ext fun _ _ ↦ by simp [Matrix.mul_add]) fun _ _ ↦
    AddMonoidHom.ext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.add_mul]

@[simp] theorem cubicMatrixFormHom_apply (Y Z : CubicMatrix n) :
    cubicMatrixFormHom Y Z = cubicMatrixForm Y Z := by rfl

/-- Matrix-valued sesquilinear trace form `Tr(Y⃗ᴴ Z⃗)` with entry `Tr(Y_{(p)}ᴴ * Z_{(k)})`. -/
def cubicMatrixConjForm (Y Z : CubicMatrix n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p k ↦ (cubicSliceConj Y p * cubicSlice Z k).trace

theorem cubicMatrixConjForm_def : (cubicMatrixConjForm (n := n)) =
    fun Y Z ↦ Matrix.of fun p k ↦ (cubicSliceConj Y p * cubicSlice Z k).trace := by rfl

@[simp] theorem cubicMatrixConjForm_apply (Y Z : CubicMatrix n) (p k : Fin n) :
    cubicMatrixConjForm Y Z p k = (cubicSliceConj Y p * cubicSlice Z k).trace := by rfl

theorem cubicMatrixConjForm_apply_sum (Y Z : CubicMatrix n) (p k : Fin n) :
    cubicMatrixConjForm Y Z p k = ∑ r, ∑ s, star (Y r s p) * Z r s k := by
  simp only [cubicMatrixConjForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    cubicSliceConj_apply, cubicSlice_apply]; exact Finset.sum_comm

/-- Right-action representation `cubicMul X Y Z = X ▷ Tr(Y⃗ Z⃗)`. -/
theorem cubicMul_eq_rightAction (X Y Z : CubicMatrix n) :
    cubicMul X Y Z = cubicRightAction X (cubicMatrixForm Y Z) := by
  ext i j k; simp only [cubicMul_apply, cubicRightAction_apply, cubicMatrixForm_apply_sum,
    Finset.mul_sum, mul_assoc]

/-- Right-action representation `cubicConjMulAlt X Y Z = X ▷ Tr(Y⃗ᴴ Z⃗)`. -/
theorem cubicConjMulAlt_eq_rightAction (X Y Z : CubicMatrix n) :
    cubicConjMulAlt X Y Z = cubicRightAction X (cubicMatrixConjForm Y Z) := by
  ext i j k; simp only [cubicConjMulAlt_apply, cubicRightAction_apply,
    cubicMatrixConjForm_apply_sum, Finset.mul_sum, mul_assoc]

/-- Scalar double-trace `ℂ`-trilinear cubic matrix product `X · Y · Z = Tr(Tr(Y⃗ Z⃗)) • X`. -/
def cubicScalarTraceMul (X Y Z : CubicMatrix n) : CubicMatrix n := (cubicMatrixForm Y Z).trace • X

theorem cubicScalarTraceMul_def : (cubicScalarTraceMul (n := n)) =
    fun X Y Z ↦ (cubicMatrixForm Y Z).trace • X := by rfl

@[simp] theorem cubicScalarTraceMul_apply (X Y Z : CubicMatrix n) :
    cubicScalarTraceMul X Y Z = (cubicMatrixForm Y Z).trace • X := by rfl

/-- Scalar double-trace conjugate-linear cubic product `X · Y · Z = Tr(Tr(Y⃗ᴴ Z⃗)) • X`. -/
def cubicScalarConjTraceMul (X Y Z : CubicMatrix n) : CubicMatrix n :=
  (cubicMatrixConjForm Y Z).trace • X

theorem cubicScalarConjTraceMul_def : (cubicScalarConjTraceMul (n := n)) =
    fun X Y Z ↦ (cubicMatrixConjForm Y Z).trace • X := by rfl

@[simp] theorem cubicScalarConjTraceMul_apply (X Y Z : CubicMatrix n) :
    cubicScalarConjTraceMul X Y Z = (cubicMatrixConjForm Y Z).trace • X := by rfl

/-- Transpose symmetry `(Tr(Z⃗ V⃗))ᵀ = Tr(V⃗ Z⃗)` of `cubicMatrixForm`. -/
theorem cubicMatrixForm_transpose (Z V : CubicMatrix n) :
    (cubicMatrixForm Z V).transpose = cubicMatrixForm V Z :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.transpose_apply, cubicMatrixForm_apply]; exact Matrix.trace_mul_comm _ _

theorem trace_cubicMatrixForm_comm (Y Z : CubicMatrix n) :
    (cubicMatrixForm Y Z).trace = (cubicMatrixForm Z Y).trace := by
  rw [← cubicMatrixForm_transpose, Matrix.trace_transpose]

/-- Conjugate-transpose symmetry `(Tr(Z⃗ᴴ V⃗))ᴴ = Tr(V⃗ᴴ Z⃗)` of `cubicMatrixConjForm`. -/
theorem cubicMatrixConjForm_conjTranspose (Z V : CubicMatrix n) :
    (cubicMatrixConjForm Z V).conjTranspose = cubicMatrixConjForm V Z :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.conjTranspose_apply, cubicMatrixConjForm_apply,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, cubicSliceConj_def,
      Matrix.conjTranspose_conjTranspose]

theorem star_trace_cubicMatrixConjForm (Y Z : CubicMatrix n) :
    star (cubicMatrixConjForm Y Z).trace = (cubicMatrixConjForm Z Y).trace := by
  rw [← Matrix.trace_conjTranspose, cubicMatrixConjForm_conjTranspose]

/-- Factoring `cubicRightAction` out of the second argument of `cubicMatrixForm`. -/
theorem cubicMatrixForm_rightAction_right (X Y : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) :
    cubicMatrixForm X (cubicRightAction Y A) = cubicMatrixForm X Y * A :=
  Matrix.ext fun _ _ ↦ by
    simp only [cubicMatrixForm_apply, cubicSlice_cubicRightAction, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Factoring `cubicRightAction` out of the first argument of `cubicMatrixForm`. -/
theorem cubicMatrixForm_rightAction_left (X Y : CubicMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) :
    cubicMatrixForm (cubicRightAction X A) Y = A.transpose * cubicMatrixForm X Y :=
  Matrix.ext fun _ _ ↦ by simp [cubicSlice_cubicRightAction, Matrix.sum_mul, Matrix.mul_apply]

/-- Right multiplicative compatibility `β(X, Y ▷ β(Z, V)) = β(X, Y) * β(Z, V)`. -/
theorem cubicMatrixForm_assoc_right (X Y Z V : CubicMatrix n) :
    cubicMatrixForm X (cubicRightAction Y (cubicMatrixForm Z V)) =
      cubicMatrixForm X Y * cubicMatrixForm Z V :=
  cubicMatrixForm_rightAction_right X Y (cubicMatrixForm Z V)

/-- Second-kind left multiplicative compatibility `β(X ▷ β(Z, V), Y) = β(V, Z) * β(X, Y)`. -/
theorem cubicMatrixForm_assoc_left (X Y Z V : CubicMatrix n) :
    cubicMatrixForm (cubicRightAction X (cubicMatrixForm Z V)) Y =
      cubicMatrixForm V Z * cubicMatrixForm X Y := by
  rw [cubicMatrixForm_rightAction_left, cubicMatrixForm_transpose]

theorem cubicMatrixConjForm_rightAction_right (X Y : CubicMatrix n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    cubicMatrixConjForm X (cubicRightAction Y A) = cubicMatrixConjForm X Y * A :=
  Matrix.ext fun _ _ ↦ by
    simp only [cubicMatrixConjForm_apply, cubicSlice_cubicRightAction, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem cubicMatrixConjForm_rightAction_left (X Y : CubicMatrix n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    cubicMatrixConjForm (cubicRightAction X A) Y = A.conjTranspose * cubicMatrixConjForm X Y := by
  have hs : ∀ p : Fin n,
      cubicSliceConj (cubicRightAction X A) p = ∑ m, star (A m p) • cubicSliceConj X m :=
    fun _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.sum_apply, star_sum, mul_comm]
  exact Matrix.ext fun p _ ↦ by simp [hs p, Matrix.sum_mul, Matrix.mul_apply]

theorem cubicMatrixConjForm_assoc_right (X Y Z V : CubicMatrix n) :
    cubicMatrixConjForm X (cubicRightAction Y (cubicMatrixConjForm Z V)) =
      cubicMatrixConjForm X Y * cubicMatrixConjForm Z V :=
  cubicMatrixConjForm_rightAction_right X Y (cubicMatrixConjForm Z V)

theorem cubicMatrixConjForm_assoc_left (X Y Z V : CubicMatrix n) :
    cubicMatrixConjForm (cubicRightAction X (cubicMatrixConjForm Z V)) Y =
      cubicMatrixConjForm V Z * cubicMatrixConjForm X Y := by
  rw [cubicMatrixConjForm_rightAction_left, cubicMatrixConjForm_conjTranspose]

private def swap12 (Y : CubicMatrix n) : CubicMatrix n := fun i j k ↦ Y j i k

private theorem cubicMulAlt_eq_act (X Y Z : CubicMatrix n) :
    cubicMulAlt X Y Z = cubicRightAction X (cubicMatrixForm (swap12 Y) Z) := by
  ext i j k; simp only [cubicMulAlt_apply, cubicRightAction_apply, cubicMatrixForm_apply_sum,
    swap12, Finset.mul_sum, mul_assoc]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem cubicConjMul_eq_act (X Y Z : CubicMatrix n) :
    cubicConjMul X Y Z = cubicRightAction X (cubicMatrixConjForm (swap12 Y) Z) := by
  ext i j k; simp only [cubicConjMul_apply, cubicRightAction_apply, cubicMatrixConjForm_apply_sum,
    swap12, Finset.mul_sum, mul_assoc]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem form_swap12_tr (Z V : CubicMatrix n) :
    (cubicMatrixForm (swap12 Z) V).transpose = cubicMatrixForm (swap12 V) Z :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.transpose_apply, cubicMatrixForm_apply_sum, swap12]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem conjForm_swap12_ct (Z V : CubicMatrix n) :
    (cubicMatrixConjForm (swap12 Z) V).conjTranspose = cubicMatrixConjForm (swap12 V) Z :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.conjTranspose_apply, cubicMatrixConjForm_apply_sum, swap12, star_sum,
      star_mul', star_star]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

section CubicProductHelpers
variable {m : CubicMatrix n → CubicMatrix n → CubicMatrix n → CubicMatrix n}
  {β : CubicMatrix n → CubicMatrix n → Matrix (Fin n) (Fin n) ℂ}

private theorem act_assoc_l (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (h₂ : ∀ v w s t, β (cubicRightAction s (β w v)) t = β v w * β s t) (a b c d e : CubicMatrix n) :
    m (m a b c) d e = m a (m d c b) e := by
  rw [hm (m a b c), hm a b c, cubicRightAction_mul, hm a (m d c b), hm d c b, h₂ b c d e]

private theorem act_assoc_r (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (h₁ : ∀ v w s t, β v (cubicRightAction w (β s t)) = β v w * β s t) (a b c d e : CubicMatrix n) :
    m (m a b c) d e = m a b (m c d e) := by
  rw [hm (m a b c), hm a b c, cubicRightAction_mul, hm a b (m c d e), hm c d e, h₁ b c d e]

private theorem act_add_l (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (u₁ u₂ v w : CubicMatrix n) : m (u₁ + u₂) v w = m u₁ v w + m u₂ v w := by
  ext i j k; simp [hm, add_mul, Finset.sum_add_distrib]

private theorem act_add_m (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (hb : ∀ y₁ y₂ z, β (y₁ + y₂) z = β y₁ z + β y₂ z) (u v₁ v₂ w : CubicMatrix n) :
    m u (v₁ + v₂) w = m u v₁ w + m u v₂ w := by
  ext i j k; simp [hm, hb, mul_add, Finset.sum_add_distrib]

private theorem act_add_r (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (hb : ∀ y z₁ z₂, β y (z₁ + z₂) = β y z₁ + β y z₂) (u v w₁ w₂ : CubicMatrix n) :
    m u v (w₁ + w₂) = m u v w₁ + m u v w₂ := by
  ext i j k; simp [hm, hb, mul_add, Finset.sum_add_distrib]

private theorem act_smul_l (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (c : ℂ) (u v w : CubicMatrix n) : m (c • u) v w = c • m u v w := by
  ext i j k; simp [hm, Finset.mul_sum, mul_assoc]

private theorem act_smul_m (f : ℂ → ℂ) (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (hb : ∀ c y z, β (c • y) z = f c • β y z) (c : ℂ) (u v w : CubicMatrix n) :
    m u (c • v) w = f c • m u v w := by ext i j k; simp [hm, hb, Finset.mul_sum, mul_left_comm]

private theorem act_smul_r (hm : ∀ X Y Z, m X Y Z = cubicRightAction X (β Y Z))
    (hb : ∀ (c : ℂ) y z, β y (c • z) = c • β y z) (c : ℂ) (u v w : CubicMatrix n) :
    m u v (c • w) = c • m u v w := by ext i j k; simp [hm, hb, Finset.mul_sum, mul_left_comm]
end CubicProductHelpers

private theorem cf_add_l (y₁ y₂ z : CubicMatrix n) :
    cubicMatrixForm (y₁ + y₂) z = cubicMatrixForm y₁ z + cubicMatrixForm y₂ z :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.add_mul]
private theorem cf_add_r (y z₁ z₂ : CubicMatrix n) :
    cubicMatrixForm y (z₁ + z₂) = cubicMatrixForm y z₁ + cubicMatrixForm y z₂ :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_add]
private theorem cf_smul_l (c : ℂ) (y z : CubicMatrix n) :
    cubicMatrixForm (c • y) z = c • cubicMatrixForm y z := Matrix.ext fun _ _ ↦ by simp
private theorem cf_smul_r (c : ℂ) (y z : CubicMatrix n) :
    cubicMatrixForm y (c • z) = c • cubicMatrixForm y z := Matrix.ext fun _ _ ↦ by simp
private theorem ccf_add_l (y₁ y₂ z : CubicMatrix n) :
    cubicMatrixConjForm (y₁ + y₂) z = cubicMatrixConjForm y₁ z + cubicMatrixConjForm y₂ z :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.add_mul]
private theorem ccf_add_r (y z₁ z₂ : CubicMatrix n) :
    cubicMatrixConjForm y (z₁ + z₂) = cubicMatrixConjForm y z₁ + cubicMatrixConjForm y z₂ :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_add]
private theorem ccf_smul_l (c : ℂ) (y z : CubicMatrix n) :
    cubicMatrixConjForm (c • y) z = star c • cubicMatrixConjForm y z := Matrix.ext fun _ _ ↦ by simp
private theorem ccf_smul_r (c : ℂ) (y z : CubicMatrix n) :
    cubicMatrixConjForm y (c • z) = c • cubicMatrixConjForm y z := Matrix.ext fun _ _ ↦ by simp

/-- `Ternar` structure on `CubicMatrix n` given by `cubicMul`. -/
@[expose, instance_reducible] def cubicMulTernar (n : ℕ) : Ternar (CubicMatrix n) where
  br := cubicMul

theorem cubicMulTernar_br (X Y Z : CubicMatrix n) :
    @Ternar.br (CubicMatrix n) (cubicMulTernar n) X Y Z = cubicMul X Y Z := by rfl

/-- `ComplexTernaryAlgebra` structure on `CubicMatrix n` for `cubicMul`. -/
@[expose, instance_reducible] def cubicMulComplexTernaryAlgebra (n : ℕ) :
    ComplexTernaryAlgebra (CubicMatrix n) where
  toTernar := cubicMulTernar n
  mul_add_left := by exact act_add_l cubicMul_eq_rightAction
  mul_add_mid := by exact act_add_m cubicMul_eq_rightAction cf_add_l
  mul_add_right := by exact act_add_r cubicMul_eq_rightAction cf_add_r
  mul_smul_left := by exact act_smul_l cubicMul_eq_rightAction
  mul_smul_mid := by exact act_smul_m id cubicMul_eq_rightAction cf_smul_l
  mul_smul_right := by exact act_smul_r cubicMul_eq_rightAction cf_smul_r

/-- Second-kind associative `Semiheap` structure on `CubicMatrix n` for `cubicMul`. -/
@[expose, instance_reducible] def cubicMulSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  toTernar := cubicMulTernar n
  br_assoc_left := by
    exact act_assoc_l cubicMul_eq_rightAction fun v w s t ↦ cubicMatrixForm_assoc_left s t w v
  br_assoc_right := by exact act_assoc_r cubicMul_eq_rightAction cubicMatrixForm_assoc_right

/-- `cubicMulSemiheap n` agrees with `rightModuleSemiheap` on `cubicRightModule n`. -/
theorem cubicMulSemiheap_eq_rightModule (n : ℕ) :
    cubicMulSemiheap n =
      @rightModuleSemiheap (Matrix (Fin n) (Fin n) ℂ) (CubicMatrix n) _ _ (cubicRightModule n)
        cubicMatrixFormHom (fun v w s t ↦ by exact cubicMatrixForm_assoc_right v w s t)
        (fun v w s t ↦ by exact cubicMatrixForm_assoc_left s t w v) :=
  Semiheap.ext fun X Y Z ↦ by exact cubicMul_eq_rightAction X Y Z

/-- `ComplexTernaryAlgebra` structure on `CubicMatrix n` for `cubicMulAlt`. -/
@[instance_reducible] def cubicMulAltComplexTernaryAlgebra (n : ℕ) :
    ComplexTernaryAlgebra (CubicMatrix n) where
  br := cubicMulAlt
  mul_add_left := by exact act_add_l cubicMulAlt_eq_act
  mul_add_mid := by exact act_add_m cubicMulAlt_eq_act fun _ _ z ↦ cf_add_l _ _ z
  mul_add_right := by exact act_add_r cubicMulAlt_eq_act fun _ ↦ cf_add_r _
  mul_smul_left := by exact act_smul_l cubicMulAlt_eq_act
  mul_smul_mid := by exact act_smul_m id cubicMulAlt_eq_act fun c _ z ↦ cf_smul_l c _ z
  mul_smul_right := by exact act_smul_r cubicMulAlt_eq_act fun c _ ↦ cf_smul_r c _

/-- Second-kind associative `Semiheap` structure on `CubicMatrix n` for `cubicMulAlt`. -/
@[instance_reducible] def cubicMulAltSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  br := cubicMulAlt
  br_assoc_left := by
    exact act_assoc_l cubicMulAlt_eq_act fun _ _ s t ↦ by
      change cubicMatrixForm (cubicRightAction (swap12 s) _) t = _
      rw [cubicMatrixForm_rightAction_left, form_swap12_tr]
  br_assoc_right := by
    exact act_assoc_r cubicMulAlt_eq_act fun _ w _ _ ↦ cubicMatrixForm_rightAction_right _ w _

/-- `ConjLinearTernaryAlgebra` structure on `CubicMatrix n` for `cubicConjMul`. -/
@[instance_reducible] def cubicConjMulConjLinearTernaryAlgebra (n : ℕ) :
    ConjLinearTernaryAlgebra (CubicMatrix n) where
  br := cubicConjMul
  mul_add_left := by exact act_add_l cubicConjMul_eq_act
  mul_add_mid := by exact act_add_m cubicConjMul_eq_act fun _ _ z ↦ ccf_add_l _ _ z
  mul_add_right := by exact act_add_r cubicConjMul_eq_act fun _ ↦ ccf_add_r _
  mul_smul_left := by exact act_smul_l cubicConjMul_eq_act
  mul_smul_mid := by exact act_smul_m star cubicConjMul_eq_act fun c _ z ↦ ccf_smul_l c _ z
  mul_smul_right := by exact act_smul_r cubicConjMul_eq_act fun c _ ↦ ccf_smul_r c _

/-- Second-kind associative `Semiheap` structure on `CubicMatrix n` for `cubicConjMul`. -/
@[instance_reducible] def cubicConjMulSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  br := cubicConjMul
  br_assoc_left := by
    exact act_assoc_l cubicConjMul_eq_act fun _ _ s t ↦ by
      change cubicMatrixConjForm (cubicRightAction (swap12 s) _) t = _
      rw [cubicMatrixConjForm_rightAction_left, conjForm_swap12_ct]
  br_assoc_right := by
    exact act_assoc_r cubicConjMul_eq_act fun _ w _ _ ↦
      cubicMatrixConjForm_rightAction_right _ w _

/-- `ConjLinearTernaryAlgebra` structure on `CubicMatrix n` for `cubicConjMulAlt`. -/
@[instance_reducible] def cubicConjMulAltConjLinearTernaryAlgebra (n : ℕ) :
    ConjLinearTernaryAlgebra (CubicMatrix n) where
  br := cubicConjMulAlt
  mul_add_left := by exact act_add_l cubicConjMulAlt_eq_rightAction
  mul_add_mid := by exact act_add_m cubicConjMulAlt_eq_rightAction ccf_add_l
  mul_add_right := by exact act_add_r cubicConjMulAlt_eq_rightAction ccf_add_r
  mul_smul_left := by exact act_smul_l cubicConjMulAlt_eq_rightAction
  mul_smul_mid := by exact act_smul_m star cubicConjMulAlt_eq_rightAction ccf_smul_l
  mul_smul_right := by exact act_smul_r cubicConjMulAlt_eq_rightAction ccf_smul_r

/-- Second-kind associative `Semiheap` structure on `CubicMatrix n` for `cubicConjMulAlt`. -/
@[instance_reducible] def cubicConjMulAltSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  br := cubicConjMulAlt
  br_assoc_left := by
    exact act_assoc_l cubicConjMulAlt_eq_rightAction fun v w s t ↦
      cubicMatrixConjForm_assoc_left s t w v
  br_assoc_right := by
    exact act_assoc_r cubicConjMulAlt_eq_rightAction cubicMatrixConjForm_assoc_right

/-- `ComplexTernaryAlgebra` structure on `CubicMatrix n` for `cubicScalarTraceMul`. -/
@[instance_reducible] def cubicScalarTraceComplexTernaryAlgebra (n : ℕ) :
    ComplexTernaryAlgebra (CubicMatrix n) where
  br := cubicScalarTraceMul
  mul_add_left _ _ _ _ := smul_add _ _ _
  mul_add_mid _ _ _ _ := by simp [cubicScalarTraceMul, cf_add_l, add_smul]
  mul_add_right _ _ _ _ := by simp [cubicScalarTraceMul, cf_add_r, add_smul]
  mul_smul_left c u _ _ := smul_comm _ c u
  mul_smul_mid _ _ _ _ := by simp [cubicScalarTraceMul, cf_smul_l, mul_smul]
  mul_smul_right _ _ _ _ := by simp [cubicScalarTraceMul, cf_smul_r, mul_smul]

/-- Second-kind associative `Semiheap` structure on `CubicMatrix n` for `cubicScalarTraceMul`. -/
@[instance_reducible] def cubicScalarTraceSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  br := cubicScalarTraceMul
  br_assoc_left _ v w _ _ := by
    simp [cubicScalarTraceMul, cf_smul_l, smul_smul, trace_cubicMatrixForm_comm w v, mul_comm]
  br_assoc_right _ _ _ _ _ := by simp [cubicScalarTraceMul, cf_smul_r, smul_smul]

/-- `ConjLinearTernaryAlgebra` structure on `CubicMatrix n` for `cubicScalarConjTraceMul`. -/
@[instance_reducible] def cubicScalarConjTraceConjLinearTernaryAlgebra (n : ℕ) :
    ConjLinearTernaryAlgebra (CubicMatrix n) where
  br := cubicScalarConjTraceMul
  mul_add_left _ _ _ _ := smul_add _ _ _
  mul_add_mid _ _ _ _ := by simp [cubicScalarConjTraceMul, ccf_add_l, add_smul]
  mul_add_right _ _ _ _ := by simp [cubicScalarConjTraceMul, ccf_add_r, add_smul]
  mul_smul_left c u _ _ := smul_comm _ c u
  mul_smul_mid _ _ _ _ := by simp [cubicScalarConjTraceMul, ccf_smul_l, mul_smul]
  mul_smul_right _ _ _ _ := by simp [cubicScalarConjTraceMul, ccf_smul_r, mul_smul]

/-- Second-kind associative `Semiheap` on `CubicMatrix n` for `cubicScalarConjTraceMul`. -/
@[instance_reducible] def cubicScalarConjTraceSemiheap (n : ℕ) : Semiheap (CubicMatrix n) where
  br := cubicScalarConjTraceMul
  br_assoc_left _ v w _ _ := by
    simp [cubicScalarConjTraceMul, ccf_smul_l, smul_smul,
      star_trace_cubicMatrixConjForm w v, mul_comm]
  br_assoc_right _ _ _ _ _ := by simp [cubicScalarConjTraceMul, ccf_smul_r, smul_smul]
end CubicMatrices

end Papers.arxiv_2510_23433
