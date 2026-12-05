module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Heisenberg-Robertson-Schrodinger Uncertainty Principles", arXiv:2502.05154 (v1),
   https://arxiv.org/abs/2502.05154. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2502_05154.HilbertCStarModule

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Unbounded Self-Adjoint Morphisms and Noncommutative Uncertainty Quantities

This module formalizes possibly unbounded self-adjoint morphisms on left Hilbert C*-modules,
operator products, commutators `[A, B] = AB - BA` and anti-commutators `{A, B} = AB + BA` on
`𝒟(AB) ∩ 𝒟(BA)`, and the noncommutative norm-uncertainty `Δ_x(A)` and modular-uncertainty
`d_x(A)` introduced in Section 2 of K. Mahesh Krishna, *Noncommutative
Heisenberg-Robertson-Schrodinger Uncertainty Principles* (`arXiv:2502.05154v1`).

## Main declarations

* `Papers.arxiv_2502_05154.IsModuleSymmetric`,
  `Papers.arxiv_2502_05154.IsModuleSelfAdjoint`: symmetry and self-adjointness for
  partially defined `A`-linear operators `T : E →ₗ.[A] E` on a left Hilbert `A`-module `E`.
* `Papers.arxiv_2502_05154.isModuleSelfAdjoint_complex_iff_isSelfAdjoint`: equivalence with
  Mathlib's `IsSelfAdjoint` on complex Hilbert spaces (`A = ℂ`).
* `Papers.arxiv_2502_05154.rightMulPMap`,
  `Papers.arxiv_2502_05154.isModuleSelfAdjoint_rightMulPMap`: bounded self-adjoint right
  multiplication morphisms `x ↦ x * a` on `E = A`.
* `Papers.arxiv_2502_05154.opMul`, `Papers.arxiv_2502_05154.opComm`,
  `Papers.arxiv_2502_05154.opAntiComm`, `Papers.arxiv_2502_05154.ringComm`,
  `Papers.arxiv_2502_05154.ringAntiComm`: operator composition, commutators, and
  anti-commutators.
* `Papers.arxiv_2502_05154.normUncertainty`, `Papers.arxiv_2502_05154.modularUncertainty`,
  `Papers.arxiv_2502_05154.normUncertainty_eq_norm_modularUncertainty`: noncommutative
  norm-uncertainty `Δ_x(A)` and modular-uncertainty `d_x(A)`.

## Source correspondence

* `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`):
  - Section 2 definitions (lines 151–163): `normUncertainty` (`Δ_x(A)`), `modularUncertainty`
    (`d_x(A)`), `opComm` (`[A, B]`), `opAntiComm` (`{A, B}`), `ringComm` (`[a, b]`),
    `ringAntiComm` (`{a, b}`).
  - Proof identities (lines 222–257): `inner_centeredVec_self`, `inner_centeredVec_cross`,
    `inner_centeredVec_add_swap`, `inner_centeredVec_sub_swap`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace LinearPMap

namespace Papers.arxiv_2502_05154

section SymmetryAndSelfAdjoint

variable (A : Type*) {E : Type*} [Ring A] [AddCommGroup E] [Module A E] [Inner A E]

/-- A partially defined `A`-linear operator `T : E →ₗ.[A] E` is symmetric if
`⟪T x, y⟫_A = ⟪x, T y⟫_A` for all `x, y ∈ 𝒟(T)`. -/
def IsModuleSymmetric (T : E →ₗ.[A] E) : Prop :=
  ∀ x y : T.domain, inner A (T x) (y : E) = inner A (x : E) (T y)

/-- A partially defined `A`-linear operator `T : E →ₗ.[A] E` on a topological left Hilbert
`A`-module `E` is self-adjoint if its domain is dense, it is symmetric, and its adjoint is
contained in `T` (`𝒟(T^*) ⊆ 𝒟(T)` with `T^* y = T y`). -/
structure IsModuleSelfAdjoint [TopologicalSpace E] (T : E →ₗ.[A] E) : Prop where
  /-- The domain `𝒟(T)` is dense in `E`. -/
  dense_domain : Dense (T.domain : Set E)
  /-- `T` is symmetric: `⟪T x, y⟫_A = ⟪x, T y⟫_A` on `𝒟(T)`. -/
  symm : IsModuleSymmetric A T
  /-- Maximality (`T^* ≤ T`): any adjoint pair `(y, z)` lies in the graph of `T`. -/
  adjoint_le : ∀ (y z : E),
    (∀ x : T.domain, inner A (T x) y = inner A (x : E) z) →
      ∃ hy : y ∈ T.domain, T ⟨y, hy⟩ = z

end SymmetryAndSelfAdjoint

section ComplexSelfAdjointEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Over `A = ℂ` on a complex Hilbert space `H`, `IsModuleSelfAdjoint ℂ T` (with respect to the
canonical left Hilbert `ℂ`-module structure `LeftCStarModule.ofInnerProductSpace`) coincides with
Mathlib's `IsSelfAdjoint T`. -/
theorem isModuleSelfAdjoint_complex_iff_isSelfAdjoint (T : H →ₗ.[ℂ] H) :
    @IsModuleSelfAdjoint ℂ H _ _ _ LeftCStarModule.ofInnerProductSpace.toInner _ T ↔
      IsSelfAdjoint T := by
  let : LeftCStarModule ℂ H := LeftCStarModule.ofInnerProductSpace
  constructor
  · intro hT
    have hformal : T.IsFormalAdjoint T := fun x y ↦ by
      rw [← inner_conj_symm (T x) (y : H), ← inner_conj_symm (x : H) (T y)]
      exact congrArg (starRingEnd ℂ) (hT.symm x y)
    refine le_antisymm ?_ (hformal.le_adjoint hT.dense_domain)
    refine ⟨fun y hy ↦ ?_, fun y y' hyy' ↦ ?_⟩
    · have hadj := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain ⟨y, hy⟩
      obtain ⟨hyT, _⟩ := hT.adjoint_le y (T† ⟨y, hy⟩) fun x ↦ (hadj x).symm
      exact hyT
    · have hadj := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain y
      obtain ⟨hyT, hval⟩ := hT.adjoint_le (y : H) (T† y) fun x ↦ (hadj x).symm
      have hy_eq : (⟨(y : H), hyT⟩ : T.domain) = y' := Subtype.ext hyy'
      change T† y = T y'
      rw [← hy_eq, hval]
  · intro hT
    refine ⟨hT.dense_domain, fun x y ↦ ?_, fun y z hyz ↦ ?_⟩
    · have hy_adj : (y : H) ∈ T†.domain := by
        rw [LinearPMap.isSelfAdjoint_def.mp hT]
        exact y.2
      have hadj := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain ⟨(y : H), hy_adj⟩ x
      have hTy : T† ⟨(y : H), hy_adj⟩ = T y := by
        have hT_eq : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
        revert hadj hy_adj
        rw [hT_eq]
        intro _ _
        rfl
      rw [hTy] at hadj
      exact hadj.symm
    · have hy_dom : y ∈ T†.domain :=
        LinearPMap.mem_adjoint_domain_of_exists y ⟨z, fun x ↦ (hyz x).symm⟩
      have hy_dom' : y ∈ T.domain := by rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hy_dom
      refine ⟨hy_dom', ?_⟩
      have heq := LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, hy_dom⟩ fun x ↦ (hyz x).symm
      have hT_eq : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
      revert hy_dom heq
      rw [hT_eq]
      intro _ heq
      exact heq

end ComplexSelfAdjointEquiv

section RightMulMorphisms

/-- Right multiplication `x ↦ x * a` as an everywhere-defined left `A`-linear operator
`A →ₗ.[A] A`. -/
def rightMulPMap {A : Type*} [Ring A] (a : A) : A →ₗ.[A] A where
  domain := ⊤
  toFun :=
    { toFun := fun x ↦ (x : A) * a
      map_add' := fun _ _ ↦ add_mul _ _ a
      map_smul' := fun b x ↦ mul_assoc b (x : A) a }

@[simp]
lemma rightMulPMap_domain {A : Type*} [Ring A] (a : A) : (rightMulPMap a).domain = ⊤ := rfl

@[simp]
lemma rightMulPMap_apply {A : Type*} [Ring A] (a : A) (x : (rightMulPMap a).domain) :
    rightMulPMap a x = (x : A) * a := rfl

/-- On a unital C*-algebra `A` viewed as a left Hilbert `A`-module over itself, right
multiplication by any self-adjoint element `a : A` is a self-adjoint module morphism. -/
theorem isModuleSelfAdjoint_rightMulPMap {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) :
    IsModuleSelfAdjoint A (rightMulPMap a) where
  dense_domain := by simp [dense_iff_closure_eq]
  symm x y := by
    simp only [rightMulPMap_apply, LeftCStarModule.inner_self_algebra_apply, star_mul, ha.star_eq,
      mul_assoc]
  adjoint_le y z hyz := by
    refine ⟨Submodule.mem_top, ?_⟩
    have h1 := hyz ⟨1, Submodule.mem_top⟩
    simp only [rightMulPMap_apply, LeftCStarModule.inner_self_algebra_apply, one_mul] at h1
    have h2 := congrArg star h1
    simp only [star_mul, star_star, ha.star_eq] at h2
    exact h2

end RightMulMorphisms

section OperatorAlgebra

/-- Commutator `[a, b] := a * b - b * a` in a ring `A`. -/
def ringComm {A : Type*} [Ring A] (a b : A) : A := a * b - b * a

/-- Anti-commutator `{a, b} := a * b + b * a` in a ring `A`. -/
def ringAntiComm {A : Type*} [Ring A] (a b : A) : A := a * b + b * a

lemma ringComm_def {A : Type*} [Ring A] (a b : A) : ringComm a b = a * b - b * a := rfl
lemma ringAntiComm_def {A : Type*} [Ring A] (a b : A) : ringAntiComm a b = a * b + b * a := rfl

@[simp]
lemma ringComm_of_commute {A : Type*} [Ring A] {a b : A} (h : Commute a b) :
    ringComm a b = 0 :=
  sub_eq_zero.mpr h.eq

@[simp]
lemma ringAntiComm_of_commute {A : Type*} [Ring A] {a b : A} (h : Commute a b) :
    ringAntiComm a b = 2 * (a * b) := by
  rw [ringAntiComm, ← h.eq, two_mul]

/-- Membership predicate `x ∈ 𝒟(TS)` (`x ∈ 𝒟(S)` and `S x ∈ 𝒟(T)`). -/
structure OpMulMem {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) (x : E) : Prop where
  /-- `x` lies in the domain of `S`. -/
  mem_right : x ∈ S.domain
  /-- `S x` lies in the domain of `T`. -/
  mem_left : S ⟨x, mem_right⟩ ∈ T.domain

/-- The domain `𝒟(TS) = {x ∈ 𝒟(S) | S x ∈ 𝒟(T)}` of the operator product `T S`. -/
def opMulDomain {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) : Submodule A E where
  carrier := {x : E | OpMulMem T S x}
  zero_mem' := by
    refine ⟨S.domain.zero_mem, ?_⟩
    have h0 : S ⟨0, S.domain.zero_mem⟩ = 0 := S.map_zero
    rw [h0]
    exact T.domain.zero_mem
  add_mem' := by
    rintro x y ⟨hxS, hxT⟩ ⟨hyS, hyT⟩
    refine ⟨S.domain.add_mem hxS hyS, ?_⟩
    have hS : S ⟨x + y, S.domain.add_mem hxS hyS⟩ = S ⟨x, hxS⟩ + S ⟨y, hyS⟩ :=
      S.map_add ⟨x, hxS⟩ ⟨y, hyS⟩
    rw [hS]
    exact T.domain.add_mem hxT hyT
  smul_mem' := by
    rintro a x ⟨hxS, hxT⟩
    refine ⟨S.domain.smul_mem a hxS, ?_⟩
    have hS : S ⟨a • x, S.domain.smul_mem a hxS⟩ = a • S ⟨x, hxS⟩ :=
      S.toFun.map_smul a ⟨x, hxS⟩
    rw [hS]
    exact T.domain.smul_mem a hxT

/-- Extract `OpMulMem T S x` from `x ∈ opMulDomain T S`. -/
theorem OpMulMem.ofMem {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    {T S : E →ₗ.[A] E} {x : E} (hx : x ∈ opMulDomain T S) : OpMulMem T S x := hx

/-- Product `T S` of two partially defined `A`-linear operators on domain `𝒟(TS)`. -/
def opMul {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) : E →ₗ.[A] E where
  domain := opMulDomain T S
  toFun :=
    { toFun := fun x ↦ T ⟨S ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩, (OpMulMem.ofMem x.2).mem_left⟩
      map_add' := fun x y ↦ by
        have hS :
            (⟨S ⟨(x + y : opMulDomain T S).1, (OpMulMem.ofMem (x + y).2).mem_right⟩,
              (OpMulMem.ofMem (x + y).2).mem_left⟩ : T.domain) =
            ⟨S ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩, (OpMulMem.ofMem x.2).mem_left⟩ +
              ⟨S ⟨y.1, (OpMulMem.ofMem y.2).mem_right⟩, (OpMulMem.ofMem y.2).mem_left⟩ := by
          ext
          exact S.map_add ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩
            ⟨y.1, (OpMulMem.ofMem y.2).mem_right⟩
        rw [hS]
        exact T.map_add _ _
      map_smul' := fun a x ↦ by
        have hS :
            (⟨S ⟨(a • x : opMulDomain T S).1, (OpMulMem.ofMem (a • x).2).mem_right⟩,
              (OpMulMem.ofMem (a • x).2).mem_left⟩ : T.domain) =
            a • ⟨S ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩,
              (OpMulMem.ofMem x.2).mem_left⟩ := by
          ext
          exact S.toFun.map_smul a ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩
        rw [hS, RingHom.id_apply]
        exact T.toFun.map_smul a _ }

@[simp]
lemma opMul_apply {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) (x : (opMul T S).domain) :
    opMul T S x =
      T ⟨S ⟨x.1, (OpMulMem.ofMem x.2).mem_right⟩, (OpMulMem.ofMem x.2).mem_left⟩ := rfl

/-- Operator commutator `[T, S] := T S - S T` defined on `𝒟(TS) ∩ 𝒟(ST)`. -/
def opComm {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) : E →ₗ.[A] E :=
  opMul T S - opMul S T

/-- Operator anti-commutator `{T, S} := T S + S T` defined on `𝒟(TS) ∩ 𝒟(ST)`. -/
def opAntiComm {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) : E →ₗ.[A] E :=
  opMul T S + opMul S T

lemma opComm_domain {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) :
    (opComm T S).domain = (opMul T S).domain ⊓ (opMul S T).domain := rfl

lemma opAntiComm_domain {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) :
    (opAntiComm T S).domain = (opMul T S).domain ⊓ (opMul S T).domain := rfl

lemma opComm_apply {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) (x : (opComm T S).domain) :
    opComm T S x =
      T ⟨S ⟨x.1, (OpMulMem.ofMem x.2.1).mem_right⟩, (OpMulMem.ofMem x.2.1).mem_left⟩ -
        S ⟨T ⟨x.1, (OpMulMem.ofMem x.2.2).mem_right⟩, (OpMulMem.ofMem x.2.2).mem_left⟩ := rfl

lemma opAntiComm_apply {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (T S : E →ₗ.[A] E) (x : (opAntiComm T S).domain) :
    opAntiComm T S x =
      T ⟨S ⟨x.1, (OpMulMem.ofMem x.2.1).mem_right⟩, (OpMulMem.ofMem x.2.1).mem_left⟩ +
        S ⟨T ⟨x.1, (OpMulMem.ofMem x.2.2).mem_right⟩, (OpMulMem.ofMem x.2.2).mem_left⟩ := rfl

end OperatorAlgebra

section UncertaintyDefinitions

variable (A : Type*) {E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [Module A E] [Norm E] [LeftCStarModule A E]

local notation "⟪" x ", " y "⟫" => inner A x y

/-- Centered fluctuation vector `T x - ⟪T x, x⟫_A • x` for `x ∈ 𝒟(T)`. -/
def centeredVec (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) : E :=
  T ⟨x, hx⟩ - ⟪T ⟨x, hx⟩, x⟫ • x

/-- Noncommutative norm-uncertainty `Δ_x(T) := ‖T x - ⟪T x, x⟫_A • x‖` (Section 2, line 153). -/
noncomputable def normUncertainty (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) : ℝ :=
  ‖centeredVec A T x hx‖

/-- Noncommutative modular-uncertainty `d_x(T) := √(⟪T x, T x⟫_A - ⟪T x, x⟫_A ^ 2)`
(Section 2, line 157). -/
noncomputable def modularUncertainty (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) : A :=
  CFC.sqrt (⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2)

omit [StarOrderedRing A] in
lemma centeredVec_def (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) :
    centeredVec A T x hx = T ⟨x, hx⟩ - ⟪T ⟨x, hx⟩, x⟫ • x := rfl

omit [StarOrderedRing A] in
lemma normUncertainty_def (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) :
    normUncertainty A T x hx = ‖centeredVec A T x hx‖ := rfl

lemma modularUncertainty_def (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) :
    modularUncertainty A T x hx =
      CFC.sqrt (⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2) := rfl

omit [StarOrderedRing A] in
/-- For a symmetric morphism `T` and `x ∈ 𝒟(T)`, `⟪T x, x⟫_A` is self-adjoint. -/
lemma isSelfAdjoint_inner_apply_self {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) :
    IsSelfAdjoint ⟪T ⟨x, hx⟩, x⟫ := by
  rw [IsSelfAdjoint, LeftCStarModule.star_inner]
  exact (hT ⟨x, hx⟩ ⟨x, hx⟩).symm

omit [StarOrderedRing A] in
/-- For a symmetric morphism `T` and unit vector `x ∈ 𝒟(T)` (`⟪x, x⟫_A = 1`), the diagonal
inner product of `T x - ⟪T x, x⟫_A • x` equals `⟪T x, T x⟫_A - ⟪T x, x⟫_A ^ 2`. -/
theorem inner_centeredVec_self {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x hx, centeredVec A T x hx⟫ =
      ⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2 := by
  have ha : star ⟪T ⟨x, hx⟩, x⟫ = ⟪T ⟨x, hx⟩, x⟫ :=
    (isSelfAdjoint_inner_apply_self A hT hx).star_eq
  have hxT : ⟪x, T ⟨x, hx⟩⟫ = ⟪T ⟨x, hx⟩, x⟫ := by
    rw [← LeftCStarModule.star_inner (T ⟨x, hx⟩) x, ha]
  simp only [centeredVec, LeftCStarModule.inner_sub_left, LeftCStarModule.inner_sub_right,
    LeftCStarModule.inner_op_smul_left, LeftCStarModule.inner_op_smul_right,
    ha, hxT, hx1, mul_one, sub_self, zero_mul, sq]
  abel

omit [StarOrderedRing A] in
/-- Positivity `0 ≤ ⟪T x, T x⟫_A - ⟪T x, x⟫_A ^ 2` for symmetric `T` and `⟪x, x⟫_A = 1`. -/
theorem inner_apply_sub_sq_nonneg {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) (hx1 : ⟪x, x⟫ = 1) :
    0 ≤ ⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2 := by
  rw [← inner_centeredVec_self A hT hx hx1]
  exact LeftCStarModule.inner_self_nonneg

/-- Nonnegativity `0 ≤ d_x(T)` of the modular uncertainty. -/
lemma modularUncertainty_nonneg (T : E →ₗ.[A] E) (x : E) (hx : x ∈ T.domain) :
    0 ≤ modularUncertainty A T x hx := by
  rw [modularUncertainty_def]
  exact CFC.sqrt_nonneg _

/-- Squared modular uncertainty `d_x(T) ^ 2 = ⟪T x, T x⟫_A - ⟪T x, x⟫_A ^ 2`. -/
theorem modularUncertainty_sq {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) (hx1 : ⟪x, x⟫ = 1) :
    modularUncertainty A T x hx ^ 2 = ⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2 := by
  rw [modularUncertainty_def]
  exact CFC.sq_sqrt _ (inner_apply_sub_sq_nonneg A hT hx hx1)

/-- Equality `Δ_x(T) = ‖d_x(T)‖` between norm-uncertainty and the norm of modular-uncertainty
(Section 2, line 161). -/
theorem normUncertainty_eq_norm_modularUncertainty {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) (hx1 : ⟪x, x⟫ = 1) :
    normUncertainty A T x hx = ‖modularUncertainty A T x hx‖ := by
  have hsa : star (modularUncertainty A T x hx) = modularUncertainty A T x hx :=
    (IsSelfAdjoint.of_nonneg (modularUncertainty_nonneg A T x hx)).star_eq
  rw [normUncertainty_def, LeftCStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    inner_centeredVec_self A hT hx hx1, ← modularUncertainty_sq A hT hx hx1, sq]
  conv_lhs => rhs; rhs; lhs; rw [← hsa]
  rw [CStarRing.norm_star_mul_self, ← sq, Real.sqrt_sq (_root_.norm_nonneg _)]

omit [StarOrderedRing A] in
/-- Squared norm-uncertainty `Δ_x(T) ^ 2 = ‖⟪T x, T x⟫_A - ⟪T x, x⟫_A ^ 2‖` (line 153). -/
theorem normUncertainty_sq_eq {T : E →ₗ.[A] E} (hT : IsModuleSymmetric A T)
    {x : E} (hx : x ∈ T.domain) (hx1 : ⟪x, x⟫ = 1) :
    normUncertainty A T x hx ^ 2 = ‖⟪T ⟨x, hx⟩, T ⟨x, hx⟩⟫ - ⟪T ⟨x, hx⟩, x⟫ ^ 2‖ := by
  rw [normUncertainty_def, LeftCStarModule.norm_sq_eq A, inner_centeredVec_self A hT hx hx1]

omit [StarOrderedRing A] in
/-- Cross inner product of centered fluctuation vectors (proof of Theorem 2.1(i), line 223):
`⟪T x - ⟪T x, x⟫_A • x, S x - ⟪S x, x⟫_A • x⟫_A = ⟪T x, S x⟫_A - ⟪T x, x⟫_A * ⟪S x, x⟫_A`. -/
theorem inner_centeredVec_cross {T S : E →ₗ.[A] E} (hS : IsModuleSymmetric A S)
    {x : E} (hxT : x ∈ T.domain) (hxS : x ∈ S.domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x hxT, centeredVec A S x hxS⟫ =
      ⟪T ⟨x, hxT⟩, S ⟨x, hxS⟩⟫ - ⟪T ⟨x, hxT⟩, x⟫ * ⟪S ⟨x, hxS⟩, x⟫ := by
  have hb : star ⟪S ⟨x, hxS⟩, x⟫ = ⟪S ⟨x, hxS⟩, x⟫ :=
    (isSelfAdjoint_inner_apply_self A hS hxS).star_eq
  have hxS' : ⟪x, S ⟨x, hxS⟩⟫ = ⟪S ⟨x, hxS⟩, x⟫ := by
    rw [← LeftCStarModule.star_inner (S ⟨x, hxS⟩) x, hb]
  simp only [centeredVec, LeftCStarModule.inner_sub_left, LeftCStarModule.inner_sub_right,
    LeftCStarModule.inner_op_smul_left, LeftCStarModule.inner_op_smul_right,
    hb, hxS', hx1, mul_one, sub_self, zero_mul]
  abel

omit [StarOrderedRing A] in
/-- Sum of swapped centered cross inner products (proof of Theorem 2.1(vi), line 250):
`⟪z, w⟫_A + ⟪w, z⟫_A = ⟪{T, S} x, x⟫_A - {⟪T x, x⟫_A, ⟪S x, x⟫_A}`. -/
theorem inner_centeredVec_add_swap {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opAntiComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ +
      ⟪centeredVec A S x (OpMulMem.ofMem hx.1).mem_right,
        centeredVec A T x (OpMulMem.ofMem hx.2).mem_right⟫ =
      ⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
        ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ := by
  have hTS : ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ =
      ⟪S ⟨T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, (OpMulMem.ofMem hx.2).mem_left⟩, x⟫ :=
    (hS ⟨T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, (OpMulMem.ofMem hx.2).mem_left⟩
      ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩).symm
  have hST : ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ =
      ⟪T ⟨S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, (OpMulMem.ofMem hx.1).mem_left⟩, x⟫ :=
    (hT ⟨S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, (OpMulMem.ofMem hx.1).mem_left⟩
      ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩).symm
  rw [inner_centeredVec_cross A hS _ _ hx1, inner_centeredVec_cross A hT _ _ hx1,
    hTS, hST, opAntiComm_apply, LeftCStarModule.inner_add_left', ringAntiComm_def]
  abel

omit [StarOrderedRing A] in
/-- Difference of swapped centered cross inner products (proof of Theorem 2.1(vi), line 256):
`⟪z, w⟫_A - ⟪w, z⟫_A = -(⟪[T, S] x, x⟫_A + [⟪T x, x⟫_A, ⟪S x, x⟫_A])`. -/
theorem inner_centeredVec_sub_swap {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ -
      ⟪centeredVec A S x (OpMulMem.ofMem hx.1).mem_right,
        centeredVec A T x (OpMulMem.ofMem hx.2).mem_right⟫ =
      -(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) := by
  have hTS : ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ =
      ⟪S ⟨T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, (OpMulMem.ofMem hx.2).mem_left⟩, x⟫ :=
    (hS ⟨T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, (OpMulMem.ofMem hx.2).mem_left⟩
      ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩).symm
  have hST : ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ =
      ⟪T ⟨S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, (OpMulMem.ofMem hx.1).mem_left⟩, x⟫ :=
    (hT ⟨S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, (OpMulMem.ofMem hx.1).mem_left⟩
      ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩).symm
  rw [inner_centeredVec_cross A hS _ _ hx1, inner_centeredVec_cross A hT _ _ hx1,
    hTS, hST, opComm_apply, LeftCStarModule.inner_sub_left, ringComm_def]
  abel

end UncertaintyDefinitions

end Papers.arxiv_2502_05154
