module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2512_04707.RegularComposition
public import Papers.arxiv_2512_04707.HilbertBimodule

/-!
# Adjoint Operators via Regular Composition

This module formalizes Section 4 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap`: the normed space
  `\mathscr{B}_{\mathcal{RO}}(H_1, H_2)` of bounded right `𝕆`-para-linear operators between normed
  octonionic modules, together with `ContinuousRightParaLinearMap.id` and `leftMulCLM`.
- `Papers.«arxiv-2512.04707».tripleAssoc`, `tripleAssoc_eq_sum`: the triple associator
  `[y, T, x] := [⟨y, ·⟩, T, x]_⊚` and its imaginary-basis expansion
  `∑_{i=1}^7 ⟨y, B_{e_i}(T, x)⟩_ℝ • e_i`.
- `Papers.«arxiv-2512.04707».paraAdjoint`, `octInner_paraAdjoint_left`,
  `octInner_paraAdjoint_right`, `paraAdjoint_eq_adjoint`: the adjoint operator `T^*` constructed
  via regular composition and the Riesz representation theorem for right para-linear functionals,
  its octonionic inner-product characterization, and identification with the real Hilbert-space
  adjoint.
- `Papers.«arxiv-2512.04707».tripleAssoc_vanishing`: vanishing of `[y, T, x]` when `T` is right
  `𝕆`-linear, `x ∈ \mathrm{Re}\,H_1`, or `y ∈ \mathrm{Re}\,H_2`.
- `Papers.«arxiv-2512.04707».tripleAssoc_symm`, `real_inner_secondRightAssoc_paraAdjoint`:
  associator symmetry relations `[y, T, x] = [x, T^*, y]` and
  `⟨y, B_p(T, x)⟩_ℝ = ⟨x, B_p(T^*, y)⟩_ℝ` for arbitrary `T ∈ \mathscr{B}_ℝ(H_1, H_2)`.
- `Papers.«arxiv-2512.04707».isRightParaLinear_paraAdjoint`,
  `ContinuousRightParaLinearMap.adjoint`, `paraAdjoint_octSMulLeftCLM`: right para-linearity of
  `T^*`, bundled linear isometric involution on `ContinuousRightParaLinearMap`, and
  `(L_p)^* = L_{\overline{p}}`.

## Source correspondence

- Section 4 (`251103Oselfadjoint.tex:682-792`, `\label{sec:adjoint_operators}`):
  - Bundled carrier `\mathscr{B}_{\mathcal{RO}}(H_1, H_2)` (`:685,730,784`):
    `ContinuousRightParaLinearMap`.
  - Definition 4.1 (`:692-710`, `\label{def:adjoint_operator}`, `\label{eq:adjoint_def}`,
    `\label{eq:[yTx]}`): `continuous_regComp_octInner_bundled`, `paraAdjoint`, `tripleAssoc`,
    `tripleAssoc_eq_sum`, `octInner_paraAdjoint_left`, `octInner_paraAdjoint_right`.
  - Remark 4.2 (`:712-724`, `\label{rem:T*=T*R}`): `real_inner_paraAdjoint_right`,
    `paraAdjoint_eq_adjoint`, `paraAdjoint_add`, `paraAdjoint_smul`, `paraAdjoint_paraAdjoint`,
    `norm_paraAdjoint`.
  - Lemma 4.3 (`:728-736`, `\label{lem:vanishing_associator}`):
    `tripleAssoc_eq_zero_of_isRightOctLinear`, `tripleAssoc_eq_zero_of_mem_reSubmodule_right`,
    `tripleAssoc_eq_zero_of_mem_reSubmodule_left`, `tripleAssoc_vanishing`,
    `octInner_paraAdjoint_of_vanishing`.
  - Lemma 4.4 (`:742-774`, `\label{lem:associator_symmetry}`, `\label{eq:dual[x,y,T]=[y,x,T*]}`,
    `\label{eq:dual re<x,Ap(yT*)>=re<Ap(xT),y>}`): `tripleAssoc_symm`,
    `real_inner_secondRightAssoc_paraAdjoint`.
  - Theorem 4.5 (`:782-791`, `\label{thm:T* is paralinear}`): `isRightParaLinear_paraAdjoint`,
    `ContinuousRightParaLinearMap.adjoint`, `paraAdjoint_octSMulLeftCLM`.
- See `README.md#formalization-notes` for details on the Eq. (4.1) sign (`Erratum #6`).
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

/-! ### Bounded Right Para-Linear Operator Carrier `ContinuousRightParaLinearMap` -/

/-- Bundled bounded right `𝕆`-para-linear operator between a normed right `𝕆`-module `H₁` and a
normed `𝕆`-bimodule `H₂`. -/
structure ContinuousRightParaLinearMap (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [OctBimodule H₂]
    extends H₁ →L[ℝ] H₂ where
  /-- Vanishing of the real part of the second right associator. -/
  paraLinear' : IsRightParaLinear toContinuousLinearMap.toLinearMap

namespace ContinuousRightParaLinearMap

section BasicAPI

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [RightOctModule H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [OctBimodule H₂]

/-- Function-coercion instance for `ContinuousRightParaLinearMap`. -/
instance instFunLike : FunLike (ContinuousRightParaLinearMap H₁ H₂) H₁ H₂ where
  coe T := T.toContinuousLinearMap
  coe_injective S T h := by
    cases S
    cases T
    congr
    exact DFunLike.coe_injective h

/-- Continuous `ℝ`-linear map class instance for `ContinuousRightParaLinearMap`. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (ContinuousRightParaLinearMap H₁ H₂) ℝ H₁ H₂ where
  map_add T := T.toContinuousLinearMap.map_add
  map_smulₛₗ T := T.toContinuousLinearMap.map_smul
  map_continuous T := T.toContinuousLinearMap.continuous

/-- Underlying algebraic `RightParaLinearMap` of a bounded right para-linear operator. -/
def toRightParaLinearMap (T : ContinuousRightParaLinearMap H₁ H₂) :
    RightParaLinearMap H₁ H₂ where
  toLinearMap := T.toContinuousLinearMap.toLinearMap
  paraLinear' := T.paraLinear'

@[simp] theorem toContinuousLinearMap_eq_coe (T : ContinuousRightParaLinearMap H₁ H₂) :
    (T.toContinuousLinearMap : H₁ → H₂) = T := by rfl

@[simp] theorem coe_toContinuousLinearMap_apply (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    T.toContinuousLinearMap x = T x := by rfl

@[simp] theorem toRightParaLinearMap_eq_coe (T : ContinuousRightParaLinearMap H₁ H₂) :
    (T.toRightParaLinearMap : H₁ → H₂) = T := by rfl

@[simp] theorem coe_toRightParaLinearMap_apply (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    T.toRightParaLinearMap x = T x := by rfl

@[simp] theorem toLinearMap_toRightParaLinearMap (T : ContinuousRightParaLinearMap H₁ H₂) :
    T.toRightParaLinearMap.toLinearMap = T.toContinuousLinearMap.toLinearMap := by rfl

@[simp] theorem coe_mk (f : H₁ →L[ℝ] H₂) (hf : IsRightParaLinear f.toLinearMap) :
    ((⟨f, hf⟩ : ContinuousRightParaLinearMap H₁ H₂) : H₁ → H₂) = f := by rfl

/-- Pointwise extensionality for bounded right para-linear operators. -/
@[ext]
theorem ext {S T : ContinuousRightParaLinearMap H₁ H₂} (h : ∀ x, S x = T x) : S = T :=
  DFunLike.ext S T h

/-- The forgetful map to `H₁ →L[ℝ] H₂` is injective. -/
theorem toContinuousLinearMap_injective :
    Function.Injective
      (toContinuousLinearMap : ContinuousRightParaLinearMap H₁ H₂ → (H₁ →L[ℝ] H₂)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- The forgetful map to `RightParaLinearMap H₁ H₂` is injective. -/
theorem toRightParaLinearMap_injective :
    Function.Injective
      (toRightParaLinearMap : ContinuousRightParaLinearMap H₁ H₂ → RightParaLinearMap H₁ H₂) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Underlying right para-linearity predicate of `T : ContinuousRightParaLinearMap H₁ H₂`. -/
theorem paraLinear (T : ContinuousRightParaLinearMap H₁ H₂) :
    IsRightParaLinear T.toContinuousLinearMap.toLinearMap :=
  T.paraLinear'

@[simp]
theorem reProj_secondRightAssoc (T : ContinuousRightParaLinearMap H₁ H₂)
    (p : DivisionOctonionReal) (x : H₁) :
    reProj (secondRightAssoc p T.toContinuousLinearMap.toLinearMap x) = 0 :=
  isRightParaLinear_iff.mp T.paraLinear p x

/-- Zero bounded right para-linear operator. -/
instance instZero : Zero (ContinuousRightParaLinearMap H₁ H₂) where
  zero := ⟨0, isRightParaLinear_iff.mpr fun _ _ ↦ by simp⟩

/-- Addition of bounded right para-linear operators. -/
instance instAdd : Add (ContinuousRightParaLinearMap H₁ H₂) where
  add S T := ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p
        (S.toContinuousLinearMap.toLinearMap + T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [secondRightAssoc_add_map, map_add, S.reProj_secondRightAssoc,
        T.reProj_secondRightAssoc, add_zero]⟩

/-- Negation of a bounded right para-linear operator. -/
instance instNeg : Neg (ContinuousRightParaLinearMap H₁ H₂) where
  neg T := ⟨-T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p (-T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [secondRightAssoc_neg_map, map_neg, T.reProj_secondRightAssoc, neg_zero]⟩

/-- Subtraction of bounded right para-linear operators. -/
instance instSub : Sub (ContinuousRightParaLinearMap H₁ H₂) where
  sub S T := ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p
        (S.toContinuousLinearMap.toLinearMap - T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [secondRightAssoc_sub_map, map_sub, S.reProj_secondRightAssoc,
        T.reProj_secondRightAssoc, sub_zero]⟩

/-- Real scalar multiplication on bounded right para-linear operators. -/
instance instSMulReal : SMul ℝ (ContinuousRightParaLinearMap H₁ H₂) where
  smul r T := ⟨r • T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p (r • T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [secondRightAssoc_smul_map, map_smul, T.reProj_secondRightAssoc, smul_zero]⟩

/-- Natural-number scalar multiplication on bounded right para-linear operators. -/
instance instSMulNat : SMul ℕ (ContinuousRightParaLinearMap H₁ H₂) where
  smul n T := ⟨n • T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p (n • T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [← Nat.cast_smul_eq_nsmul ℝ, secondRightAssoc_smul_map, map_smul,
        T.reProj_secondRightAssoc, smul_zero]⟩

/-- Integer scalar multiplication on bounded right para-linear operators. -/
instance instSMulInt : SMul ℤ (ContinuousRightParaLinearMap H₁ H₂) where
  smul n T := ⟨n • T.toContinuousLinearMap,
    isRightParaLinear_iff.mpr fun p x ↦ by
      change reProj (secondRightAssoc p (n • T.toContinuousLinearMap.toLinearMap) x) = 0
      rw [← Int.cast_smul_eq_zsmul ℝ, secondRightAssoc_smul_map, map_smul,
        T.reProj_secondRightAssoc, smul_zero]⟩

@[simp] theorem zero_apply (x : H₁) : (0 : ContinuousRightParaLinearMap H₁ H₂) x = 0 := by rfl
@[simp] theorem add_apply (S T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    (S + T) x = S x + T x := by rfl
@[simp] theorem neg_apply (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    (-T) x = -T x := by rfl
@[simp] theorem sub_apply (S T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    (S - T) x = S x - T x := by rfl
@[simp] theorem smul_apply (r : ℝ) (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    (r • T) x = r • T x := by rfl

@[simp] theorem toContinuousLinearMap_zero :
    (0 : ContinuousRightParaLinearMap H₁ H₂).toContinuousLinearMap = 0 := by rfl
@[simp] theorem toContinuousLinearMap_add (S T : ContinuousRightParaLinearMap H₁ H₂) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := by rfl
@[simp] theorem toContinuousLinearMap_neg (T : ContinuousRightParaLinearMap H₁ H₂) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := by rfl
@[simp] theorem toContinuousLinearMap_sub (S T : ContinuousRightParaLinearMap H₁ H₂) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := by rfl
@[simp] theorem toContinuousLinearMap_smul (r : ℝ) (T : ContinuousRightParaLinearMap H₁ H₂) :
    (r • T).toContinuousLinearMap = r • T.toContinuousLinearMap := by rfl

@[simp] theorem toRightParaLinearMap_zero :
    (0 : ContinuousRightParaLinearMap H₁ H₂).toRightParaLinearMap = 0 := by ext x; simp
@[simp] theorem toRightParaLinearMap_add (S T : ContinuousRightParaLinearMap H₁ H₂) :
    (S + T).toRightParaLinearMap = S.toRightParaLinearMap + T.toRightParaLinearMap := by
  ext x; simp
@[simp] theorem toRightParaLinearMap_neg (T : ContinuousRightParaLinearMap H₁ H₂) :
    (-T).toRightParaLinearMap = -T.toRightParaLinearMap := by ext x; simp
@[simp] theorem toRightParaLinearMap_sub (S T : ContinuousRightParaLinearMap H₁ H₂) :
    (S - T).toRightParaLinearMap = S.toRightParaLinearMap - T.toRightParaLinearMap := by
  ext x; simp
@[simp] theorem toRightParaLinearMap_smul (r : ℝ) (T : ContinuousRightParaLinearMap H₁ H₂) :
    (r • T).toRightParaLinearMap = r • T.toRightParaLinearMap := by ext x; simp

/-- Additive commutative group structure on `ContinuousRightParaLinearMap H₁ H₂`. -/
instance instAddCommGroup : AddCommGroup (ContinuousRightParaLinearMap H₁ H₂) :=
  toContinuousLinearMap_injective.addCommGroup _
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Real vector space structure on `ContinuousRightParaLinearMap H₁ H₂`. -/
instance instModuleReal : Module ℝ (ContinuousRightParaLinearMap H₁ H₂) :=
  Function.Injective.module ℝ
    { toFun := toContinuousLinearMap, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    toContinuousLinearMap_injective (fun _ _ ↦ by rfl)

/-- Operator-norm `NormedAddCommGroup` structure on `ContinuousRightParaLinearMap H₁ H₂` induced
isometrically from `H₁ →L[ℝ] H₂`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ContinuousRightParaLinearMap H₁ H₂) :=
  NormedAddCommGroup.induced (ContinuousRightParaLinearMap H₁ H₂) (H₁ →L[ℝ] H₂)
    ({ toFun := toContinuousLinearMap
       map_zero' := by rfl
       map_add' := fun _ _ ↦ by rfl } : ContinuousRightParaLinearMap H₁ H₂ →+ (H₁ →L[ℝ] H₂))
    toContinuousLinearMap_injective

/-- Induced `NormedSpace ℝ` structure on `ContinuousRightParaLinearMap H₁ H₂`. -/
noncomputable instance instNormedSpaceReal :
    NormedSpace ℝ (ContinuousRightParaLinearMap H₁ H₂) :=
  NormedSpace.induced ℝ (ContinuousRightParaLinearMap H₁ H₂) (H₁ →L[ℝ] H₂)
    ({ toFun := toContinuousLinearMap
       map_add' := fun _ _ ↦ by rfl
       map_smul' := fun _ _ ↦ by rfl } : ContinuousRightParaLinearMap H₁ H₂ →ₗ[ℝ] (H₁ →L[ℝ] H₂))

/-- The operator norm on `ContinuousRightParaLinearMap H₁ H₂` equals that of the underlying
continuous `ℝ`-linear map. -/
theorem norm_def (T : ContinuousRightParaLinearMap H₁ H₂) :
    ‖T‖ = ‖T.toContinuousLinearMap‖ := by rfl

@[simp]
theorem norm_toContinuousLinearMap (T : ContinuousRightParaLinearMap H₁ H₂) :
    ‖T.toContinuousLinearMap‖ = ‖T‖ := by rfl

/-- Fundamental operator-norm bound `‖T x‖ ≤ ‖T‖ * ‖x‖`. -/
theorem le_opNorm (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ :=
  T.toContinuousLinearMap.le_opNorm x

/-- Least-upper-bound property of the operator norm on `ContinuousRightParaLinearMap H₁ H₂`. -/
theorem opNorm_le_bound (T : ContinuousRightParaLinearMap H₁ H₂) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : H₁, ‖T x‖ ≤ C * ‖x‖) : ‖T‖ ≤ C :=
  T.toContinuousLinearMap.opNorm_le_bound hC h

end BasicAPI

section Identity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [OctBimodule H]

variable (H) in
/-- Identity operator bundled as a `ContinuousRightParaLinearMap`. -/
def id : ContinuousRightParaLinearMap H H where
  toContinuousLinearMap := ContinuousLinearMap.id ℝ H
  paraLinear' := isRightParaLinear_iff.mpr fun _ _ ↦ by simp [secondRightAssoc_def]

variable (H) in
@[simp]
theorem toContinuousLinearMap_id :
    (ContinuousRightParaLinearMap.id H).toContinuousLinearMap = ContinuousLinearMap.id ℝ H := by
  rfl

@[simp]
theorem id_apply (x : H) : ContinuousRightParaLinearMap.id H x = x := by rfl

variable (H) in
@[simp]
theorem toRightParaLinearMap_id :
    (ContinuousRightParaLinearMap.id H).toRightParaLinearMap = RightParaLinearMap.id H := by
  ext x; simp

end Identity

end ContinuousRightParaLinearMap

section LeftMulCLM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

@[simp]
theorem toLinearMap_octSMulLeftCLM (p : DivisionOctonionReal) :
    (octSMulLeftCLM (H := H) p).toLinearMap = LeftOctModule.octSMulLeft p := by
  ext x
  exact octSMulLeftCLM_apply p x

variable (H) in
/-- Left octonionic scalar multiplication `L_p : x ↦ p ▹ x` bundled as a bounded right para-linear
operator `ContinuousRightParaLinearMap H H`. -/
noncomputable def leftMulCLM (p : DivisionOctonionReal) : ContinuousRightParaLinearMap H H where
  toContinuousLinearMap := octSMulLeftCLM p
  paraLinear' := by
    rw [toLinearMap_octSMulLeftCLM]
    exact isRightParaLinear_octSMulLeft p

@[simp]
theorem toContinuousLinearMap_leftMulCLM (p : DivisionOctonionReal) :
    (leftMulCLM H p).toContinuousLinearMap = octSMulLeftCLM p := by rfl

@[simp]
theorem leftMulCLM_apply (p : DivisionOctonionReal) (x : H) :
    leftMulCLM H p x = p ▹ x :=
  octSMulLeftCLM_apply p x

@[simp]
theorem toRightParaLinearMap_leftMulCLM (p : DivisionOctonionReal) :
    (leftMulCLM H p).toRightParaLinearMap = leftMulParaMap H p := by
  ext x; simp

/-- On any nontrivial pre-Hilbert `𝕆`-bimodule `H`, `‖octSMulLeftCLM p‖ = ‖p‖`. -/
@[simp]
theorem norm_octSMulLeftCLM [Nontrivial H] (p : DivisionOctonionReal) :
    ‖octSMulLeftCLM (H := H) p‖ = ‖p‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun x ↦ ?_
    rw [octSMulLeftCLM_apply, norm_octSMulLeft]
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle : ‖p‖ * ‖x‖ ≤ ‖octSMulLeftCLM (H := H) p‖ * ‖x‖ := by
      calc ‖p‖ * ‖x‖
          = ‖octSMulLeftCLM (H := H) p x‖ := by rw [octSMulLeftCLM_apply, norm_octSMulLeft]
        _ ≤ ‖octSMulLeftCLM (H := H) p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
    exact le_of_mul_le_mul_right hle hx_pos

/-- On any nontrivial pre-Hilbert `𝕆`-bimodule `H`, `‖leftMulCLM H p‖ = ‖p‖`. -/
@[simp]
theorem norm_leftMulCLM [Nontrivial H] (p : DivisionOctonionReal) :
    ‖leftMulCLM H p‖ = ‖p‖ := by
  rw [ContinuousRightParaLinearMap.norm_def, toContinuousLinearMap_leftMulCLM,
    norm_octSMulLeftCLM]

end LeftMulCLM

/-! ### Triple Associator -/

section TripleAssociator

variable {H₁ H₂ : Type*}
  [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
  [PreHilbertRightOctModule H₂]

/-- The triple associator `[y, T, x] := [⟨y, ·⟩, T, x]_⊚` associated with `y ∈ H₂`, an `ℝ`-linear
map `T : H₁ →ₗ[ℝ] H₂`, and `x ∈ H₁`. -/
noncomputable def tripleAssoc (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) : DivisionOctonionReal :=
  compAssoc (octInner_bundled y) T x

/-- Unfolded definition of `tripleAssoc` in terms of `compAssoc` and `octInner_bundled`. -/
theorem tripleAssoc_def (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y T x = compAssoc (octInner_bundled y) T x := by rfl

/-- Difference form `[y, T, x] = (⟨y, ·⟩ ⊚ T)(x) - ⟨y, T x⟩` of the triple associator. -/
theorem tripleAssoc_eq_regComp_sub (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y T x = regComp (octInner_bundled y) T x - octInner y (T x) := by
  rw [tripleAssoc_def, compAssoc_def, octInner_bundled_apply]

/-- Imaginary-basis expansion `[y, T, x] = ∑_{i=1}^7 ⟨y, B_{e_i}(T, x)⟩_ℝ • e_i` of the triple
associator. -/
theorem tripleAssoc_eq_sum (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y T x =
      ∑ i : Fin 7, ⟪y, secondRightAssoc (octBasis i.succ) T x⟫_ℝ • octBasis i.succ := by
  rw [tripleAssoc_def, compAssoc_eq_sum_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [octInner_bundled_apply, reProj_oct_eq, octRe_octInner, octSMulLeft_oct_apply,
    mul_smul_comm, mul_one]

/-- The triple associator `[y, T, x]` has vanishing real part. -/
@[simp]
theorem octRe_tripleAssoc (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    octRe (tripleAssoc y T x) = 0 := by
  have h := reProj_compAssoc (octInner_bundled y) T x
  rw [← tripleAssoc_def, reProj_oct_eq] at h
  have hre := congr_arg octRe h
  rwa [octRe_smul_one, map_zero] at hre

/-- Because `[y, T, x]` is purely imaginary, its octonionic conjugate equals `-[y, T, x]`. -/
@[simp]
theorem star_tripleAssoc (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    star (tripleAssoc y T x) = -tripleAssoc y T x := by
  rw [star_eq_two_octRe_sub, octRe_tripleAssoc, mul_zero, zero_smul, zero_sub]

private theorem octInner_bundled_add (y₁ y₂ : H₂) :
    octInner_bundled (y₁ + y₂) = octInner_bundled y₁ + octInner_bundled y₂ :=
  RightParaLinearMap.ext fun _ ↦ by simp

private theorem octInner_bundled_smul (r : ℝ) (y : H₂) :
    octInner_bundled (r • y) = r • octInner_bundled y :=
  RightParaLinearMap.ext fun _ ↦ by simp

@[simp]
theorem tripleAssoc_zero_left (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc (0 : H₂) T x = 0 := by
  have h0 : octInner_bundled (0 : H₂) = 0 := RightParaLinearMap.ext fun _ ↦ by simp
  rw [tripleAssoc_def, h0, compAssoc_zero_left]

@[simp]
theorem tripleAssoc_zero_middle (y : H₂) (x : H₁) :
    tripleAssoc y (0 : H₁ →ₗ[ℝ] H₂) x = 0 :=
  compAssoc_zero_right (octInner_bundled y) x

@[simp]
theorem tripleAssoc_zero_right (y : H₂) (T : H₁ →ₗ[ℝ] H₂) :
    tripleAssoc y T 0 = 0 :=
  compAssoc_zero_arg (octInner_bundled y) T

/-- Additivity of `tripleAssoc` in its first (`H₂`) argument. -/
theorem tripleAssoc_add_left (y₁ y₂ : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc (y₁ + y₂) T x = tripleAssoc y₁ T x + tripleAssoc y₂ T x := by
  rw [tripleAssoc_def, octInner_bundled_add, compAssoc_add_left]; rfl

/-- Additivity of `tripleAssoc` in its operator argument `T`. -/
theorem tripleAssoc_add_middle (y : H₂) (S T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y (S + T) x = tripleAssoc y S x + tripleAssoc y T x :=
  compAssoc_add_right (octInner_bundled y) S T x

/-- Additivity of `tripleAssoc` in its vector argument `x`. -/
theorem tripleAssoc_add_right (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x₁ x₂ : H₁) :
    tripleAssoc y T (x₁ + x₂) = tripleAssoc y T x₁ + tripleAssoc y T x₂ :=
  compAssoc_add_arg (octInner_bundled y) T x₁ x₂

/-- Real scalar homogeneity of `tripleAssoc` in its first (`H₂`) argument. -/
theorem tripleAssoc_smul_left (r : ℝ) (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc (r • y) T x = r • tripleAssoc y T x := by
  rw [tripleAssoc_def, octInner_bundled_smul, compAssoc_smul_left]; rfl

/-- Real scalar homogeneity of `tripleAssoc` in its operator argument `T`. -/
theorem tripleAssoc_smul_middle (r : ℝ) (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y (r • T) x = r • tripleAssoc y T x :=
  compAssoc_smul_right r (octInner_bundled y) T x

/-- Real scalar homogeneity of `tripleAssoc` in its vector argument `x`. -/
theorem tripleAssoc_smul_right (r : ℝ) (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y T (r • x) = r • tripleAssoc y T x :=
  compAssoc_smul_arg r (octInner_bundled y) T x

@[simp]
theorem tripleAssoc_neg_left (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc (-y) T x = -tripleAssoc y T x := by
  rw [← neg_one_smul ℝ y, tripleAssoc_smul_left, neg_one_smul]

@[simp]
theorem tripleAssoc_neg_middle (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y (-T) x = -tripleAssoc y T x := by
  rw [← neg_one_smul ℝ T, tripleAssoc_smul_middle, neg_one_smul]

@[simp]
theorem tripleAssoc_neg_right (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y T (-x) = -tripleAssoc y T x := by
  rw [← neg_one_smul ℝ x, tripleAssoc_smul_right, neg_one_smul]

/-- Subtraction law for `tripleAssoc` in its first (`H₂`) argument. -/
theorem tripleAssoc_sub_left (y₁ y₂ : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc (y₁ - y₂) T x = tripleAssoc y₁ T x - tripleAssoc y₂ T x := by
  rw [sub_eq_add_neg, tripleAssoc_add_left, tripleAssoc_neg_left, sub_eq_add_neg]

/-- Subtraction law for `tripleAssoc` in its operator argument `T`. -/
theorem tripleAssoc_sub_middle (y : H₂) (S T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    tripleAssoc y (S - T) x = tripleAssoc y S x - tripleAssoc y T x := by
  rw [sub_eq_add_neg, tripleAssoc_add_middle, tripleAssoc_neg_middle, sub_eq_add_neg]

/-- Subtraction law for `tripleAssoc` in its vector argument `x`. -/
theorem tripleAssoc_sub_right (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x₁ x₂ : H₁) :
    tripleAssoc y T (x₁ - x₂) = tripleAssoc y T x₁ - tripleAssoc y T x₂ := by
  rw [sub_eq_add_neg, tripleAssoc_add_right, tripleAssoc_neg_right, sub_eq_add_neg]

end TripleAssociator

/-! ### Adjoint Operator Construction and Real-Adjoint Coincidence -/

/-- Real part of the regular-composition functional `(⟨y, ·⟩ ⊚ T)(x)` equals `⟨y, T x⟩_ℝ`. -/
theorem octRe_regComp_octInner_bundled
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
    [PreHilbertRightOctModule H₂]
    (y : H₂) (T : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    octRe (regComp (octInner_bundled y) T x) = ⟪y, T x⟫_ℝ := by
  have h := congr_arg octRe (reProj_regComp_apply (octInner_bundled y) T x)
  rwa [reProj_oct_eq, octRe_smul_one, octInner_bundled_apply, reProj_oct_eq, octRe_smul_one,
    octRe_octInner] at h

section AdjointDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [RightOctModule H₁]
  [PreHilbertRightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
  [PreHilbertRightOctModule H₂]

/-- Continuity of the right para-linear functional `x ↦ (⟨y, ·⟩ ⊚ T)(x)` for any bounded
`ℝ`-linear operator `T : H₁ →L[ℝ] H₂`. -/
theorem continuous_regComp_octInner_bundled (y : H₂) (T : H₁ →L[ℝ] H₂) :
    Continuous (regComp (octInner_bundled y) T.toLinearMap) := by
  rw [continuous_rightParaLinear_iff_continuous_octRe]
  have hfun : (fun x : H₁ ↦ octRe (regComp (octInner_bundled y) T.toLinearMap x)) =
      fun x : H₁ ↦ ⟪y, T x⟫_ℝ :=
    funext (octRe_regComp_octInner_bundled y T.toLinearMap)
  rw [hfun]
  exact continuous_const.inner T.continuous

section CompleteDomain

variable [CompleteSpace H₁]

private noncomputable def paraAdjointFun (T : H₁ →L[ℝ] H₂) (y : H₂) : H₁ :=
  (riesz_representation_rightParaLinear (continuous_regComp_octInner_bundled y T)).choose

private theorem octInner_paraAdjointFun (T : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    octInner (paraAdjointFun T y) x = regComp (octInner_bundled y) T.toLinearMap x :=
  ((riesz_representation_rightParaLinear
    (continuous_regComp_octInner_bundled y T)).choose_spec.1 x).symm

private theorem real_inner_paraAdjointFun_left (T : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    ⟪paraAdjointFun T y, x⟫_ℝ = ⟪y, T x⟫_ℝ := by
  rw [real_inner_eq_octRe, octInner_paraAdjointFun, octRe_regComp_octInner_bundled,
    ContinuousLinearMap.coe_coe]

private theorem paraAdjointFun_add (T : H₁ →L[ℝ] H₂) (y₁ y₂ : H₂) :
    paraAdjointFun T (y₁ + y₂) = paraAdjointFun T y₁ + paraAdjointFun T y₂ := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [inner_add_left, real_inner_paraAdjointFun_left, real_inner_paraAdjointFun_left,
    real_inner_paraAdjointFun_left, inner_add_left]

private theorem paraAdjointFun_smul (T : H₁ →L[ℝ] H₂) (r : ℝ) (y : H₂) :
    paraAdjointFun T (r • y) = r • paraAdjointFun T y := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [real_inner_smul_left, real_inner_paraAdjointFun_left, real_inner_paraAdjointFun_left,
    real_inner_smul_left]

private theorem norm_paraAdjointFun_le (T : H₁ →L[ℝ] H₂) (y : H₂) :
    ‖paraAdjointFun T y‖ ≤ ‖T‖ * ‖y‖ := by
  set z := paraAdjointFun T y
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
  · rw [← hz0]; exact mul_nonneg (norm_nonneg T) (norm_nonneg y)
  · have hle : ‖z‖ * ‖z‖ ≤ (‖T‖ * ‖y‖) * ‖z‖ := by
      calc ‖z‖ * ‖z‖
          = ‖z‖ ^ 2 := (sq ‖z‖).symm
        _ = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
        _ = ⟪y, T z⟫_ℝ := real_inner_paraAdjointFun_left T y z
        _ ≤ ‖y‖ * ‖T z‖ := real_inner_le_norm y (T z)
        _ ≤ ‖y‖ * (‖T‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm z) (norm_nonneg y)
        _ = (‖T‖ * ‖y‖) * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hle hz_pos

/-- Adjoint `T^* : H₂ →L[ℝ] H₁` of a bounded `ℝ`-linear operator `T : H₁ →L[ℝ] H₂`, mapping each
`y ∈ H₂` to the unique Riesz representative in `H₁` of the continuous right para-linear functional
`x ↦ (⟨y, ·⟩ ⊚ T)(x)`. -/
noncomputable def paraAdjoint (T : H₁ →L[ℝ] H₂) : H₂ →L[ℝ] H₁ :=
  LinearMap.mkContinuous
    { toFun := paraAdjointFun T
      map_add' := paraAdjointFun_add T
      map_smul' := paraAdjointFun_smul T }
    ‖T‖ (norm_paraAdjointFun_le T)

private theorem paraAdjoint_apply_eq (T : H₁ →L[ℝ] H₂) (y : H₂) :
    paraAdjoint T y = paraAdjointFun T y := by rfl

/-- Riesz regular-composition identity `⟨T^* y, x⟩ = (⟨y, ·⟩ ⊚ T)(x)`. -/
theorem octInner_paraAdjoint_eq_regComp (T : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    octInner (paraAdjoint T y) x = regComp (octInner_bundled y) T.toLinearMap x := by
  rw [paraAdjoint_apply_eq, octInner_paraAdjointFun]

/-- Uniqueness characterization of `paraAdjoint T y` via the octonionic inner product. -/
theorem eq_paraAdjoint_iff_octInner_eq (T : H₁ →L[ℝ] H₂) (y : H₂) (z : H₁) :
    z = paraAdjoint T y ↔
      ∀ x : H₁, octInner z x = octInner y (T x) + tripleAssoc y T.toLinearMap x := by
  constructor
  · rintro rfl x
    rw [octInner_paraAdjoint_eq_regComp, regComp_apply_eq_add_compAssoc, octInner_bundled_apply,
      ContinuousLinearMap.coe_coe, tripleAssoc_def]
  · intro hz
    rw [paraAdjoint_apply_eq]
    refine (riesz_representation_rightParaLinear
      (continuous_regComp_octInner_bundled y T)).unique (fun x ↦ ?_)
      (fun x ↦ (octInner_paraAdjointFun T y x).symm)
    rw [hz x, regComp_apply_eq_add_compAssoc, octInner_bundled_apply,
      ContinuousLinearMap.coe_coe, tripleAssoc_def]

/-- Riesz-slot octonionic inner-product identity `⟨T^* y, x⟩ = ⟨y, T x⟩ + [y, T, x]`. -/
theorem octInner_paraAdjoint_left (T : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    octInner (paraAdjoint T y) x = octInner y (T x) + tripleAssoc y T.toLinearMap x :=
  (eq_paraAdjoint_iff_octInner_eq T y (paraAdjoint T y)).mp rfl x

/-- Conjugate-slot octonionic inner-product identity `⟨x, T^* y⟩ = ⟨T x, y⟩ - [y, T, x]`. -/
theorem octInner_paraAdjoint_right (T : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) :
    octInner x (paraAdjoint T y) = octInner (T x) y - tripleAssoc y T.toLinearMap x := by
  calc octInner x (paraAdjoint T y)
      = star (octInner (paraAdjoint T y) x) := (star_octInner _ _).symm
    _ = star (octInner y (T x) + tripleAssoc y T.toLinearMap x) := by
          rw [octInner_paraAdjoint_left]
    _ = octInner (T x) y - tripleAssoc y T.toLinearMap x := by
          rw [star_add, star_octInner, star_tripleAssoc, sub_eq_add_neg]

/-- Left real inner-product adjoint identity `⟪paraAdjoint T y, x⟫_ℝ = ⟪y, T x⟫_ℝ`. -/
theorem real_inner_paraAdjoint_left (T : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    ⟪paraAdjoint T y, x⟫_ℝ = ⟪y, T x⟫_ℝ := by
  rw [paraAdjoint_apply_eq, real_inner_paraAdjointFun_left]

/-- Right real inner-product adjoint identity `⟪x, paraAdjoint T y⟫_ℝ = ⟪T x, y⟫_ℝ`. -/
theorem real_inner_paraAdjoint_right (T : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) :
    ⟪x, paraAdjoint T y⟫_ℝ = ⟪T x, y⟫_ℝ := by
  rw [real_inner_comm, real_inner_paraAdjoint_left, real_inner_comm]

@[simp]
theorem paraAdjoint_zero : paraAdjoint (0 : H₁ →L[ℝ] H₂) = 0 := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [real_inner_paraAdjoint_right]
  simp

/-- Additivity `(S + T)^* = S^* + T^*` of `paraAdjoint`. -/
theorem paraAdjoint_add (S T : H₁ →L[ℝ] H₂) :
    paraAdjoint (S + T) = paraAdjoint S + paraAdjoint T := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  simp [real_inner_paraAdjoint_right, inner_add_left, inner_add_right]

/-- Real scalar linearity `(r • T)^* = r • T^*` of `paraAdjoint`. -/
theorem paraAdjoint_smul (r : ℝ) (T : H₁ →L[ℝ] H₂) :
    paraAdjoint (r • T) = r • paraAdjoint T := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  simp [real_inner_paraAdjoint_right, real_inner_smul_left, real_inner_smul_right]

@[simp]
theorem paraAdjoint_neg (T : H₁ →L[ℝ] H₂) :
    paraAdjoint (-T) = -paraAdjoint T := by
  rw [← neg_one_smul ℝ T, paraAdjoint_smul, neg_one_smul]

/-- Subtraction law `(S - T)^* = S^* - T^*` of `paraAdjoint`. -/
theorem paraAdjoint_sub (S T : H₁ →L[ℝ] H₂) :
    paraAdjoint (S - T) = paraAdjoint S - paraAdjoint T := by
  rw [sub_eq_add_neg, paraAdjoint_add, paraAdjoint_neg, sub_eq_add_neg]

/-- Operator-norm isometry `‖paraAdjoint T‖ = ‖T‖`. -/
@[simp]
theorem norm_paraAdjoint (T : H₁ →L[ℝ] H₂) : ‖paraAdjoint T‖ = ‖T‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  · refine T.opNorm_le_bound (norm_nonneg (paraAdjoint T)) fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg x)
    · have hle : ‖T x‖ * ‖T x‖ ≤ (‖paraAdjoint T‖ * ‖x‖) * ‖T x‖ := by
        calc ‖T x‖ * ‖T x‖
            = ‖T x‖ ^ 2 := (sq ‖T x‖).symm
          _ = ⟪T x, T x⟫_ℝ := (real_inner_self_eq_norm_sq (T x)).symm
          _ = ⟪x, paraAdjoint T (T x)⟫_ℝ := (real_inner_paraAdjoint_right T x (T x)).symm
          _ ≤ ‖x‖ * ‖paraAdjoint T (T x)‖ := real_inner_le_norm x _
          _ ≤ ‖x‖ * (‖paraAdjoint T‖ * ‖T x‖) :=
              mul_le_mul_of_nonneg_left ((paraAdjoint T).le_opNorm (T x)) (norm_nonneg x)
          _ = (‖paraAdjoint T‖ * ‖x‖) * ‖T x‖ := by ring
      exact le_of_mul_le_mul_right hle hpos

end CompleteDomain

section CompleteBoth

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Between complete Hilbert right `𝕆`-modules, `paraAdjoint T` coincides with the real
Hilbert-space adjoint `ContinuousLinearMap.adjoint T`. -/
theorem paraAdjoint_eq_adjoint (T : H₁ →L[ℝ] H₂) :
    paraAdjoint T = ContinuousLinearMap.adjoint T := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [real_inner_paraAdjoint_right, ContinuousLinearMap.adjoint_inner_right]

/-- Involutive double-adjoint identity `paraAdjoint (paraAdjoint T) = T`. -/
@[simp]
theorem paraAdjoint_paraAdjoint (T : H₁ →L[ℝ] H₂) :
    paraAdjoint (paraAdjoint T) = T := by
  rw [paraAdjoint_eq_adjoint, paraAdjoint_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

end CompleteBoth

end AdjointDef

@[simp]
theorem paraAdjoint_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RightOctModule H] [PreHilbertRightOctModule H] [CompleteSpace H] :
    paraAdjoint (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H := by
  rw [paraAdjoint_eq_adjoint, ContinuousLinearMap.adjoint_id]

/-- The adjoint of left octonionic scalar multiplication `octSMulLeftCLM p` on a complete Hilbert
`𝕆`-bimodule is `octSMulLeftCLM (star p)`. -/
@[simp]
theorem octSMulLeftCLM_paraAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]
    (p : DivisionOctonionReal) :
    paraAdjoint (octSMulLeftCLM (H := H) p) = octSMulLeftCLM (star p) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [real_inner_paraAdjoint_right, octSMulLeftCLM_apply, octSMulLeftCLM_apply]
  exact (real_inner_octSMulLeft p x y).symm

/-! ### Counterexamples for Conjugate-Slot Para-Linearity and Sign of Triple Associator -/

section Counterexamples

/-- On `DivisionOctonionReal`, the first-slot inner-product functional `x ↦ octInner x 1`
(`x ↦ star x`) is not right para-linear. -/
theorem not_isRightParaLinear_octInner_left :
    ¬ IsRightParaLinear (octInner.flip (1 : DivisionOctonionReal)) := by
  rw [isRightParaLinear_iff]
  intro h
  have h1 := h (octBasis 1) (octBasis 1)
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  simp only [secondRightAssoc_def, LinearMap.flip_apply, octInner_oct_apply,
    octSMulRight_oct_apply, mul_one, he1, neg_mul, hsq, neg_neg, star_neg, star_one,
    sub_neg_eq_add, reProj_oct_eq, map_add, octRe_one] at h1
  have hre := congr_arg octRe h1
  simp only [map_add, octRe_smul_one, map_zero] at hre
  norm_num at hre

/-- On `DivisionOctonionReal` with `T = octSMulLeftCLM (octBasis 1)`, `x = octBasis 2`, and
`y = octBasis 4`, `octInner x (paraAdjoint T y) = octBasis 7` whereas
`octInner (T x) y + tripleAssoc y T.toLinearMap x = (-3) • octBasis 7`, refuting the unflipped
`+` sign in the conjugate-slot adjoint formula. -/
theorem adjoint_def_paper_sign_counterexample :
    let T : DivisionOctonionReal →L[ℝ] DivisionOctonionReal := octSMulLeftCLM (octBasis 1)
    let x : DivisionOctonionReal := octBasis 2
    let y : DivisionOctonionReal := octBasis 4
    octInner x (paraAdjoint T y) = octBasis 7 ∧
    octInner (T x) y + tripleAssoc y T.toLinearMap x = (-3 : ℝ) • octBasis 7 ∧
    octInner x (paraAdjoint T y) ≠ octInner (T x) y + tripleAssoc y T.toLinearMap x := by
  intro T x y
  rcases octBasis_mul_fano with ⟨f123, f145, _, _, f257, f347, _⟩
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have he2 : star (octBasis 2) = -octBasis 2 := star_octBasis_succ 1
  have he3 : star (octBasis 3) = -octBasis 3 := star_octBasis_succ 2
  have hlhs : octInner x (paraAdjoint T y) = octBasis 7 := by
    dsimp only [T, x, y]
    rw [octSMulLeftCLM_paraAdjoint, octSMulLeftCLM_apply, octSMulLeft_oct_apply, he1, neg_mul,
      f145, octInner_oct_apply, he2, neg_mul_neg, f257]
  have hTx_y : octInner (T x) y = -octBasis 7 := by
    dsimp only [T, x, y]
    rw [octSMulLeftCLM_apply, octSMulLeft_oct_apply, f123, octInner_oct_apply, he3, neg_mul, f347]
  have htrip : tripleAssoc y T.toLinearMap x = (-2 : ℝ) • octBasis 7 := by
    have h2 : tripleAssoc y T.toLinearMap x = -octBasis 7 - octBasis 7 := by
      calc tripleAssoc y T.toLinearMap x
          = octInner (T x) y - octInner x (paraAdjoint T y) := by
              rw [octInner_paraAdjoint_right]; abel
        _ = -octBasis 7 - octBasis 7 := by rw [hTx_y, hlhs]
    rw [h2]
    have hnum : (-2 : ℝ) = -(1 + 1) := by norm_num
    rw [hnum, neg_smul, add_smul, one_smul]
    abel
  have hrhs : octInner (T x) y + tripleAssoc y T.toLinearMap x = (-3 : ℝ) • octBasis 7 := by
    rw [hTx_y, htrip]
    have hnum : (-3 : ℝ) = -(1 : ℝ) + (-2 : ℝ) := by norm_num
    rw [hnum, add_smul, neg_one_smul]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  intro heq
  have h4 : (4 : ℝ) • octBasis 7 = 0 := by
    have hnum : (4 : ℝ) = (1 : ℝ) - (-3 : ℝ) := by norm_num
    rw [hnum, sub_smul, one_smul, ← heq, sub_self]
  have h7 : octBasis 7 = 0 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have hn : ‖octBasis 7‖ = (0 : ℝ) := by rw [h7, norm_zero]
  rw [norm_octBasis] at hn
  exact one_ne_zero hn

end Counterexamples

/-! ### Vanishing of the Triple Associator -/

section VanishingTripleAssociator

/-- If `T : H₁ →ₗ[ℝ] H₂` is right `𝕆`-linear, then `tripleAssoc y T x = 0`. -/
theorem tripleAssoc_eq_zero_of_isRightOctLinear
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
    [PreHilbertRightOctModule H₂]
    (y : H₂) {T : H₁ →ₗ[ℝ] H₂} (hT : IsRightOctLinear T) (x : H₁) :
    tripleAssoc y T x = 0 :=
  compAssoc_eq_zero_of_isRightOctLinear_right (octInner_bundled y) hT x

/-- For any right para-linear operator `T` and `x ∈ reSubmodule H₁`, `tripleAssoc y T x = 0`. -/
theorem tripleAssoc_eq_zero_of_mem_reSubmodule_right
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [OctBimodule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
    [PreHilbertRightOctModule H₂]
    (y : H₂) (T : RightParaLinearMap H₁ H₂) {x : H₁} (hx : x ∈ reSubmodule H₁) :
    tripleAssoc y T.toLinearMap x = 0 :=
  compAssoc_eq_zero_of_mem_reSubmodule (octInner_bundled y) T hx

/-- When `y ∈ reSubmodule H₂`, the inner-product functional `z ↦ octInner y z` is right
`𝕆`-linear. -/
theorem isRightOctLinear_octInner_of_mem_reSubmodule
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [OctBimodule H₂] [PreHilbertRightOctModule H₂]
    {y : H₂} (hy : y ∈ reSubmodule H₂) :
    IsRightOctLinear (octInner y) :=
  isRightOctLinear_iff.mpr fun p z ↦ by
    rw [octSMulRight_oct_apply]
    exact octInner_octSMulRight_right_of_mem_reSubmodule_left hy z p

/-- For any right para-linear operator `T` and `y ∈ reSubmodule H₂`, `tripleAssoc y T x = 0`. -/
theorem tripleAssoc_eq_zero_of_mem_reSubmodule_left
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
    [PreHilbertRightOctModule H₂]
    {y : H₂} (hy : y ∈ reSubmodule H₂) (T : RightParaLinearMap H₁ H₂) (x : H₁) :
    tripleAssoc y T.toLinearMap x = 0 := by
  have hy' : IsRightOctLinear (octInner_bundled y).toLinearMap := by
    rw [octInner_bundled_toLinearMap]
    exact isRightOctLinear_octInner_of_mem_reSubmodule hy
  exact compAssoc_eq_zero_of_isRightOctLinear_left hy' T x

/-- Combined three-case vanishing criterion for `[y, T, x]` when `T` is a bounded right
para-linear operator: `[y, T, x] = 0` whenever `T` is right `𝕆`-linear, `x ∈ reSubmodule H₁`,
or `y ∈ reSubmodule H₂`. -/
theorem tripleAssoc_vanishing
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [OctBimodule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
    [PreHilbertRightOctModule H₂]
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) (y : H₂)
    (h : IsRightOctLinear T.toContinuousLinearMap.toLinearMap ∨
      x ∈ reSubmodule H₁ ∨ y ∈ reSubmodule H₂) :
    tripleAssoc y T.toContinuousLinearMap.toLinearMap x = 0 := by
  rcases h with hT | hx | hy
  · exact tripleAssoc_eq_zero_of_isRightOctLinear y hT x
  · rw [← T.toLinearMap_toRightParaLinearMap]
    exact tripleAssoc_eq_zero_of_mem_reSubmodule_right y T.toRightParaLinearMap hx
  · rw [← T.toLinearMap_toRightParaLinearMap]
    exact tripleAssoc_eq_zero_of_mem_reSubmodule_left hy T.toRightParaLinearMap x

/-- Whenever `T` is right `𝕆`-linear, `x ∈ reSubmodule H₁`, or `y ∈ reSubmodule H₂`, the adjoint
satisfies the associator-free identity `octInner x (paraAdjoint T y) = octInner (T x) y`. -/
theorem octInner_paraAdjoint_of_vanishing
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
    [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
    [PreHilbertRightOctModule H₂]
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) (y : H₂)
    (h : IsRightOctLinear T.toContinuousLinearMap.toLinearMap ∨
      x ∈ reSubmodule H₁ ∨ y ∈ reSubmodule H₂) :
    octInner x (paraAdjoint T.toContinuousLinearMap y) = octInner (T x) y := by
  rw [octInner_paraAdjoint_right, tripleAssoc_vanishing T x y h, sub_zero,
    ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]

end VanishingTripleAssociator

/-! ### Associator Symmetry and Para-Linearity of the Adjoint -/

private theorem secondRightAssoc_eq_sum_octBasis
    {M M' : Type*} [AddCommGroup M] [Module ℝ M] [RightOctModule M]
    [AddCommGroup M'] [Module ℝ M'] [RightOctModule M']
    (p : DivisionOctonionReal) (f : M →ₗ[ℝ] M') (z : M) :
    secondRightAssoc p f z =
      ∑ k : Fin 8, octRe (p * star (octBasis k)) • secondRightAssoc (octBasis k) f z := by
  let L : DivisionOctonionReal →ₗ[ℝ] M' :=
    { toFun q := secondRightAssoc q f z
      map_add' q₁ q₂ := secondRightAssoc_add_left q₁ q₂ f z
      map_smul' r q := secondRightAssoc_smul_left r q f z }
  calc secondRightAssoc p f z
      = L p := rfl
    _ = L (∑ k : Fin 8, octRe (p * star (octBasis k)) • octBasis k) :=
          congr_arg L (oct_eq_sum_octBasis p)
    _ = ∑ k : Fin 8, octRe (p * star (octBasis k)) • secondRightAssoc (octBasis k) f z := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ L.map_smul _ _

section CoreProperties

section AssociatorSymmetry

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [RightOctModule H₁]
  [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
  [PreHilbertRightOctModule H₂] [CompleteSpace H₂]

/-- Triple-associator symmetry `[y, T, x] = [x, T^*, y]` for any bounded `ℝ`-linear operator
`T : H₁ →L[ℝ] H₂` between complete Hilbert right `𝕆`-modules. -/
theorem tripleAssoc_symm (T : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) :
    tripleAssoc y T.toLinearMap x = tripleAssoc x (paraAdjoint T).toLinearMap y := by
  have hT : tripleAssoc y T.toLinearMap x = octInner (paraAdjoint T y) x - octInner y (T x) :=
    eq_sub_of_add_eq' (octInner_paraAdjoint_left T y x).symm
  have hTstar : tripleAssoc x (paraAdjoint T).toLinearMap y =
      octInner (T x) y - octInner x (paraAdjoint T y) := by
    have h := eq_sub_of_add_eq' (octInner_paraAdjoint_left (paraAdjoint T) x y).symm
    rwa [paraAdjoint_paraAdjoint] at h
  calc tripleAssoc y T.toLinearMap x
      = octInner (paraAdjoint T y) x - octInner y (T x) := hT
    _ = -star (octInner (T x) y - octInner x (paraAdjoint T y)) := by
          rw [star_sub, star_octInner, star_octInner, neg_sub]
    _ = -star (tripleAssoc x (paraAdjoint T).toLinearMap y) := by rw [hTstar]
    _ = tripleAssoc x (paraAdjoint T).toLinearMap y := by rw [star_tripleAssoc, neg_neg]

private theorem real_inner_secondRightAssoc_paraAdjoint_octBasis
    (T : H₁ →L[ℝ] H₂) (k : Fin 8) (x : H₁) (y : H₂) :
    ⟪y, secondRightAssoc (octBasis k) T.toLinearMap x⟫_ℝ =
      ⟪x, secondRightAssoc (octBasis k) (paraAdjoint T).toLinearMap y⟫_ℝ := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [octBasis_zero, secondRightAssoc_one, secondRightAssoc_one, inner_zero_right,
      inner_zero_right]
  · have hsum := tripleAssoc_symm T x y
    rw [tripleAssoc_eq_sum, tripleAssoc_eq_sum] at hsum
    have hj := congr_arg (fun z : DivisionOctonionReal ↦ ⟪octBasis j.succ, z⟫_ℝ) hsum
    have hextract : ∀ c : Fin 7 → ℝ,
        ⟪octBasis j.succ, ∑ i : Fin 7, c i • octBasis i.succ⟫_ℝ = c j := fun c ↦ by
      rw [inner_sum]
      have hterm : ∀ i : Fin 7,
          ⟪octBasis j.succ, c i • octBasis i.succ⟫_ℝ = if i = j then c i else 0 := fun i ↦ by
        rw [real_inner_smul_right, inner_octBasis]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : j.succ ≠ i.succ := fun h ↦ hij (Fin.succ_inj.mp h).symm
          simp [hij, hne]
      simp [hterm]
    rwa [hextract, hextract] at hj

/-- Second-associator duality `⟪y, B_p(T, x)⟫_ℝ = ⟪x, B_p(T^*, y)⟫_ℝ` for any bounded `ℝ`-linear
operator `T : H₁ →L[ℝ] H₂`, `p ∈ 𝕆`, `x ∈ H₁`, and `y ∈ H₂`. -/
theorem real_inner_secondRightAssoc_paraAdjoint
    (T : H₁ →L[ℝ] H₂) (p : DivisionOctonionReal) (x : H₁) (y : H₂) :
    ⟪y, secondRightAssoc p T.toLinearMap x⟫_ℝ =
      ⟪x, secondRightAssoc p (paraAdjoint T).toLinearMap y⟫_ℝ := by
  rw [secondRightAssoc_eq_sum_octBasis p T.toLinearMap x,
    secondRightAssoc_eq_sum_octBasis p (paraAdjoint T).toLinearMap y, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right,
    real_inner_secondRightAssoc_paraAdjoint_octBasis T k x y]

end AssociatorSymmetry

section ParaLinearAdjoint

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
  [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
  [PreHilbertRightOctModule H₂] [CompleteSpace H₂]

/-- If `T : ContinuousRightParaLinearMap H₁ H₂` is a bounded right para-linear operator between
complete Hilbert `𝕆`-bimodules, then `paraAdjoint T` is also right para-linear. -/
theorem isRightParaLinear_paraAdjoint (T : ContinuousRightParaLinearMap H₁ H₂) :
    IsRightParaLinear (paraAdjoint T.toContinuousLinearMap).toLinearMap := by
  rw [isRightParaLinear_iff]
  intro p y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_zero_right]
  calc ⟪x, reProj (secondRightAssoc p (paraAdjoint T.toContinuousLinearMap).toLinearMap y)⟫_ℝ
      = ⟪reProj x, secondRightAssoc p (paraAdjoint T.toContinuousLinearMap).toLinearMap y⟫_ℝ :=
          (real_inner_reProj_symm x _).symm
    _ = ⟪y, secondRightAssoc p T.toContinuousLinearMap.toLinearMap (reProj x)⟫_ℝ :=
          (real_inner_secondRightAssoc_paraAdjoint T.toContinuousLinearMap p (reProj x) y).symm
    _ = 0 := by
          rw [← T.toLinearMap_toRightParaLinearMap,
            T.toRightParaLinearMap.secondRightAssoc_eq_zero_of_mem_reSubmodule (reProj_mem x) p,
            inner_zero_right]

namespace ContinuousRightParaLinearMap

/-- Bundled adjoint `T ↦ T^*` as a linear isometric equivalence
`ContinuousRightParaLinearMap H₁ H₂ ≃ₗᵢ[ℝ] ContinuousRightParaLinearMap H₂ H₁`. -/
noncomputable def adjoint :
    ContinuousRightParaLinearMap H₁ H₂ ≃ₗᵢ[ℝ] ContinuousRightParaLinearMap H₂ H₁ where
  toFun T := ⟨paraAdjoint T.toContinuousLinearMap, isRightParaLinear_paraAdjoint T⟩
  invFun S := ⟨paraAdjoint S.toContinuousLinearMap, isRightParaLinear_paraAdjoint S⟩
  map_add' S T := ext fun y ↦ by
    simp [coe_mk, toContinuousLinearMap_add, paraAdjoint_add]
  map_smul' r T := ext fun y ↦ by
    simp [coe_mk, toContinuousLinearMap_smul, paraAdjoint_smul]
  left_inv T := ext fun x ↦ by simp [coe_mk]
  right_inv S := ext fun y ↦ by simp [coe_mk]
  norm_map' T := by
    rw [norm_def, norm_def]
    exact norm_paraAdjoint T.toContinuousLinearMap

@[simp]
theorem toContinuousLinearMap_adjoint (T : ContinuousRightParaLinearMap H₁ H₂) :
    T.adjoint.toContinuousLinearMap = paraAdjoint T.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `ContinuousRightParaLinearMap.adjoint` via `paraAdjoint`. -/
theorem adjoint_apply (T : ContinuousRightParaLinearMap H₁ H₂) (y : H₂) :
    T.adjoint y = paraAdjoint T.toContinuousLinearMap y := by rfl

@[simp]
theorem adjoint_adjoint (T : ContinuousRightParaLinearMap H₁ H₂) :
    T.adjoint.adjoint = T :=
  adjoint.symm_apply_apply T

@[simp]
theorem adjoint_symm :
    (adjoint : ContinuousRightParaLinearMap H₁ H₂ ≃ₗᵢ[ℝ] ContinuousRightParaLinearMap H₂ H₁).symm =
      adjoint := by
  rfl

/-- Operator-norm isometry `‖T.adjoint‖ = ‖T‖` for bundled right para-linear operators. -/
theorem norm_adjoint (T : ContinuousRightParaLinearMap H₁ H₂) :
    ‖T.adjoint‖ = ‖T‖ :=
  adjoint.norm_map T

/-- Riesz-slot octonionic inner-product formula for `T.adjoint`. -/
theorem octInner_adjoint_left (T : ContinuousRightParaLinearMap H₁ H₂) (y : H₂) (x : H₁) :
    octInner (T.adjoint y) x =
      octInner y (T x) + tripleAssoc y T.toContinuousLinearMap.toLinearMap x := by
  rw [adjoint_apply]
  exact octInner_paraAdjoint_left T.toContinuousLinearMap y x

/-- Conjugate-slot octonionic inner-product formula for `T.adjoint`. -/
theorem octInner_adjoint_right (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) (y : H₂) :
    octInner x (T.adjoint y) =
      octInner (T x) y - tripleAssoc y T.toContinuousLinearMap.toLinearMap x := by
  rw [adjoint_apply]
  exact octInner_paraAdjoint_right T.toContinuousLinearMap x y

@[simp]
theorem real_inner_adjoint_right (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) (y : H₂) :
    ⟪x, T.adjoint y⟫_ℝ = ⟪T x, y⟫_ℝ := by
  rw [adjoint_apply]
  exact real_inner_paraAdjoint_right T.toContinuousLinearMap x y

@[simp]
theorem real_inner_adjoint_left (T : ContinuousRightParaLinearMap H₁ H₂) (y : H₂) (x : H₁) :
    ⟪T.adjoint y, x⟫_ℝ = ⟪y, T x⟫_ℝ := by
  rw [adjoint_apply]
  exact real_inner_paraAdjoint_left T.toContinuousLinearMap y x

end ContinuousRightParaLinearMap

end ParaLinearAdjoint

section SelfEndomorphisms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

@[simp]
theorem ContinuousRightParaLinearMap.adjoint_id :
    (ContinuousRightParaLinearMap.id H).adjoint = ContinuousRightParaLinearMap.id H := by
  ext x
  simp [ContinuousRightParaLinearMap.adjoint_apply]

/-- The bundled adjoint of `leftMulCLM H p` equals `leftMulCLM H (star p)`. -/
@[simp]
theorem paraAdjoint_octSMulLeftCLM (p : DivisionOctonionReal) :
    (leftMulCLM H p).adjoint = leftMulCLM H (star p) := by
  ext y
  rw [ContinuousRightParaLinearMap.adjoint_apply, toContinuousLinearMap_leftMulCLM,
    octSMulLeftCLM_paraAdjoint, octSMulLeftCLM_apply, leftMulCLM_apply]

end SelfEndomorphisms

end CoreProperties

end Papers.arxiv_2512_04707
