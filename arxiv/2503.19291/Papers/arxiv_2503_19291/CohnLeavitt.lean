module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.BaseChange
public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Family
public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Paths
public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Universal
public import Mathlib.Algebra.Star.StarAlgHom
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Doubled Path Algebra, Cohn Path Algebra, and Leavitt Path Algebra

This module constructs the doubled path algebra `DoubledPathAlgebra R E`, the Cohn path algebra
`CohnPathAlgebra R E` ($C_R(E)$), and the Leavitt path algebra `LeavittPathAlgebra R E` ($L_R(E)$)
of an arbitrary directed graph `E` (`[Quiver.{v} E]`, with no finiteness assumption on vertices or
edges) over a commutative ring `R`, following the paper's left-to-right path concatenation
convention (`s(e) e = e r(e) = e`, `e^* f = \delta_{e, f} r(e)`, and
`v = \sum_{e \in s^{-1}(v)} e e^*` at regular vertices `v`), equipped with the standard
$R$-linear path-reversal involution fixing `R`.

## Main declarations

* `Papers.arxiv_2503_19291.IsStarModuleIdeal`: predicate on two-sided ideals of non-unital
  star `R`-algebras inducing quotient `Module R` and `StarRing` structures.
* `Papers.arxiv_2503_19291.DoubledPathAlgebra`: doubled path algebra with left-to-right path
  concatenation, scalar-fixing path-reversal involution, and universal non-unital `R`-algebra lift.
* `Papers.arxiv_2503_19291.CohnPathAlgebra`, `Papers.arxiv_2503_19291.cohnVertex`,
  `Papers.arxiv_2503_19291.cohnEdge`, `Papers.arxiv_2503_19291.cohnGhostEdge`,
  `Papers.arxiv_2503_19291.cohnPath`, `Papers.arxiv_2503_19291.cohnGhostPath`,
  `Papers.arxiv_2503_19291.CohnPathAlgebra.liftNonUnitalAlgHom`: the Cohn path algebra $C_R(E)$
  and its universal property.
* `Papers.arxiv_2503_19291.LeavittPathAlgebra`, `Papers.arxiv_2503_19291.leavittVertex`,
  `Papers.arxiv_2503_19291.leavittEdge`, `Papers.arxiv_2503_19291.leavittGhostEdge`,
  `Papers.arxiv_2503_19291.leavittPath`, `Papers.arxiv_2503_19291.leavittGhostPath`,
  `Papers.arxiv_2503_19291.LeavittPathAlgebra.liftNonUnitalAlgHom`: the Leavitt path algebra
  $L_R(E)$ and its universal property.
* `Papers.arxiv_2503_19291.ckElement`, `Papers.arxiv_2503_19291.ckIdeal`,
  `Papers.arxiv_2503_19291.cohnToLeavitt`,
  `Papers.arxiv_2503_19291.leavittStarAlgEquivCohnQuot`: the regular-vertex `(CK2)` ideal
  $I \triangleleft C_R(E)$ and the canonical $*$-algebra isomorphism $L_R(E) \cong C_R(E) / I$.

## Source correspondence

* `\label{definition_1.1}` (and unlabelled Definition 1.2): `LeavittPathAlgebra`,
  `CohnPathAlgebra`, `leavittVertex`, `leavittEdge`, `leavittGhostEdge`, `cohnVertex`, `cohnEdge`,
  `cohnGhostEdge`.
* `\label{Remark_1}`: `ckElement`, `ckIdeal`, `cohnToLeavitt`, `leavittStarAlgEquivCohnQuot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver MulOpposite

universe u v w z

/-! ### 1. Quotients of non-unital star `R`-algebras by scalar- and star-closed two-sided ideals -/

section NonUnitalQuotientInfra

/-- A two-sided ideal `I` of a non-unital `R`-algebra `A` closed under scalar multiplication and
`star`. -/
class IsStarModuleIdeal (R : outParam (Type w)) {A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [Star A] (I : TwoSidedIdeal A) : Prop where
  /-- Closure under scalar multiplication by `R`. -/
  smul_mem : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I
  /-- Closure under the `star` operation. -/
  star_mem : ∀ {x : A}, x ∈ I → star x ∈ I

section QuotientModule

variable {R : Type w} {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [Star A] (I : TwoSidedIdeal A) [IsStarModuleIdeal R I]

/-- `R`-scalar action on `A ⧸ I` for a scalar-closed two-sided ideal `I`. -/
instance instSMulTwoSidedQuotient : SMul R (A ⧸ I) where
  smul r := Quotient.map' (r • ·) fun a b hab ↦ by
    rw [TwoSidedIdeal.quotientRel_def] at hab ⊢
    rw [← smul_sub]
    exact IsStarModuleIdeal.smul_mem r hab

@[simp] theorem twoSidedQuotient_mk_smul (r : R) (a : A) :
    r • TwoSidedIdeal.Quotient.mk I a = TwoSidedIdeal.Quotient.mk I (r • a) := by
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk,
    ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  rfl

/-- `R`-module structure on `A ⧸ I` for a scalar-closed two-sided ideal `I`. -/
noncomputable instance instModuleTwoSidedQuotient : Module R (A ⧸ I) where
  one_smul x := TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, one_smul]
  mul_smul r s x := TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, twoSidedQuotient_mk_smul, twoSidedQuotient_mk_smul, mul_smul]
  smul_zero r := by
    rw [← map_zero (TwoSidedIdeal.Quotient.mk I), twoSidedQuotient_mk_smul, smul_zero]
  smul_add r x y := TwoSidedIdeal.Quotient.induction_on x fun a ↦
    TwoSidedIdeal.Quotient.induction_on y fun b ↦ by
      rw [← map_add, twoSidedQuotient_mk_smul, smul_add, map_add, twoSidedQuotient_mk_smul,
        twoSidedQuotient_mk_smul]
  add_smul r s x := TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, twoSidedQuotient_mk_smul, twoSidedQuotient_mk_smul, add_smul,
      map_add]
  zero_smul x := TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, zero_smul, map_zero]

/-- `IsScalarTower` instance on `A ⧸ I` inherited from `A`. -/
instance instIsScalarTowerTwoSidedQuotient [IsScalarTower R A A] :
    IsScalarTower R (A ⧸ I) (A ⧸ I) where
  smul_assoc r x y := TwoSidedIdeal.Quotient.induction_on x fun a ↦
    TwoSidedIdeal.Quotient.induction_on y fun b ↦ by
      simp only [smul_eq_mul, twoSidedQuotient_mk_smul]
      rw [← map_mul (TwoSidedIdeal.Quotient.mk I), smul_mul_assoc,
        ← map_mul (TwoSidedIdeal.Quotient.mk I), twoSidedQuotient_mk_smul]

/-- `SMulCommClass` instance on `A ⧸ I` inherited from `A`. -/
instance instSMulCommClassTwoSidedQuotient [SMulCommClass R A A] :
    SMulCommClass R (A ⧸ I) (A ⧸ I) where
  smul_comm r x y := TwoSidedIdeal.Quotient.induction_on x fun a ↦
    TwoSidedIdeal.Quotient.induction_on y fun b ↦ by
      simp only [smul_eq_mul, twoSidedQuotient_mk_smul]
      rw [← map_mul (TwoSidedIdeal.Quotient.mk I), ← map_mul (TwoSidedIdeal.Quotient.mk I),
        mul_smul_comm, twoSidedQuotient_mk_smul]

end QuotientModule

section QuotientStar

variable {R : Type w} {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [StarRing A] (I : TwoSidedIdeal A) [IsStarModuleIdeal R I]

/-- `Star` operation on `A ⧸ I` for a star-closed two-sided ideal `I`. -/
instance instStarTwoSidedQuotient : _root_.Star (A ⧸ I) where
  star := Quotient.map' star fun a b hab ↦ by
    rw [TwoSidedIdeal.quotientRel_def] at hab ⊢
    rw [← star_sub]; exact IsStarModuleIdeal.star_mem (R := R) hab

@[simp] theorem twoSidedQuotient_mk_star (a : A) :
    star (TwoSidedIdeal.Quotient.mk I a) = TwoSidedIdeal.Quotient.mk I (star a) := by
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk,
    ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  rfl

/-- `StarRing` structure on `A ⧸ I` for a star-closed two-sided ideal `I`. -/
instance instStarRingTwoSidedQuotient : StarRing (A ⧸ I) where
  star_involutive x := TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_star, twoSidedQuotient_mk_star, star_star]
  star_mul x y := TwoSidedIdeal.Quotient.induction_on x fun a ↦
    TwoSidedIdeal.Quotient.induction_on y fun b ↦ by
      rw [← map_mul, twoSidedQuotient_mk_star, star_mul, map_mul, twoSidedQuotient_mk_star,
        twoSidedQuotient_mk_star]
  star_add x y := TwoSidedIdeal.Quotient.induction_on x fun a ↦
    TwoSidedIdeal.Quotient.induction_on y fun b ↦ by
      rw [← map_add, twoSidedQuotient_mk_star, star_add, map_add, twoSidedQuotient_mk_star,
        twoSidedQuotient_mk_star]

end QuotientStar

end NonUnitalQuotientInfra

/-! ### 2. Doubled path algebra with left-to-right multiplication and scalar-fixing involution -/

/-- The doubled path algebra `(TauCeti.pathAlgebra R (Symmetrify E))ᵐᵒᵖ` of an arbitrary quiver
`E` over `R`, whose opposite multiplication concatenates paths from left to right. -/
abbrev DoubledPathAlgebra (R : Type w) (E : Type u) [Zero R] [Quiver.{v} E] : Type (max u v w) :=
  (TauCeti.pathAlgebra R (Symmetrify E))ᵐᵒᵖ

namespace DoubledPathAlgebra

section RingAndStar

variable {R : Type w} {E : Type u} [CommRing R] [Quiver.{v} E]

theorem op_sum_univ {ι : Type*} [Fintype ι]
    (f : ι → TauCeti.pathAlgebra R (Symmetrify E)) :
    op (∑ i : ι, f i) = ∑ i : ι, op (f i) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, op_add, ih]

private noncomputable def revPathAlg (f : TauCeti.pathAlgebra R (Symmetrify E)) :
    TauCeti.pathAlgebra R (Symmetrify E) :=
  ((TauCeti.pathAlgebraBasis R (Symmetrify E)).repr f).sum fun x c ↦
    TauCeti.PathAlgebra.single x.reverse c

private theorem revPathAlg_single (x : TauCeti.Quiver.TotalPath (Symmetrify E)) (c : R) :
    revPathAlg (TauCeti.PathAlgebra.single x c) = TauCeti.PathAlgebra.single x.reverse c := by
  rw [revPathAlg, TauCeti.pathAlgebraBasis_repr_single, Finsupp.sum_single_index (by simp)]

private theorem revPathAlg_zero : revPathAlg (0 : TauCeti.pathAlgebra R (Symmetrify E)) = 0 := by
  rw [revPathAlg, map_zero, Finsupp.sum_zero_index]

private theorem revPathAlg_add (f g : TauCeti.pathAlgebra R (Symmetrify E)) :
    revPathAlg (f + g) = revPathAlg f + revPathAlg g := by
  rw [revPathAlg, revPathAlg, revPathAlg, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ TauCeti.PathAlgebra.single_add _ _ _)

private theorem revPathAlg_smul (r : R) (f : TauCeti.pathAlgebra R (Symmetrify E)) :
    revPathAlg (r • f) = r • revPathAlg f := by
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => simp [revPathAlg_zero]
  | add f g hf hg => rw [smul_add, revPathAlg_add, hf, hg, revPathAlg_add, smul_add]
  | single x c =>
    rw [TauCeti.PathAlgebra.smul_single, revPathAlg_single, revPathAlg_single,
      TauCeti.PathAlgebra.smul_single]

private theorem revPathAlg_involutive (f : TauCeti.pathAlgebra R (Symmetrify E)) :
    revPathAlg (revPathAlg f) = f := by
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => rw [revPathAlg_zero, revPathAlg_zero]
  | add f g hf hg => rw [revPathAlg_add, revPathAlg_add, hf, hg]
  | single x c =>
    rw [revPathAlg_single, revPathAlg_single, TauCeti.Quiver.TotalPath.reverse_reverse]

private theorem revPathAlg_mul (f g : TauCeti.pathAlgebra R (Symmetrify E)) :
    revPathAlg (f * g) = revPathAlg g * revPathAlg f := by
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => simp [revPathAlg_zero]
  | add f₁ f₂ hf₁ hf₂ => rw [add_mul, revPathAlg_add, revPathAlg_add, mul_add, hf₁, hf₂]
  | single x a =>
    induction g using TauCeti.PathAlgebra.induction_linear with
    | zero => simp [revPathAlg_zero]
    | add g₁ g₂ hg₁ hg₂ => rw [mul_add, revPathAlg_add, revPathAlg_add, add_mul, hg₁, hg₂]
    | single y b =>
      rw [TauCeti.PathAlgebra.single_mul_single, revPathAlg_single, revPathAlg_single,
        TauCeti.PathAlgebra.single_mul_single, ← TauCeti.Quiver.TotalPath.map_reverse_mul?]
      cases x.mul? y with
      | none => simp [revPathAlg_zero]
      | some z => simp [revPathAlg_single, mul_comm a b]

private theorem revPathAlg_ofPath (x : TauCeti.Quiver.TotalPath (Symmetrify E)) :
    revPathAlg (TauCeti.PathAlgebra.ofPath x : TauCeti.pathAlgebra R (Symmetrify E)) =
      TauCeti.PathAlgebra.ofPath x.reverse := by
  rw [TauCeti.PathAlgebra.ofPath_eq_single, revPathAlg_single,
    ← TauCeti.PathAlgebra.ofPath_eq_single]

private theorem revPathAlg_vertexIdempotent (v : Symmetrify E) :
    revPathAlg (TauCeti.PathAlgebra.vertexIdempotent R v) =
      TauCeti.PathAlgebra.vertexIdempotent R v := by
  rw [TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath, revPathAlg_ofPath,
    TauCeti.Quiver.TotalPath.reverse_mk, Path.reverse,
    ← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]

private theorem revPathAlg_ofArrow {a b : Symmetrify E} (e : a ⟶ b) :
    revPathAlg (TauCeti.PathAlgebra.ofArrow e : TauCeti.pathAlgebra R (Symmetrify E)) =
      TauCeti.PathAlgebra.ofArrow (Quiver.reverse e) := by
  rw [TauCeti.PathAlgebra.ofArrow_eq_ofPath, revPathAlg_ofPath,
    TauCeti.Quiver.TotalPath.reverse_mk, Path.reverse_toPath,
    ← TauCeti.PathAlgebra.ofArrow_eq_ofPath]

/-- Scalar-fixing path-reversal `StarRing` structure on `DoubledPathAlgebra R E`. -/
noncomputable instance instStarRing : StarRing (DoubledPathAlgebra R E) where
  star x := op (((TauCeti.pathAlgebraBasis R (Symmetrify E)).repr (unop x)).sum fun y c ↦
    TauCeti.PathAlgebra.single y.reverse c)
  star_involutive := by exact fun x ↦ congrArg op (revPathAlg_involutive (unop x))
  star_mul := by exact fun x y ↦ congrArg op (revPathAlg_mul (unop y) (unop x))
  star_add := by exact fun x y ↦ congrArg op (revPathAlg_add (unop x) (unop y))

private theorem star_eq_op_revPathAlg (x : DoubledPathAlgebra R E) :
    star x = op (revPathAlg (unop x)) := rfl

/-- The standard involution on `DoubledPathAlgebra R E` is `R`-linear (`star (r • x) = r • star x`)
without requiring a `StarRing` instance on `R`. -/
@[simp, grind =] theorem star_smul_ring (r : R) (x : DoubledPathAlgebra R E) :
    star (r • x) = r • star x := by
  rw [star_eq_op_revPathAlg, star_eq_op_revPathAlg, unop_smul, revPathAlg_smul, op_smul]

/-- Every element of `DoubledPathAlgebra R E` admits a left local unit idempotent. -/
theorem exists_left_local_unit (x : DoubledPathAlgebra R E) :
    ∃ u : DoubledPathAlgebra R E, u * x = x := by
  classical
  let f : TauCeti.pathAlgebra R (Symmetrify E) := unop x
  let S : Finset (Symmetrify E) :=
    ((TauCeti.pathAlgebraBasis R (Symmetrify E)).repr f).support.image Sigma.fst
  refine ⟨op (∑ v ∈ S, TauCeti.PathAlgebra.vertexIdempotent R v), ?_⟩
  suffices f * ∑ v ∈ S, TauCeti.PathAlgebra.vertexIdempotent R v = f by
    exact congrArg op this
  have hmem : ∀ y ∈ ((TauCeti.pathAlgebraBasis R (Symmetrify E)).repr f).support, y.1 ∈ S :=
    fun y hy ↦ Finset.mem_image_of_mem Sigma.fst hy
  have hf : f = ((TauCeti.pathAlgebraBasis R (Symmetrify E)).repr f).sum
      TauCeti.PathAlgebra.single := by
    conv_lhs => rw [← (TauCeti.pathAlgebraBasis R (Symmetrify E)).linearCombination_repr f]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun y _ ↦ ?_
    rw [TauCeti.coe_pathAlgebraBasis, ← TauCeti.PathAlgebra.single_eq_smul_ofPath]
  rw [hf, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single y.1]
  · exact TauCeti.PathAlgebra.single_mul_vertexIdempotent y _
  · intro v _ hvy
    rw [TauCeti.PathAlgebra.vertexIdempotent_eq_single]
    exact TauCeti.PathAlgebra.single_mul_single_of_not_composable
      (y := ⟨v, v, Path.nil⟩) hvy _ 1
  · intro hyS; exact absurd (hmem y hy) hyS

/-- Every two-sided ideal of `DoubledPathAlgebra R E` is closed under `R`-scalar multiplication. -/
theorem smul_mem_twoSidedIdeal (I : TwoSidedIdeal (DoubledPathAlgebra R E)) (r : R)
    {x : DoubledPathAlgebra R E} (hx : x ∈ I) : r • x ∈ I := by
  obtain ⟨u, hu⟩ := exists_left_local_unit x
  have hru : r • x = (r • u) * x := by rw [smul_mul_assoc, hu]
  rw [hru]; exact I.mul_mem_left (r • u) x hx

end RingAndStar

section Generators

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Vertex generator `v` in `DoubledPathAlgebra R E`. -/
noncomputable def vertex (v : E) : DoubledPathAlgebra R E :=
  op (TauCeti.doubledVertexIdempotent R v)
/-- Real-edge generator `e` in `DoubledPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def edge {u v : E} (e : u ⟶ v) : DoubledPathAlgebra R E :=
  op (TauCeti.doubledRealArrow R e)
/-- Ghost-edge generator `e*` in `DoubledPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def ghostEdge {u v : E} (e : u ⟶ v) : DoubledPathAlgebra R E :=
  op (TauCeti.doubledGhostArrow R e)
/-- Positive path element in `DoubledPathAlgebra R E` for `p : Path u v`. -/
noncomputable def path {u v : E} (p : Path u v) : DoubledPathAlgebra R E :=
  op (TauCeti.doubledRealPath R p)
/-- Ghost path element `p*` in `DoubledPathAlgebra R E` for `p : Path u v`. -/
noncomputable def ghostPath {u v : E} (p : Path u v) : DoubledPathAlgebra R E :=
  op (TauCeti.doubledGhostPath R p)

theorem vertex_def (v : E) : vertex R v = op (TauCeti.doubledVertexIdempotent R v) := rfl
theorem edge_def {u v : E} (e : u ⟶ v) : edge R e = op (TauCeti.doubledRealArrow R e) := rfl
theorem ghostEdge_def {u v : E} (e : u ⟶ v) :
    ghostEdge R e = op (TauCeti.doubledGhostArrow R e) := rfl

@[simp] theorem vertex_mul_self (v : E) : vertex R v * vertex R v = vertex R v := by
  rw [vertex, ← op_mul, TauCeti.doubledVertexIdempotent_mul_self]
@[simp] theorem vertex_mul_of_ne {u v : E} (h : u ≠ v) :
    vertex R u * vertex R v = 0 := by
  rw [vertex, vertex, ← op_mul, TauCeti.doubledVertexIdempotent_mul_of_ne R h.symm, op_zero]
@[simp] theorem vertex_mul_edge {u v : E} (e : u ⟶ v) :
    vertex R u * edge R e = edge R e := by
  rw [vertex, edge, ← op_mul, TauCeti.doubledRealArrow_mul_doubledVertexIdempotent]
@[simp] theorem edge_mul_vertex {u v : E} (e : u ⟶ v) :
    edge R e * vertex R v = edge R e := by
  rw [vertex, edge, ← op_mul, TauCeti.doubledVertexIdempotent_mul_doubledRealArrow]
@[simp] theorem vertex_mul_ghostEdge {u v : E} (e : u ⟶ v) :
    vertex R v * ghostEdge R e = ghostEdge R e := by
  rw [vertex, ghostEdge, ← op_mul, TauCeti.doubledGhostArrow_mul_doubledVertexIdempotent]
@[simp] theorem ghostEdge_mul_vertex {u v : E} (e : u ⟶ v) :
    ghostEdge R e * vertex R u = ghostEdge R e := by
  rw [vertex, ghostEdge, ← op_mul, TauCeti.doubledVertexIdempotent_mul_doubledGhostArrow]

@[simp] theorem path_nil (v : E) : path R (Path.nil : Path v v) = vertex R v := by
  rw [path, TauCeti.doubledRealPath_nil, vertex]
@[simp] theorem ghostPath_nil (v : E) : ghostPath R (Path.nil : Path v v) = vertex R v := by
  rw [ghostPath, TauCeti.doubledGhostPath_nil, vertex]
@[simp] theorem path_toPath {u v : E} (e : u ⟶ v) : path R e.toPath = edge R e := by
  rw [path, TauCeti.doubledRealPath_toPath, edge]
@[simp] theorem ghostPath_toPath {u v : E} (e : u ⟶ v) :
    ghostPath R e.toPath = ghostEdge R e := by
  rw [ghostPath, TauCeti.doubledGhostPath_toPath, ghostEdge]
@[simp] theorem path_comp {u v w : E} (p : Path u v) (q : Path v w) :
    path R (p.comp q) = path R p * path R q := by
  rw [path, path, path, TauCeti.doubledRealPath_comp, op_mul]
@[simp] theorem ghostPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    ghostPath R (p.comp q) = ghostPath R q * ghostPath R p := by
  rw [ghostPath, ghostPath, ghostPath, TauCeti.doubledGhostPath_comp, op_mul]
@[simp] theorem path_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    path R (p.cons e) = path R p * edge R e := by
  rw [← Path.comp_toPath_eq_cons, path_comp, path_toPath]
@[simp] theorem ghostPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    ghostPath R (p.cons e) = ghostEdge R e * ghostPath R p := by
  rw [← Path.comp_toPath_eq_cons, ghostPath_comp, ghostPath_toPath]

@[simp] theorem star_vertex (v : E) : star (vertex R v) = vertex R v := by
  rw [vertex, star_eq_op_revPathAlg, unop_op, TauCeti.doubledVertexIdempotent_def,
    revPathAlg_vertexIdempotent]
@[simp] theorem star_edge {u v : E} (e : u ⟶ v) : star (edge R e) = ghostEdge R e := by
  rw [edge, ghostEdge, star_eq_op_revPathAlg, unop_op, TauCeti.doubledRealArrow_def,
    TauCeti.doubledGhostArrow_def, revPathAlg_ofArrow]
@[simp] theorem star_ghostEdge {u v : E} (e : u ⟶ v) : star (ghostEdge R e) = edge R e := by
  rw [← star_edge, star_star]
@[simp] theorem star_path {u v : E} (p : Path u v) : star (path R p) = ghostPath R p := by
  induction p with
  | nil => rw [path_nil, ghostPath_nil, star_vertex]
  | cons p e ih => rw [path_cons, ghostPath_cons, star_mul, star_edge, ih]
@[simp] theorem star_ghostPath {u v : E} (p : Path u v) : star (ghostPath R p) = path R p := by
  rw [← star_path, star_star]

end Generators

section UniversalNonUnital

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]
variable {B : Type z} [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Evaluates a doubled-quiver arrow in `B`, dispatching `.inl e` to `real e` and `.inr e` to
`ghost e`. -/
def evalDoubledArrow (real : ∀ {u v : E}, (u ⟶ v) → B)
    (ghost : ∀ {u v : E}, (u ⟶ v) → B) {i j : Symmetrify E} : (i ⟶ j) → B
  | .inl e => real e
  | .inr e => ghost e

/-- Evaluates a path in `Symmetrify E` in `B` by left-to-right multiplication starting from the
source vertex image `vert i`. -/
def evalDoubledPath (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    {i : Symmetrify E} : ∀ {j : Symmetrify E}, Path i j → B
  | _, .nil => vert i
  | _, .cons p b => evalDoubledPath vert real ghost p * evalDoubledArrow real ghost b

private theorem vertex_mul_evalDoubledPath (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    {i j : Symmetrify E} (p : Path i j) :
    vert i * evalDoubledPath vert real ghost p = evalDoubledPath vert real ghost p := by
  induction p with
  | nil => exact hidem i
  | cons p b ih =>
    dsimp only [evalDoubledPath]
    rw [← mul_assoc, ih]

private theorem evalDoubledPath_mul_vertex (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    {i j : Symmetrify E} (p : Path i j) :
    evalDoubledPath vert real ghost p * vert j = evalDoubledPath vert real ghost p := by
  cases p with
  | nil => exact hidem i
  | cons p b =>
    dsimp only [evalDoubledPath]
    rw [mul_assoc]
    rcases b with e | e
    · exact congrArg (evalDoubledPath vert real ghost p * ·) (hvr e)
    · exact congrArg (evalDoubledPath vert real ghost p * ·) (hgr e)

theorem evalDoubledPath_comp (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    {i j l : Symmetrify E} (p : Path i j) (q : Path j l) :
    evalDoubledPath vert real ghost (p.comp q) =
      evalDoubledPath vert real ghost p * evalDoubledPath vert real ghost q := by
  induction q with
  | nil =>
    exact (evalDoubledPath_mul_vertex vert real ghost hidem hvr hgr p).symm
  | cons q b ih =>
    rw [Path.comp_cons]
    dsimp only [evalDoubledPath]
    rw [ih, mul_assoc]

theorem evalDoubledPath_mul_of_ne (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    {i j l m : Symmetrify E} (p : Path i j) (q : Path l m) (h : j ≠ l) :
    evalDoubledPath vert real ghost p * evalDoubledPath vert real ghost q = 0 := by
  rw [← evalDoubledPath_mul_vertex vert real ghost hidem hvr hgr p,
    ← vertex_mul_evalDoubledPath vert real ghost hidem q,
    mul_assoc, ← mul_assoc (vert j), hortho h, zero_mul, mul_zero]

/-- Universal non-unital `R`-algebra lift out of `DoubledPathAlgebra R E` from generators
satisfying `(V)` and right-target absorption of `(E1)` and `(E2)` under left-to-right
multiplication. -/
noncomputable def liftNonUnitalAlgHom (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e) :
    DoubledPathAlgebra R E →ₙₐ[R] B :=
  let φop : TauCeti.pathAlgebra R (Symmetrify E) →ₙₐ[R] Bᵐᵒᵖ :=
    TauCeti.PathAlgebra.liftNonUnitalAlgHom R
      (fun x ↦ op (evalDoubledPath vert real ghost x.2.2))
      (fun p q ↦ by
        rw [← op_mul, evalDoubledPath_comp vert real ghost hidem hvr hgr q p])
      (fun {x y} h ↦ by
        rw [← op_mul, evalDoubledPath_mul_of_ne vert real ghost hidem hortho hvr hgr
          y.2.2 x.2.2 h, op_zero])
  { toFun x := unop (φop (unop x))
    map_smul' r x := by
      change unop (φop (r • unop x)) = r • unop (φop (unop x))
      rw [map_smul, unop_smul]
    map_zero' := by change unop (φop 0) = 0; rw [map_zero, unop_zero]
    map_add' x y := by
      change unop (φop (unop x + unop y)) = unop (φop (unop x)) + unop (φop (unop y))
      rw [map_add, unop_add]
    map_mul' x y := by
      change unop (φop (unop y * unop x)) = unop (φop (unop x)) * unop (φop (unop y))
      rw [map_mul, unop_mul] }

@[simp] theorem liftNonUnitalAlgHom_vertex (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e) (v : E) :
    liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr (vertex R v) = vert v := by
  change unop (TauCeti.PathAlgebra.liftNonUnitalAlgHom R _ _ _
    (TauCeti.doubledVertexIdempotent R v)) = vert v
  rw [TauCeti.doubledVertexIdempotent_def, TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]
  rfl

/-- Action of `DoubledPathAlgebra.liftNonUnitalAlgHom` on a real edge `edge R e` when left-source
absorption `vert u * real e = real e` holds. -/
theorem liftNonUnitalAlgHom_edge (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e) {u v : E} (e : u ⟶ v) :
    liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr (edge R e) = real e := by
  change unop (TauCeti.PathAlgebra.liftNonUnitalAlgHom R _ _ _
    (TauCeti.doubledRealArrow R e)) = real e
  rw [TauCeti.doubledRealArrow_def, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]
  change vert u * real e = real e
  exact hvl e

/-- Action of `DoubledPathAlgebra.liftNonUnitalAlgHom` on a ghost edge `ghostEdge R e` when
left-range absorption `vert v * ghost e = ghost e` holds. -/
theorem liftNonUnitalAlgHom_ghostEdge (vert : E → B)
    (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e) {u v : E} (e : u ⟶ v) :
    liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr (ghostEdge R e) = ghost e := by
  change unop (TauCeti.PathAlgebra.liftNonUnitalAlgHom R _ _ _
    (TauCeti.doubledGhostArrow R e)) = ghost e
  rw [TauCeti.doubledGhostArrow_def, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.liftNonUnitalAlgHom_ofPath]
  change vert v * ghost e = ghost e
  exact hgl e

end UniversalNonUnital

section HomExt

variable {R : Type w} {E : Type u} {B : Type z} [CommRing R] [Quiver.{v} E]
variable [NonUnitalRing B] [Module R B]

/-- Two non-unital `R`-algebra homomorphisms out of `DoubledPathAlgebra R E` are equal if they
agree on all vertex, real-edge, and ghost-edge generators. -/
theorem nonUnitalAlgHom_ext {φ ψ : DoubledPathAlgebra R E →ₙₐ[R] B}
    (hv : ∀ v : E, φ (vertex R v) = ψ (vertex R v))
    (he : ∀ {u v : E} (e : u ⟶ v), φ (edge R e) = ψ (edge R e))
    (hg : ∀ {u v : E} (e : u ⟶ v), φ (ghostEdge R e) = ψ (ghostEdge R e)) : φ = ψ := by
  ext x
  obtain ⟨f, rfl⟩ : ∃ f, op f = x := ⟨unop x, rfl⟩
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => rw [op_zero, map_zero, map_zero]
  | add f g hf hg' => rw [op_add, map_add, map_add, hf, hg']
  | single y c =>
    rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, op_smul, map_smul, map_smul]
    congr 1
    obtain ⟨a, b, p⟩ := y
    induction p with
    | nil =>
      rw [← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
      have ha : op (TauCeti.PathAlgebra.vertexIdempotent R a) =
          vertex R (show E from a) := by
        rw [vertex_def, TauCeti.doubledVertexIdempotent_def]; rfl
      rw [ha]; exact hv a
    | @cons b' c' p' arr ih =>
      rw [← TauCeti.PathAlgebra.ofArrow_mul_ofPath, op_mul, map_mul, map_mul, ih]
      congr 1
      rcases arr with e | e
      · let u : E := b'; let v : E := c'; let e' : u ⟶ v := e
        have he' : op (TauCeti.PathAlgebra.ofArrow (Sum.inl e : b' ⟶ c')) = edge R e' := by
          rw [edge_def, TauCeti.doubledRealArrow_def]; rfl
        rw [he']; exact he e'
      · let u : E := c'; let v : E := b'; let e' : u ⟶ v := e
        have hg' : op (TauCeti.PathAlgebra.ofArrow (Sum.inr e : b' ⟶ c')) = ghostEdge R e' := by
          rw [ghostEdge_def, TauCeti.doubledGhostArrow_def]; rfl
        rw [hg']; exact hg e'

end HomExt

end DoubledPathAlgebra

/-! ### 3. Cohn and Leavitt path algebras, universal properties, and Remark 1 -/

section CohnAndLeavittDefs

variable (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E]

/-- Generating set of `(CK1)` relators `e* e - r(e)` and `e* f` (`e ≠ f` with shared source) in
`DoubledPathAlgebra R E`. -/
def cohnRelatorSet : Set (DoubledPathAlgebra R E) :=
  {r | (∃ (u v : E) (e : u ⟶ v), r = op (TauCeti.ckOneDiagRelator R e)) ∨
    (∃ (u v v' : E) (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ ∧ r = op (TauCeti.ckOneOffDiagRelator R f e))}

/-- Generating set of `(CK1)` and `(CK2)` relators in `DoubledPathAlgebra R E`. -/
def leavittRelatorSet : Set (DoubledPathAlgebra R E) :=
  cohnRelatorSet R E ∪
    {r | ∃ (u : E) (hu : IsRegularVertex u), r = op (TauCeti.ckTwoRelator R u hu)}

/-- The two-sided `(CK1)` ideal in `DoubledPathAlgebra R E` defining $C_R(E)$. -/
noncomputable def cohnRelIdeal : TwoSidedIdeal (DoubledPathAlgebra R E) :=
  TwoSidedIdeal.span (cohnRelatorSet R E)

/-- The two-sided `(CK1) + (CK2)` ideal in `DoubledPathAlgebra R E` defining $L_R(E)$. -/
noncomputable def leavittRelIdeal : TwoSidedIdeal (DoubledPathAlgebra R E) :=
  TwoSidedIdeal.span (leavittRelatorSet R E)

private theorem star_mem_cohnRelatorSet {r : DoubledPathAlgebra R E}
    (hr : r ∈ cohnRelatorSet R E) : star r ∈ cohnRelatorSet R E := by
  rcases hr with ⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, hef, rfl⟩
  · refine Or.inl ⟨u, v, e, ?_⟩
    rw [TauCeti.ckOneDiagRelator_def, ← TauCeti.doubledRealArrow_mul_doubledGhostArrow_self,
      op_sub, op_mul, ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
      ← DoubledPathAlgebra.vertex_def, star_sub, star_mul, DoubledPathAlgebra.star_edge,
      DoubledPathAlgebra.star_ghostEdge, DoubledPathAlgebra.star_vertex]
  · refine Or.inr ⟨u, v', v, f, e, hef.symm, ?_⟩
    rw [TauCeti.ckOneOffDiagRelator_def, TauCeti.ckOneOffDiagRelator_def, op_mul, op_mul,
      ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
      ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def, star_mul,
      DoubledPathAlgebra.star_edge, DoubledPathAlgebra.star_ghostEdge]

private theorem star_ckTwoRelator_op (u : E) (hu : IsRegularVertex u) :
    star (op (TauCeti.ckTwoRelator R u hu) : DoubledPathAlgebra R E) =
      op (TauCeti.ckTwoRelator R u hu) := by
  let _ : Fintype (Star u) := @Fintype.ofFinite (Star u) hu.2
  rw [TauCeti.ckTwoRelator_eq_sub_sum, op_sub, DoubledPathAlgebra.op_sum_univ]
  have hterm : ∀ s : Star u,
      (op (TauCeti.tailBacktrackElem R s.2) : DoubledPathAlgebra R E) =
        DoubledPathAlgebra.edge R s.2 * DoubledPathAlgebra.ghostEdge R s.2 := fun s ↦ by
    rw [← TauCeti.doubledGhostArrow_mul_doubledRealArrow_self, op_mul,
      DoubledPathAlgebra.edge_def, DoubledPathAlgebra.ghostEdge_def]
  simp_rw [hterm, ← DoubledPathAlgebra.vertex_def]
  rw [star_sub, DoubledPathAlgebra.star_vertex, star_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_mul, DoubledPathAlgebra.star_ghostEdge, DoubledPathAlgebra.star_edge]

/-- Scalar- and star-closure instance for `cohnRelIdeal R E`. -/
instance instIsStarModuleIdealCohnRel : IsStarModuleIdeal R (cohnRelIdeal R E) where
  smul_mem := DoubledPathAlgebra.smul_mem_twoSidedIdeal (cohnRelIdeal R E)
  star_mem {x} hx := by
    rw [cohnRelIdeal] at hx ⊢
    induction hx using TwoSidedIdeal.span_induction with
    | mem r hr => exact TwoSidedIdeal.subset_span (star_mem_cohnRelatorSet R E hr)
    | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact TwoSidedIdeal.add_mem _ ha hb
    | neg a _ ha => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ ha
    | left_absorb a b _ hb => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hb
    | right_absorb b a _ ha => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha

/-- Scalar- and star-closure instance for `leavittRelIdeal R E`. -/
instance instIsStarModuleIdealLeavittRel : IsStarModuleIdeal R (leavittRelIdeal R E) where
  smul_mem := DoubledPathAlgebra.smul_mem_twoSidedIdeal (leavittRelIdeal R E)
  star_mem {x} hx := by
    rw [leavittRelIdeal] at hx ⊢
    induction hx using TwoSidedIdeal.span_induction with
    | mem r hr =>
      rcases hr with hcohn | ⟨u, hu, rfl⟩
      · exact TwoSidedIdeal.subset_span (Or.inl (star_mem_cohnRelatorSet R E hcohn))
      · rw [star_ckTwoRelator_op]; exact TwoSidedIdeal.subset_span (Or.inr ⟨u, hu, rfl⟩)
    | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact TwoSidedIdeal.add_mem _ ha hb
    | neg a _ ha => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ ha
    | left_absorb a b _ hb => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hb
    | right_absorb b a _ ha => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha

/-- The **Cohn path algebra** $C_R(E)$ of an arbitrary directed graph `E` over a commutative ring
`R`, presented by vertex idempotents `v`, edges `e`, and ghost edges `e*` subject to `(V)`,
`(E1)`, `(E2)`, and `(CK1)` under left-to-right path multiplication. -/
abbrev CohnPathAlgebra : Type (max u v w) :=
  DoubledPathAlgebra R E ⧸ cohnRelIdeal R E

/-- The **Leavitt path algebra** $L_R(E)$ of an arbitrary directed graph `E` over a commutative
ring `R`, presented by vertex idempotents `v`, edges `e`, and ghost edges `e*` subject to `(V)`,
`(E1)`, `(E2)`, `(CK1)`, and `(CK2)` under left-to-right path multiplication. -/
abbrev LeavittPathAlgebra : Type (max u v w) :=
  DoubledPathAlgebra R E ⧸ leavittRelIdeal R E

/-- The standard involution on `CohnPathAlgebra R E` fixes scalars in `R`. -/
@[simp, grind =] theorem CohnPathAlgebra.star_smul_ring (r : R) (x : CohnPathAlgebra R E) :
    star (r • x) = r • star x :=
  TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, twoSidedQuotient_mk_star, twoSidedQuotient_mk_star,
      DoubledPathAlgebra.star_smul_ring, twoSidedQuotient_mk_smul]

/-- The standard involution on `LeavittPathAlgebra R E` fixes scalars in `R`. -/
@[simp, grind =] theorem LeavittPathAlgebra.star_smul_ring (r : R) (x : LeavittPathAlgebra R E) :
    star (r • x) = r • star x :=
  TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
    rw [twoSidedQuotient_mk_smul, twoSidedQuotient_mk_star, twoSidedQuotient_mk_star,
      DoubledPathAlgebra.star_smul_ring, twoSidedQuotient_mk_smul]

/-- Canonical non-unital `R`-linear `⋆`-algebra quotient map
`DoubledPathAlgebra R E →⋆ₙₐ[R] CohnPathAlgebra R E`. -/
noncomputable def CohnPathAlgebra.mk :
    DoubledPathAlgebra R E →⋆ₙₐ[R] CohnPathAlgebra R E where
  toFun := TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E)
  map_smul' r a := (twoSidedQuotient_mk_smul (cohnRelIdeal R E) r a).symm
  map_zero' := map_zero (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E))
  map_add' := map_add (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E))
  map_mul' := map_mul (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E))
  map_star' a := (twoSidedQuotient_mk_star (cohnRelIdeal R E) a).symm

/-- Canonical non-unital `R`-linear `⋆`-algebra quotient map
`DoubledPathAlgebra R E →⋆ₙₐ[R] LeavittPathAlgebra R E`. -/
noncomputable def LeavittPathAlgebra.mk :
    DoubledPathAlgebra R E →⋆ₙₐ[R] LeavittPathAlgebra R E where
  toFun := TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E)
  map_smul' r a := (twoSidedQuotient_mk_smul (leavittRelIdeal R E) r a).symm
  map_zero' := map_zero (TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E))
  map_add' := map_add (TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E))
  map_mul' := map_mul (TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E))
  map_star' a := (twoSidedQuotient_mk_star (leavittRelIdeal R E) a).symm

theorem CohnPathAlgebra.mk_apply (x : DoubledPathAlgebra R E) :
    CohnPathAlgebra.mk R E x = TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E) x := rfl

theorem LeavittPathAlgebra.mk_apply (x : DoubledPathAlgebra R E) :
    LeavittPathAlgebra.mk R E x = TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E) x := rfl

theorem CohnPathAlgebra.mk_surjective : Function.Surjective (CohnPathAlgebra.mk R E) :=
  fun x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ ⟨a, rfl⟩

theorem LeavittPathAlgebra.mk_surjective : Function.Surjective (LeavittPathAlgebra.mk R E) :=
  fun x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ ⟨a, rfl⟩

@[simp, grind =] theorem CohnPathAlgebra.mk_eq_zero_iff {x : DoubledPathAlgebra R E} :
    CohnPathAlgebra.mk R E x = 0 ↔ x ∈ cohnRelIdeal R E :=
  TwoSidedIdeal.Quotient.eq_zero_iff_mem

@[simp, grind =] theorem LeavittPathAlgebra.mk_eq_zero_iff {x : DoubledPathAlgebra R E} :
    LeavittPathAlgebra.mk R E x = 0 ↔ x ∈ leavittRelIdeal R E :=
  TwoSidedIdeal.Quotient.eq_zero_iff_mem

end CohnAndLeavittDefs

section GeneratorsAndRemark1

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Vertex idempotent `v` in `CohnPathAlgebra R E`. -/
noncomputable def cohnVertex (v : E) : CohnPathAlgebra R E :=
  CohnPathAlgebra.mk R E (DoubledPathAlgebra.vertex R v)
/-- Real-edge generator `e` in `CohnPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def cohnEdge {u v : E} (e : u ⟶ v) : CohnPathAlgebra R E :=
  CohnPathAlgebra.mk R E (DoubledPathAlgebra.edge R e)
/-- Ghost-edge generator `e*` in `CohnPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def cohnGhostEdge {u v : E} (e : u ⟶ v) : CohnPathAlgebra R E :=
  CohnPathAlgebra.mk R E (DoubledPathAlgebra.ghostEdge R e)
/-- Positive path evaluation `p` in `CohnPathAlgebra R E` for `p : Path u v`. -/
noncomputable def cohnPath {u v : E} (p : Path u v) : CohnPathAlgebra R E :=
  CohnPathAlgebra.mk R E (DoubledPathAlgebra.path R p)
/-- Reversed ghost-path evaluation `p*` in `CohnPathAlgebra R E` for `p : Path u v`. -/
noncomputable def cohnGhostPath {u v : E} (p : Path u v) : CohnPathAlgebra R E :=
  CohnPathAlgebra.mk R E (DoubledPathAlgebra.ghostPath R p)

/-- Vertex idempotent `v` in `LeavittPathAlgebra R E`. -/
noncomputable def leavittVertex (v : E) : LeavittPathAlgebra R E :=
  LeavittPathAlgebra.mk R E (DoubledPathAlgebra.vertex R v)
/-- Real-edge generator `e` in `LeavittPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def leavittEdge {u v : E} (e : u ⟶ v) : LeavittPathAlgebra R E :=
  LeavittPathAlgebra.mk R E (DoubledPathAlgebra.edge R e)
/-- Ghost-edge generator `e*` in `LeavittPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def leavittGhostEdge {u v : E} (e : u ⟶ v) : LeavittPathAlgebra R E :=
  LeavittPathAlgebra.mk R E (DoubledPathAlgebra.ghostEdge R e)
/-- Positive path evaluation `p` in `LeavittPathAlgebra R E` for `p : Path u v`. -/
noncomputable def leavittPath {u v : E} (p : Path u v) : LeavittPathAlgebra R E :=
  LeavittPathAlgebra.mk R E (DoubledPathAlgebra.path R p)
/-- Reversed ghost-path evaluation `p*` in `LeavittPathAlgebra R E` for `p : Path u v`. -/
noncomputable def leavittGhostPath {u v : E} (p : Path u v) : LeavittPathAlgebra R E :=
  LeavittPathAlgebra.mk R E (DoubledPathAlgebra.ghostPath R p)

@[simp, grind =] theorem cohnVertex_mul_self (v : E) :
    cohnVertex R v * cohnVertex R v = cohnVertex R v := by
  rw [cohnVertex, ← map_mul, DoubledPathAlgebra.vertex_mul_self]
@[simp, grind =] theorem cohnVertex_mul_of_ne {u v : E} (h : u ≠ v) :
    cohnVertex R u * cohnVertex R v = 0 := by
  rw [cohnVertex, cohnVertex, ← map_mul, DoubledPathAlgebra.vertex_mul_of_ne R h, map_zero]
@[simp, grind =] theorem cohnVertex_mul_cohnEdge {u v : E} (e : u ⟶ v) :
    cohnVertex R u * cohnEdge R e = cohnEdge R e := by
  rw [cohnVertex, cohnEdge, ← map_mul, DoubledPathAlgebra.vertex_mul_edge]
@[simp, grind =] theorem cohnEdge_mul_cohnVertex {u v : E} (e : u ⟶ v) :
    cohnEdge R e * cohnVertex R v = cohnEdge R e := by
  rw [cohnVertex, cohnEdge, ← map_mul, DoubledPathAlgebra.edge_mul_vertex]
@[simp, grind =] theorem cohnVertex_mul_cohnGhostEdge {u v : E} (e : u ⟶ v) :
    cohnVertex R v * cohnGhostEdge R e = cohnGhostEdge R e := by
  rw [cohnVertex, cohnGhostEdge, ← map_mul, DoubledPathAlgebra.vertex_mul_ghostEdge]
@[simp, grind =] theorem cohnGhostEdge_mul_cohnVertex {u v : E} (e : u ⟶ v) :
    cohnGhostEdge R e * cohnVertex R u = cohnGhostEdge R e := by
  rw [cohnVertex, cohnGhostEdge, ← map_mul, DoubledPathAlgebra.ghostEdge_mul_vertex]

/-- Diagonal `(CK1)` relation `e* * e = r(e)` in `CohnPathAlgebra R E`. -/
@[simp, grind =] theorem cohnGhostEdge_mul_cohnEdge_self {u v : E} (e : u ⟶ v) :
    cohnGhostEdge R e * cohnEdge R e = cohnVertex R v := by
  have hmem : (op (TauCeti.ckOneDiagRelator R e) : DoubledPathAlgebra R E) ∈ cohnRelIdeal R E :=
    TwoSidedIdeal.subset_span (Or.inl ⟨u, v, e, rfl⟩)
  have h0 := (CohnPathAlgebra.mk_eq_zero_iff R E).mpr hmem
  rw [TauCeti.ckOneDiagRelator_def, ← TauCeti.doubledRealArrow_mul_doubledGhostArrow_self,
    op_sub, op_mul, ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
    ← DoubledPathAlgebra.vertex_def, map_sub, map_mul, sub_eq_zero] at h0
  exact h0

/-- Off-diagonal `(CK1)` relation `e* * f = 0` for distinct outgoing edges in `Star u`. -/
theorem cohnGhostEdge_mul_cohnEdge_of_ne {u v v' : E} (e : u ⟶ v) (f : u ⟶ v')
    (h : (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩) : cohnGhostEdge R e * cohnEdge R f = 0 := by
  have hmem :
      (op (TauCeti.ckOneOffDiagRelator R f e) : DoubledPathAlgebra R E) ∈ cohnRelIdeal R E :=
    TwoSidedIdeal.subset_span (Or.inr ⟨u, v, v', e, f, h, rfl⟩)
  have h0 := (CohnPathAlgebra.mk_eq_zero_iff R E).mpr hmem
  rw [TauCeti.ckOneOffDiagRelator_def, op_mul, ← DoubledPathAlgebra.ghostEdge_def,
    ← DoubledPathAlgebra.edge_def, map_mul] at h0
  exact h0

/-- Off-diagonal `(CK1)` relation `e* * f = 0` when `s(e) ≠ s(f)`. -/
theorem cohnGhostEdge_mul_cohnEdge_of_source_ne {u v u' v' : E}
    (e : u ⟶ v) (f : u' ⟶ v') (h : u ≠ u') : cohnGhostEdge R e * cohnEdge R f = 0 := by
  rw [← cohnGhostEdge_mul_cohnVertex R e, ← cohnVertex_mul_cohnEdge R f, mul_assoc,
    ← mul_assoc (cohnVertex R u), cohnVertex_mul_of_ne R h, zero_mul, mul_zero]

@[simp, grind =] theorem cohnPath_nil (v : E) :
    cohnPath R (Path.nil : Path v v) = cohnVertex R v := by
  rw [cohnPath, DoubledPathAlgebra.path_nil, cohnVertex]
@[simp, grind =] theorem cohnGhostPath_nil (v : E) :
    cohnGhostPath R (Path.nil : Path v v) = cohnVertex R v := by
  rw [cohnGhostPath, DoubledPathAlgebra.ghostPath_nil, cohnVertex]
@[simp, grind =] theorem cohnPath_toPath {u v : E} (e : u ⟶ v) :
    cohnPath R e.toPath = cohnEdge R e := by
  rw [cohnPath, DoubledPathAlgebra.path_toPath, cohnEdge]
@[simp, grind =] theorem cohnGhostPath_toPath {u v : E} (e : u ⟶ v) :
    cohnGhostPath R e.toPath = cohnGhostEdge R e := by
  rw [cohnGhostPath, DoubledPathAlgebra.ghostPath_toPath, cohnGhostEdge]
@[simp, grind =] theorem cohnPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    cohnPath R (p.comp q) = cohnPath R p * cohnPath R q := by
  rw [cohnPath, cohnPath, cohnPath, DoubledPathAlgebra.path_comp, map_mul]
@[simp, grind =] theorem cohnGhostPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    cohnGhostPath R (p.comp q) = cohnGhostPath R q * cohnGhostPath R p := by
  rw [cohnGhostPath, cohnGhostPath, cohnGhostPath, DoubledPathAlgebra.ghostPath_comp, map_mul]
@[simp, grind =] theorem cohnPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    cohnPath R (p.cons e) = cohnPath R p * cohnEdge R e := by
  rw [← Path.comp_toPath_eq_cons, cohnPath_comp, cohnPath_toPath]
@[simp, grind =] theorem cohnGhostPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    cohnGhostPath R (p.cons e) = cohnGhostEdge R e * cohnGhostPath R p := by
  rw [← Path.comp_toPath_eq_cons, cohnGhostPath_comp, cohnGhostPath_toPath]

@[simp, grind =] theorem star_cohnVertex (v : E) : star (cohnVertex R v) = cohnVertex R v := by
  rw [cohnVertex, ← map_star, DoubledPathAlgebra.star_vertex]
@[simp, grind =] theorem star_cohnEdge {u v : E} (e : u ⟶ v) :
    star (cohnEdge R e) = cohnGhostEdge R e := by
  rw [cohnEdge, cohnGhostEdge, ← map_star, DoubledPathAlgebra.star_edge]
@[simp, grind =] theorem star_cohnGhostEdge {u v : E} (e : u ⟶ v) :
    star (cohnGhostEdge R e) = cohnEdge R e := by
  rw [← star_cohnEdge, star_star]
@[simp, grind =] theorem star_cohnPath {u v : E} (p : Path u v) :
    star (cohnPath R p) = cohnGhostPath R p := by
  rw [cohnPath, cohnGhostPath, ← map_star, DoubledPathAlgebra.star_path]
@[simp, grind =] theorem star_cohnGhostPath {u v : E} (p : Path u v) :
    star (cohnGhostPath R p) = cohnPath R p := by
  rw [← star_cohnPath, star_star]
@[simp, grind =] theorem star_cohnPath_mul_cohnGhostPath {u v w : E}
    (α : Path u v) (β : Path w v) :
    star (cohnPath R α * cohnGhostPath R β) = cohnPath R β * cohnGhostPath R α := by
  rw [star_mul, star_cohnGhostPath, star_cohnPath]

@[simp, grind =] theorem cohnVertex_mul_cohnPath {u v : E} (p : Path u v) :
    cohnVertex R u * cohnPath R p = cohnPath R p := by
  rw [← cohnPath_nil, ← cohnPath_comp, Path.nil_comp]
@[simp, grind =] theorem cohnPath_mul_cohnVertex {u v : E} (p : Path u v) :
    cohnPath R p * cohnVertex R v = cohnPath R p := by
  rw [← cohnPath_nil, ← cohnPath_comp, Path.comp_nil]
@[simp, grind =] theorem cohnVertex_mul_cohnGhostPath {u v : E} (p : Path u v) :
    cohnVertex R v * cohnGhostPath R p = cohnGhostPath R p := by
  rw [← cohnGhostPath_nil, ← cohnGhostPath_comp, Path.comp_nil]
@[simp, grind =] theorem cohnGhostPath_mul_cohnVertex {u v : E} (p : Path u v) :
    cohnGhostPath R p * cohnVertex R u = cohnGhostPath R p := by
  rw [← cohnGhostPath_nil, ← cohnGhostPath_comp, Path.nil_comp]
@[simp, grind =] theorem cohnVertex_mul_cohnPath_of_ne {u v w : E} (p : Path u v) (h : w ≠ u) :
    cohnVertex R w * cohnPath R p = 0 := by
  rw [← cohnVertex_mul_cohnPath R p, ← mul_assoc, cohnVertex_mul_of_ne R h, zero_mul]
@[simp, grind =] theorem cohnPath_mul_cohnVertex_of_ne {u v w : E} (p : Path u v) (h : v ≠ w) :
    cohnPath R p * cohnVertex R w = 0 := by
  rw [← cohnPath_mul_cohnVertex R p, mul_assoc, cohnVertex_mul_of_ne R h, mul_zero]
@[simp, grind =] theorem cohnVertex_mul_cohnGhostPath_of_ne {u v w : E}
    (p : Path u v) (h : w ≠ v) : cohnVertex R w * cohnGhostPath R p = 0 := by
  rw [← cohnVertex_mul_cohnGhostPath R p, ← mul_assoc, cohnVertex_mul_of_ne R h, zero_mul]
@[simp, grind =] theorem cohnGhostPath_mul_cohnVertex_of_ne {u v w : E}
    (p : Path u v) (h : u ≠ w) : cohnGhostPath R p * cohnVertex R w = 0 := by
  rw [← cohnGhostPath_mul_cohnVertex R p, mul_assoc, cohnVertex_mul_of_ne R h, mul_zero]
@[simp, grind =] theorem cohnEdge_mul_cohnVertex_of_ne {u v w : E} (e : u ⟶ v) (h : v ≠ w) :
    cohnEdge R e * cohnVertex R w = 0 := by
  rw [← cohnEdge_mul_cohnVertex R e, mul_assoc, cohnVertex_mul_of_ne R h, mul_zero]
@[simp, grind =] theorem cohnGhostEdge_mul_cohnVertex_of_ne {u v w : E} (e : u ⟶ v) (h : u ≠ w) :
    cohnGhostEdge R e * cohnVertex R w = 0 := by
  rw [← cohnGhostEdge_mul_cohnVertex R e, mul_assoc, cohnVertex_mul_of_ne R h, mul_zero]

/-- Universal non-unital `R`-algebra lift out of `CohnPathAlgebra R E` for any `(V, E1, E2, CK1)`
family in a non-unital `R`-algebra `B`. -/
noncomputable def CohnPathAlgebra.liftNonUnitalAlgHom {B : Type z} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0) :
    CohnPathAlgebra R E →ₙₐ[R] B :=
  let Φ := DoubledPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr
  let Φring : DoubledPathAlgebra R E →ₙ+* B :=
    { toFun := Φ
      map_zero' := map_zero Φ
      map_add' := map_add Φ
      map_mul' := map_mul Φ }
  have hker : ∀ a ∈ cohnRelIdeal R E, Φring a = 0 := fun a ha ↦ by
    have hle : cohnRelIdeal R E ≤ TwoSidedIdeal.ker Φring := by
      rw [cohnRelIdeal, TwoSidedIdeal.span_le]
      rintro r (⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, hef, rfl⟩)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, TauCeti.ckOneDiagRelator_def,
          ← TauCeti.doubledRealArrow_mul_doubledGhostArrow_self, op_sub, op_mul,
          ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
          ← DoubledPathAlgebra.vertex_def]
        change Φ (DoubledPathAlgebra.ghostEdge R e * DoubledPathAlgebra.edge R e -
          DoubledPathAlgebra.vertex R v) = 0
        rw [map_sub, map_mul, DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_vertex, hck1_diag, sub_self]
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, TauCeti.ckOneOffDiagRelator_def, op_mul,
          ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def]
        change Φ (DoubledPathAlgebra.ghostEdge R e * DoubledPathAlgebra.edge R f) = 0
        rw [map_mul, DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl), hck1_off e f hef]
    exact (TwoSidedIdeal.mem_ker Φring).mp (hle ha)
  { toFun := TwoSidedIdeal.Quotient.lift (cohnRelIdeal R E) Φring hker
    map_smul' := fun r x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
      rw [twoSidedQuotient_mk_smul, TwoSidedIdeal.Quotient.lift_mk,
        TwoSidedIdeal.Quotient.lift_mk]
      exact map_smul Φ r a
    map_zero' := map_zero _
    map_add' := map_add _
    map_mul' := map_mul _ }

@[simp] theorem CohnPathAlgebra.liftNonUnitalAlgHom_mk {B : Type z} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0) (a : DoubledPathAlgebra R E) :
    CohnPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvl hvr hgl hgr
      hck1_diag hck1_off (CohnPathAlgebra.mk R E a) =
        DoubledPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr a :=
  TwoSidedIdeal.Quotient.lift_mk (cohnRelIdeal R E) _ _ a

@[simp] theorem CohnPathAlgebra.liftNonUnitalAlgHom_vertex {B : Type z} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0) (v : E) :
    CohnPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvl hvr hgl hgr
      hck1_diag hck1_off (cohnVertex R v) = vert v := by
  rw [cohnVertex, CohnPathAlgebra.liftNonUnitalAlgHom_mk R (E := E),
    DoubledPathAlgebra.liftNonUnitalAlgHom_vertex]

@[simp] theorem CohnPathAlgebra.liftNonUnitalAlgHom_edge {B : Type z} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0) {u v : E} (e : u ⟶ v) :
    CohnPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvl hvr hgl hgr
      hck1_diag hck1_off (cohnEdge R e) = real e := by
  rw [cohnEdge, CohnPathAlgebra.liftNonUnitalAlgHom_mk R (E := E),
    DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl)]

@[simp] theorem CohnPathAlgebra.liftNonUnitalAlgHom_ghostEdge {B : Type z} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0) {u v : E} (e : u ⟶ v) :
    CohnPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvl hvr hgl hgr
      hck1_diag hck1_off (cohnGhostEdge R e) = ghost e := by
  rw [cohnGhostEdge, CohnPathAlgebra.liftNonUnitalAlgHom_mk R (E := E),
    DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl)]

@[simp, grind =] theorem leavittVertex_mul_self (v : E) :
    leavittVertex R v * leavittVertex R v = leavittVertex R v := by
  rw [leavittVertex, ← map_mul, DoubledPathAlgebra.vertex_mul_self]
@[simp, grind =] theorem leavittVertex_mul_of_ne {u v : E} (h : u ≠ v) :
    leavittVertex R u * leavittVertex R v = 0 := by
  rw [leavittVertex, leavittVertex, ← map_mul, DoubledPathAlgebra.vertex_mul_of_ne R h, map_zero]
@[simp, grind =] theorem leavittVertex_mul_leavittEdge {u v : E} (e : u ⟶ v) :
    leavittVertex R u * leavittEdge R e = leavittEdge R e := by
  rw [leavittVertex, leavittEdge, ← map_mul, DoubledPathAlgebra.vertex_mul_edge]
@[simp, grind =] theorem leavittEdge_mul_leavittVertex {u v : E} (e : u ⟶ v) :
    leavittEdge R e * leavittVertex R v = leavittEdge R e := by
  rw [leavittVertex, leavittEdge, ← map_mul, DoubledPathAlgebra.edge_mul_vertex]
@[simp, grind =] theorem leavittVertex_mul_leavittGhostEdge {u v : E} (e : u ⟶ v) :
    leavittVertex R v * leavittGhostEdge R e = leavittGhostEdge R e := by
  rw [leavittVertex, leavittGhostEdge, ← map_mul, DoubledPathAlgebra.vertex_mul_ghostEdge]
@[simp, grind =] theorem leavittGhostEdge_mul_leavittVertex {u v : E} (e : u ⟶ v) :
    leavittGhostEdge R e * leavittVertex R u = leavittGhostEdge R e := by
  rw [leavittVertex, leavittGhostEdge, ← map_mul, DoubledPathAlgebra.ghostEdge_mul_vertex]

/-- Diagonal `(CK1)` relation `e* * e = r(e)` in `LeavittPathAlgebra R E`. -/
@[simp, grind =] theorem leavittGhostEdge_mul_leavittEdge_self {u v : E} (e : u ⟶ v) :
    leavittGhostEdge R e * leavittEdge R e = leavittVertex R v := by
  have hmem : (op (TauCeti.ckOneDiagRelator R e) : DoubledPathAlgebra R E) ∈ leavittRelIdeal R E :=
    TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨u, v, e, rfl⟩))
  have h0 := (LeavittPathAlgebra.mk_eq_zero_iff R E).mpr hmem
  rw [TauCeti.ckOneDiagRelator_def, ← TauCeti.doubledRealArrow_mul_doubledGhostArrow_self,
    op_sub, op_mul, ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
    ← DoubledPathAlgebra.vertex_def, map_sub, map_mul, sub_eq_zero] at h0
  exact h0

/-- Off-diagonal `(CK1)` relation `e* * f = 0` for distinct outgoing edges in `Star u`. -/
theorem leavittGhostEdge_mul_leavittEdge_of_ne {u v v' : E} (e : u ⟶ v) (f : u ⟶ v')
    (h : (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩) : leavittGhostEdge R e * leavittEdge R f = 0 := by
  have hmem :
      (op (TauCeti.ckOneOffDiagRelator R f e) : DoubledPathAlgebra R E) ∈ leavittRelIdeal R E :=
    TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨u, v, v', e, f, h, rfl⟩))
  have h0 := (LeavittPathAlgebra.mk_eq_zero_iff R E).mpr hmem
  rw [TauCeti.ckOneOffDiagRelator_def, op_mul, ← DoubledPathAlgebra.ghostEdge_def,
    ← DoubledPathAlgebra.edge_def, map_mul] at h0
  exact h0

/-- `(CK2)` relation `v = ∑_{s : Star v} e_s * e_s*` at a regular vertex `v` in
`LeavittPathAlgebra R E`. -/
theorem leavittVertex_eq_sum_leavittEdge_mul_leavittGhostEdge (u : E) (hu : IsRegularVertex u)
    [Fintype (Star u)] :
    leavittVertex R u = ∑ s : Star u, leavittEdge R s.2 * leavittGhostEdge R s.2 := by
  have hmem : (op (TauCeti.ckTwoRelator R u hu) : DoubledPathAlgebra R E) ∈ leavittRelIdeal R E :=
    TwoSidedIdeal.subset_span (Or.inr ⟨u, hu, rfl⟩)
  have h0 := (LeavittPathAlgebra.mk_eq_zero_iff R E).mpr hmem
  rw [TauCeti.ckTwoRelator_eq_sub_sum, op_sub, DoubledPathAlgebra.op_sum_univ,
    ← DoubledPathAlgebra.vertex_def, map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [← TauCeti.doubledGhostArrow_mul_doubledRealArrow_self, op_mul,
    ← DoubledPathAlgebra.edge_def, ← DoubledPathAlgebra.ghostEdge_def, map_mul]
  rfl

@[simp, grind =] theorem leavittPath_nil (v : E) :
    leavittPath R (Path.nil : Path v v) = leavittVertex R v := by
  rw [leavittPath, DoubledPathAlgebra.path_nil, leavittVertex]
@[simp, grind =] theorem leavittGhostPath_nil (v : E) :
    leavittGhostPath R (Path.nil : Path v v) = leavittVertex R v := by
  rw [leavittGhostPath, DoubledPathAlgebra.ghostPath_nil, leavittVertex]
@[simp, grind =] theorem leavittPath_toPath {u v : E} (e : u ⟶ v) :
    leavittPath R e.toPath = leavittEdge R e := by
  rw [leavittPath, DoubledPathAlgebra.path_toPath, leavittEdge]
@[simp, grind =] theorem leavittGhostPath_toPath {u v : E} (e : u ⟶ v) :
    leavittGhostPath R e.toPath = leavittGhostEdge R e := by
  rw [leavittGhostPath, DoubledPathAlgebra.ghostPath_toPath, leavittGhostEdge]
@[simp, grind =] theorem leavittPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    leavittPath R (p.comp q) = leavittPath R p * leavittPath R q := by
  rw [leavittPath, leavittPath, leavittPath, DoubledPathAlgebra.path_comp, map_mul]
@[simp, grind =] theorem leavittGhostPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    leavittGhostPath R (p.comp q) = leavittGhostPath R q * leavittGhostPath R p := by
  rw [leavittGhostPath, leavittGhostPath, leavittGhostPath, DoubledPathAlgebra.ghostPath_comp,
    map_mul]
@[simp, grind =] theorem leavittPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    leavittPath R (p.cons e) = leavittPath R p * leavittEdge R e := by
  rw [← Path.comp_toPath_eq_cons, leavittPath_comp, leavittPath_toPath]
@[simp, grind =] theorem leavittGhostPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    leavittGhostPath R (p.cons e) = leavittGhostEdge R e * leavittGhostPath R p := by
  rw [← Path.comp_toPath_eq_cons, leavittGhostPath_comp, leavittGhostPath_toPath]

@[simp, grind =] theorem star_leavittVertex (v : E) :
    star (leavittVertex R v) = leavittVertex R v := by
  rw [leavittVertex, ← map_star, DoubledPathAlgebra.star_vertex]
@[simp, grind =] theorem star_leavittEdge {u v : E} (e : u ⟶ v) :
    star (leavittEdge R e) = leavittGhostEdge R e := by
  rw [leavittEdge, leavittGhostEdge, ← map_star, DoubledPathAlgebra.star_edge]
@[simp, grind =] theorem star_leavittGhostEdge {u v : E} (e : u ⟶ v) :
    star (leavittGhostEdge R e) = leavittEdge R e := by
  rw [← star_leavittEdge, star_star]
@[simp, grind =] theorem star_leavittPath {u v : E} (p : Path u v) :
    star (leavittPath R p) = leavittGhostPath R p := by
  rw [leavittPath, leavittGhostPath, ← map_star, DoubledPathAlgebra.star_path]
@[simp, grind =] theorem star_leavittGhostPath {u v : E} (p : Path u v) :
    star (leavittGhostPath R p) = leavittPath R p := by
  rw [← star_leavittPath, star_star]
@[simp, grind =] theorem star_leavittPath_mul_leavittGhostPath {u v w : E}
    (α : Path u v) (β : Path w v) :
    star (leavittPath R α * leavittGhostPath R β) = leavittPath R β * leavittGhostPath R α := by
  rw [star_mul, star_leavittGhostPath, star_leavittPath]

/-- Universal non-unital `R`-algebra lift out of `LeavittPathAlgebra R E` for any
`(V, E1, E2, CK1, CK2)` family in a non-unital `R`-algebra `B`. -/
noncomputable def LeavittPathAlgebra.liftNonUnitalAlgHom {B : Type z} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (vert : E → B) (real : ∀ {u v : E}, (u ⟶ v) → B) (ghost : ∀ {u v : E}, (u ⟶ v) → B)
    (hidem : ∀ v : E, vert v * vert v = vert v)
    (hortho : ∀ {u v : E}, u ≠ v → vert u * vert v = 0)
    (hvl : ∀ {u v : E} (e : u ⟶ v), vert u * real e = real e)
    (hvr : ∀ {u v : E} (e : u ⟶ v), real e * vert v = real e)
    (hgl : ∀ {u v : E} (e : u ⟶ v), vert v * ghost e = ghost e)
    (hgr : ∀ {u v : E} (e : u ⟶ v), ghost e * vert u = ghost e)
    (hck1_diag : ∀ {u v : E} (e : u ⟶ v), ghost e * real e = vert v)
    (hck1_off : ∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩ → ghost e * real f = 0)
    (hck2 : ∀ (u : E), IsRegularVertex u → ∀ [Fintype (Star u)],
      vert u = ∑ s : Star u, real s.2 * ghost s.2) :
    LeavittPathAlgebra R E →ₙₐ[R] B :=
  let Φ := DoubledPathAlgebra.liftNonUnitalAlgHom R vert real ghost hidem hortho hvr hgr
  let Φring : DoubledPathAlgebra R E →ₙ+* B :=
    { toFun := Φ
      map_zero' := map_zero Φ
      map_add' := map_add Φ
      map_mul' := map_mul Φ }
  have hker : ∀ a ∈ leavittRelIdeal R E, Φring a = 0 := fun a ha ↦ by
    have hle : leavittRelIdeal R E ≤ TwoSidedIdeal.ker Φring := by
      rw [leavittRelIdeal, TwoSidedIdeal.span_le]
      rintro r ((⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, hef, rfl⟩) | ⟨u, hu, rfl⟩)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, TauCeti.ckOneDiagRelator_def,
          ← TauCeti.doubledRealArrow_mul_doubledGhostArrow_self, op_sub, op_mul,
          ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def,
          ← DoubledPathAlgebra.vertex_def]
        change Φ (DoubledPathAlgebra.ghostEdge R e * DoubledPathAlgebra.edge R e -
          DoubledPathAlgebra.vertex R v) = 0
        rw [map_sub, map_mul, DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_vertex, hck1_diag, sub_self]
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, TauCeti.ckOneOffDiagRelator_def, op_mul,
          ← DoubledPathAlgebra.ghostEdge_def, ← DoubledPathAlgebra.edge_def]
        change Φ (DoubledPathAlgebra.ghostEdge R e * DoubledPathAlgebra.edge R f) = 0
        rw [map_mul, DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl),
          DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl), hck1_off e f hef]
      · let _ : Fintype (Star u) := @Fintype.ofFinite (Star u) hu.2
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, TauCeti.ckTwoRelator_eq_sub_sum, op_sub,
          DoubledPathAlgebra.op_sum_univ, ← DoubledPathAlgebra.vertex_def]
        change Φ (DoubledPathAlgebra.vertex R u -
          ∑ s : Star u, op (TauCeti.tailBacktrackElem R s.2)) = 0
        rw [map_sub, map_sum, DoubledPathAlgebra.liftNonUnitalAlgHom_vertex]
        have hterm : ∀ s : Star u,
            Φ (op (TauCeti.tailBacktrackElem R s.2)) = real s.2 * ghost s.2 := fun s ↦ by
          rw [← TauCeti.doubledGhostArrow_mul_doubledRealArrow_self, op_mul,
            ← DoubledPathAlgebra.edge_def, ← DoubledPathAlgebra.ghostEdge_def, map_mul,
            DoubledPathAlgebra.liftNonUnitalAlgHom_edge R (hvl := hvl),
            DoubledPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (hgl := hgl)]
        simp_rw [hterm, hck2 u hu, sub_self]
    exact (TwoSidedIdeal.mem_ker Φring).mp (hle ha)
  { toFun := TwoSidedIdeal.Quotient.lift (leavittRelIdeal R E) Φring hker
    map_smul' := fun r x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
      rw [twoSidedQuotient_mk_smul, TwoSidedIdeal.Quotient.lift_mk,
        TwoSidedIdeal.Quotient.lift_mk]
      exact map_smul Φ r a
    map_zero' := map_zero _
    map_add' := map_add _
    map_mul' := map_mul _ }

/-- Regular-vertex `(CK2)` generator `v - ∑_{s : Star v} e_s * e_s*` in `CohnPathAlgebra R E`. -/
noncomputable def ckElement (v : E) (hv : IsRegularVertex v) : CohnPathAlgebra R E :=
  let inst : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  cohnVertex R v -
    @Finset.sum _ _ _ (@Finset.univ (Star v) inst)
      (fun s ↦ cohnEdge R s.2 * cohnGhostEdge R s.2)

/-- Unfolding formula for `ckElement` with respect to any `Fintype (Star v)` instance. -/
theorem ckElement_eq_sub_sum (v : E) (hv : IsRegularVertex v) [Fintype (Star v)] :
    ckElement R v hv = cohnVertex R v - ∑ s : Star v, cohnEdge R s.2 * cohnGhostEdge R s.2 := by
  rw [ckElement]; congr 1
  exact Finset.sum_congr (congrArg (@Finset.univ (Star v)) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- `ckElement R v hv` is the quotient image of `op (TauCeti.ckTwoRelator R v hv)` in
`CohnPathAlgebra R E`. -/
theorem mk_ckTwoRelator_eq_ckElement (v : E) (hv : IsRegularVertex v) :
    CohnPathAlgebra.mk R E (op (TauCeti.ckTwoRelator R v hv)) = ckElement R v hv := by
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  rw [TauCeti.ckTwoRelator_eq_sub_sum, ckElement_eq_sub_sum, op_sub,
    DoubledPathAlgebra.op_sum_univ, ← DoubledPathAlgebra.vertex_def, map_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← TauCeti.doubledGhostArrow_mul_doubledRealArrow_self, op_mul,
    ← DoubledPathAlgebra.edge_def, ← DoubledPathAlgebra.ghostEdge_def, map_mul]
  rfl

/-- Every `ckElement R v hv` is self-adjoint under the standard involution on
`CohnPathAlgebra R E`. -/
@[simp, grind =] theorem star_ckElement (v : E) (hv : IsRegularVertex v) :
    star (ckElement R v hv) = ckElement R v hv := by
  rw [← mk_ckTwoRelator_eq_ckElement, ← map_star, star_ckTwoRelator_op]

variable (E)

/-- Generating set `{ckElement R v hv | v ∈ Reg(E)}` of `ckIdeal R E` in `CohnPathAlgebra R E`. -/
def ckGeneratorSet : Set (CohnPathAlgebra R E) :=
  {y | ∃ (v : E) (hv : IsRegularVertex v), y = ckElement R v hv}

/-- The two-sided ideal $I \triangleleft C_R(E)$ generated by
`{v - ∑_{e ∈ s⁻¹(v)} e e* | v ∈ Reg(E)}`. -/
noncomputable def ckIdeal : TwoSidedIdeal (CohnPathAlgebra R E) :=
  TwoSidedIdeal.span (ckGeneratorSet R E)

theorem ckIdeal_def : ckIdeal R E = TwoSidedIdeal.span (ckGeneratorSet R E) := rfl

/-- Every `ckElement R v hv` belongs to `ckIdeal R E`. -/
theorem ckElement_mem_ckIdeal {v : E} (hv : IsRegularVertex v) :
    ckElement R v hv ∈ ckIdeal R E :=
  TwoSidedIdeal.subset_span ⟨v, hv, rfl⟩

/-- Every element of `CohnPathAlgebra R E` admits a left local unit, so every two-sided ideal of
`CohnPathAlgebra R E` is closed under `R`-scalar multiplication. -/
theorem CohnPathAlgebra.smul_mem_twoSidedIdeal (J : TwoSidedIdeal (CohnPathAlgebra R E))
    (r : R) {x : CohnPathAlgebra R E} (hx : x ∈ J) : r • x ∈ J := by
  obtain ⟨a, rfl⟩ := CohnPathAlgebra.mk_surjective R E x
  obtain ⟨u, hu⟩ := DoubledPathAlgebra.exists_left_local_unit a
  have hru : r • CohnPathAlgebra.mk R E a =
      (r • CohnPathAlgebra.mk R E u) * CohnPathAlgebra.mk R E a := by
    rw [smul_mul_assoc, ← map_mul, hu]
  rw [hru]; exact J.mul_mem_left _ _ hx

/-- Scalar- and star-closure instance for `ckIdeal R E`. -/
instance instIsStarModuleIdealCkIdeal : IsStarModuleIdeal R (ckIdeal R E) where
  smul_mem := CohnPathAlgebra.smul_mem_twoSidedIdeal R E (ckIdeal R E)
  star_mem {x} hx := by
    rw [ckIdeal_def] at hx ⊢
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [star_ckElement]; exact TwoSidedIdeal.subset_span ⟨v, hv, rfl⟩
    | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact TwoSidedIdeal.add_mem _ ha hb
    | neg a _ ha => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ ha
    | left_absorb a b _ hb => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hb
    | right_absorb b a _ ha => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha

/-- Canonical surjective non-unital `R`-linear `⋆`-algebra projection
`CohnPathAlgebra R E →⋆ₙₐ[R] LeavittPathAlgebra R E` reducing modulo `(CK2)`. -/
noncomputable def cohnToLeavitt : CohnPathAlgebra R E →⋆ₙₐ[R] LeavittPathAlgebra R E :=
  let hsub : cohnRelIdeal R E ≤ leavittRelIdeal R E :=
    TwoSidedIdeal.span_mono (Set.subset_union_left : cohnRelatorSet R E ⊆ leavittRelatorSet R E)
  let f := TwoSidedIdeal.Quotient.factor hsub
  { toFun := f
    map_smul' := fun r x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
      rw [twoSidedQuotient_mk_smul]
      change f (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E) (r • a)) =
        r • f (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E) a)
      dsimp only [f]
      rw [TwoSidedIdeal.Quotient.factor_mk, TwoSidedIdeal.Quotient.factor_mk,
        twoSidedQuotient_mk_smul]
    map_zero' := map_zero f
    map_add' := map_add f
    map_mul' := map_mul f
    map_star' := fun x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
      rw [twoSidedQuotient_mk_star]
      change f (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E) (star a)) =
        star (f (TwoSidedIdeal.Quotient.mk (cohnRelIdeal R E) a))
      dsimp only [f]
      rw [TwoSidedIdeal.Quotient.factor_mk, TwoSidedIdeal.Quotient.factor_mk,
        twoSidedQuotient_mk_star] }

@[simp, grind =] theorem cohnToLeavitt_mk (a : DoubledPathAlgebra R E) :
    cohnToLeavitt R E (CohnPathAlgebra.mk R E a) = LeavittPathAlgebra.mk R E a := by
  rw [cohnToLeavitt, CohnPathAlgebra.mk_apply, LeavittPathAlgebra.mk_apply]
  exact TwoSidedIdeal.Quotient.factor_mk _ a

theorem cohnToLeavitt_surjective : Function.Surjective (cohnToLeavitt R E) := by
  intro z
  obtain ⟨a, rfl⟩ := LeavittPathAlgebra.mk_surjective R E z
  exact ⟨CohnPathAlgebra.mk R E a, cohnToLeavitt_mk R E a⟩

@[simp, grind =] theorem cohnToLeavitt_cohnVertex (v : E) :
    cohnToLeavitt R E (cohnVertex R v) = leavittVertex R v :=
  cohnToLeavitt_mk R E _
@[simp, grind =] theorem cohnToLeavitt_cohnEdge {u v : E} (e : u ⟶ v) :
    cohnToLeavitt R E (cohnEdge R e) = leavittEdge R e :=
  cohnToLeavitt_mk R E _
@[simp, grind =] theorem cohnToLeavitt_cohnGhostEdge {u v : E} (e : u ⟶ v) :
    cohnToLeavitt R E (cohnGhostEdge R e) = leavittGhostEdge R e :=
  cohnToLeavitt_mk R E _
@[simp, grind =] theorem cohnToLeavitt_cohnPath {u v : E} (p : Path u v) :
    cohnToLeavitt R E (cohnPath R p) = leavittPath R p :=
  cohnToLeavitt_mk R E _
@[simp, grind =] theorem cohnToLeavitt_cohnGhostPath {u v : E} (p : Path u v) :
    cohnToLeavitt R E (cohnGhostPath R p) = leavittGhostPath R p :=
  cohnToLeavitt_mk R E _

/-- Underlying non-unital ring homomorphism `CohnPathAlgebra R E →ₙ+* LeavittPathAlgebra R E` of
`cohnToLeavitt R E`. -/
noncomputable def cohnToLeavittRingHom :
    CohnPathAlgebra R E →ₙ+* LeavittPathAlgebra R E where
  toFun := cohnToLeavitt R E
  map_zero' := map_zero (cohnToLeavitt R E)
  map_add' := map_add (cohnToLeavitt R E)
  map_mul' := map_mul (cohnToLeavitt R E)

/-- The kernel of `cohnToLeavitt R E : CohnPathAlgebra R E →⋆ₙₐ[R] LeavittPathAlgebra R E` is
precisely `ckIdeal R E`. -/
theorem ker_cohnToLeavitt_eq_ckIdeal :
    TwoSidedIdeal.ker (cohnToLeavittRingHom R E) = ckIdeal R E := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := CohnPathAlgebra.mk_surjective R E x
    have hx0 : cohnToLeavitt R E (CohnPathAlgebra.mk R E a) = 0 :=
      (TwoSidedIdeal.mem_ker _).mp hx
    rw [cohnToLeavitt_mk, LeavittPathAlgebra.mk_eq_zero_iff, leavittRelIdeal] at hx0
    clear hx
    induction hx0 using TwoSidedIdeal.span_induction with
    | mem r hr =>
      rcases hr with hcohn | ⟨u, hu, rfl⟩
      · rw [(CohnPathAlgebra.mk_eq_zero_iff R E).mpr (TwoSidedIdeal.subset_span hcohn)]
        exact TwoSidedIdeal.zero_mem _
      · rw [mk_ckTwoRelator_eq_ckElement]
        exact ckElement_mem_ckIdeal R E hu
    | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
    | add b₁ b₂ _ _ hb₁ hb₂ => rw [map_add]; exact TwoSidedIdeal.add_mem _ hb₁ hb₂
    | neg b _ hb => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ hb
    | left_absorb b₁ b₂ _ hb₂ => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hb₂
    | right_absorb b₁ b₂ _ hb₁ => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hb₁
  · rw [ckIdeal_def, TwoSidedIdeal.span_le]
    rintro y ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, ← mk_ckTwoRelator_eq_ckElement]
    change cohnToLeavitt R E (CohnPathAlgebra.mk R E _) = 0
    rw [cohnToLeavitt_mk]
    exact (LeavittPathAlgebra.mk_eq_zero_iff R E).mpr
      (TwoSidedIdeal.subset_span (Or.inr ⟨v, hv, rfl⟩))

@[simp, grind =] theorem cohnToLeavitt_eq_zero_iff {x : CohnPathAlgebra R E} :
    cohnToLeavitt R E x = 0 ↔ x ∈ ckIdeal R E := by
  rw [← ker_cohnToLeavitt_eq_ckIdeal, TwoSidedIdeal.mem_ker]; rfl

/-- For any directed graph `E` and commutative ring `R`, `LeavittPathAlgebra R E` is canonically
isomorphic as an `R`-linear `⋆`-algebra to the quotient `CohnPathAlgebra R E ⧸ ckIdeal R E`. -/
noncomputable def leavittStarAlgEquivCohnQuot :
    LeavittPathAlgebra R E ≃⋆ₐ[R] (CohnPathAlgebra R E ⧸ ckIdeal R E) :=
  let πC : CohnPathAlgebra R E →⋆ₙₐ[R] (CohnPathAlgebra R E ⧸ ckIdeal R E) :=
    { toFun := TwoSidedIdeal.Quotient.mk (ckIdeal R E)
      map_smul' := fun r a ↦ (twoSidedQuotient_mk_smul (ckIdeal R E) r a).symm
      map_zero' := map_zero (TwoSidedIdeal.Quotient.mk (ckIdeal R E))
      map_add' := map_add (TwoSidedIdeal.Quotient.mk (ckIdeal R E))
      map_mul' := map_mul (TwoSidedIdeal.Quotient.mk (ckIdeal R E))
      map_star' := fun a ↦ (twoSidedQuotient_mk_star (ckIdeal R E) a).symm }
  let hkill : ∀ a ∈ ckIdeal R E, cohnToLeavittRingHom R E a = 0 :=
    fun a ha ↦ (cohnToLeavitt_eq_zero_iff R E).mpr ha
  let bwdRing := TwoSidedIdeal.Quotient.lift (ckIdeal R E) (cohnToLeavittRingHom R E) hkill
  let bwd : (CohnPathAlgebra R E ⧸ ckIdeal R E) →⋆ₙₐ[R] LeavittPathAlgebra R E :=
    { toFun := bwdRing
      map_smul' := fun r x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
        rw [twoSidedQuotient_mk_smul, TwoSidedIdeal.Quotient.lift_mk,
          TwoSidedIdeal.Quotient.lift_mk]
        exact map_smul (cohnToLeavitt R E) r a
      map_zero' := map_zero bwdRing
      map_add' := map_add bwdRing
      map_mul' := map_mul bwdRing
      map_star' := fun x ↦ TwoSidedIdeal.Quotient.induction_on x fun a ↦ by
        rw [twoSidedQuotient_mk_star, TwoSidedIdeal.Quotient.lift_mk,
          TwoSidedIdeal.Quotient.lift_mk]
        exact map_star (cohnToLeavitt R E) a }
  let πCD : DoubledPathAlgebra R E →ₙ+* (CohnPathAlgebra R E ⧸ ckIdeal R E) :=
    { toFun := fun a ↦ πC (CohnPathAlgebra.mk R E a)
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  let hinv_kill : ∀ a ∈ leavittRelIdeal R E, πCD a = 0 := fun a ha ↦ by
    change TwoSidedIdeal.Quotient.mk (ckIdeal R E) (CohnPathAlgebra.mk R E a) = 0
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← cohnToLeavitt_eq_zero_iff, cohnToLeavitt_mk]
    exact (LeavittPathAlgebra.mk_eq_zero_iff R E).mpr ha
  let fwdRing := TwoSidedIdeal.Quotient.lift (leavittRelIdeal R E) πCD hinv_kill
  let fwd : LeavittPathAlgebra R E →⋆ₙₐ[R] (CohnPathAlgebra R E ⧸ ckIdeal R E) :=
    { toFun := fwdRing
      map_smul' := fun r z ↦ TwoSidedIdeal.Quotient.induction_on z fun a ↦ by
        rw [twoSidedQuotient_mk_smul, TwoSidedIdeal.Quotient.lift_mk,
          TwoSidedIdeal.Quotient.lift_mk]
        exact map_smul (πC.comp (CohnPathAlgebra.mk R E)) r a
      map_zero' := map_zero fwdRing
      map_add' := map_add fwdRing
      map_mul' := map_mul fwdRing
      map_star' := fun z ↦ TwoSidedIdeal.Quotient.induction_on z fun a ↦ by
        rw [twoSidedQuotient_mk_star, TwoSidedIdeal.Quotient.lift_mk,
          TwoSidedIdeal.Quotient.lift_mk]
        exact map_star (πC.comp (CohnPathAlgebra.mk R E)) a }
  StarAlgEquiv.ofNonUnitalStarAlgHom fwd bwd
    (by
      ext z
      obtain ⟨a, rfl⟩ := LeavittPathAlgebra.mk_surjective R E z
      rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq,
        LeavittPathAlgebra.mk_apply]
      change bwdRing (fwdRing (TwoSidedIdeal.Quotient.mk (leavittRelIdeal R E) a)) = _
      rw [TwoSidedIdeal.Quotient.lift_mk]
      change bwdRing (TwoSidedIdeal.Quotient.mk (ckIdeal R E) (CohnPathAlgebra.mk R E a)) = _
      rw [TwoSidedIdeal.Quotient.lift_mk]
      exact (cohnToLeavitt_mk R E a).trans (LeavittPathAlgebra.mk_apply R E a))
    (by
      ext w
      refine TwoSidedIdeal.Quotient.induction_on w fun x ↦ ?_
      obtain ⟨a, rfl⟩ := CohnPathAlgebra.mk_surjective R E x
      rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq]
      change fwdRing (bwdRing (TwoSidedIdeal.Quotient.mk (ckIdeal R E)
        (CohnPathAlgebra.mk R E a))) = _
      rw [TwoSidedIdeal.Quotient.lift_mk]
      change fwdRing (cohnToLeavitt R E (CohnPathAlgebra.mk R E a)) = _
      rw [cohnToLeavitt_mk, LeavittPathAlgebra.mk_apply, TwoSidedIdeal.Quotient.lift_mk]
      rfl)

@[simp] theorem leavittStarAlgEquivCohnQuot_cohnToLeavitt (x : CohnPathAlgebra R E) :
    leavittStarAlgEquivCohnQuot R E (cohnToLeavitt R E x) =
      TwoSidedIdeal.Quotient.mk (ckIdeal R E) x := by
  obtain ⟨a, rfl⟩ := CohnPathAlgebra.mk_surjective R E x
  rw [cohnToLeavitt_mk, LeavittPathAlgebra.mk_apply, leavittStarAlgEquivCohnQuot,
    StarAlgEquiv.ofNonUnitalStarAlgHom_apply]
  exact TwoSidedIdeal.Quotient.lift_mk (leavittRelIdeal R E) _ _ a

@[simp] theorem leavittStarAlgEquivCohnQuot_symm_mk (x : CohnPathAlgebra R E) :
    (leavittStarAlgEquivCohnQuot R E).symm (TwoSidedIdeal.Quotient.mk (ckIdeal R E) x) =
      cohnToLeavitt R E x := by
  rw [leavittStarAlgEquivCohnQuot, StarAlgEquiv.ofNonUnitalStarAlgHom_symm_apply]
  exact TwoSidedIdeal.Quotient.lift_mk (ckIdeal R E) _ _ x

end GeneratorsAndRemark1

end Papers.arxiv_2503_19291
