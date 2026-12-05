module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric M. Schmid Jr., Fernando Tohmé, and
   William Chin, "Sheaf Subcategories of Quiver Representations", arXiv:2510.23580,
   https://arxiv.org/abs/2510.23580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23580.ComparisonProjectives
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Section 6.6 (Part 1): Idempotent Corner Algebras and $\mathrm{mod}\text{-}kQ$

This module formalizes the algebra-level half of Section 6.6 (Proposition 6.8, first claim) and the
foundational category $\mathrm{mod}\text{-}kQ$ of finite-dimensional right $kQ$-modules:

* `sigmaIdempotent`, `isIdempotentElem_sigmaIdempotent`, `cornerAlgEquivReducedPathAlgebra`: for
  $A = kQ$, $e = \sum_{u \in \Sigma} e_u$, and $B = eAe$, there is a canonical $k$-algebra
  isomorphism $B \cong kQ_\Sigma$ (Proposition 6.8, `\label{prop:linear}`, `\label{res:6-8}`).
* `pathOp`, `pathUnop`, `pathOpEquiv`, `opPathAlgebraAlgEquiv`: path reversal gives
  $(kQ)^{\mathrm{op}} \cong k(Q^{\mathrm{op}})$, matching right $kQ$-modules with covariant
  representations of $Q^{\mathrm{op}}$ (contravariant $k$-linear representations of
  $\mathrm{Paths}(Q)$).
* `ModkQ`, `modkQEquivFinDimPathModule`: the abelian $k$-linear category $\mathrm{mod}\text{-}kQ$
  and its equivalence with finite-dimensional path-algebra modules.
-/

@[expose] public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat

universe u v w'

/-! ### Part 1: Corner Algebra Isomorphism $B = e(kQ)e \cong kQ_\Sigma$ -/

section CornerAlgebra

variable (k : Type w') [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- The idempotent $e = \sum_{u \in \Sigma} e_u \in kQ$ attached to a vertex subset $\Sigma$
(Section 6.6, line 907). -/
noncomputable def sigmaIdempotent (U : Set Q) : pathAlgebra k Q :=
  @Finset.sum (ReducedQuiver Q U) (pathAlgebra k Q) _
    (@Finset.univ (ReducedQuiver Q U) (Fintype.ofFinite (ReducedQuiver Q U)))
    fun u ↦ PathAlgebra.vertexIdempotent k u.val

theorem sigmaIdempotent_eq_sum (U : Set Q) [Fintype (ReducedQuiver Q U)] :
    sigmaIdempotent k U =
      ∑ u : ReducedQuiver Q U, PathAlgebra.vertexIdempotent k u.val :=
  Finset.sum_congr (congrArg (@Finset.univ (ReducedQuiver Q U)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

theorem sigmaIdempotent_mul_ofPath_of_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.2.1 ∈ U) :
    sigmaIdempotent k U * PathAlgebra.ofPath x = PathAlgebra.ofPath x := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.sum_mul,
    Finset.sum_eq_single_of_mem (⟨x.2.1, hx⟩ : ReducedQuiver Q U) (Finset.mem_univ _)]
  · exact PathAlgebra.vertexIdempotent_mul_ofPath x.2.2
  · intro u _ hu
    have hval : u.val ≠ x.2.1 := fun h ↦ hu (ReducedQuiver.ext h)
    exact PathAlgebra.vertexIdempotent_mul_ofPath_of_ne x hval

theorem sigmaIdempotent_mul_ofPath_of_not_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.2.1 ∉ U) :
    sigmaIdempotent k U * PathAlgebra.ofPath x = 0 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hval : u.val ≠ x.2.1 := fun h ↦ hx (h ▸ u.prop)
  exact PathAlgebra.vertexIdempotent_mul_ofPath_of_ne x hval

theorem ofPath_mul_sigmaIdempotent_of_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.1 ∈ U) :
    PathAlgebra.ofPath x * sigmaIdempotent k U = PathAlgebra.ofPath x := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.mul_sum,
    Finset.sum_eq_single_of_mem (⟨x.1, hx⟩ : ReducedQuiver Q U) (Finset.mem_univ _)]
  · exact PathAlgebra.ofPath_mul_vertexIdempotent x.2.2
  · intro u _ hu
    have hval : u.val ≠ x.1 := fun h ↦ hu (ReducedQuiver.ext h)
    exact PathAlgebra.ofPath_mul_vertexIdempotent_of_ne x hval

theorem ofPath_mul_sigmaIdempotent_of_not_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.1 ∉ U) :
    PathAlgebra.ofPath x * sigmaIdempotent k U = 0 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hval : u.val ≠ x.1 := fun h ↦ hx (h ▸ u.prop)
  exact PathAlgebra.ofPath_mul_vertexIdempotent_of_ne x hval

/-- The element $e = \sum_{u \in \Sigma} e_u$ is an idempotent in $kQ$. -/
theorem isIdempotentElem_sigmaIdempotent (U : Set Q) :
    IsIdempotentElem (sigmaIdempotent k U) := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  change sigmaIdempotent k U * sigmaIdempotent k U = sigmaIdempotent k U
  conv_lhs => rhs; rw [sigmaIdempotent_eq_sum]
  conv_rhs => rw [sigmaIdempotent_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [PathAlgebra.vertexIdempotent_eq_single, ← PathAlgebra.ofPath_eq_single]
  exact sigmaIdempotent_mul_ofPath_of_mem k u.prop

/-- Path-expansion assignment from paths in $Q_\Sigma$ to elements of the corner $e(kQ)e$. -/
noncomputable def reducedTotalPathToCorner (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    (isIdempotentElem_sigmaIdempotent k U).Corner :=
  ⟨PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_sigmaIdempotent k U)).mpr
      ⟨sigmaIdempotent_mul_ofPath_of_mem k x.2.1.prop,
       ofPath_mul_sigmaIdempotent_of_mem k x.1.prop⟩⟩

theorem reducedCorner_hcomp (U : Set Q) {u w z : ReducedQuiver Q U}
    (P : Path u w) (Q_p : Path z u) :
    reducedTotalPathToCorner k U ⟨u, w, P⟩ * reducedTotalPathToCorner k U ⟨z, u, Q_p⟩ =
      reducedTotalPathToCorner k U ⟨z, w, Q_p.comp P⟩ :=
  Subtype.ext <| by
    change PathAlgebra.ofPath ⟨u.val, w.val, expandReducedPath P⟩ *
        PathAlgebra.ofPath ⟨z.val, u.val, expandReducedPath Q_p⟩ =
      PathAlgebra.ofPath ⟨z.val, w.val, expandReducedPath (Q_p.comp P)⟩
    rw [PathAlgebra.ofPath_mul_ofPath_of_comp, expandReducedPath_comp]

theorem reducedCorner_hzero (U : Set Q)
    {x y : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)} (hne : y.2.1 ≠ x.1) :
    reducedTotalPathToCorner k U x * reducedTotalPathToCorner k U y = 0 :=
  Subtype.ext <| by
    have hval : y.2.1.val ≠ x.1.val := fun h ↦ hne (ReducedQuiver.ext h)
    change PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ *
        PathAlgebra.ofPath ⟨y.1.val, y.2.1.val, expandReducedPath y.2.2⟩ = 0
    rw [PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
      PathAlgebra.single_mul_single_of_not_composable hval]

theorem reducedCorner_hone (U : Set Q) :
    @Finset.sum (ReducedQuiver Q U) (isIdempotentElem_sigmaIdempotent k U).Corner _
      (@Finset.univ (ReducedQuiver Q U) (Fintype.ofFinite (ReducedQuiver Q U)))
      (fun v ↦ reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩) = 1 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  apply Subtype.ext
  have hval_sum : ∀ s : Finset (ReducedQuiver Q U),
      (∑ v ∈ s, reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 =
        ∑ v ∈ s, (reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]
  change (∑ v, reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 = sigmaIdempotent k U
  rw [hval_sum]
  conv_rhs => rw [sigmaIdempotent_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change PathAlgebra.ofPath ⟨u.val, u.val, Path.nil⟩ = PathAlgebra.vertexIdempotent k u.val
  rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]

/-- Canonical $k$-algebra homomorphism $kQ_\Sigma \to e(kQ)e$ induced by path expansion. -/
noncomputable def reducedPathAlgebraToCorner (U : Set Q) :
    pathAlgebra k (ReducedQuiver Q U) →ₐ[k] (isIdempotentElem_sigmaIdempotent k U).Corner :=
  PathAlgebra.liftAlgHom k (reducedTotalPathToCorner k U)
    (reducedCorner_hcomp k U) (reducedCorner_hzero k U) (reducedCorner_hone k U)

@[simp]
theorem reducedPathAlgebraToCorner_ofPath (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    (reducedPathAlgebraToCorner k U (PathAlgebra.ofPath x)).1 =
      PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ :=
  congrArg Subtype.val
    (PathAlgebra.liftAlgHom_ofPath k (reducedTotalPathToCorner k U)
      (reducedCorner_hcomp k U) (reducedCorner_hzero k U) (reducedCorner_hone k U) x)

omit [Finite Q] in
private theorem expandTotalPath_injective (U : Set Q) :
    Function.Injective (fun x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U) ↦
      (⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ : TauCeti.Quiver.TotalPath Q)) := by
  rintro ⟨u₁, w₁, P₁⟩ ⟨u₂, w₂, P₂⟩ h
  have hu : u₁ = u₂ :=
    ReducedQuiver.ext (congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.1) h)
  have hw : w₁ = w₂ :=
    ReducedQuiver.ext (congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.1) h)
  subst hu hw
  injection h with _ h₂
  injection h₂ with _ hp
  have hP : P₁ = P₂ :=
    (expandReducedPathEquiv U u₁ w₁).injective
      (((expandReducedPathEquiv_apply P₁).trans hp).trans
        (expandReducedPathEquiv_apply P₂).symm)
  subst hP
  rfl

theorem reducedPathAlgebraToCorner_bijective (U : Set Q) :
    Function.Bijective (reducedPathAlgebraToCorner k U) := by
  constructor
  · intro f g hfg
    suffices ∀ d : pathAlgebra k (ReducedQuiver Q U),
        (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U d).1 =
          Finsupp.mapDomain
            (fun x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U) ↦
              (⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ : TauCeti.Quiver.TotalPath Q))
            ((pathAlgebraBasis k (ReducedQuiver Q U)).repr d) by
      have hf := this f
      have hg := this g
      have hval : (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U f).1 =
          (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U g).1 :=
        congrArg (fun z ↦ (pathAlgebraBasis k Q).repr z.1) hfg
      rw [hf, hg] at hval
      exact (pathAlgebraBasis k (ReducedQuiver Q U)).repr.injective
        (Finsupp.mapDomain_injective (expandTotalPath_injective U) hval)
    intro d
    induction d using PathAlgebra.induction_linear with
    | zero =>
      simp only [map_zero, IsIdempotentElem.Corner.val_zero, Finsupp.mapDomain_zero]
    | add d₁ d₂ hd₁ hd₂ =>
      rw [map_add, IsIdempotentElem.Corner.val_add, map_add, hd₁, hd₂, map_add,
        Finsupp.mapDomain_add]
    | single x c =>
      rw [PathAlgebra.single_eq_smul_ofPath, map_smul, IsIdempotentElem.Corner.val_smul,
        reducedPathAlgebraToCorner_ofPath, map_smul, map_smul, Finsupp.mapDomain_smul]
      congr 1
      rw [PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
        TauCeti.pathAlgebraBasis_repr_single, TauCeti.pathAlgebraBasis_repr_single,
        Finsupp.mapDomain_single]
  · intro b
    let he := isIdempotentElem_sigmaIdempotent k U
    suffices ∀ y : pathAlgebra k Q, he.compress y ∈ Set.range (reducedPathAlgebraToCorner k U) by
      exact Set.mem_range.mp (by simpa only [he.compress_val b] using this b.1)
    intro y
    induction y using PathAlgebra.induction_linear with
    | zero =>
      exact ⟨0, by simp⟩
    | add y₁ y₂ hy₁ hy₂ =>
      obtain ⟨z₁, hz₁⟩ := hy₁
      obtain ⟨z₂, hz₂⟩ := hy₂
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, he.compress_add]⟩
    | single x c =>
      obtain ⟨a, d, p⟩ := x
      rw [PathAlgebra.single_eq_smul_ofPath, he.compress_smul]
      by_cases ha : a ∈ U
      · by_cases hd : d ∈ U
        · let u : ReducedQuiver Q U := ⟨a, ha⟩
          let w : ReducedQuiver Q U := ⟨d, hd⟩
          let P : Path u w := (expandReducedPathEquiv U u w).symm p
          have hP : expandReducedPath P = p := by
            rw [← expandReducedPathEquiv_apply, Equiv.apply_symm_apply]
          refine ⟨c • PathAlgebra.ofPath ⟨u, w, P⟩, Subtype.ext ?_⟩
          rw [map_smul, IsIdempotentElem.Corner.val_smul, reducedPathAlgebraToCorner_ofPath,
            IsIdempotentElem.Corner.val_smul, he.val_compress]
          dsimp only [u, w]
          rw [hP, sigmaIdempotent_mul_ofPath_of_mem k hd, ofPath_mul_sigmaIdempotent_of_mem k ha]
        · refine ⟨0, Subtype.ext ?_⟩
          rw [map_zero, IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_smul,
            he.val_compress, sigmaIdempotent_mul_ofPath_of_not_mem k hd, zero_mul, smul_zero]
      · refine ⟨0, Subtype.ext ?_⟩
        rw [map_zero, IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_smul,
          he.val_compress, mul_assoc, ofPath_mul_sigmaIdempotent_of_not_mem k ha, mul_zero,
          smul_zero]

/-- Proposition 6.8, first claim (`\label{prop:linear}`, `\label{res:6-8}`, line 911): the corner
algebra $B = e(kQ)e$ for $e = \sum_{u \in \Sigma} e_u$ is canonically isomorphic as a $k$-algebra to
the path algebra $kQ_\Sigma$ of the reduced quiver. -/
noncomputable def cornerAlgEquivReducedPathAlgebra (U : Set Q) :
    (isIdempotentElem_sigmaIdempotent k U).Corner ≃ₐ[k] pathAlgebra k (ReducedQuiver Q U) :=
  (AlgEquiv.ofBijective (reducedPathAlgebraToCorner k U)
    (reducedPathAlgebraToCorner_bijective k U)).symm

@[simp]
theorem cornerAlgEquivReducedPathAlgebra_symm_ofPath (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    ((cornerAlgEquivReducedPathAlgebra k U).symm (PathAlgebra.ofPath x)).1 =
      PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ :=
  reducedPathAlgebraToCorner_ofPath k U x

end CornerAlgebra

section SigmaIdempotentFilter

/-- Explicit sum presentation $e = \sum_{v \in Q_0,\, v \in \Sigma} e_v$. -/
theorem sigmaIdempotent_eq_sum_filter (k : Type w') [CommSemiring k] {Q : Type u} [Quiver.{v} Q]
    (U : Set Q) [Fintype Q] [DecidablePred (· ∈ U)] :
    sigmaIdempotent k U =
      ∑ v ∈ Finset.univ.filter (· ∈ U), PathAlgebra.vertexIdempotent k v := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum]
  refine Finset.sum_bij (fun u _ ↦ u.val)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.prop⟩)
    (fun _ _ _ _ h ↦ ReducedQuiver.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

end SigmaIdempotentFilter

/-! ### Part 2: Opposite Quiver Paths, Variance Dictionary, and $\mathrm{mod}\text{-}kQ$ -/

section OppositePathsAndModkQ

/-- Equivalence `R ≃ Rᵒᵖ`. -/
def oppositeEquiv (R : Type u) : R ≃ Rᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

scoped instance instFiniteOpposite {R : Type u} [Finite R] : Finite Rᵒᵖ :=
  Finite.of_equiv R (oppositeEquiv R)

scoped instance instFiniteOppositeHom {R : Type u} [Quiver.{v} R] [∀ a b : R, Finite (a ⟶ b)]
    (x y : Rᵒᵖ) : Finite (x ⟶ y) :=
  Finite.of_equiv (y.unop ⟶ x.unop) Quiver.Hom.opEquiv

/-- Reversing a path in $R$ gives a path in the opposite quiver $R^{\mathrm{op}}$. -/
def pathOp {R : Type u} [Quiver.{v} R] {a : R} :
    ∀ {b : R}, Path a b → Path (op b) (op a)
  | _, .nil => .nil
  | _, .cons p e => (Quiver.Hom.op e).toPath.comp (pathOp p)

/-- Unreversing a path in $R^{\mathrm{op}}$ gives a path in $R$. -/
def pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ}, Path x y → Path y.unop x.unop
  | _, .nil => .nil
  | _, .cons p e => (Quiver.Hom.unop e).toPath.comp (pathUnop p)

@[simp]
theorem pathOp_nil {R : Type u} [Quiver.{v} R] (a : R) :
    pathOp (Path.nil : Path a a) = Path.nil :=
  rfl

@[simp]
theorem pathOp_toPath {R : Type u} [Quiver.{v} R] {a b : R} (e : a ⟶ b) :
    pathOp e.toPath = (Quiver.Hom.op e).toPath := by
  simp [pathOp, Quiver.Hom.toPath]

theorem pathOp_comp {R : Type u} [Quiver.{v} R] {a b c : R} (p : Path a b) :
    ∀ (q : Path b c), pathOp (p.comp q) = (pathOp q).comp (pathOp p)
  | .nil => by simp [pathOp]
  | .cons q e => by
    rw [Path.comp_cons, pathOp, pathOp_comp p q, pathOp, ← Path.comp_assoc]

@[simp]
theorem pathUnop_nil {R : Type u} [Quiver.{v} R] (x : Rᵒᵖ) :
    pathUnop (Path.nil : Path x x) = Path.nil :=
  rfl

@[simp]
theorem pathUnop_toPath {R : Type u} [Quiver.{v} R] {x y : Rᵒᵖ} (e : x ⟶ y) :
    pathUnop e.toPath = (Quiver.Hom.unop e).toPath := by
  simp [pathUnop, Quiver.Hom.toPath]

theorem pathUnop_comp {R : Type u} [Quiver.{v} R] {x y z : Rᵒᵖ} (p : Path x y) :
    ∀ (q : Path y z), pathUnop (p.comp q) = (pathUnop q).comp (pathUnop p)
  | .nil => by simp [pathUnop]
  | .cons q e => by
    rw [Path.comp_cons, pathUnop, pathUnop_comp p q, pathUnop, ← Path.comp_assoc]

@[simp]
theorem pathUnop_pathOp {R : Type u} [Quiver.{v} R] {a : R} :
    ∀ {b : R} (p : Path a b), pathUnop (pathOp p) = p
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathOp, pathUnop_comp, pathUnop_pathOp, pathUnop_toPath]
    exact Path.comp_toPath_eq_cons p e

@[simp]
theorem pathOp_pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ} (p : Path x y), pathOp (pathUnop p) = p
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathUnop, pathOp_comp, pathOp_pathUnop, pathOp_toPath]
    exact Path.comp_toPath_eq_cons p e

/-- Equivalence `Path a b ≃ Path (op b) (op a)` reversing directed paths. -/
def pathOpEquiv {R : Type u} [Quiver.{v} R] (a b : R) :
    Path a b ≃ Path (op b) (op a) where
  toFun := pathOp
  invFun := pathUnop
  left_inv := pathUnop_pathOp
  right_inv := pathOp_pathUnop

@[simp]
theorem length_pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ} (p : Path x y), (pathUnop p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathUnop, Path.length_comp, length_pathUnop p, Path.length_toPath, Path.length_cons,
      Nat.add_comm]

theorem isAcyclic_opposite {R : Type u} [Quiver.{v} R] (hR : Quiver.IsAcyclic R) :
    Quiver.IsAcyclic Rᵒᵖ := by
  rw [Quiver.isAcyclic_iff_forall_length_eq_zero]
  intro x p
  rw [← length_pathUnop p]
  exact hR.length_eq_zero (pathUnop p)

theorem finite_opposite_hom {R : Type u} [Quiver.{v} R] [∀ a b : R, Finite (a ⟶ b)]
    (x y : Rᵒᵖ) : Finite (x ⟶ y) :=
  inferInstance

theorem finite_path_of_isAcyclic {R : Type u} [Quiver.{v} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (a b : R) :
    Finite (Path a b) := by
  have _ : Finite (TauCeti.Quiver.TotalPath R) := TauCeti.finite_paths_of_isAcyclic hR
  exact Finite.of_injective (fun p : Path a b ↦ (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath R))
    fun p₁ p₂ h ↦ by
      injection h with _ h₂
      injection h₂ with _ hp

/-- Variance dictionary isomorphism $(kQ)^{\mathrm{op}} \simeq_k k(Q^{\mathrm{op}})$ identifying
right $kQ$-modules with left $k(Q^{\mathrm{op}})$-modules (Section 2 & Section 8.2). -/
noncomputable def opPathAlgebraAlgEquiv (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] :
    (pathAlgebra k Q)ᵐᵒᵖ ≃ₐ[k] pathAlgebra k Qᵒᵖ :=
  AlgEquiv.ofAlgHom
    (AlgHom.opComm
      (PathAlgebra.liftAlgHom k
        (fun x : TauCeti.Quiver.TotalPath Q ↦
          MulOpposite.op (PathAlgebra.ofPath ⟨op x.2.1, op x.1, pathOp x.2.2⟩))
        (fun {a b c} p q ↦ by
          rw [← MulOpposite.op_mul, PathAlgebra.ofPath_mul_ofPath_of_comp, ← pathOp_comp])
        (fun {x y} hne ↦ by
          have hop : op x.1 ≠ op y.2.1 := fun h ↦ hne (congrArg Opposite.unop h).symm
          rw [← MulOpposite.op_mul, PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
            PathAlgebra.single_mul_single_of_not_composable hop, MulOpposite.op_zero])
        (by
          let _ : Fintype Q := Fintype.ofFinite Q
          let _ : Fintype Qᵒᵖ := Fintype.ofFinite Qᵒᵖ
          rw [← Finset.op_sum Finset.univ]
          refine (congrArg MulOpposite.op ?_).trans
            (congrArg MulOpposite.op PathAlgebra.one_def.symm)
          refine Finset.sum_bij (fun v _ ↦ op v) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Opposite.op_injective h)
            (fun x _ ↦ ⟨x.unop, Finset.mem_univ _, rfl⟩) fun v _ ↦ ?_
          change PathAlgebra.ofPath ⟨op v, op v, Path.nil⟩ = PathAlgebra.vertexIdempotent k (op v)
          rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single])))
    (PathAlgebra.liftAlgHom k
      (fun x : TauCeti.Quiver.TotalPath Qᵒᵖ ↦
        MulOpposite.op (PathAlgebra.ofPath ⟨x.2.1.unop, x.1.unop, pathUnop x.2.2⟩))
      (fun {x y z} p q ↦ by
        rw [← MulOpposite.op_mul, PathAlgebra.ofPath_mul_ofPath_of_comp, ← pathUnop_comp])
      (fun {x y} hne ↦ by
        have hunop : x.1.unop ≠ y.2.1.unop := fun h ↦ hne (Opposite.unop_injective h.symm)
        rw [← MulOpposite.op_mul, PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
          PathAlgebra.single_mul_single_of_not_composable hunop, MulOpposite.op_zero])
      (by
        let _ : Fintype Q := Fintype.ofFinite Q
        let _ : Fintype Qᵒᵖ := Fintype.ofFinite Qᵒᵖ
        rw [← Finset.op_sum Finset.univ]
        refine (congrArg MulOpposite.op ?_).trans
          (congrArg MulOpposite.op PathAlgebra.one_def.symm)
        refine Finset.sum_bij (fun x _ ↦ x.unop) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Opposite.unop_injective h)
          (fun v _ ↦ ⟨op v, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
        change PathAlgebra.ofPath ⟨x.unop, x.unop, Path.nil⟩ = PathAlgebra.vertexIdempotent k x.unop
        rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]))
    (PathAlgebra.algHom_ext k fun ⟨x, y, p⟩ ↦ by simp)
    (AlgHom.unop.injective <| PathAlgebra.algHom_ext k fun ⟨a, b, p⟩ ↦ by simp)

/-- The abelian $k$-linear category $\mathrm{mod}\text{-}kQ$ of finite-dimensional right
$kQ$-modules, realized as pointwise finite-dimensional representations of $Q^{\mathrm{op}}$
(contravariant $k$-linear representations of $\mathrm{Paths}(Q)$, Section 6.6 & Section 7). -/
abbrev ModkQ (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (TauCeti.IsFinDim.{u, u, u, u} k Qᵒᵖ)

/-- Standard `HasExt` instance on `ModkQ k Q` scoped to this paper's namespace. -/
scoped instance instHasExtModkQ (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] :
    CategoryTheory.HasExt.{u + 1} (ModkQ k Q) :=
  CategoryTheory.HasExt.standard (ModkQ k Q)

namespace ModkQ

variable {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]

/-- Vector space $M(v)$ assigned by $M \in \mathrm{mod}\text{-}kQ$ to a vertex $v \in Q_0$. -/
def eval (M : ModkQ k Q) (v : Q) : ModuleCat.{u} k :=
  M.obj.obj (ofVertex (op v))

instance instFiniteDimensionalEval (M : ModkQ k Q) (v : Q) :
    FiniteDimensional k (M.eval v) :=
  TauCeti.isFinDim_iff.mp M.property (ofVertex (op v))

/-- Contravariant structure map $M(p) : M(v) \to M(u)$ along a path $p : u \to v$ in $Q$. -/
def mapPath (M : ModkQ k Q) {u v : Q} (p : Path u v) : M.eval v ⟶ M.eval u :=
  M.obj.map (pathToHom (R := Qᵒᵖ) (pathOp p))

/-- Contravariant structure map $M(a) : M(v) \to M(u)$ along an arrow $a : u \to v$ in $Q$. -/
def mapArrow (M : ModkQ k Q) {u v : Q} (a : u ⟶ v) : M.eval v ⟶ M.eval u :=
  M.mapPath a.toPath

@[simp]
theorem mapPath_nil (M : ModkQ k Q) (v : Q) :
    M.mapPath (Path.nil : Path v v) = 𝟙 (M.eval v) := by
  change M.obj.map (pathToHom (R := Qᵒᵖ) Path.nil) = 𝟙 _
  rw [pathToHom_nil]
  exact M.obj.map_id _

theorem mapPath_comp (M : ModkQ k Q) {u v w : Q} (p : Path u v) (q : Path v w) :
    M.mapPath (p.comp q) = M.mapPath q ≫ M.mapPath p := by
  change M.obj.map (pathToHom (R := Qᵒᵖ) (pathOp (p.comp q))) = _
  rw [pathOp_comp, pathToHom_comp, M.obj.map_comp]
  rfl

/-- Component $f_v : M(v) \to N(v)$ of a morphism $f : M \to N$ in $\mathrm{mod}\text{-}kQ$. -/
def appHom {M N : ModkQ k Q} (f : M ⟶ N) (v : Q) : M.eval v ⟶ N.eval v :=
  f.hom.app (ofVertex (op v))

theorem appHom_naturality_path {M N : ModkQ k Q} (f : M ⟶ N) {u v : Q} (p : Path u v) :
    M.mapPath p ≫ appHom f u = appHom f v ≫ N.mapPath p :=
  f.hom.naturality (pathToHom (R := Qᵒᵖ) (pathOp p))

theorem hom_ext {M N : ModkQ k Q} {f g : M ⟶ N} (h : ∀ v : Q, appHom f v = appHom g v) :
    f = g := by
  apply (ObjectProperty.ι _).map_injective
  refine NatTrans.ext (funext fun x ↦ ?_)
  have hx : x = ofVertex (op (toVertex x).unop) := by
    rw [Opposite.op_unop]
    rfl
  rw [hx]
  exact h (toVertex x).unop

end ModkQ

/-- Equivalence between `ModkQ k Q` and finite-dimensional modules over `pathAlgebra k Qᵒᵖ`
($\cong (kQ)^{\mathrm{op}}$). -/
noncomputable def modkQEquivFinDimPathModule (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q]
    [Finite Q] :
    ModkQ k Q ≌
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
  let E := TauCeti.quiverRepEquivalence.{u, u, u, u} k Qᵒᵖ
  let F : ModkQ k Q ⥤
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.functor) fun M ↦
      TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Qᵒᵖ M.obj M.property
  let G :
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) ⥤ ModkQ k Q :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.inverse) fun N ↦ by
      change TauCeti.IsFinDim k Qᵒᵖ (E.inverse.obj N.obj)
      rw [TauCeti.quiverRepEquivalence_inverse]
      exact TauCeti.isFinDim_quiverRepFunctor_obj k Qᵒᵖ N.obj N.property
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun M ↦
        { hom := ObjectProperty.homMk (E.unitIso.hom.app M.obj)
          inv := ObjectProperty.homMk (E.unitIso.inv.app M.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).inv_hom_id })
      fun f ↦ (ObjectProperty.ι _).map_injective (E.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents
      (fun N ↦
        { hom := ObjectProperty.homMk (E.counitIso.hom.app N.obj)
          inv := ObjectProperty.homMk (E.counitIso.inv.app N.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).inv_hom_id })
      fun g ↦ (ObjectProperty.ι _).map_injective (E.counitIso.hom.naturality g.hom))

end OppositePathsAndModkQ

end Papers.arxiv_2510_23580
