module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Forsman, "Semi-abelian by Design:
   Johnstone Algebras Unifying Implication and Division", arXiv:2504.19877 (v1),
   https://arxiv.org/abs/2504.19877v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19877.Johnstone
public import Papers.arxiv_2504_19877.ProtomodularNoGo
public import Papers.arxiv_2504_19877.RelativeClosure

import Mathlib.CategoryTheory.Equivalence
import TauCeti.ModelTheory.Term.Substitution

/-!
# Syntactic and Categorical Semi-Abelianity of Johnstone Varieties

This module formalizes the universal-algebraic and categorical theory of Johnstone algebras and
their enhanced varieties over the canonical algebraic language `(*, ⇨, 1)` from David Forsman,
*"Semi-abelian by Design: Johnstone Algebras Unifying Implication and Division"*
(`arXiv:2504.19877v1`).

## Main declarations

- `FirstOrder.Language.MulImpOneFunc`, `FirstOrder.Language.mulImpOneLanguage`,
  `FirstOrder.Language.instIsAlgebraicMulImpOneLanguage`,
  `FirstOrder.Language.mulImpOneStructureOfOps`, `FirstOrder.Language.mulOfMulImpOneStructure`,
  `FirstOrder.Language.himpOfMulImpOneStructure`, `FirstOrder.Language.oneOfMulImpOneStructure`,
  `FirstOrder.Language.mulImpOneStructureOfOps_extracted`,
  `FirstOrder.Language.mulImpOneStructureEquiv`: the canonical `(*, ⇨, 1)` first-order language and
  its bijection with `(Mul M, HImp M, One M)` structures.
- `FirstOrder.Language.jReflFinEq`, `FirstOrder.Language.jUnitRedFinEq`,
  `FirstOrder.Language.jMonotoneDivFinEq`, `FirstOrder.Language.johnstoneVariety`,
  `FirstOrder.Language.johnstoneTheory`, `FirstOrder.Language.johnstoneProtomodularTerms`,
  `FirstOrder.Language.johnstoneVariety_models_iff`: the equational variety `J` of Johnstone
  algebras, its `ℕ`-variable equational theory, its syntactic protomodular terms, and its model
  characterization via `JohnstoneAlgebra`.
- `FirstOrder.Language.ded_mul_one_johnstoneTheory`,
  `FirstOrder.Language.isPointedBy_one_johnstoneTheory`,
  `FirstOrder.Language.isPointedTheory_johnstoneTheory`,
  `FirstOrder.Language.johnstoneProtomodularTerms_holds`,
  `FirstOrder.Language.isProtomodularTheory_johnstoneTheory`,
  `FirstOrder.Language.isSemiAbelianTheory_johnstoneTheory`,
  `FirstOrder.Language.isMalcevTheory_johnstoneTheory`,
  `FirstOrder.Language.isSemiAbelian_johnstoneVariety_modelCat`: syntactic pointedness, right
  identity, protomodularity, Malcev and semi-abelian properties of `J`, and categorical
  `CategoryTheory.IsSemiAbelian` on `Variety.ModelCat johnstoneVariety`.
- `FirstOrder.Language.isPReflexive_impLe_johnstoneTheory`,
  `FirstOrder.Language.isPAntisymmetric_impLe_johnstoneTheory`,
  `FirstOrder.Language.isSemiDeterminedBy_impLe_johnstoneTheory`,
  `FirstOrder.Language.ded_johnstoneTheory_iff_ded_altJohnstoneTheory`,
  `FirstOrder.Language.not_ded_johnstoneTheory_theta2_self_eq_var`: syntactic reflexivity,
  anti-symmetry, and semi-determination of `x ⇨ y ≈ 1` in `J`, together with the syntactic
  equivalence replacing unit-reduction by `θ₂(x, x) ≈ 1` and `x * 1 ≈ x`.
- `FirstOrder.Language.residuatedJohnstoneVariety`,
  `FirstOrder.Language.compositionalJohnstoneVariety`, `FirstOrder.Language.rbjVariety`,
  `FirstOrder.Language.rbcjVariety`, `FirstOrder.Language.leftLoopVariety`,
  `FirstOrder.Language.hoopVariety`, `FirstOrder.Language.heytingSemilatticeVariety`,
  `FirstOrder.Language.isSemiAbelianTheory_of_johnstone_subset`,
  `FirstOrder.Language.isSemiAbelian_modelCat_of_johnstone_subset`,
  `FirstOrder.Language.ded_monotone_exchange_residuatedJohnstoneVariety`,
  `FirstOrder.Language.rbjVariety_models_iff`, `FirstOrder.Language.rbcjVariety_models_iff`:
  enhanced Johnstone varieties, preservation of syntactic and categorical semi-abelianity across all
  extensions of `J`, syntactic derivation of the M-axiom from residuation and monotone division,
  model characterizations, and concrete separating `Variety.Models` witnesses.
- `MulImpOneHom`, `JohnstoneAlgCat`, `JohnstoneAlgCat.equivModelCat`: concrete category of bundled
  Johnstone algebras and its categorical equivalence with `Variety.ModelCat johnstoneVariety`.

## Source correspondence

`main.tex` (`arXiv:2504.19877v1`):
- Introduction (lines 84–103): `johnstoneProtomodularTerms`, `altJohnstoneTheory`,
  `ded_johnstoneTheory_iff_ded_altJohnstoneTheory`,
  `not_ded_johnstoneTheory_theta2_self_eq_var`.
- `\label{Examples of theories}` (b), (c), (e) (lines 170–241): `MulImpOneFunc`,
  `mulImpOneLanguage`, `leftLoopVariety`, `hoopVariety`, `heytingSemilatticeVariety`,
  `ded_monotone_exchange_residuatedJohnstoneVariety`, `leftLoopVariety_models_iff`,
  `hoopVariety_models_iff`, `heytingSemilatticeVariety_models_iff`.
- `\label{def:johnstone_algebra}` (lines 595–609): `jReflFinEq`, `jUnitRedFinEq`,
  `jMonotoneDivFinEq`, `johnstoneVariety`, `johnstoneTheory`, `johnstoneProtomodularTerms`,
  `johnstoneVariety_models_iff`, `JohnstoneAlgCat`, `JohnstoneAlgCat.equivModelCat`.
- `\label{thm:J_properties}` (lines 616–665): `ded_mul_one_johnstoneTheory`,
  `isPointedBy_one_johnstoneTheory`, `isPointedTheory_johnstoneTheory`,
  `johnstoneProtomodularTerms_holds`, `isProtomodularTheory_johnstoneTheory`,
  `isSemiAbelianTheory_johnstoneTheory`, `isMalcevTheory_johnstoneTheory`,
  `isSemiAbelian_johnstoneVariety_modelCat`, `isPReflexive_impLe_johnstoneTheory`,
  `isPAntisymmetric_impLe_johnstoneTheory`, `isSemiDeterminedBy_impLe_johnstoneTheory`.
- `\label{Properties of Johnstone algebras}` and concluding unification remark (lines 667–732):
  `residuatedJohnstoneVariety`, `compositionalJohnstoneVariety`, `rbjVariety`, `rbcjVariety`,
  `isSemiAbelianTheory_of_johnstone_subset`, `isSemiAbelian_modelCat_of_johnstone_subset`,
  `isSemiAbelianTheory_residuatedJohnstoneVariety`..`isSemiAbelianTheory_heytingSemilatticeVariety`,
  `isSemiAbelian_residuatedJohnstoneVariety_modelCat`..
  `isSemiAbelian_heytingSemilatticeVariety_modelCat`, `isEquationalOrder_impLe_rbjVariety`,
  `isEquationalOrder_impLe_rbcjVariety`, `rbjVariety_models_iff`, `rbcjVariety_models_iff`,
  `johnstoneVariety_models_commLoop6_separating`, `hoopVariety_models_negIntHoop_separating`,
  `rbcjVariety_models_int_prod_heytingFin3_separating`.

## Formalization Notes

- Introduction, line 102 (`arXiv:2504.19877v1`): in the remark noting that unit-reduction
  `e → x ≈ x` in `J` can be equivalently replaced by two equations via substituting `y := x` in
  monotone division, the first replacement equation is printed as `θ₂(x, x) ≈ x` rather than
  `θ₂(x, x) ≈ e`. Syntactically, `J ⊬ θ₂(x, x) ≈ x`
  (`not_ded_johnstoneTheory_theta2_self_eq_var`), whereas replacing unit-reduction by
  `θ₂(x, x) ≈ e` and `x * e ≈ x` yields an equivalent equational theory
  (`ded_johnstoneTheory_iff_ded_altJohnstoneTheory`).
-/

@[expose] public section

universe w

open CategoryTheory FirstOrder

namespace FirstOrder.Language

/-! ### 1. Canonical `(*, ⇨, 1)` Algebraic Language -/

section MulImpOneLanguage

/-- Function symbols of the algebraic signature `(*, ⇨, 1)` of arities `(2, 2, 0)`. -/
inductive MulImpOneFunc : ℕ → Type
  /-- Binary multiplication symbol `*` of arity `2`. -/ | mul : MulImpOneFunc 2
  /-- Binary implication/division symbol `⇨` of arity `2`. -/ | himp : MulImpOneFunc 2
  /-- Distinguished unit constant symbol `1` of arity `0`. -/ | one : MulImpOneFunc 0
  deriving DecidableEq

/-- The purely algebraic first-order language `mulImpOneLanguage` of signature `(*, ⇨, 1)`. -/
def mulImpOneLanguage : Language.{0, 0} where
  Functions := MulImpOneFunc
  Relations _ := Empty

/-- Definitional unfolding of `mulImpOneLanguage`. -/
theorem mulImpOneLanguage_def : mulImpOneLanguage = ⟨MulImpOneFunc, fun _ ↦ Empty⟩ := rfl

/-- `mulImpOneLanguage` is purely algebraic (has no relation symbols). -/
instance instIsAlgebraicMulImpOneLanguage : mulImpOneLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Syntactic binary multiplication `s * t` on `mulImpOneLanguage.Term α`. -/
instance instMulMulImpOneTerm {α : Type*} : Mul (mulImpOneLanguage.Term α) :=
  ⟨fun s t ↦ Term.func (L := mulImpOneLanguage) MulImpOneFunc.mul ![s, t]⟩
/-- Syntactic binary implication `s ⇨ t` on `mulImpOneLanguage.Term α`. -/
instance instHImpMulImpOneTerm {α : Type*} : HImp (mulImpOneLanguage.Term α) :=
  ⟨fun s t ↦ Term.func (L := mulImpOneLanguage) MulImpOneFunc.himp ![s, t]⟩
/-- Syntactic unit constant `1` on `mulImpOneLanguage.Term α`. -/
instance instOneMulImpOneTerm {α : Type*} : One (mulImpOneLanguage.Term α) :=
  ⟨Constants.term (L := mulImpOneLanguage) MulImpOneFunc.one⟩

/-- Canonical `mulImpOneLanguage.Structure` induced by `[Mul M] [HImp M] [One M]`. -/
@[instance_reducible]
def mulImpOneStructureOfOps (M : Type w) [Mul M] [HImp M] [One M] :
    mulImpOneLanguage.Structure M where
  funMap {n} f := match n, f with
    | _, MulImpOneFunc.mul => fun x ↦ x 0 * x 1
    | _, MulImpOneFunc.himp => fun x ↦ x 0 ⇨ x 1
    | _, MulImpOneFunc.one => fun _ ↦ (1 : M)
  RelMap r := nomatch r

/-- Extract `[Mul M]` from a `mulImpOneLanguage.Structure M`. -/
@[instance_reducible]
def mulOfMulImpOneStructure (M : Type w) [mulImpOneLanguage.Structure M] : Mul M :=
  ⟨fun a b ↦ Structure.funMap (L := mulImpOneLanguage) MulImpOneFunc.mul ![a, b]⟩
/-- Extract `[HImp M]` from a `mulImpOneLanguage.Structure M`. -/
@[instance_reducible]
def himpOfMulImpOneStructure (M : Type w) [mulImpOneLanguage.Structure M] : HImp M :=
  ⟨fun a b ↦ Structure.funMap (L := mulImpOneLanguage) MulImpOneFunc.himp ![a, b]⟩
/-- Extract `[One M]` from a `mulImpOneLanguage.Structure M`. -/
@[instance_reducible]
def oneOfMulImpOneStructure (M : Type w) [mulImpOneLanguage.Structure M] : One M :=
  ⟨Structure.funMap (L := mulImpOneLanguage) MulImpOneFunc.one Fin.elim0⟩

/-- Round-trip identity recovering any `mulImpOneLanguage.Structure` from its extracted `(*, ⇨, 1)`
operations. -/
theorem mulImpOneStructureOfOps_extracted (M : Type w) [S : mulImpOneLanguage.Structure M] :
    @mulImpOneStructureOfOps M (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
      (oneOfMulImpOneStructure M) = S := by
  apply Structure.ext
  · funext _ f x; cases f with
    | mul =>
      change @Structure.funMap mulImpOneLanguage M S 2 MulImpOneFunc.mul ![x 0, x 1] = _
      congr 1; funext k; fin_cases k <;> rfl
    | himp =>
      change @Structure.funMap mulImpOneLanguage M S 2 MulImpOneFunc.himp ![x 0, x 1] = _
      congr 1; funext k; fin_cases k <;> rfl
    | one =>
      change @Structure.funMap mulImpOneLanguage M S 0 MulImpOneFunc.one Fin.elim0 = _
      congr 1; exact Subsingleton.elim _ _
  · funext _ r; exact Empty.elim r

/-- Canonical bijection between `mulImpOneLanguage.Structure M` and `Mul M × HImp M × One M`. -/
def mulImpOneStructureEquiv (M : Type w) :
    mulImpOneLanguage.Structure M ≃ Mul M × HImp M × One M where
  toFun S := (@mulOfMulImpOneStructure M S, @himpOfMulImpOneStructure M S,
    @oneOfMulImpOneStructure M S)
  invFun p := @mulImpOneStructureOfOps M p.1 p.2.1 p.2.2
  left_inv S := @mulImpOneStructureOfOps_extracted M S
  right_inv := fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ ↦ rfl

@[simp, grind =] theorem mulImpOneStructureEquiv_apply (M : Type w)
    (S : mulImpOneLanguage.Structure M) :
    mulImpOneStructureEquiv M S =
      (@mulOfMulImpOneStructure M S, @himpOfMulImpOneStructure M S,
        @oneOfMulImpOneStructure M S) := rfl

@[simp, grind =] theorem mulImpOneStructureEquiv_symm_apply (M : Type w)
    (p : Mul M × HImp M × One M) :
    (mulImpOneStructureEquiv M).symm p = @mulImpOneStructureOfOps M p.1 p.2.1 p.2.2 := rfl

@[simp, grind =] theorem realize_mulImpOne_mul {M : Type w} [Mul M] [HImp M] [One M] {α : Type*}
    (s t : mulImpOneLanguage.Term α) (v : α → M) :
    @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v (s * t) =
      @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v s *
        @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v t := rfl

@[simp, grind =] theorem realize_mulImpOne_himp {M : Type w} [Mul M] [HImp M] [One M] {α : Type*}
    (s t : mulImpOneLanguage.Term α) (v : α → M) :
    @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v (s ⇨ t) =
      @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v s ⇨
        @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v t := rfl

@[simp, grind =] theorem realize_mulImpOne_one {M : Type w} [Mul M] [HImp M] [One M] {α : Type*}
    (v : α → M) :
    @Term.realize mulImpOneLanguage M (mulImpOneStructureOfOps M) α v
        (1 : mulImpOneLanguage.Term α) = (1 : M) := rfl

private theorem relabel_mulImpOne_mul {α β : Type*} (g : α → β)
    (s t : mulImpOneLanguage.Term α) : (s * t).relabel g = s.relabel g * t.relabel g := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.mul (Term.relabel g ∘ ![s, t]) = _
  congr 1; funext k; fin_cases k <;> rfl

@[simp] private theorem relabel_mulImpOne_himp {α β : Type*} (g : α → β)
    (s t : mulImpOneLanguage.Term α) : (s ⇨ t).relabel g = s.relabel g ⇨ t.relabel g := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.himp (Term.relabel g ∘ ![s, t]) = _
  congr 1; funext k; fin_cases k <;> rfl

@[simp] private theorem relabel_mulImpOne_one {α β : Type*} (g : α → β) :
    (1 : mulImpOneLanguage.Term α).relabel g = 1 := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.one (Term.relabel g ∘ Fin.elim0) = _
  congr 1; exact Subsingleton.elim _ _

private theorem subst_mulImpOne_mul {α β : Type*} (σ : α → mulImpOneLanguage.Term β)
    (s t : mulImpOneLanguage.Term α) : (s * t).subst σ = s.subst σ * t.subst σ := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.mul (fun i ↦ (![s, t] i).subst σ) = _
  congr 1; funext k; fin_cases k <;> rfl

@[simp] private theorem subst_mulImpOne_himp {α β : Type*} (σ : α → mulImpOneLanguage.Term β)
    (s t : mulImpOneLanguage.Term α) : (s ⇨ t).subst σ = s.subst σ ⇨ t.subst σ := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.himp (fun i ↦ (![s, t] i).subst σ) = _
  congr 1; funext k; fin_cases k <;> rfl

@[simp] private theorem subst_mulImpOne_one {α β : Type*} (σ : α → mulImpOneLanguage.Term β) :
    (1 : mulImpOneLanguage.Term α).subst σ = 1 := by
  change Term.func (L := mulImpOneLanguage) MulImpOneFunc.one
    (fun i : Fin 0 ↦ (Fin.elim0 i : mulImpOneLanguage.Term α).subst σ) = _
  congr 1; exact Subsingleton.elim _ _

private theorem var_relabel {n : ℕ} (i : Fin n) :
    (Term.var i : mulImpOneLanguage.Term (Fin n)).relabel Fin.val = Term.var i.val := rfl

private theorem var_relabel_fin {m : ℕ} (g : Fin m → ℕ) (i : Fin m) :
    (Term.var i : mulImpOneLanguage.Term (Fin m)).relabel g = Term.var (g i) := rfl

private theorem var_subst (σ : ℕ → mulImpOneLanguage.Term ℕ) (k : ℕ) :
    (Term.var k : mulImpOneLanguage.Term ℕ).subst σ = σ k := rfl

private theorem ded_mul_congr {T : Set (mulImpOneLanguage.Equation ℕ)}
    {a₁ a₂ b₁ b₂ : mulImpOneLanguage.Term ℕ}
    (ha : Ded T a₁ a₂) (hb : Ded T b₁ b₂) : Ded T (a₁ * b₁) (a₂ * b₂) :=
  Ded.func (L := mulImpOneLanguage) (n := 2) MulImpOneFunc.mul (ts₁ := ![a₁, b₁]) (ts₂ := ![a₂, b₂])
    fun k ↦ by fin_cases k; exacts [ha, hb]

private theorem ded_himp_congr {T : Set (mulImpOneLanguage.Equation ℕ)}
    {a₁ a₂ b₁ b₂ : mulImpOneLanguage.Term ℕ}
    (ha : Ded T a₁ a₂) (hb : Ded T b₁ b₂) : Ded T (a₁ ⇨ b₁) (a₂ ⇨ b₂) :=
  Ded.func (L := mulImpOneLanguage) (n := 2) MulImpOneFunc.himp (ts₁ := ![a₁, b₁])
    (ts₂ := ![a₂, b₂]) fun k ↦ by fin_cases k; exacts [ha, hb]

private theorem sat_mulImpOne_eq1 {M : Type w} [mulImpOneLanguage.Structure M]
    (s t : mulImpOneLanguage.Term (Fin 1)) :
    SatisfiesEquation M s t ↔ ∀ x : M, s.realize ![x] = t.realize ![x] :=
  ⟨fun h x ↦ satisfiesEquation_iff.mp h ![x],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0] by funext k; fin_cases k; rfl]; exact h (v 0)⟩

private theorem sat_mulImpOne_eq2 {M : Type w} [mulImpOneLanguage.Structure M]
    (s t : mulImpOneLanguage.Term (Fin 2)) :
    SatisfiesEquation M s t ↔ ∀ x y : M, s.realize ![x, y] = t.realize ![x, y] :=
  ⟨fun h x y ↦ satisfiesEquation_iff.mp h ![x, y],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0, v 1] by funext k; fin_cases k <;> rfl]; exact h (v 0) (v 1)⟩

private theorem sat_mulImpOne_eq3 {M : Type w} [mulImpOneLanguage.Structure M]
    (s t : mulImpOneLanguage.Term (Fin 3)) :
    SatisfiesEquation M s t ↔ ∀ x y z : M, s.realize ![x, y, z] = t.realize ![x, y, z] :=
  ⟨fun h x y z ↦ satisfiesEquation_iff.mp h ![x, y, z],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0, v 1, v 2] by funext k; fin_cases k <;> rfl]; exact h (v 0) (v 1) (v 2)⟩

/-! ### 2. Theory `J`, Syntactic and Categorical Semi-Abelianity, and Axiom Equivalence -/

/-- Reflexivity `x ⇨ x ≈ 1` as a finitary equation in `mulImpOneLanguage`. -/
def jReflFinEq : mulImpOneLanguage.FinEquation := ⟨1, Term.var 0 ⇨ Term.var 0, 1⟩
/-- Definitional unfolding of `jReflFinEq`. -/
theorem jReflFinEq_def : jReflFinEq = ⟨1, Term.var 0 ⇨ Term.var 0, 1⟩ := rfl

/-- Unit-reduction `1 ⇨ x ≈ x` as a finitary equation in `mulImpOneLanguage`. -/
def jUnitRedFinEq : mulImpOneLanguage.FinEquation := ⟨1, 1 ⇨ Term.var 0, Term.var 0⟩
/-- Definitional unfolding of `jUnitRedFinEq`. -/
theorem jUnitRedFinEq_def : jUnitRedFinEq = ⟨1, 1 ⇨ Term.var 0, Term.var 0⟩ := rfl

/-- Monotone division `((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) ≈ x` as a finitary equation in
`mulImpOneLanguage`. -/
def jMonotoneDivFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) *
      (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0), Term.var 0⟩
/-- Definitional unfolding of `jMonotoneDivFinEq`. -/
theorem jMonotoneDivFinEq_def :
    jMonotoneDivFinEq =
      ⟨2, ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) *
          (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0), Term.var 0⟩ := rfl

/-- The equational variety `johnstoneVariety` of Johnstone algebras (`J`-algebras) over
`mulImpOneLanguage`, defined by reflexivity, unit-reduction, and monotone division. -/
def johnstoneVariety : mulImpOneLanguage.Variety :=
  ⟨{jReflFinEq, jUnitRedFinEq, jMonotoneDivFinEq}⟩
/-- Definitional unfolding of `johnstoneVariety`. -/
theorem johnstoneVariety_def :
    johnstoneVariety = ⟨{jReflFinEq, jUnitRedFinEq, jMonotoneDivFinEq}⟩ := rfl

/-- The `ℕ`-indexed equational theory `johnstoneTheory` (`J`) of Johnstone algebras. -/
def johnstoneTheory : Set (mulImpOneLanguage.Equation ℕ) :=
  finEquationsToNat johnstoneVariety.equations
/-- Definitional unfolding of `johnstoneTheory`. -/
theorem johnstoneTheory_def :
    johnstoneTheory = finEquationsToNat johnstoneVariety.equations := rfl

/-- The syntactic Johnstone protomodular terms `θ(x₀, x₁, x₂) = (x₁ ⇨ x₀) * x₂`, `θ₁(x, y) = x ⇨ y`,
`θ₂(x, y) = ((x ⇨ y) ⇨ y) ⇨ x`, and closed constants `(1, 1)` over `mulImpOneLanguage`. -/
def johnstoneProtomodularTerms : mulImpOneLanguage.ProtomodularTerms where
  arity := 2
  recon := (Term.var 1 ⇨ Term.var 0) * Term.var 2
  bin := ![Term.var 0 ⇨ Term.var 1, ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0]
  const := ![1, 1]

/-- Definitional unfolding of `johnstoneProtomodularTerms`. -/
theorem johnstoneProtomodularTerms_def :
    johnstoneProtomodularTerms =
      ⟨2, (Term.var 1 ⇨ Term.var 0) * Term.var 2,
        ![Term.var 0 ⇨ Term.var 1, ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0],
        ![1, 1]⟩ := rfl

/-- Every `JohnstoneAlgebra M` models `johnstoneVariety` under `mulImpOneStructureOfOps M`. -/
theorem johnstoneVariety_models_of_johnstoneAlgebra (M : Type w) [JohnstoneAlgebra M] :
    @Variety.Models mulImpOneLanguage johnstoneVariety M (mulImpOneStructureOfOps M) := by
  let _ : mulImpOneLanguage.Structure M := mulImpOneStructureOfOps M
  rw [Variety.models_iff, johnstoneVariety_def]
  rintro e (rfl | rfl | rfl)
  · exact (sat_mulImpOne_eq1 _ _).mpr JohnstoneAlgebra.himp_self
  · exact (sat_mulImpOne_eq1 _ _).mpr JohnstoneAlgebra.one_himp
  · exact (sat_mulImpOne_eq2 _ _).mpr JohnstoneAlgebra.monotone_div

/-- From `johnstoneVariety.Models M`, derive the three Johnstone algebra laws on extracted
operations. -/
theorem johnstone_props_of_models {M : Type w} [S : mulImpOneLanguage.Structure M]
    (hM : johnstoneVariety.Models M) :
    let _ : Mul M := mulOfMulImpOneStructure M
    let _ : HImp M := himpOfMulImpOneStructure M
    let _ : One M := oneOfMulImpOneStructure M
    (∀ x : M, x ⇨ x = 1) ∧ (∀ x : M, 1 ⇨ x = x) ∧
      (∀ x y : M, ((x ⇨ y) ⇨ y) * (((x ⇨ y) ⇨ y) ⇨ x) = x) := by
  let _ : Mul M := mulOfMulImpOneStructure M
  let _ : HImp M := himpOfMulImpOneStructure M
  let _ : One M := oneOfMulImpOneStructure M
  have hS : mulImpOneStructureOfOps M = S := @mulImpOneStructureOfOps_extracted M S
  have hM' : @Variety.Models mulImpOneLanguage johnstoneVariety M (mulImpOneStructureOfOps M) :=
    hS.symm ▸ hM
  exact ⟨(@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp (hM' jReflFinEq (Or.inl rfl)),
    (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp
      (hM' jUnitRedFinEq (Or.inr (Or.inl rfl))),
    (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp
      (hM' jMonotoneDivFinEq (Or.inr (Or.inr rfl)))⟩

/-- Extract a `JohnstoneAlgebra M` instance from `johnstoneVariety.Models M`. -/
@[instance_reducible]
def johnstoneAlgebraOfModels (M : Type w) [mulImpOneLanguage.Structure M]
    (hM : johnstoneVariety.Models M) : JohnstoneAlgebra M where
  toMul := mulOfMulImpOneStructure M
  toHImp := himpOfMulImpOneStructure M
  toOne := oneOfMulImpOneStructure M
  himp_self := (johnstone_props_of_models hM).1
  one_himp := (johnstone_props_of_models hM).2.1
  monotone_div := (johnstone_props_of_models hM).2.2

/-- A `mulImpOneLanguage.Structure M` models `johnstoneVariety` if and only if `M` carries a
compatible `JohnstoneAlgebra` structure. -/
theorem johnstoneVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    johnstoneVariety.Models M ↔
      ∃ inst : JohnstoneAlgebra M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S :=
  ⟨fun hM ↦ ⟨johnstoneAlgebraOfModels M hM, mulImpOneStructureOfOps_extracted M⟩,
   fun ⟨inst, hS⟩ ↦ hS ▸ @johnstoneVariety_models_of_johnstoneAlgebra M inst⟩

private def sub1 (a : mulImpOneLanguage.Term ℕ) : ℕ → mulImpOneLanguage.Term ℕ := fun _ ↦ a

private def sub2 (a b : mulImpOneLanguage.Term ℕ) : ℕ → mulImpOneLanguage.Term ℕ
  | 0 => a
  | _ + 1 => b

private def sub3 (a b c : mulImpOneLanguage.Term ℕ) : ℕ → mulImpOneLanguage.Term ℕ
  | 0 => a
  | 1 => b
  | _ + 2 => c

private theorem mem_finEquationsToNat_of_mem {E : Set mulImpOneLanguage.FinEquation}
    {e : mulImpOneLanguage.FinEquation} (he : e ∈ E) :
    (e.2.1.relabel Fin.val, e.2.2.relabel Fin.val) ∈ finEquationsToNat E := by
  rw [finEquationsToNat_def]; exact ⟨e, he, rfl⟩

private theorem ded_jRefl_johnstoneTheory (t : mulImpOneLanguage.Term ℕ) :
    Ded johnstoneTheory (t ⇨ t) 1 := by
  rw [johnstoneTheory_def]
  have hm := mem_finEquationsToNat_of_mem (E := johnstoneVariety.equations)
    (e := jReflFinEq) (by rw [johnstoneVariety_def]; exact Or.inl rfl)
  simp only [jReflFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel,
    Fin.val_zero] at hm
  simpa only [subst_mulImpOne_himp, subst_mulImpOne_one, var_subst, sub1] using
    (Ded.ext hm).subst_single (sub1 t)

private theorem ded_jUnitRed_johnstoneTheory (t : mulImpOneLanguage.Term ℕ) :
    Ded johnstoneTheory (1 ⇨ t) t := by
  rw [johnstoneTheory_def]
  have hm := mem_finEquationsToNat_of_mem (E := johnstoneVariety.equations)
    (e := jUnitRedFinEq) (by rw [johnstoneVariety_def]; exact Or.inr (Or.inl rfl))
  simp only [jUnitRedFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel,
    Fin.val_zero] at hm
  simpa only [subst_mulImpOne_himp, subst_mulImpOne_one, var_subst, sub1] using
    (Ded.ext hm).subst_single (sub1 t)

private theorem ded_jMonotoneDiv_johnstoneTheory (s t : mulImpOneLanguage.Term ℕ) :
    Ded johnstoneTheory (((s ⇨ t) ⇨ t) * (((s ⇨ t) ⇨ t) ⇨ s)) s := by
  rw [johnstoneTheory_def]
  have hm := mem_finEquationsToNat_of_mem (E := johnstoneVariety.equations)
    (e := jMonotoneDivFinEq) (by rw [johnstoneVariety_def]; exact Or.inr (Or.inr rfl))
  simp only [jMonotoneDivFinEq_def, relabel_mulImpOne_mul, relabel_mulImpOne_himp, var_relabel,
    Fin.val_zero, Fin.val_one] at hm
  simpa only [subst_mulImpOne_mul, subst_mulImpOne_himp, var_subst, sub2] using
    (Ded.ext hm).subst_single (sub2 s t)

/-- Syntactic right-identity derivation in `johnstoneTheory`: `J ⊢ x * 1 ≈ x` for every term `x`. -/
theorem ded_mul_one_johnstoneTheory (x : mulImpOneLanguage.Term ℕ) :
    Ded johnstoneTheory (x * 1) x := by
  have h1 : Ded johnstoneTheory (x * 1) (x * (x ⇨ x)) :=
    ded_mul_congr (Ded.refl x) (ded_jRefl_johnstoneTheory x).symm
  have h2 : Ded johnstoneTheory (x * (x ⇨ x)) ((1 ⇨ x) * ((1 ⇨ x) ⇨ x)) :=
    ded_mul_congr (ded_jUnitRed_johnstoneTheory x).symm
      (ded_himp_congr (ded_jUnitRed_johnstoneTheory x).symm (Ded.refl x))
  have h3 : Ded johnstoneTheory ((1 ⇨ x) * ((1 ⇨ x) ⇨ x))
      (((x ⇨ x) ⇨ x) * (((x ⇨ x) ⇨ x) ⇨ x)) :=
    ded_mul_congr (ded_himp_congr (ded_jRefl_johnstoneTheory x).symm (Ded.refl x))
      (ded_himp_congr (ded_himp_congr (ded_jRefl_johnstoneTheory x).symm (Ded.refl x)) (Ded.refl x))
  exact ((h1.trans h2).trans h3).trans (ded_jMonotoneDiv_johnstoneTheory x x)

/-- The theory `johnstoneTheory` is syntactically pointed by `1` (`MulImpOneFunc.one`). -/
theorem isPointedBy_one_johnstoneTheory :
    IsPointedBy johnstoneTheory (MulImpOneFunc.one : mulImpOneLanguage.Constants) := by
  intro n f
  cases f with
  | mul =>
    have hargs :
        (fun _ : Fin 2 ↦ Constants.term (L := mulImpOneLanguage) (α := ℕ) MulImpOneFunc.one) =
          ![1, 1] := by funext k; fin_cases k <;> rfl
    rw [hargs]; exact ded_mul_one_johnstoneTheory 1
  | himp =>
    have hargs :
        (fun _ : Fin 2 ↦ Constants.term (L := mulImpOneLanguage) (α := ℕ) MulImpOneFunc.one) =
          ![1, 1] := by funext k; fin_cases k <;> rfl
    rw [hargs]; exact ded_jRefl_johnstoneTheory 1
  | one =>
    have hargs :
        (fun _ : Fin 0 ↦ Constants.term (L := mulImpOneLanguage) (α := ℕ) MulImpOneFunc.one) =
          Fin.elim0 := Subsingleton.elim _ _
    rw [hargs]; exact Ded.refl 1

/-- The theory `johnstoneTheory` is a pointed equational theory. -/
theorem isPointedTheory_johnstoneTheory : IsPointedTheory johnstoneTheory :=
  ⟨MulImpOneFunc.one, isPointedBy_one_johnstoneTheory⟩

/-- The syntactic Johnstone protomodular terms satisfy the protomodularity equations in
`johnstoneTheory`: `J ⊢ θ₁(x, x) ≈ 1`, `J ⊢ θ₂(x, x) ≈ 1`, and
`J ⊢ θ(y, θ₁(x, y), θ₂(x, y)) ≈ x`. -/
theorem johnstoneProtomodularTerms_holds :
    johnstoneProtomodularTerms.HoldsSyntactically johnstoneTheory := by
  rw [ProtomodularTerms.holdsSyntactically_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change Ded johnstoneTheory ((Term.var 0 ⇨ Term.var 1 :
          mulImpOneLanguage.Term (Fin 2)).relabel ![0, 0])
        ((1 : mulImpOneLanguage.Term Empty).relabel Empty.elim)
      simp only [relabel_mulImpOne_himp, relabel_mulImpOne_one, Term.relabel]
      exact ded_jRefl_johnstoneTheory (Term.var 0)
    · change Ded johnstoneTheory
        ((((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0 :
          mulImpOneLanguage.Term (Fin 2)).relabel ![0, 0])
        ((1 : mulImpOneLanguage.Term Empty).relabel Empty.elim)
      simp only [relabel_mulImpOne_himp, relabel_mulImpOne_one, Term.relabel]
      have h1 : Ded johnstoneTheory
          (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0)
          ((1 ⇨ Term.var 0) ⇨ Term.var 0) :=
        ded_himp_congr (ded_himp_congr (ded_jRefl_johnstoneTheory (Term.var 0)) (Ded.refl _))
          (Ded.refl _)
      have h2 : Ded johnstoneTheory ((1 ⇨ Term.var 0) ⇨ Term.var 0) (Term.var 0 ⇨ Term.var 0) :=
        ded_himp_congr (ded_jUnitRed_johnstoneTheory (Term.var 0)) (Ded.refl _)
      exact (h1.trans h2).trans (ded_jRefl_johnstoneTheory (Term.var 0))
  · let σ : Fin 3 → mulImpOneLanguage.Term ℕ :=
      Fin.cons (Term.var 1) fun i ↦ (johnstoneProtomodularTerms.bin i).relabel ![0, 1]
    change Ded johnstoneTheory
      (((Term.var 1 ⇨ Term.var 0) * Term.var 2 : mulImpOneLanguage.Term (Fin 3)).subst σ)
      (Term.var 0)
    have hσ1 : σ 1 = Term.var 0 ⇨ Term.var 1 := by
      change (Term.var 0 ⇨ Term.var 1 : mulImpOneLanguage.Term (Fin 2)).relabel ![0, 1] = _
      simp only [relabel_mulImpOne_himp, Term.relabel]; rfl
    have hσ2 : σ 2 = ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0 := by
      change (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0 :
          mulImpOneLanguage.Term (Fin 2)).relabel ![0, 1] = _
      simp only [relabel_mulImpOne_himp, Term.relabel]; rfl
    rw [subst_mulImpOne_mul, subst_mulImpOne_himp]
    dsimp only [Term.subst]
    rw [show σ 0 = Term.var 1 from rfl, hσ1, hσ2]
    exact ded_jMonotoneDiv_johnstoneTheory (Term.var 0) (Term.var 1)

/-- `johnstoneTheory` is a protomodular equational theory. -/
theorem isProtomodularTheory_johnstoneTheory : IsProtomodularTheory johnstoneTheory :=
  ⟨johnstoneProtomodularTerms, johnstoneProtomodularTerms_holds⟩

/-- `johnstoneTheory` is a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_johnstoneTheory : IsSemiAbelianTheory johnstoneTheory :=
  ⟨isPointedTheory_johnstoneTheory, isProtomodularTheory_johnstoneTheory⟩

/-- `johnstoneTheory` is a Malcev equational theory. -/
theorem isMalcevTheory_johnstoneTheory : IsMalcevTheory johnstoneTheory :=
  isProtomodularTheory_johnstoneTheory.isMalcevTheory

/-- The category `Variety.ModelCat johnstoneVariety` of Johnstone algebras in universe `w` is a
semi-abelian category (`CategoryTheory.IsSemiAbelian`). -/
theorem isSemiAbelian_johnstoneVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} johnstoneVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy isPointedBy_one_johnstoneTheory) :=
  Variety.ModelCat.isSemiAbelian_of_isPointedBy_of_isProtomodular.{0, 0, w}
    isPointedBy_one_johnstoneTheory isProtomodularTheory_johnstoneTheory

/-- Binary equation `x ⇨ y ≈ 1` representing the implicative relation `impLe` over
`mulImpOneLanguage`. -/
def mulImpOneLeEq : mulImpOneLanguage.Equation (Fin 2) := (Term.var 0 ⇨ Term.var 1, 1)
/-- Definitional unfolding of `mulImpOneLeEq`. -/
theorem mulImpOneLeEq_def : mulImpOneLeEq = (Term.var 0 ⇨ Term.var 1, 1) := rfl

/-- Binary relative closure term `t(x, y) = (x ⇨ y) ⇨ y` over `mulImpOneLanguage`. -/
def mulImpOneClosureTerm : mulImpOneLanguage.Term (Fin 2) := (Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1
/-- Definitional unfolding of `mulImpOneClosureTerm`. -/
theorem mulImpOneClosureTerm_def :
    mulImpOneClosureTerm = ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) := rfl

/-- Syntactic reflexivity of `x ⇨ y ≈ 1` in `johnstoneTheory`. -/
theorem isPReflexive_impLe_johnstoneTheory :
    IsPReflexive johnstoneTheory mulImpOneLeEq := by
  rw [isPReflexive_iff, mulImpOneLeEq_def, Equation.instVars2_fst, Equation.instVars2_snd,
    relabel_mulImpOne_himp, relabel_mulImpOne_one]
  exact ded_jRefl_johnstoneTheory (Term.var 0)

/-- Syntactic anti-symmetry of `x ⇨ y ≈ 1` in `johnstoneTheory`:
`J ⊢ {x ⇨ y ≈ 1, y ⇨ x ≈ 1} ⇒ x ≈ y`. -/
theorem isPAntisymmetric_impLe_johnstoneTheory :
    IsPAntisymmetric johnstoneTheory mulImpOneLeEq := by
  rw [isPAntisymmetric_iff_forall_modelsTheory]
  intro M S hM x y hxy hyx
  obtain ⟨inst, hS⟩ := (johnstoneVariety_models_iff M).mp
    ((modelsTheory_finEquationsToNat_iff johnstoneVariety M).mp hM)
  let _ : JohnstoneAlgebra M := inst
  clear hM; subst hS
  rw [mulImpOneLeEq_def, realize_mulImpOne_himp, realize_mulImpOne_one] at hxy hyx
  exact JohnstoneAlgebra.impLe_antisymm (impLe_iff.mpr hxy) (impLe_iff.mpr hyx)

/-- Syntactic semi-determination of `x ⇨ y ≈ 1` by `t(x, y) = (x ⇨ y) ⇨ y` in `johnstoneTheory`:
`J ⊢ {x ⇨ y ≈ 1} ⇒ (x ⇨ y) ⇨ y ≈ y`. -/
theorem isSemiDeterminedBy_impLe_johnstoneTheory :
    IsSemiDeterminedBy johnstoneTheory mulImpOneLeEq mulImpOneClosureTerm := by
  rw [isSemiDeterminedBy_iff_forall_modelsTheory]
  intro M S hM x y hxy
  obtain ⟨inst, hS⟩ := (johnstoneVariety_models_iff M).mp
    ((modelsTheory_finEquationsToNat_iff johnstoneVariety M).mp hM)
  let _ : JohnstoneAlgebra M := inst
  clear hM; subst hS
  rw [mulImpOneLeEq_def, realize_mulImpOne_himp, realize_mulImpOne_one] at hxy
  rw [mulImpOneClosureTerm_def, realize_mulImpOne_himp, realize_mulImpOne_himp]
  exact JohnstoneAlgebra.impClosure_eq_of_impLe (impLe_iff.mpr hxy)

/-- Diagonal second protomodular identity `θ₂(x, x) ≈ 1` (`(((x ⇨ x) ⇨ x) ⇨ x) ≈ 1`) as a finitary
equation in `mulImpOneLanguage`. -/
def jTheta2SelfFinEq : mulImpOneLanguage.FinEquation :=
  ⟨1, ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0, 1⟩
/-- Definitional unfolding of `jTheta2SelfFinEq`. -/
theorem jTheta2SelfFinEq_def :
    jTheta2SelfFinEq = ⟨1, ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0, 1⟩ := rfl

/-- Right multiplicative identity `x * 1 ≈ x` as a finitary equation in `mulImpOneLanguage`. -/
def rightIdFinEq : mulImpOneLanguage.FinEquation := ⟨1, Term.var 0 * 1, Term.var 0⟩
/-- Definitional unfolding of `rightIdFinEq`. -/
theorem rightIdFinEq_def : rightIdFinEq = ⟨1, Term.var 0 * 1, Term.var 0⟩ := rfl

/-- Alternative Johnstone variety replacing unit-reduction `1 ⇨ x ≈ x` by `θ₂(x, x) ≈ 1` and right
identity `x * 1 ≈ x`. -/
def altJohnstoneVariety : mulImpOneLanguage.Variety :=
  ⟨{jReflFinEq, jTheta2SelfFinEq, rightIdFinEq, jMonotoneDivFinEq}⟩
/-- Definitional unfolding of `altJohnstoneVariety`. -/
theorem altJohnstoneVariety_def :
    altJohnstoneVariety = ⟨{jReflFinEq, jTheta2SelfFinEq, rightIdFinEq, jMonotoneDivFinEq}⟩ := rfl

/-- Alternative `ℕ`-variable Johnstone theory `{Refl, θ₂(x, x) ≈ 1, x * 1 ≈ x, MonotoneDiv}`. -/
def altJohnstoneTheory : Set (mulImpOneLanguage.Equation ℕ) :=
  finEquationsToNat altJohnstoneVariety.equations
/-- Definitional unfolding of `altJohnstoneTheory`. -/
theorem altJohnstoneTheory_def :
    altJohnstoneTheory = finEquationsToNat altJohnstoneVariety.equations := rfl

/-- Syntactic equivalence between `johnstoneTheory` (`{Refl, UnitRed, MonotoneDiv}`) and
`altJohnstoneTheory` (`{Refl, θ₂(x, x) ≈ 1, x * 1 ≈ x, MonotoneDiv}`), proved directly via
substituting `y := x` in monotone division. -/
theorem ded_johnstoneTheory_iff_ded_altJohnstoneTheory
    (s t : mulImpOneLanguage.Term ℕ) :
    Ded johnstoneTheory s t ↔ Ded altJohnstoneTheory s t := by
  refine ⟨fun h ↦ h.cut ?_, fun h ↦ h.cut ?_⟩
  · rw [johnstoneTheory_def, finEquationsToNat_def]
    rintro _ ⟨e, he, rfl⟩
    rw [johnstoneVariety_def] at he
    rcases he with rfl | rfl | rfl
    · exact Ded.ext (mem_finEquationsToNat_of_mem (by rw [altJohnstoneVariety_def]; simp))
    · dsimp only
      simp only [jUnitRedFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel,
        Fin.val_zero]
      rw [altJohnstoneTheory_def]
      have hRefl : Ded (finEquationsToNat altJohnstoneVariety.equations)
          (Term.var 0 ⇨ Term.var 0) 1 := by
        have hm := mem_finEquationsToNat_of_mem (E := altJohnstoneVariety.equations)
          (e := jReflFinEq) (by rw [altJohnstoneVariety_def]; simp)
        simp only [jReflFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel,
          Fin.val_zero] at hm
        exact Ded.ext hm
      have hTheta2 : Ded (finEquationsToNat altJohnstoneVariety.equations)
          (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0) 1 := by
        have hm := mem_finEquationsToNat_of_mem (E := altJohnstoneVariety.equations)
          (e := jTheta2SelfFinEq) (by rw [altJohnstoneVariety_def]; simp)
        simp only [jTheta2SelfFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one,
          var_relabel, Fin.val_zero] at hm
        exact Ded.ext hm
      have hRightId : Ded (finEquationsToNat altJohnstoneVariety.equations)
          (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) * 1)
          ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) := by
        have hm := mem_finEquationsToNat_of_mem (E := altJohnstoneVariety.equations)
          (e := rightIdFinEq) (by rw [altJohnstoneVariety_def]; simp)
        simp only [rightIdFinEq_def, relabel_mulImpOne_mul, relabel_mulImpOne_one, var_relabel,
          Fin.val_zero] at hm
        simpa only [subst_mulImpOne_mul, subst_mulImpOne_one, var_subst, sub1] using
          (Ded.ext hm).subst_single (sub1 ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0))
      have hDivDiag : Ded (finEquationsToNat altJohnstoneVariety.equations)
          (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) *
            (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0)) (Term.var 0) := by
        have hm := mem_finEquationsToNat_of_mem (E := altJohnstoneVariety.equations)
          (e := jMonotoneDivFinEq) (by rw [altJohnstoneVariety_def]; simp)
        simp only [jMonotoneDivFinEq_def, relabel_mulImpOne_mul, relabel_mulImpOne_himp,
          var_relabel, Fin.val_zero, Fin.val_one] at hm
        simpa only [subst_mulImpOne_mul, subst_mulImpOne_himp, var_subst, sub2] using
          (Ded.ext hm).subst_single (sub2 (Term.var 0) (Term.var 0))
      have hStep1 : Ded (finEquationsToNat altJohnstoneVariety.equations) (1 ⇨ Term.var 0)
          ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) :=
        ded_himp_congr hRefl.symm (Ded.refl _)
      have hStep2 : Ded (finEquationsToNat altJohnstoneVariety.equations)
          ((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0)
          (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) *
            (((Term.var 0 ⇨ Term.var 0) ⇨ Term.var 0) ⇨ Term.var 0)) :=
        hRightId.symm.trans (ded_mul_congr (Ded.refl _) hTheta2.symm)
      exact (hStep1.trans hStep2).trans hDivDiag
    · exact Ded.ext (mem_finEquationsToNat_of_mem (by rw [altJohnstoneVariety_def]; simp))
  · rw [altJohnstoneTheory_def, finEquationsToNat_def]
    rintro _ ⟨e, he, rfl⟩
    rw [altJohnstoneVariety_def] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Ded.ext (mem_finEquationsToNat_of_mem (by rw [johnstoneVariety_def]; simp))
    · dsimp only
      simp only [jTheta2SelfFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel,
        Fin.val_zero]
      have hpt := johnstoneProtomodularTerms_holds.1 ⟨1, by decide⟩
      change Ded johnstoneTheory
        ((((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0 :
          mulImpOneLanguage.Term (Fin 2)).relabel ![0, 0])
        ((1 : mulImpOneLanguage.Term Empty).relabel Empty.elim) at hpt
      simpa only [relabel_mulImpOne_himp, relabel_mulImpOne_one, var_relabel_fin,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hpt
    · dsimp only
      simp only [rightIdFinEq_def, relabel_mulImpOne_mul, relabel_mulImpOne_one, var_relabel,
        Fin.val_zero]
      exact ded_mul_one_johnstoneTheory (Term.var 0)
    · exact Ded.ext (mem_finEquationsToNat_of_mem (by rw [johnstoneVariety_def]; simp))

/-- Syntactic witness for the source typo on line 102: `johnstoneTheory` does not prove the literal
equation `θ₂(x, x) ≈ x`. -/
theorem not_ded_johnstoneTheory_theta2_self_eq_var :
    ¬ Ded johnstoneTheory (johnstoneTheta2 (Term.var 0) (Term.var 0)) (Term.var 0) := by
  intro h
  let _ : mulImpOneLanguage.Structure (HeytingAsMul Bool) :=
    mulImpOneStructureOfOps (HeytingAsMul Bool)
  have hMod : ModelsTheory johnstoneTheory (HeytingAsMul Bool) :=
    (modelsTheory_finEquationsToNat_iff johnstoneVariety (HeytingAsMul Bool)).mpr
      (johnstoneVariety_models_of_johnstoneAlgebra (HeytingAsMul Bool))
  refine HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self fun x ↦ ?_
  have hx := satisfiesEquation_iff.mp (Ded.sound hMod h) (fun _ ↦ x)
  rwa [johnstoneTheta2_eq_himp, realize_mulImpOne_himp, realize_mulImpOne_himp,
    realize_mulImpOne_himp] at hx

/-! ### 3. Enhanced Johnstone Varieties, Semi-Abelian Unification, and M-Axiom Derivation -/

/-- Multiplicative associativity `(x * y) * z ≈ x * (y * z)` in `mulImpOneLanguage`. -/
def mulAssocFinEq : mulImpOneLanguage.FinEquation :=
  ⟨3, (Term.var 0 * Term.var 1) * Term.var 2, Term.var 0 * (Term.var 1 * Term.var 2)⟩
/-- Definitional unfolding of `mulAssocFinEq`. -/
theorem mulAssocFinEq_def :
    mulAssocFinEq =
      ⟨3, (Term.var 0 * Term.var 1) * Term.var 2, Term.var 0 * (Term.var 1 * Term.var 2)⟩ := rfl

/-- Left multiplicative identity `1 * x ≈ x` in `mulImpOneLanguage`. -/
def leftIdFinEq : mulImpOneLanguage.FinEquation := ⟨1, 1 * Term.var 0, Term.var 0⟩
/-- Definitional unfolding of `leftIdFinEq`. -/
theorem leftIdFinEq_def : leftIdFinEq = ⟨1, 1 * Term.var 0, Term.var 0⟩ := rfl

/-- Multiplicative commutativity `x * y ≈ y * x` in `mulImpOneLanguage`. -/
def mulCommFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, Term.var 0 * Term.var 1, Term.var 1 * Term.var 0⟩
/-- Definitional unfolding of `mulCommFinEq`. -/
theorem mulCommFinEq_def : mulCommFinEq = ⟨2, Term.var 0 * Term.var 1, Term.var 1 * Term.var 0⟩ :=
  rfl

/-- Hoop-symmetry `x * (x ⇨ y) ≈ y * (y ⇨ x)` in `mulImpOneLanguage`. -/
def hoopSymmFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, Term.var 0 * (Term.var 0 ⇨ Term.var 1), Term.var 1 * (Term.var 1 ⇨ Term.var 0)⟩
/-- Definitional unfolding of `hoopSymmFinEq`. -/
theorem hoopSymmFinEq_def :
    hoopSymmFinEq =
      ⟨2, Term.var 0 * (Term.var 0 ⇨ Term.var 1), Term.var 1 * (Term.var 1 ⇨ Term.var 0)⟩ := rfl

/-- Residuation `x ⇨ (y ⇨ z) ≈ (y * x) ⇨ z` in `mulImpOneLanguage`. -/
def residFinEq : mulImpOneLanguage.FinEquation :=
  ⟨3, Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2), (Term.var 1 * Term.var 0) ⇨ Term.var 2⟩
/-- Definitional unfolding of `residFinEq`. -/
theorem residFinEq_def :
    residFinEq =
      ⟨3, Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2), (Term.var 1 * Term.var 0) ⇨ Term.var 2⟩ := rfl

/-- Fusion `x * y ≈ y * (y ⇨ x)` in `mulImpOneLanguage`. -/
def fusionFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, Term.var 0 * Term.var 1, Term.var 1 * (Term.var 1 ⇨ Term.var 0)⟩
/-- Definitional unfolding of `fusionFinEq`. -/
theorem fusionFinEq_def :
    fusionFinEq = ⟨2, Term.var 0 * Term.var 1, Term.var 1 * (Term.var 1 ⇨ Term.var 0)⟩ := rfl

/-- Lower left-division cancellation `x * (x ⇨ y) ≈ y` in `mulImpOneLanguage`. -/
def lowerDivFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, Term.var 0 * (Term.var 0 ⇨ Term.var 1), Term.var 1⟩
/-- Definitional unfolding of `lowerDivFinEq`. -/
theorem lowerDivFinEq_def :
    lowerDivFinEq = ⟨2, Term.var 0 * (Term.var 0 ⇨ Term.var 1), Term.var 1⟩ := rfl

/-- Upper left-division cancellation `x ⇨ (x * y) ≈ y` in `mulImpOneLanguage`. -/
def upperDivFinEq : mulImpOneLanguage.FinEquation :=
  ⟨2, Term.var 0 ⇨ (Term.var 0 * Term.var 1), Term.var 1⟩
/-- Definitional unfolding of `upperDivFinEq`. -/
theorem upperDivFinEq_def :
    upperDivFinEq = ⟨2, Term.var 0 ⇨ (Term.var 0 * Term.var 1), Term.var 1⟩ := rfl

/-- Compositionality (B-axiom) `(x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) ≈ 1` in `mulImpOneLanguage`. -/
def compFinEq : mulImpOneLanguage.FinEquation :=
  ⟨3, (Term.var 0 ⇨ Term.var 1) ⇨ ((Term.var 2 ⇨ Term.var 0) ⇨ (Term.var 2 ⇨ Term.var 1)), 1⟩
/-- Definitional unfolding of `compFinEq`. -/
theorem compFinEq_def :
    compFinEq =
      ⟨3, (Term.var 0 ⇨ Term.var 1) ⇨
        ((Term.var 2 ⇨ Term.var 0) ⇨ (Term.var 2 ⇨ Term.var 1)), 1⟩ := rfl

/-- Variety of residuated Johnstone algebras (`RJ`-algebras) extending `johnstoneVariety`. -/
def residuatedJohnstoneVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪ {residFinEq}⟩
/-- Definitional unfolding of `residuatedJohnstoneVariety`. -/
theorem residuatedJohnstoneVariety_def :
    residuatedJohnstoneVariety = ⟨johnstoneVariety.equations ∪ {residFinEq}⟩ := rfl

/-- Variety of compositional Johnstone algebras (`BJ`-algebras) extending `johnstoneVariety`. -/
def compositionalJohnstoneVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪ {compFinEq}⟩
/-- Definitional unfolding of `compositionalJohnstoneVariety`. -/
theorem compositionalJohnstoneVariety_def :
    compositionalJohnstoneVariety = ⟨johnstoneVariety.equations ∪ {compFinEq}⟩ := rfl

/-- Variety of `RBJ`-algebras (residuated, compositional Johnstone algebras) extending
`johnstoneVariety`. -/
def rbjVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪ {residFinEq, compFinEq}⟩
/-- Definitional unfolding of `rbjVariety`. -/
theorem rbjVariety_def : rbjVariety = ⟨johnstoneVariety.equations ∪ {residFinEq, compFinEq}⟩ := rfl

/-- Variety of `RBCJ`-algebras (residuated, compositional, commutative Johnstone algebras) extending
`johnstoneVariety`. -/
def rbcjVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪ {residFinEq, compFinEq, mulCommFinEq}⟩
/-- Definitional unfolding of `rbcjVariety`. -/
theorem rbcjVariety_def :
    rbcjVariety = ⟨johnstoneVariety.equations ∪ {residFinEq, compFinEq, mulCommFinEq}⟩ := rfl

/-- Variety of left-loops over `mulImpOneLanguage`, presented as an extension of
`johnstoneVariety`. -/
def leftLoopVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪ {lowerDivFinEq, upperDivFinEq, rightIdFinEq, leftIdFinEq}⟩
/-- Definitional unfolding of `leftLoopVariety`. -/
theorem leftLoopVariety_def :
    leftLoopVariety =
      ⟨johnstoneVariety.equations ∪
        {lowerDivFinEq, upperDivFinEq, rightIdFinEq, leftIdFinEq}⟩ := rfl

/-- Variety of hoops over `mulImpOneLanguage`, presented as an extension of `johnstoneVariety`. -/
def hoopVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪
    {mulAssocFinEq, rightIdFinEq, leftIdFinEq, mulCommFinEq, hoopSymmFinEq, residFinEq}⟩
/-- Definitional unfolding of `hoopVariety`. -/
theorem hoopVariety_def :
    hoopVariety =
      ⟨johnstoneVariety.equations ∪
        {mulAssocFinEq, rightIdFinEq, leftIdFinEq, mulCommFinEq, hoopSymmFinEq, residFinEq}⟩ := rfl

/-- Variety of Heyting semilattices over `mulImpOneLanguage`, presented as an extension of
`johnstoneVariety` by the hoop equations and fusion. -/
def heytingSemilatticeVariety : mulImpOneLanguage.Variety :=
  ⟨johnstoneVariety.equations ∪
    {mulAssocFinEq, rightIdFinEq, leftIdFinEq, mulCommFinEq, hoopSymmFinEq, residFinEq,
      fusionFinEq}⟩
/-- Definitional unfolding of `heytingSemilatticeVariety`. -/
theorem heytingSemilatticeVariety_def :
    heytingSemilatticeVariety =
      ⟨johnstoneVariety.equations ∪
        {mulAssocFinEq, rightIdFinEq, leftIdFinEq, mulCommFinEq, hoopSymmFinEq, residFinEq,
          fusionFinEq}⟩ := rfl

/-- Every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations` is pointed by
`MulImpOneFunc.one`. -/
theorem isPointedBy_one_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    IsPointedBy (finEquationsToNat V.equations)
      (MulImpOneFunc.one : mulImpOneLanguage.Constants) :=
  fun f ↦ (isPointedBy_one_johnstoneTheory f).mono (Set.image_mono hsub)

/-- Every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations` has a pointed
equational theory. -/
theorem isPointedTheory_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    IsPointedTheory (finEquationsToNat V.equations) :=
  ⟨MulImpOneFunc.one, isPointedBy_one_of_johnstone_subset hsub⟩

/-- Every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations` has a
protomodular equational theory. -/
theorem isProtomodularTheory_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    IsProtomodularTheory (finEquationsToNat V.equations) :=
  isProtomodularTheory_johnstoneTheory.mono (Set.image_mono hsub)

/-- Every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations` has a
semi-abelian equational theory. -/
theorem isSemiAbelianTheory_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    IsSemiAbelianTheory (finEquationsToNat V.equations) :=
  ⟨isPointedTheory_of_johnstone_subset hsub, isProtomodularTheory_of_johnstone_subset hsub⟩

/-- Every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations` has a Malcev
equational theory. -/
theorem isMalcevTheory_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    IsMalcevTheory (finEquationsToNat V.equations) :=
  (isProtomodularTheory_of_johnstone_subset hsub).isMalcevTheory

/-- For every variety `V` over `mulImpOneLanguage` extending `johnstoneVariety.equations`, the
model category `Variety.ModelCat V` is a semi-abelian category (`CategoryTheory.IsSemiAbelian`). -/
theorem isSemiAbelian_modelCat_of_johnstone_subset {V : mulImpOneLanguage.Variety}
    (hsub : johnstoneVariety.equations ⊆ V.equations) :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} V) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy (isPointedBy_one_of_johnstone_subset hsub)) :=
  Variety.ModelCat.isSemiAbelian_of_isPointedBy_of_isProtomodular.{0, 0, w}
    (isPointedBy_one_of_johnstone_subset hsub) (isProtomodularTheory_of_johnstone_subset hsub)

/-- `residuatedJohnstoneVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_residuatedJohnstoneVariety :
    IsSemiAbelianTheory (finEquationsToNat residuatedJohnstoneVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat residuatedJohnstoneVariety` is a semi-abelian category. -/
theorem isSemiAbelian_residuatedJohnstoneVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} residuatedJohnstoneVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `compositionalJohnstoneVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_compositionalJohnstoneVariety :
    IsSemiAbelianTheory (finEquationsToNat compositionalJohnstoneVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat compositionalJohnstoneVariety` is a semi-abelian category. -/
theorem isSemiAbelian_compositionalJohnstoneVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} compositionalJohnstoneVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `rbjVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_rbjVariety :
    IsSemiAbelianTheory (finEquationsToNat rbjVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat rbjVariety` is a semi-abelian category. -/
theorem isSemiAbelian_rbjVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} rbjVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `rbcjVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_rbcjVariety :
    IsSemiAbelianTheory (finEquationsToNat rbcjVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat rbcjVariety` is a semi-abelian category. -/
theorem isSemiAbelian_rbcjVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} rbcjVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `leftLoopVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_leftLoopVariety :
    IsSemiAbelianTheory (finEquationsToNat leftLoopVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat leftLoopVariety` is a semi-abelian category. -/
theorem isSemiAbelian_leftLoopVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} leftLoopVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `hoopVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_hoopVariety :
    IsSemiAbelianTheory (finEquationsToNat hoopVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat hoopVariety` is a semi-abelian category. -/
theorem isSemiAbelian_hoopVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} hoopVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- `heytingSemilatticeVariety` forms a semi-abelian equational theory. -/
theorem isSemiAbelianTheory_heytingSemilatticeVariety :
    IsSemiAbelianTheory (finEquationsToNat heytingSemilatticeVariety.equations) :=
  isSemiAbelianTheory_of_johnstone_subset Set.subset_union_left

/-- `Variety.ModelCat heytingSemilatticeVariety` is a semi-abelian category. -/
theorem isSemiAbelian_heytingSemilatticeVariety_modelCat :
    @CategoryTheory.IsSemiAbelian (Variety.ModelCat.{0, 0, w} heytingSemilatticeVariety) _
      (Variety.ModelCat.hasZeroMorphismsOfIsPointedBy
        (isPointedBy_one_of_johnstone_subset Set.subset_union_left)) :=
  isSemiAbelian_modelCat_of_johnstone_subset Set.subset_union_left

/-- Syntactic derivation of monotone exchange (the M-axiom)
`(impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) ≈ x ⇨ z` from residuation and monotone division in
`residuatedJohnstoneVariety`. -/
theorem ded_monotone_exchange_residuatedJohnstoneVariety
    (x y z : mulImpOneLanguage.Term ℕ) :
    Ded (finEquationsToNat residuatedJohnstoneVariety.equations)
      ((impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z)) (x ⇨ z) := by
  have hResid0 : Ded (finEquationsToNat residuatedJohnstoneVariety.equations)
      (Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2)) ((Term.var 1 * Term.var 0) ⇨ Term.var 2) := by
    have hm := mem_finEquationsToNat_of_mem (E := residuatedJohnstoneVariety.equations)
      (e := residFinEq) (by rw [residuatedJohnstoneVariety_def]; exact Or.inr rfl)
    simp only [residFinEq_def, relabel_mulImpOne_himp, relabel_mulImpOne_mul, var_relabel,
      Fin.val_zero, Fin.val_one, Fin.val_two] at hm
    exact Ded.ext hm
  have hResid : Ded (finEquationsToNat residuatedJohnstoneVariety.equations)
      ((impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z))
      ((impClosure x y * (impClosure x y ⇨ x)) ⇨ z) := by
    simpa only [subst_mulImpOne_himp, subst_mulImpOne_mul, var_subst, sub3] using
      hResid0.subst_single (sub3 (impClosure x y ⇨ x) (impClosure x y) z)
  have hDiv : Ded (finEquationsToNat residuatedJohnstoneVariety.equations)
      (impClosure x y * (impClosure x y ⇨ x)) x := by
    rw [impClosure_def]
    exact (ded_jMonotoneDiv_johnstoneTheory x y).mono
      (Set.image_mono (by rw [residuatedJohnstoneVariety_def]; exact Set.subset_union_left))
  exact hResid.trans (ded_himp_congr hDiv (Ded.refl z))

private theorem models_union_iff {E₁ E₂ : Set mulImpOneLanguage.FinEquation}
    {M : Type w} [mulImpOneLanguage.Structure M] :
    (⟨E₁ ∪ E₂⟩ : mulImpOneLanguage.Variety).Models M ↔
      (⟨E₁⟩ : mulImpOneLanguage.Variety).Models M ∧
        ∀ e ∈ E₂, SatisfiesEquation M e.2.1 e.2.2 := by
  simp only [Variety.models_iff, Set.mem_union, or_imp, forall_and]

/-- Model characterization for `residuatedJohnstoneVariety` via `ResiduatedJohnstoneAlgebra`. -/
theorem residuatedJohnstoneVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    residuatedJohnstoneVariety.Models M ↔
      ∃ inst : ResiduatedJohnstoneAlgebra M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [residuatedJohnstoneVariety_def, models_union_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [show (⟨johnstoneVariety.equations⟩ : mulImpOneLanguage.Variety) = johnstoneVariety from rfl,
    johnstoneVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hR⟩; let _ : JohnstoneAlgebra M := inst
    exact ⟨{ toJohnstoneAlgebra := inst
             mul_resid := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hR }, rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : ResiduatedJohnstoneAlgebra M := inst
    exact ⟨⟨inst.toJohnstoneAlgebra, rfl⟩,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr
        ResiduatedJohnstoneAlgebra.mul_resid⟩

/-- Model characterization for `compositionalJohnstoneVariety` via
`CompositionalJohnstoneAlgebra`. -/
theorem compositionalJohnstoneVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    compositionalJohnstoneVariety.Models M ↔
      ∃ inst : CompositionalJohnstoneAlgebra M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [compositionalJohnstoneVariety_def, models_union_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [show (⟨johnstoneVariety.equations⟩ : mulImpOneLanguage.Variety) = johnstoneVariety from rfl,
    johnstoneVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hC⟩; let _ : JohnstoneAlgebra M := inst
    exact ⟨{ toJohnstoneAlgebra := inst
             compositionality := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hC },
           rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : CompositionalJohnstoneAlgebra M := inst
    exact ⟨⟨inst.toJohnstoneAlgebra, rfl⟩,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr
        CompositionalJohnstoneAlgebra.compositionality⟩

/-- A `mulImpOneLanguage.Structure M` models `rbjVariety` if and only if `M` carries a compatible
`RBJAlgebra` structure. -/
theorem rbjVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    rbjVariety.Models M ↔
      ∃ inst : RBJAlgebra M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [rbjVariety_def, models_union_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [show (⟨johnstoneVariety.equations⟩ : mulImpOneLanguage.Variety) = johnstoneVariety from rfl,
    johnstoneVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hR, hC⟩; let _ : JohnstoneAlgebra M := inst
    exact ⟨{ toJohnstoneAlgebra := inst
             mul_resid := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hR
             compositionality := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hC },
           rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : RBJAlgebra M := inst
    exact ⟨⟨inst.toJohnstoneAlgebra, rfl⟩,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr
        ResiduatedJohnstoneAlgebra.mul_resid,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr
        CompositionalJohnstoneAlgebra.compositionality⟩

private theorem rbcjVariety_eq_union :
    rbcjVariety = ⟨rbjVariety.equations ∪ {mulCommFinEq}⟩ := by
  rw [rbcjVariety_def, rbjVariety_def]; congr 1; ext
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- A `mulImpOneLanguage.Structure M` models `rbcjVariety` if and only if `M` carries a compatible
`RBCJAlgebra` structure. -/
theorem rbcjVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    rbcjVariety.Models M ↔
      ∃ inst : RBCJAlgebra M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [rbcjVariety_eq_union, models_union_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [show (⟨rbjVariety.equations⟩ : mulImpOneLanguage.Variety) = rbjVariety from rfl,
    rbjVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hComm⟩; let _ : RBJAlgebra M := inst
    exact ⟨{ toRBJAlgebra := inst
             mul_comm := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hComm }, rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : RBCJAlgebra M := inst
    exact ⟨⟨inst.toRBJAlgebra, rfl⟩,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr RBCJAlgebra.mul_comm⟩

/-- Syntactic equational-order property (`IsEquationalOrder`) of `x ⇨ y ≈ 1` in `rbjVariety`. -/
theorem isEquationalOrder_impLe_rbjVariety :
    IsEquationalOrder (finEquationsToNat rbjVariety.equations) mulImpOneLeEq := by
  have hsub : johnstoneTheory ⊆ finEquationsToNat rbjVariety.equations :=
    Set.image_mono Set.subset_union_left
  refine ⟨Ded.mono hsub isPReflexive_impLe_johnstoneTheory,
    DedQuasi.mono_left hsub isPAntisymmetric_impLe_johnstoneTheory, ?_⟩
  rw [isPTransitive_iff_forall_modelsTheory]
  intro M S hM x y z hxy hyz
  obtain ⟨inst, hS⟩ := (rbjVariety_models_iff M).mp
    ((modelsTheory_finEquationsToNat_iff rbjVariety M).mp hM)
  let _ : RBJAlgebra M := inst
  clear hM; subst hS
  rw [mulImpOneLeEq_def, realize_mulImpOne_himp, realize_mulImpOne_one] at hxy hyz ⊢
  exact impLe_iff.mp (JohnstoneAlgebra.impLe_trans_of_comp
    CompositionalJohnstoneAlgebra.compositionality (impLe_iff.mpr hxy) (impLe_iff.mpr hyz))

/-- Syntactic equational-order property (`IsEquationalOrder`) of `x ⇨ y ≈ 1` in `rbcjVariety`. -/
theorem isEquationalOrder_impLe_rbcjVariety :
    IsEquationalOrder (finEquationsToNat rbcjVariety.equations) mulImpOneLeEq := by
  have hsub : finEquationsToNat rbjVariety.equations ⊆ finEquationsToNat rbcjVariety.equations :=
    Set.image_mono (by rw [rbcjVariety_eq_union]; exact Set.subset_union_left)
  exact ⟨Ded.mono hsub isEquationalOrder_impLe_rbjVariety.1,
    DedQuasi.mono_left hsub isEquationalOrder_impLe_rbjVariety.2.1,
    DedQuasi.mono_left hsub isEquationalOrder_impLe_rbjVariety.2.2⟩

/-- Model characterization for `leftLoopVariety` via `LeftLoop`. -/
theorem leftLoopVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    leftLoopVariety.Models M ↔
      ∃ inst : LeftLoop M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [leftLoopVariety_def, models_union_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [show (⟨johnstoneVariety.equations⟩ : mulImpOneLanguage.Variety) = johnstoneVariety from rfl,
    johnstoneVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hLD, hUD, hRI, hLI⟩; let _ : JohnstoneAlgebra M := inst
    exact ⟨{ toMul := inst.toMul, toHImp := inst.toHImp, toOne := inst.toOne
             mul_himp_cancel := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hLD
             himp_mul_cancel := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hUD
             mul_one := (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp hRI
             one_mul := (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp hLI }, rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : LeftLoop M := inst
    exact ⟨⟨LeftLoop.toJohnstoneAlgebra, rfl⟩,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr LeftQuasigroup.mul_himp_cancel,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr LeftQuasigroup.himp_mul_cancel,
      (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mpr mul_one,
      (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mpr one_mul⟩

/-- Model characterization for `hoopVariety` via `Hoop`. -/
theorem hoopVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    hoopVariety.Models M ↔
      ∃ inst : Hoop M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [hoopVariety_def, models_union_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [show (⟨johnstoneVariety.equations⟩ : mulImpOneLanguage.Variety) = johnstoneVariety from rfl,
    johnstoneVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hA, hRI, hLI, hC, hHS, hR⟩; let _ : JohnstoneAlgebra M := inst
    exact ⟨{ toMul := inst.toMul, toHImp := inst.toHImp, toOne := inst.toOne
             mul_assoc := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hA
             mul_one := (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp hRI
             one_mul := (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mp hLI
             mul_comm := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hC
             himp_self := inst.himp_self, one_himp := inst.one_himp
             hoop_symm := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hHS
             mul_resid := (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mp hR }, rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : Hoop M := inst
    exact ⟨⟨Hoop.toJohnstoneAlgebra, rfl⟩,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr mul_assoc,
      (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mpr mul_one,
      (@sat_mulImpOne_eq1 M (mulImpOneStructureOfOps M) _ _).mpr one_mul,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr mul_comm,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr Hoop.hoop_symm,
      (@sat_mulImpOne_eq3 M (mulImpOneStructureOfOps M) _ _).mpr Hoop.mul_resid⟩

private theorem heytingSemilatticeVariety_eq_union :
    heytingSemilatticeVariety = ⟨hoopVariety.equations ∪ {fusionFinEq}⟩ := by
  rw [heytingSemilatticeVariety_def, hoopVariety_def]; congr 1; ext
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- Model characterization for `heytingSemilatticeVariety` via `HeytingSemilattice`. -/
theorem heytingSemilatticeVariety_models_iff (M : Type w) [S : mulImpOneLanguage.Structure M] :
    heytingSemilatticeVariety.Models M ↔
      ∃ inst : HeytingSemilattice M,
        @mulImpOneStructureOfOps M inst.toMul inst.toHImp inst.toOne = S := by
  rw [heytingSemilatticeVariety_eq_union, models_union_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [show (⟨hoopVariety.equations⟩ : mulImpOneLanguage.Variety) = hoopVariety from rfl,
    hoopVariety_models_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨inst, rfl⟩, hF⟩; let _ : Hoop M := inst
    exact ⟨{ toHoop := inst
             fusion := (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mp hF }, rfl⟩
  · rintro ⟨inst, rfl⟩; let _ : HeytingSemilattice M := inst
    exact ⟨⟨inst.toHoop, rfl⟩,
      (@sat_mulImpOne_eq2 M (mulImpOneStructureOfOps M) _ _).mpr HeytingSemilattice.fusion⟩

private theorem ops_eq_of_structure_eq {M : Type w} {m₁ m₂ : Mul M} {h₁ h₂ : HImp M}
    {o₁ o₂ : One M}
    (h : @mulImpOneStructureOfOps M m₁ h₁ o₁ = @mulImpOneStructureOfOps M m₂ h₂ o₂) :
    m₁ = m₂ ∧ h₁ = h₂ ∧ o₁ = o₂ := by
  have hinj : (m₁, h₁, o₁) = (m₂, h₂, o₂) := (mulImpOneStructureEquiv M).symm.injective h
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj (Prod.mk.inj hinj).2).1,
    (Prod.mk.inj (Prod.mk.inj hinj).2).2⟩

/-- Concrete model witness on `LoopAsImp Loop.CommLoop6`: models `leftLoopVariety` and
`johnstoneVariety`, while failing to model `residuatedJohnstoneVariety` and
`compositionalJohnstoneVariety`. -/
theorem johnstoneVariety_models_commLoop6_separating :
    let _ : mulImpOneLanguage.Structure (LoopAsImp Loop.CommLoop6) :=
      mulImpOneStructureOfOps (LoopAsImp Loop.CommLoop6)
    leftLoopVariety.Models (LoopAsImp Loop.CommLoop6) ∧
    johnstoneVariety.Models (LoopAsImp Loop.CommLoop6) ∧
    ¬ residuatedJohnstoneVariety.Models (LoopAsImp Loop.CommLoop6) ∧
    ¬ compositionalJohnstoneVariety.Models (LoopAsImp Loop.CommLoop6) := by
  let _ : mulImpOneLanguage.Structure (LoopAsImp Loop.CommLoop6) :=
    mulImpOneStructureOfOps (LoopAsImp Loop.CommLoop6)
  refine ⟨(leftLoopVariety_models_iff _).mpr ⟨inferInstance, rfl⟩,
    johnstoneVariety_models_of_johnstoneAlgebra _, fun hR ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨inst, hS⟩ := (residuatedJohnstoneVariety_models_iff _).mp hR
    obtain ⟨hMul, hHImp, _⟩ := ops_eq_of_structure_eq hS
    have hres := @ResiduatedJohnstoneAlgebra.mul_resid _ inst
    rw [hMul, hHImp] at hres
    exact LoopAsImp.not_resid_and_not_comp_commLoop6.2.2.1 hres
  · obtain ⟨inst, hS⟩ := (compositionalJohnstoneVariety_models_iff _).mp hC
    obtain ⟨_, hHImp, hOne⟩ := ops_eq_of_structure_eq hS
    have hcomp := @CompositionalJohnstoneAlgebra.compositionality _ inst
    rw [hHImp, hOne] at hcomp
    exact LoopAsImp.not_resid_and_not_comp_commLoop6.2.2.2 hcomp

/-- Concrete model witness on `NegIntHoop`: models `hoopVariety`, `rbcjVariety`, and
`johnstoneVariety`, while failing to model `heytingSemilatticeVariety`. -/
theorem hoopVariety_models_negIntHoop_separating :
    let _ : mulImpOneLanguage.Structure NegIntHoop := mulImpOneStructureOfOps NegIntHoop
    hoopVariety.Models NegIntHoop ∧
    rbcjVariety.Models NegIntHoop ∧
    johnstoneVariety.Models NegIntHoop ∧
    ¬ heytingSemilatticeVariety.Models NegIntHoop := by
  let _ : mulImpOneLanguage.Structure NegIntHoop := mulImpOneStructureOfOps NegIntHoop
  refine ⟨(hoopVariety_models_iff _).mpr ⟨inferInstance, rfl⟩,
    (rbcjVariety_models_iff _).mpr ⟨inferInstance, rfl⟩,
    johnstoneVariety_models_of_johnstoneAlgebra _, fun hHS ↦ ?_⟩
  obtain ⟨inst, hS⟩ := (heytingSemilatticeVariety_models_iff _).mp hHS
  obtain ⟨hMul, _, _⟩ := ops_eq_of_structure_eq hS
  obtain ⟨a, ha⟩ := NegIntHoop.exists_mul_self_ne_self
  have hidem :=
    @PointedSemilattice.mul_idem NegIntHoop (@HeytingSemilattice.toPointedSemilattice _ inst) a
  have hto : (@HeytingSemilattice.toPointedSemilattice _ inst).toMul = inst.toMul := rfl
  rw [hto, hMul] at hidem
  exact ha hidem

/-- Concrete unification witness on `GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)`: models
`rbcjVariety` and `johnstoneVariety`, while failing to model both `leftLoopVariety` and
`hoopVariety`. -/
theorem rbcjVariety_models_int_prod_heytingFin3_separating :
    let _ : mulImpOneLanguage.Structure (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) :=
      mulImpOneStructureOfOps (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3))
    rbcjVariety.Models (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) ∧
    johnstoneVariety.Models (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) ∧
    ¬ leftLoopVariety.Models (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) ∧
    ¬ hoopVariety.Models (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) := by
  let P := GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)
  let _ : mulImpOneLanguage.Structure P := mulImpOneStructureOfOps P
  refine ⟨(rbcjVariety_models_iff P).mpr ⟨inferInstance, rfl⟩,
    johnstoneVariety_models_of_johnstoneAlgebra P, fun hLL ↦ ?_, fun hH ↦ ?_⟩
  · obtain ⟨inst, hS⟩ := (leftLoopVariety_models_iff P).mp hLL
    obtain ⟨_, hHImp, hOne⟩ := ops_eq_of_structure_eq hS
    obtain ⟨a, b, hab, hne⟩ := rbcjAlgebra_int_prod_heytingFin3_separating.2.1
    have hdisc := @LeftLoop.himp_eq_one_iff P inst a b
    change @HImp.himp P inst.toHImp a b = @One.one P inst.toOne ↔ a = b at hdisc
    rw [hHImp, hOne] at hdisc
    exact hne (hdisc.mp (impLe_iff.mp hab))
  · obtain ⟨inst, hS⟩ := (hoopVariety_models_iff P).mp hH
    obtain ⟨_, hHImp, hOne⟩ := ops_eq_of_structure_eq hS
    obtain ⟨a, ha⟩ := rbcjAlgebra_int_prod_heytingFin3_separating.2.2.2
    have htop := @Hoop.himp_one P inst a
    change @HImp.himp P inst.toHImp a (@One.one P inst.toOne) = @One.one P inst.toOne at htop
    rw [hHImp, hOne] at htop
    exact ha htop

end MulImpOneLanguage

end FirstOrder.Language

/-! ### 4. Concrete Category `JohnstoneAlgCat` and Categorical Variety Equivalence -/

section JohnstoneAlgCategory
open FirstOrder FirstOrder.Language

/-- A `(*, ⇨, 1)`-algebra homomorphism preserving multiplication `*`, implication `⇨`, and `1`. -/
@[ext]
structure MulImpOneHom (M N : Type*) [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N] where
  /-- Underlying function `M → N`. -/ toFun : M → N
  /-- Preservation of binary multiplication `*`. -/
  map_mul' : ∀ x y : M, toFun (x * y) = toFun x * toFun y
  /-- Preservation of binary implication `⇨`. -/
  map_himp' : ∀ x y : M, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of the distinguished unit `1`. -/ map_one' : toFun 1 = 1

namespace MulImpOneHom

/-- Coerce a `MulImpOneHom` to its underlying function. -/
instance instCoeFun {M N : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N] :
    CoeFun (MulImpOneHom M N) (fun _ ↦ M → N) := ⟨MulImpOneHom.toFun⟩

@[simp, grind =] theorem map_mul {M N : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N]
    (f : MulImpOneHom M N) (x y : M) : f (x * y) = f x * f y := f.map_mul' x y
@[simp, grind =] theorem map_himp {M N : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N]
    (f : MulImpOneHom M N) (x y : M) : f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp, grind =] theorem map_one {M N : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N]
    (f : MulImpOneHom M N) : f 1 = 1 := f.map_one'

/-- Identity `(*, ⇨, 1)`-homomorphism. -/
def id (M : Type*) [Mul M] [HImp M] [One M] : MulImpOneHom M M :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Composition of `(*, ⇨, 1)`-homomorphisms. -/
def comp {M N P : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N]
    [Mul P] [HImp P] [One P] (g : MulImpOneHom N P) (f : MulImpOneHom M N) : MulImpOneHom M P :=
  ⟨g.toFun ∘ f.toFun, fun x y ↦ by simp [Function.comp], fun x y ↦ by simp [Function.comp],
    by simp [Function.comp]⟩

/-- Convert a `MulImpOneHom M N` into a `mulImpOneLanguage`-homomorphism. -/
def toLHom {M N : Type*} [Mul M] [HImp M] [One M] [Mul N] [HImp N] [One N]
    (f : MulImpOneHom M N) :
    @Language.Hom mulImpOneLanguage M N
      (mulImpOneStructureOfOps M) (mulImpOneStructureOfOps N) :=
  @Language.Hom.mk mulImpOneLanguage M N
    (mulImpOneStructureOfOps M) (mulImpOneStructureOfOps N) f.toFun
    (fun {n} op x ↦ match n, op with
      | _, MulImpOneFunc.mul => f.map_mul (x 0) (x 1)
      | _, MulImpOneFunc.himp => f.map_himp (x 0) (x 1)
      | _, MulImpOneFunc.one => f.map_one)
    (fun {_} r ↦ nomatch r)

/-- Convert a `mulImpOneLanguage`-homomorphism into a `MulImpOneHom` on extracted operations. -/
def ofLHom {M N : Type*} [mulImpOneLanguage.Structure M] [mulImpOneLanguage.Structure N]
    (f : M →[mulImpOneLanguage] N) :
    @MulImpOneHom M N (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
      (oneOfMulImpOneStructure M) (mulOfMulImpOneStructure N) (himpOfMulImpOneStructure N)
      (oneOfMulImpOneStructure N) :=
  @MulImpOneHom.mk M N (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
    (oneOfMulImpOneStructure M) (mulOfMulImpOneStructure N) (himpOfMulImpOneStructure N)
    (oneOfMulImpOneStructure N) (fun x ↦ f x)
    (fun x y ↦ by
      have h := f.map_fun (L := mulImpOneLanguage) MulImpOneFunc.mul ![x, y]
      rwa [show (f ∘ ![x, y]) = ![f x, f y] by funext k; fin_cases k <;> rfl] at h)
    (fun x y ↦ by
      have h := f.map_fun (L := mulImpOneLanguage) MulImpOneFunc.himp ![x, y]
      rwa [show (f ∘ ![x, y]) = ![f x, f y] by funext k; fin_cases k <;> rfl] at h)
    (by
      have h := f.map_fun (L := mulImpOneLanguage) MulImpOneFunc.one Fin.elim0
      rwa [show (f ∘ Fin.elim0) = Fin.elim0 from Subsingleton.elim _ _] at h)

/-- Canonical `mulImpOneLanguage`-homomorphism from `mulImpOneStructureOfOps` on extracted
operations to the ambient `mulImpOneLanguage.Structure`. -/
def counitHom {M : Type w} [S : mulImpOneLanguage.Structure M] :
    @Language.Hom mulImpOneLanguage M M
      (@mulImpOneStructureOfOps M (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
        (oneOfMulImpOneStructure M)) S :=
  @Language.Hom.mk mulImpOneLanguage M M
    (@mulImpOneStructureOfOps M (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
      (oneOfMulImpOneStructure M)) S _root_.id
    (by rw [@mulImpOneStructureOfOps_extracted M S]; exact fun _ _ ↦ rfl)
    (fun {_} r ↦ nomatch r)

/-- Inverse of `counitHom`. -/
def counitInv {M : Type w} [S : mulImpOneLanguage.Structure M] :
    @Language.Hom mulImpOneLanguage M M S
      (@mulImpOneStructureOfOps M (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
        (oneOfMulImpOneStructure M)) :=
  @Language.Hom.mk mulImpOneLanguage M M S
    (@mulImpOneStructureOfOps M (mulOfMulImpOneStructure M) (himpOfMulImpOneStructure M)
      (oneOfMulImpOneStructure M)) _root_.id
    (by rw [@mulImpOneStructureOfOps_extracted M S]; exact fun _ _ ↦ rfl)
    (fun {_} r ↦ nomatch r)

/-- Canonical `Variety.ModelCat` isomorphism identifying `mulImpOneStructureOfOps` on extracted
operations with the ambient model object `X`. -/
def modelSelfIso {V : mulImpOneLanguage.Variety} (X : Variety.ModelCat.{0, 0, w} V) :
    @Variety.ModelCat.of mulImpOneLanguage V X
      (@mulImpOneStructureOfOps X (mulOfMulImpOneStructure X) (himpOfMulImpOneStructure X)
        (oneOfMulImpOneStructure X))
      ((@mulImpOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety) ≅ X :=
  ⟨@Quasivariety.ModelCat.ofHom _ _ (@Variety.ModelCat.of mulImpOneLanguage V X
      (@mulImpOneStructureOfOps X (mulOfMulImpOneStructure X) (himpOfMulImpOneStructure X)
        (oneOfMulImpOneStructure X))
      ((@mulImpOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety)) X
      (@counitHom X X.str),
   @Quasivariety.ModelCat.ofHom _ _ X (@Variety.ModelCat.of mulImpOneLanguage V X
      (@mulImpOneStructureOfOps X (mulOfMulImpOneStructure X) (himpOfMulImpOneStructure X)
        (oneOfMulImpOneStructure X))
      ((@mulImpOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety))
      (@counitInv X X.str),
   Quasivariety.ModelCat.hom_ext fun _ ↦ rfl,
   Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩

end MulImpOneHom

/-- Concrete category of bundled `JohnstoneAlgebra`s and `(*, ⇨, 1)`-homomorphisms in universe
`w`. -/
structure JohnstoneAlgCat : Type (w + 1) where
  /-- Underlying carrier type. -/ carrier : Type w
  /-- `JohnstoneAlgebra` structure on `carrier`. -/ [str : JohnstoneAlgebra carrier]

attribute [instance] JohnstoneAlgCat.str

namespace JohnstoneAlgCat

/-- Coerce an object of `JohnstoneAlgCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort JohnstoneAlgCat.{w} (Type w) := ⟨JohnstoneAlgCat.carrier⟩

/-- Wrap a `JohnstoneAlgebra` carrier as an object of `JohnstoneAlgCat`. -/
def of (M : Type w) [JohnstoneAlgebra M] : JohnstoneAlgCat.{w} := ⟨M⟩

/-- Category structure on `JohnstoneAlgCat` with `MulImpOneHom` morphisms. -/
instance instCategory : Category.{w} JohnstoneAlgCat.{w} where
  Hom A B := MulImpOneHom A B
  id A := MulImpOneHom.id A
  comp f g := g.comp f
  id_comp _ := MulImpOneHom.ext rfl
  comp_id _ := MulImpOneHom.ext rfl
  assoc _ _ _ := MulImpOneHom.ext rfl

/-- Categorical equivalence `JohnstoneAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} johnstoneVariety`
identifying bundled `JohnstoneAlgebra`s with models of `johnstoneVariety`. -/
def equivModelCat : JohnstoneAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} johnstoneVariety where
  functor :=
    { obj := fun A ↦ @Variety.ModelCat.of mulImpOneLanguage johnstoneVariety A
        (mulImpOneStructureOfOps A) (johnstoneVariety_models_of_johnstoneAlgebra A)
      map := fun f ↦ Quasivariety.ModelCat.ofHom f.toLHom
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun X ↦ @of X (johnstoneAlgebraOfModels X X.models_variety)
      map := fun {X Y} f ↦ @MulImpOneHom.ofLHom X Y X.str Y.str f.hom
      map_id := fun _ ↦ MulImpOneHom.ext rfl
      map_comp := fun _ _ ↦ MulImpOneHom.ext rfl }
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩,
      ⟨id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩,
      MulImpOneHom.ext rfl, MulImpOneHom.ext rfl⟩)
    (fun _ ↦ MulImpOneHom.ext rfl)
  counitIso := NatIso.ofComponents MulImpOneHom.modelSelfIso
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

end JohnstoneAlgCat

/-- Non-degenerate intended-domain witnesses inhabiting `JohnstoneAlgCat`: the non-associative
`6`-element commutative loop `LoopAsImp Loop.CommLoop6`, the non-idempotent hoop `NegIntHoop`, and
the `RBCJ`-algebra `GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)`. -/
theorem johnstoneAlgCat_inhabited_witnesses :
    Nontrivial (JohnstoneAlgCat.of (LoopAsImp Loop.CommLoop6)) ∧
    Nontrivial (JohnstoneAlgCat.of NegIntHoop) ∧
    Nontrivial (JohnstoneAlgCat.of (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3))) :=
  ⟨show Nontrivial (LoopAsImp Loop.CommLoop6) from inferInstance,
   show Nontrivial NegIntHoop from inferInstance,
   show Nontrivial (GroupAsImp (Multiplicative ℤ) × HeytingAsMul (Fin 3)) from inferInstance⟩

end JohnstoneAlgCategory

end
