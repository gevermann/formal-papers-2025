module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Liu, Heyan Wang, Wenjuan Chen, "The
   completeness and congruences of quasi-Boolean algebras", arXiv:2510.23094v1,
   https://arxiv.org/abs/2510.23094. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2510_23094.Preliminaries

import PaperLib.Order.BooleanAlgebra.Quotient

/-!
# Standard Completeness and Variety Generation of Quasi-Boolean Algebras

This module formalizes Section 4 of Xiaohao Liu, Heyan Wang, and Wenjuan Chen,
*The completeness and congruences of quasi-Boolean algebras* (`arXiv:2510.23094v1`), in Lean with
standard Lean axioms.

We define the first-order algebraic language `langQB` of quasi-Boolean algebras of signature type
`⟨2, 2, 1, 0, 0⟩`, equip every `QuasiBooleanAlgebra` with its canonical `langQB.Structure`, build
functorial bridges between `QBHom`/`QBEmbedding`/`QBIso` and first-order morphisms, and establish:

1. Standard completeness of the variety $\mathbb{FQB}$ of flat quasi-Boolean algebras with respect
   to the three-element flat algebra $\mathbf{F}_3$, together with a syntactic term normal form.
2. Standard completeness of the variety $\mathbb{B}$ of Boolean algebras with respect to the
   two-element Boolean algebra $\mathbf{2}$ (`QB2` and `Bool`).
3. Standard completeness of the variety $\mathbb{QB}$ of quasi-Boolean algebras with respect to the
   four-element quasi-Boolean algebras $\mathbf{4}$ (`QB4`) and $\bar{\mathbf{4}}$ (`QB4Bar`).
4. Explicit finitary equational axiomatizations and Birkhoff `HSP` variety generation identities
   $\mathrm{HSP}(\{\mathbf{F}_3\}) = \mathbb{FQB}$, $\mathrm{HSP}(\{\mathbf{2}\}) = \mathbb{B}$,
   $\mathrm{HSP}(\{\mathbf{4}\}) = \mathbb{QB}$, and
   $\mathrm{HSP}(\{\bar{\mathbf{4}}\}) = \mathbb{QB}$ across arbitrary carrier universes.

## Main declarations

* `Papers.arxiv_2510_23094.QBFunc`, `Papers.arxiv_2510_23094.langQB`,
  `Papers.arxiv_2510_23094.instIsAlgebraicLangQB`,
  `Papers.arxiv_2510_23094.instStructureLangQB`: first-order algebraic language and canonical
  structure of quasi-Boolean algebras.
* `Papers.arxiv_2510_23094.botTerm`, `Papers.arxiv_2510_23094.topTerm`,
  `Papers.arxiv_2510_23094.complTerm`, `Papers.arxiv_2510_23094.supTerm`,
  `Papers.arxiv_2510_23094.infTerm`, `Papers.arxiv_2510_23094.QBHom.toLangHom`,
  `Papers.arxiv_2510_23094.QBEmbedding.toLangEmbedding`,
  `Papers.arxiv_2510_23094.QBIso.toLangEquiv`: syntactic term constructors and morphism bridges.
* `Papers.arxiv_2510_23094.FQBModels`, `Papers.arxiv_2510_23094.BModels`,
  `Papers.arxiv_2510_23094.QBModels`: semantic equational consequence over $\mathbb{FQB}$,
  $\mathbb{B}$, and $\mathbb{QB}$.
* `Papers.arxiv_2510_23094.FlatTermNF`, `Papers.arxiv_2510_23094.flatTermNF`,
  `Papers.arxiv_2510_23094.fqbModels_iff_satisfiesEquation_F3`: flat normal form and standard
  completeness of $\mathbb{FQB}$ with respect to $\mathbf{F}_3$.
* `Papers.arxiv_2510_23094.bModels_iff_satisfiesEquation_QB2`,
  `Papers.arxiv_2510_23094.bModels_iff_satisfiesEquation_Bool`: standard completeness of
  $\mathbb{B}$ with respect to $\mathbf{2}$.
* `Papers.arxiv_2510_23094.qbModels_iff_satisfiesEquation_QB4`,
  `Papers.arxiv_2510_23094.qbModels_iff_satisfiesEquation_QB4Bar`: standard completeness of
  $\mathbb{QB}$ with respect to $\mathbf{4}$ and $\bar{\mathbf{4}}$.
* `Papers.arxiv_2510_23094.qbFinEquations`, `Papers.arxiv_2510_23094.fqbFinEquations`,
  `Papers.arxiv_2510_23094.boolFinEquations`, `Papers.arxiv_2510_23094.varietyQB`,
  `Papers.arxiv_2510_23094.varietyFQB`, `Papers.arxiv_2510_23094.varietyB`,
  `Papers.arxiv_2510_23094.classHSP_ulift_F3_eq_varietyFQB`,
  `Papers.arxiv_2510_23094.classHSP_ulift_QB4_eq_varietyQB`,
  `Papers.arxiv_2510_23094.classHSP_ulift_QB4Bar_eq_varietyQB`: bundled equational varieties and
  Birkhoff `HSP` generation theorems.

## Source correspondence

* Algebraic language of `QB`-algebras (Section 2, lines 158, 190; Section 4, lines 476–483):
  `QBFunc`, `langQB`, `instStructureLangQB`, `FQBModels`, `BModels`, `QBModels`.
* Theorem 4.1 (lines 478–514): `FlatTermNF`, `flatTermNF`,
  `realize_eq_eval_flatTermNF`, `satisfiesEquation_F3_iff_flatTermNF_eq`,
  `fqbModels_iff_satisfiesEquation_F3`.
* Remark 4.1 (lines 516–518): `varietyFQB`, `mem_varietyFQB_iff`,
  `classHSP_ulift_F3_eq_varietyFQB`, `classHSP_F3_eq_varietyFQB`.
* Lemma 4.1 (lines 520–525): `bModels_iff_satisfiesEquation_Bool`,
  `bModels_iff_satisfiesEquation_QB2`, `classHSP_ulift_QB2_eq_varietyB`,
  `classHSP_QB2_eq_varietyB`.
* Theorem 4.2 (lines 529–539): `satisfiesEquation_QB4_iff_QB2_and_F3`,
  `qbModels_iff_satisfiesEquation_QB4`.
* Remark 4.2 (lines 541–545): `qbModels_iff_satisfiesEquation_QB4Bar`,
  `varietyQB`, `mem_varietyQB_iff`, `classHSP_ulift_QB4_eq_varietyQB`,
  `classHSP_ulift_QB4Bar_eq_varietyQB`, `classHSP_QB4_eq_varietyQB`,
  `classHSP_QB4Bar_eq_varietyQB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23094

open FirstOrder

universe u w

/-! ### 1. First-order algebraic language and structures for quasi-Boolean algebras -/

/-- Function symbols of the algebraic signature of quasi-Boolean algebras of type
`⟨2, 2, 1, 0, 0⟩`: constants `0` (`bot`) and `1` (`top`), unary complement `*` (`compl`), and
binary join `∨` (`sup`) and meet `∧` (`inf`). -/
inductive QBFunc : ℕ → Type
  /-- Nullary bottom constant symbol `0`. -/ | bot : QBFunc 0
  /-- Nullary top constant symbol `1`. -/ | top : QBFunc 0
  /-- Unary complement operation symbol `*`. -/ | compl : QBFunc 1
  /-- Binary join operation symbol `∨`. -/ | sup : QBFunc 2
  /-- Binary meet operation symbol `∧`. -/ | inf : QBFunc 2
  deriving DecidableEq

/-- First-order algebraic language of quasi-Boolean algebras with function symbols `QBFunc` and
empty relation symbols. -/
@[expose] def langQB : Language.{0, 0} where
  Functions := QBFunc
  Relations _ := PEmpty

/-- Definitional unfolding of `langQB`. -/
theorem langQB_def : langQB = { Functions := QBFunc, Relations := fun _ ↦ PEmpty } := rfl

/-- The language `langQB` of quasi-Boolean algebras is purely algebraic (has no relation
symbols). -/
instance instIsAlgebraicLangQB : langQB.IsAlgebraic := fun _ ↦ ⟨PEmpty.elim⟩

/-- Canonical `langQB.Structure` on any `QuasiBooleanAlgebra`, interpreting `bot`, `top`, `compl`,
`sup`, and `inf` by `⊥`, `⊤`, `ᶜ`, `⊔`, and `⊓`. -/
instance instStructureLangQB (Q : Type*) [QuasiBooleanAlgebra Q] : langQB.Structure Q where
  funMap
    | .bot, _ => ⊥
    | .top, _ => ⊤
    | .compl, x => (x 0)ᶜ
    | .sup, x => x 0 ⊔ x 1
    | .inf, x => x 0 ⊓ x 1
  RelMap r _ := PEmpty.elim r

section StructureAPI
variable {Q : Type*} [QuasiBooleanAlgebra Q]

/-- Interpretation of `QBFunc.bot` in a quasi-Boolean algebra is `⊥`. -/
@[simp, grind =] theorem funMap_bot (x : Fin 0 → Q) :
    Language.Structure.funMap (L := langQB) QBFunc.bot x = ⊥ := rfl

/-- Interpretation of `QBFunc.top` in a quasi-Boolean algebra is `⊤`. -/
@[simp, grind =] theorem funMap_top (x : Fin 0 → Q) :
    Language.Structure.funMap (L := langQB) QBFunc.top x = ⊤ := rfl

/-- Interpretation of `QBFunc.compl` in a quasi-Boolean algebra is `(x 0)ᶜ`. -/
@[simp, grind =] theorem funMap_compl (x : Fin 1 → Q) :
    Language.Structure.funMap (L := langQB) QBFunc.compl x = (x 0)ᶜ := rfl

/-- Interpretation of `QBFunc.sup` in a quasi-Boolean algebra is `x 0 ⊔ x 1`. -/
@[simp, grind =] theorem funMap_sup (x : Fin 2 → Q) :
    Language.Structure.funMap (L := langQB) QBFunc.sup x = x 0 ⊔ x 1 := rfl

/-- Interpretation of `QBFunc.inf` in a quasi-Boolean algebra is `x 0 ⊓ x 1`. -/
@[simp, grind =] theorem funMap_inf (x : Fin 2 → Q) :
    Language.Structure.funMap (L := langQB) QBFunc.inf x = x 0 ⊓ x 1 := rfl

end StructureAPI

/-- Two `QuasiBooleanAlgebra` instances on the same carrier are equal whenever their underlying
`⊔`, `⊓`, `ᶜ`, `⊥`, and `⊤` operations agree. -/
theorem quasiBooleanAlgebra_ext {Q : Type*} (i₁ i₂ : QuasiBooleanAlgebra Q)
    (hmax : i₁.toMax = i₂.toMax) (hmin : i₁.toMin = i₂.toMin)
    (hcompl : i₁.toCompl = i₂.toCompl) (hbot : i₁.toBot = i₂.toBot)
    (htop : i₁.toTop = i₂.toTop) : i₁ = i₂ := by
  cases i₁; cases ‹DistribQuasiLattice Q›; cases ‹QuasiLattice Q›
  cases i₂; cases ‹DistribQuasiLattice Q›; cases ‹QuasiLattice Q›
  cases hmax; cases hmin; cases hcompl; cases hbot; cases htop
  rfl

/-! ### 2. Term constructors, morphism bridges, and universe lifting -/

section Terms
variable {α Q : Type*} [QuasiBooleanAlgebra Q]

/-- Constant bottom term `0` in `langQB.Term α`. -/
@[expose] def botTerm : langQB.Term α := .func QBFunc.bot Fin.elim0
/-- Definitional unfolding of `botTerm`. -/
theorem botTerm_def : (botTerm : langQB.Term α) = .func QBFunc.bot Fin.elim0 := rfl

/-- Constant top term `1` in `langQB.Term α`. -/
@[expose] def topTerm : langQB.Term α := .func QBFunc.top Fin.elim0
/-- Definitional unfolding of `topTerm`. -/
theorem topTerm_def : (topTerm : langQB.Term α) = .func QBFunc.top Fin.elim0 := rfl

/-- Unary complement term `t*` in `langQB.Term α`. -/
@[expose] def complTerm (t : langQB.Term α) : langQB.Term α := .func QBFunc.compl ![t]
/-- Definitional unfolding of `complTerm`. -/
theorem complTerm_def (t : langQB.Term α) : complTerm t = .func QBFunc.compl ![t] := rfl

/-- Binary join term `t₁ ∨ t₂` in `langQB.Term α`. -/
@[expose] def supTerm (t₁ t₂ : langQB.Term α) : langQB.Term α := .func QBFunc.sup ![t₁, t₂]
/-- Definitional unfolding of `supTerm`. -/
theorem supTerm_def (t₁ t₂ : langQB.Term α) : supTerm t₁ t₂ = .func QBFunc.sup ![t₁, t₂] := rfl

/-- Binary meet term `t₁ ∧ t₂` in `langQB.Term α`. -/
@[expose] def infTerm (t₁ t₂ : langQB.Term α) : langQB.Term α := .func QBFunc.inf ![t₁, t₂]
/-- Definitional unfolding of `infTerm`. -/
theorem infTerm_def (t₁ t₂ : langQB.Term α) : infTerm t₁ t₂ = .func QBFunc.inf ![t₁, t₂] := rfl

/-- Evaluating `botTerm` under any valuation yields `⊥`. -/
@[simp, grind =] theorem realize_botTerm (v : α → Q) :
    (botTerm : langQB.Term α).realize v = ⊥ := rfl

/-- Evaluating `topTerm` under any valuation yields `⊤`. -/
@[simp, grind =] theorem realize_topTerm (v : α → Q) :
    (topTerm : langQB.Term α).realize v = ⊤ := rfl

/-- Evaluating `complTerm t` under a valuation `v` yields `(t.realize v)ᶜ`. -/
@[simp, grind =] theorem realize_complTerm (t : langQB.Term α) (v : α → Q) :
    (complTerm t).realize v = (t.realize v)ᶜ := rfl

/-- Evaluating `supTerm t₁ t₂` under a valuation `v` yields `t₁.realize v ⊔ t₂.realize v`. -/
@[simp, grind =] theorem realize_supTerm (t₁ t₂ : langQB.Term α) (v : α → Q) :
    (supTerm t₁ t₂).realize v = t₁.realize v ⊔ t₂.realize v := rfl

/-- Evaluating `infTerm t₁ t₂` under a valuation `v` yields `t₁.realize v ⊓ t₂.realize v`. -/
@[simp, grind =] theorem realize_infTerm (t₁ t₂ : langQB.Term α) (v : α → Q) :
    (infTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := rfl

end Terms

section MorphismBridges
variable {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]

/-- View a `QB`-homomorphism `f : QBHom Q₁ Q₂` as a first-order `langQB`-homomorphism
`Q₁ →[langQB] Q₂`. -/
@[expose] def QBHom.toLangHom (f : QBHom Q₁ Q₂) : Q₁ →[langQB] Q₂ where
  toFun := f
  map_fun' := fun {_} fn x ↦ by
    cases fn with
    | bot => exact f.map_bot
    | top => exact f.map_top
    | compl => exact f.map_compl (x 0)
    | sup => exact f.map_sup (x 0) (x 1)
    | inf => exact f.map_inf (x 0) (x 1)
  map_rel' := fun {_} r ↦ PEmpty.elim r

/-- Underlying function coercion of `QBHom.toLangHom`. -/
@[simp] theorem QBHom.coe_toLangHom (f : QBHom Q₁ Q₂) : (f.toLangHom : Q₁ → Q₂) = f := rfl

/-- Pointwise evaluation of `QBHom.toLangHom`. -/
@[simp, grind =] theorem QBHom.toLangHom_apply (f : QBHom Q₁ Q₂) (x : Q₁) :
    f.toLangHom x = f x := rfl

/-- Construct a `QBHom` from a first-order `langQB`-homomorphism `Q₁ →[langQB] Q₂`. -/
@[expose] def QBHom.ofLangHom (f : Q₁ →[langQB] Q₂) : QBHom Q₁ Q₂ where
  toFun := f
  map_sup' x y := f.map_fun QBFunc.sup ![x, y]
  map_inf' x y := f.map_fun QBFunc.inf ![x, y]
  map_compl' x := f.map_fun QBFunc.compl ![x]
  map_bot' := f.map_fun QBFunc.bot Fin.elim0

/-- Pointwise evaluation of `QBHom.ofLangHom`. -/
@[simp, grind =] theorem QBHom.ofLangHom_apply (f : Q₁ →[langQB] Q₂) (x : Q₁) :
    QBHom.ofLangHom f x = f x := rfl

/-- Bijection between `QBHom Q₁ Q₂` and first-order homomorphisms `Q₁ →[langQB] Q₂`. -/
@[expose] def QBHom.equivLangHom : QBHom Q₁ Q₂ ≃ (Q₁ →[langQB] Q₂) :=
  ⟨QBHom.toLangHom, QBHom.ofLangHom, fun _ ↦ QBHom.ext fun _ ↦ rfl,
   fun _ ↦ Language.Hom.ext fun _ ↦ rfl⟩

/-- Every bounded lattice homomorphism between Boolean algebras is a `QB`-homomorphism. -/
@[expose] def QBHom.ofBoundedLatticeHom {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂) : QBHom B₁ B₂ where
  toFun := f
  map_sup' := map_sup f
  map_inf' := map_inf f
  map_compl' x :=
    (IsCompl.of_eq (by rw [← map_inf, inf_compl_eq_bot, map_bot])
      (by rw [← map_sup, sup_compl_eq_top, map_top])).compl_eq.symm
  map_bot' := map_bot f

/-- Pointwise evaluation of `QBHom.ofBoundedLatticeHom`. -/
@[simp, grind =] theorem QBHom.ofBoundedLatticeHom_apply {B₁ B₂ : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (f : BoundedLatticeHom B₁ B₂) (x : B₁) :
    QBHom.ofBoundedLatticeHom f x = f x := rfl

/-- View a `QB`-embedding `f : QBEmbedding Q₁ Q₂` as a first-order `langQB`-embedding
`Q₁ ↪[langQB] Q₂`. -/
@[expose] def QBEmbedding.toLangEmbedding (f : QBEmbedding Q₁ Q₂) : Q₁ ↪[langQB] Q₂ where
  toFun := f
  inj' := f.injective
  map_fun' := f.toQBHom.toLangHom.map_fun'
  map_rel' := fun {_} r _ ↦ PEmpty.elim r

/-- Underlying function coercion of `QBEmbedding.toLangEmbedding`. -/
@[simp] theorem QBEmbedding.coe_toLangEmbedding (f : QBEmbedding Q₁ Q₂) :
    (f.toLangEmbedding : Q₁ → Q₂) = f := rfl

/-- Pointwise evaluation of `QBEmbedding.toLangEmbedding`. -/
@[simp, grind =] theorem QBEmbedding.toLangEmbedding_apply (f : QBEmbedding Q₁ Q₂) (x : Q₁) :
    f.toLangEmbedding x = f x := rfl

/-- Construct a `QBEmbedding` from a first-order `langQB`-embedding `Q₁ ↪[langQB] Q₂`. -/
@[expose] def QBEmbedding.ofLangEmbedding (f : Q₁ ↪[langQB] Q₂) : QBEmbedding Q₁ Q₂ :=
  ⟨QBHom.ofLangHom f.toHom, f.injective⟩

/-- Bijection between `QBEmbedding Q₁ Q₂` and first-order embeddings `Q₁ ↪[langQB] Q₂`. -/
@[expose] def QBEmbedding.equivLangEmbedding : QBEmbedding Q₁ Q₂ ≃ (Q₁ ↪[langQB] Q₂) :=
  ⟨QBEmbedding.toLangEmbedding, QBEmbedding.ofLangEmbedding,
   fun _ ↦ QBEmbedding.ext fun _ ↦ rfl, fun _ ↦ Language.Embedding.ext fun _ ↦ rfl⟩

/-- View a `QB`-isomorphism `f : QBIso Q₁ Q₂` as a first-order `langQB`-isomorphism
`Q₁ ≃[langQB] Q₂`. -/
@[expose] def QBIso.toLangEquiv (f : QBIso Q₁ Q₂) : Q₁ ≃[langQB] Q₂ where
  toEquiv := f.toEquiv
  map_fun' := f.toQBHom.toLangHom.map_fun'
  map_rel' := fun {_} r _ ↦ PEmpty.elim r

/-- Underlying function coercion of `QBIso.toLangEquiv`. -/
@[simp] theorem QBIso.coe_toLangEquiv (f : QBIso Q₁ Q₂) : (f.toLangEquiv : Q₁ → Q₂) = f := rfl

/-- Pointwise evaluation of `QBIso.toLangEquiv`. -/
@[simp, grind =] theorem QBIso.toLangEquiv_apply (f : QBIso Q₁ Q₂) (x : Q₁) :
    f.toLangEquiv x = f x := rfl

/-- Construct a `QBIso` from a first-order `langQB`-isomorphism `Q₁ ≃[langQB] Q₂`. -/
@[expose] def QBIso.ofLangEquiv (f : Q₁ ≃[langQB] Q₂) : QBIso Q₁ Q₂ where
  toEquiv := f.toEquiv
  map_sup' x y := f.toHom.map_fun QBFunc.sup ![x, y]
  map_inf' x y := f.toHom.map_fun QBFunc.inf ![x, y]
  map_compl' x := f.toHom.map_fun QBFunc.compl ![x]
  map_bot' := f.toHom.map_fun QBFunc.bot Fin.elim0

/-- Bijection between `QBIso Q₁ Q₂` and first-order isomorphisms `Q₁ ≃[langQB] Q₂`. -/
@[expose] def QBIso.equivLangEquiv : QBIso Q₁ Q₂ ≃ (Q₁ ≃[langQB] Q₂) :=
  ⟨QBIso.toLangEquiv, QBIso.ofLangEquiv, fun _ ↦ QBIso.ext fun _ ↦ rfl,
   fun _ ↦ Language.Equiv.ext fun _ ↦ rfl⟩

end MorphismBridges

/-- Universe-lifted `QuasiBooleanAlgebra` structure on `ULift.{w} Q`. -/
instance instQuasiBooleanAlgebraULift {Q : Type*} [QuasiBooleanAlgebra Q] :
    QuasiBooleanAlgebra (ULift.{w} Q) :=
  QuasiBooleanAlgebra.ofSurjective ULift.up Equiv.ulift.symm.surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- Canonical `QB`-isomorphism between `ULift.{w} Q` and `Q`. -/
@[expose] def QBIso.ulift (Q : Type*) [QuasiBooleanAlgebra Q] : QBIso (ULift.{w} Q) Q :=
  ⟨Equiv.ulift, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- Pointwise evaluation of `QBIso.ulift`. -/
@[simp, grind =] theorem QBIso.ulift_apply {Q : Type*} [QuasiBooleanAlgebra Q] (x : ULift.{w} Q) :
    QBIso.ulift Q x = x.down := rfl

/-- Inverse evaluation of `QBIso.ulift`. -/
@[simp, grind =] theorem QBIso.ulift_symm_apply {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    (QBIso.ulift.{w} Q).symm x = ULift.up x := rfl

/-- `ULift.{w} Q` is flat if and only if `Q` is flat. -/
@[grind =] theorem isFlat_ulift_iff (Q : Type*) [QuasiBooleanAlgebra Q] :
    IsFlat (ULift.{w} Q) ↔ IsFlat Q :=
  (QBIso.ulift Q).isFlat_iff_of_iso

/-- `ULift.{w} Q` satisfies the same `langQB`-equations as `Q`. -/
@[grind =] theorem satisfiesEquation_ulift_iff {Q α : Type*} [QuasiBooleanAlgebra Q]
    {p q : langQB.Term α} :
    Language.SatisfiesEquation (ULift.{w} Q) p q ↔ Language.SatisfiesEquation Q p q :=
  (QBIso.ulift Q).toLangEquiv.satisfiesEquation_iff

/-- Alignment of `instStructureLangQB` on binary products with `Language.prodStructure`. -/
theorem instStructureLangQB_prod_eq (Q₁ Q₂ : Type*) [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] :
    instStructureLangQB (Q₁ × Q₂) = Language.prodStructure := by
  apply Language.Structure.ext
  · funext _ f _; cases f <;> rfl
  · funext _ r; exact PEmpty.elim r

/-- Alignment of `instStructureLangQB` on indexed products with `Language.piStructure`. -/
theorem instStructureLangQB_pi_eq {ι : Type*} (Q : ι → Type*) [∀ i, QuasiBooleanAlgebra (Q i)] :
    instStructureLangQB (∀ i, Q i) = Language.piStructure := by
  apply Language.Structure.ext
  · funext _ f _; cases f <;> rfl
  · funext _ r; exact PEmpty.elim r

/-- Binary direct products of quasi-Boolean algebras preserve satisfaction of `langQB`-equations. -/
theorem satisfiesEquation_prod_qb {Q₁ Q₂ α : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] {p q : langQB.Term α}
    (h₁ : Language.SatisfiesEquation Q₁ p q) (h₂ : Language.SatisfiesEquation Q₂ p q) :
    Language.SatisfiesEquation (Q₁ × Q₂) p q := by
  rw [Language.satisfiesEquation_iff] at *
  intro v
  let π₁ : Q₁ × Q₂ →[langQB] Q₁ := (QBHom.fst Q₁ Q₂).toLangHom
  let π₂ : Q₁ × Q₂ →[langQB] Q₂ := (QBHom.snd Q₁ Q₂).toLangHom
  refine Prod.ext ?_ ?_
  · change π₁ (p.realize v) = π₁ (q.realize v)
    rw [← Language.HomClass.realize_term π₁, ← Language.HomClass.realize_term π₁]
    exact h₁ (π₁ ∘ v)
  · change π₂ (p.realize v) = π₂ (q.realize v)
    rw [← Language.HomClass.realize_term π₂, ← Language.HomClass.realize_term π₂]
    exact h₂ (π₂ ∘ v)

/-! ### 3. Equational consequence predicates over $\mathbb{FQB}$, $\mathbb{B}$, and $\mathbb{QB}$ -/

/-- Semantic equational consequence $\mathbb{FQB} \models p \approx q$ over all flat quasi-Boolean
algebras in universe `u`. -/
@[expose] def FQBModels {α : Type*} (p q : langQB.Term α) : Prop :=
  ∀ (F : Type u) [QuasiBooleanAlgebra F], IsFlat F → Language.SatisfiesEquation F p q

/-- Definitional unfolding of `FQBModels`. -/
theorem fqbModels_def {α : Type*} (p q : langQB.Term α) :
    FQBModels.{u} p q =
      ∀ (F : Type u) [QuasiBooleanAlgebra F], IsFlat F → Language.SatisfiesEquation F p q := rfl

/-- Characterization of `FQBModels`. -/
@[grind =] theorem fqbModels_iff {α : Type*} {p q : langQB.Term α} :
    FQBModels.{u} p q ↔
      ∀ (F : Type u) [QuasiBooleanAlgebra F], IsFlat F → Language.SatisfiesEquation F p q :=
  Iff.rfl

/-- Semantic equational consequence $\mathbb{B} \models p \approx q$ over all Boolean algebras in
universe `u`. -/
@[expose] def BModels {α : Type*} (p q : langQB.Term α) : Prop :=
  ∀ (B : Type u) [BooleanAlgebra B], Language.SatisfiesEquation B p q

/-- Definitional unfolding of `BModels`. -/
theorem bModels_def {α : Type*} (p q : langQB.Term α) :
    BModels.{u} p q = ∀ (B : Type u) [BooleanAlgebra B], Language.SatisfiesEquation B p q := rfl

/-- Characterization of `BModels`. -/
@[grind =] theorem bModels_iff {α : Type*} {p q : langQB.Term α} :
    BModels.{u} p q ↔ ∀ (B : Type u) [BooleanAlgebra B], Language.SatisfiesEquation B p q :=
  Iff.rfl

/-- Semantic equational consequence $\mathbb{QB} \models p \approx q$ over all quasi-Boolean
algebras in universe `u`. -/
@[expose] def QBModels {α : Type*} (p q : langQB.Term α) : Prop :=
  ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Language.SatisfiesEquation Q p q

/-- Definitional unfolding of `QBModels`. -/
theorem qbModels_def {α : Type*} (p q : langQB.Term α) :
    QBModels.{u} p q =
      ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Language.SatisfiesEquation Q p q := rfl

/-- Characterization of `QBModels`. -/
@[grind =] theorem qbModels_iff {α : Type*} {p q : langQB.Term α} :
    QBModels.{u} p q ↔
      ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Language.SatisfiesEquation Q p q := Iff.rfl

/-- Every identity valid in $\mathbb{QB}$ is valid in $\mathbb{FQB}$. -/
theorem QBModels.toFQBModels {α : Type*} {p q : langQB.Term α} (h : QBModels.{u} p q) :
    FQBModels.{u} p q := fun F _ _ ↦ h F

/-- Every identity valid in $\mathbb{QB}$ is valid in $\mathbb{B}$. -/
theorem QBModels.toBModels {α : Type*} {p q : langQB.Term α} (h : QBModels.{u} p q) :
    BModels.{u} p q := fun B _ ↦ h B

/-! ### 4. Standard completeness of $\mathbb{FQB}$ with respect to $\mathbf{F}_3$ -/

/-- Canonical normal form of a `langQB`-term over flat quasi-Boolean algebras: either the collapsed
constant `0`, a variable under an even number of complements, or a variable under an odd number of
complements. -/
inductive FlatTermNF (α : Type*) : Type _
  /-- Collapsed constant zero normal form (for any term containing `0`, `1`, `∨`, or `∧`). -/
  | zeroConst : FlatTermNF α
  /-- Variable `a` under an even number of complement operations. -/
  | varEven (a : α) : FlatTermNF α
  /-- Variable `a` under an odd number of complement operations. -/
  | varOdd (a : α) : FlatTermNF α
  deriving DecidableEq

/-- Formal complement action on `FlatTermNF α`, fixing `zeroConst` and toggling variable parity. -/
@[expose] def FlatTermNF.compl {α : Type*} : FlatTermNF α → FlatTermNF α
  | .zeroConst => .zeroConst
  | .varEven a => .varOdd a
  | .varOdd a => .varEven a

/-- Semantic evaluation of a `FlatTermNF α` in any quasi-Boolean algebra `Q` along `v : α → Q`. -/
@[expose] def FlatTermNF.eval {α Q : Type*} [QuasiBooleanAlgebra Q] (v : α → Q) :
    FlatTermNF α → Q
  | .zeroConst => ⊥
  | .varEven a => v a
  | .varOdd a => (v a)ᶜ

/-- Syntactic reduction of a `langQB`-term to its flat normal form `FlatTermNF α`. -/
@[expose] def flatTermNF {α : Type*} : langQB.Term α → FlatTermNF α
  | .var a => .varEven a
  | .func .bot _ => .zeroConst
  | .func .top _ => .zeroConst
  | .func .sup _ => .zeroConst
  | .func .inf _ => .zeroConst
  | .func .compl ts => (flatTermNF (ts 0)).compl

/-- In any flat quasi-Boolean algebra `F`, evaluating a `langQB`-term agrees with evaluating its
flat normal form `flatTermNF t`. -/
theorem realize_eq_eval_flatTermNF {α F : Type*} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    (v : α → F) (t : langQB.Term α) :
    t.realize v = (flatTermNF t).eval v := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    cases fn with
    | bot => rfl
    | top => exact (isFlat_iff F).mp hF
    | sup => exact sup_eq_bot_of_isFlat hF _ _
    | inf => exact inf_eq_bot_of_isFlat hF _ _
    | compl =>
      change ((ts 0).realize v)ᶜ = ((flatTermNF (ts 0)).compl).eval v
      rw [ih 0]
      cases flatTermNF (ts 0) with
      | zeroConst =>
        change (⊥ : F)ᶜ = ⊥
        rw [compl_bot_eq_top, (isFlat_iff F).mp hF]
      | varEven _ => rfl
      | varOdd a => exact QuasiBooleanAlgebra.compl_compl (v a)

/-- Two `FlatTermNF` normal forms that evaluate identically under every valuation into `F3` are
syntactically equal. -/
theorem FlatTermNF.eq_of_forall_eval_F3 {α : Type*} {nf₁ nf₂ : FlatTermNF α}
    (h : ∀ v : α → F3, nf₁.eval v = nf₂.eval v) : nf₁ = nf₂ := by
  cases nf₁ with
  | zeroConst =>
    cases nf₂ with
    | zeroConst => rfl
    | varEven _ | varOdd _ => cases h (fun _ ↦ F3.c)
  | varEven a =>
    cases nf₂ with
    | zeroConst | varOdd _ => cases h (fun _ ↦ F3.c)
    | varEven b =>
      classical
      by_cases hab : a = b
      · exact congrArg FlatTermNF.varEven hab
      · have hc := h (fun x ↦ if x = a then F3.c else F3.zero)
        simp only [FlatTermNF.eval, ↓reduceIte, Ne.symm hab] at hc
        cases hc
  | varOdd a =>
    cases nf₂ with
    | zeroConst | varEven _ => cases h (fun _ ↦ F3.c)
    | varOdd b =>
      classical
      by_cases hab : a = b
      · exact congrArg FlatTermNF.varOdd hab
      · have hc := h (fun x ↦ if x = a then F3.c else F3.zero)
        simp only [FlatTermNF.eval, ↓reduceIte, Ne.symm hab] at hc
        cases hc

/-- The three-element flat quasi-Boolean algebra $\mathbf{F}_3$ satisfies `p ≈ q` if and only if
`p` and `q` have the same flat normal form. -/
theorem satisfiesEquation_F3_iff_flatTermNF_eq {α : Type*} (p q : langQB.Term α) :
    Language.SatisfiesEquation F3 p q ↔ flatTermNF p = flatTermNF q := by
  rw [Language.satisfiesEquation_iff]
  refine ⟨fun h ↦ FlatTermNF.eq_of_forall_eval_F3 fun v ↦ ?_, fun h v ↦ ?_⟩
  · rw [← realize_eq_eval_flatTermNF F3.isFlat_F3 v p,
      ← realize_eq_eval_flatTermNF F3.isFlat_F3 v q, h v]
  · rw [realize_eq_eval_flatTermNF F3.isFlat_F3 v p,
      realize_eq_eval_flatTermNF F3.isFlat_F3 v q, h]

/-- Standard completeness of the variety $\mathbb{FQB}$ with respect to $\mathbf{F}_3$: for any
universe `u` and terms `p, q`, $\mathbb{FQB} \models p \approx q$ if and only if
$\mathbf{F}_3 \models p \approx q$. -/
theorem fqbModels_iff_satisfiesEquation_F3 {α : Type*} (p q : langQB.Term α) :
    FQBModels.{u} p q ↔ Language.SatisfiesEquation F3 p q := by
  refine ⟨fun h ↦ satisfiesEquation_ulift_iff.mp
    (h (ULift.{u} F3) ((isFlat_ulift_iff F3).mpr F3.isFlat_F3)), fun h F _ hF ↦ ?_⟩
  have hnf := (satisfiesEquation_F3_iff_flatTermNF_eq p q).mp h
  rw [Language.satisfiesEquation_iff]
  intro v
  rw [realize_eq_eval_flatTermNF hF v p, realize_eq_eval_flatTermNF hF v q, hnf]

/-- Syntactic characterization of $\mathbb{FQB}$-consequence via equality of flat normal forms. -/
theorem fqbModels_iff_flatTermNF_eq {α : Type*} (p q : langQB.Term α) :
    FQBModels.{u} p q ↔ flatTermNF p = flatTermNF q :=
  (fqbModels_iff_satisfiesEquation_F3 p q).trans (satisfiesEquation_F3_iff_flatTermNF_eq p q)

/-! ### 5. Standard completeness of $\mathbb{B}$ with respect to $\mathbf{2}$ -/

/-- The two-element Boolean algebra `QB2` satisfies the same `langQB`-equations as `Bool`. -/
@[grind =] theorem satisfiesEquation_QB2_iff_Bool {α : Type*} (p q : langQB.Term α) :
    Language.SatisfiesEquation QB2 p q ↔ Language.SatisfiesEquation Bool p q :=
  qb2IsoBool.toLangEquiv.satisfiesEquation_iff

private def boolToBA (B : Type*) [BooleanAlgebra B] : QBHom Bool B where
  toFun b := cond b ⊤ ⊥
  map_sup' b₁ b₂ := by cases b₁ <;> cases b₂ <;> simp
  map_inf' b₁ b₂ := by cases b₁ <;> cases b₂ <;> simp
  map_compl' b := by cases b <;> simp
  map_bot' := rfl

private theorem realize_restrictIic_eq_subst {n : ℕ} {B : Type u} [BooleanAlgebra B]
    (c : B) (tConst : langQB.Term (Fin n)) (v : Fin (n + 1) → B)
    (h0 : BooleanAlgebra.restrictIic c (v 0) =
      tConst.realize (fun i ↦ BooleanAlgebra.restrictIic c (v i.succ)))
    (t : langQB.Term (Fin (n + 1))) :
    BooleanAlgebra.restrictIic c (t.realize v) =
      (t.subst (Fin.cases tConst Language.Term.var)).realize
        (fun i ↦ BooleanAlgebra.restrictIic c (v i.succ)) := by
  let φ : B →[langQB] Set.Iic c :=
    (QBHom.ofBoundedLatticeHom (BooleanAlgebra.restrictIic c)).toLangHom
  let v' : Fin n → Set.Iic c := fun i ↦ φ (v i.succ)
  change φ (t.realize v) = (t.subst (Fin.cases tConst Language.Term.var)).realize v'
  rw [← Language.HomClass.realize_term φ, Language.Term.realize_subst]
  congr 1; funext j
  refine Fin.cases ?_ (fun _ ↦ rfl) j
  exact h0

private theorem satisfiesEquation_booleanAlgebra_of_bool_fin :
    ∀ (n : ℕ) {s₁ s₂ : langQB.Term (Fin n)},
      Language.SatisfiesEquation Bool s₁ s₂ →
      ∀ (B : Type u) [BooleanAlgebra B], Language.SatisfiesEquation B s₁ s₂
  | 0, _, _, hs, B, _ => by
    rw [Language.satisfiesEquation_iff]; intro v
    let φ : Bool →[langQB] B := (boolToBA B).toLangHom
    have hv : v = φ ∘ Fin.elim0 := funext fun i ↦ i.elim0
    rw [hv, Language.HomClass.realize_term φ, Language.HomClass.realize_term φ,
      Language.satisfiesEquation_iff.mp hs Fin.elim0]
  | n + 1, s₁, s₂, hs, B, _ => by
    rw [Language.satisfiesEquation_iff]; intro v
    let a : B := v 0
    apply (BooleanAlgebra.splitIicOrderIso a).injective
    rw [BooleanAlgebra.splitIicOrderIso_apply, BooleanAlgebra.splitIicOrderIso_apply]
    refine Prod.ext ?_ ?_
    · have h0 : BooleanAlgebra.restrictIic a (v 0) =
          (topTerm : langQB.Term (Fin n)).realize
            (fun i ↦ BooleanAlgebra.restrictIic a (v i.succ)) :=
        BooleanAlgebra.restrictIic_self a
      rw [realize_restrictIic_eq_subst a topTerm v h0 s₁,
        realize_restrictIic_eq_subst a topTerm v h0 s₂]
      exact Language.satisfiesEquation_iff.mp
        (satisfiesEquation_booleanAlgebra_of_bool_fin n
          (hs.subst (Fin.cases topTerm Language.Term.var)) (Set.Iic a)) _
    · have h0 : BooleanAlgebra.restrictIic aᶜ (v 0) =
          (botTerm : langQB.Term (Fin n)).realize
            (fun i ↦ BooleanAlgebra.restrictIic aᶜ (v i.succ)) := by
        simpa only [compl_compl, realize_botTerm] using BooleanAlgebra.restrictIic_compl_self aᶜ
      rw [realize_restrictIic_eq_subst aᶜ botTerm v h0 s₁,
        realize_restrictIic_eq_subst aᶜ botTerm v h0 s₂]
      exact Language.satisfiesEquation_iff.mp
        (satisfiesEquation_booleanAlgebra_of_bool_fin n
          (hs.subst (Fin.cases botTerm Language.Term.var)) (Set.Iic aᶜ)) _

/-- Standard completeness of the variety $\mathbb{B}$ of Boolean algebras with respect to `Bool`:
for any universe `u` and terms `p, q`, $\mathbb{B} \models p \approx q$ if and only if
$\mathrm{Bool} \models p \approx q$. -/
theorem bModels_iff_satisfiesEquation_Bool {α : Type*} (p q : langQB.Term α) :
    BModels.{u} p q ↔ Language.SatisfiesEquation Bool p q := by
  refine ⟨fun h ↦ ?_, fun h B _ ↦ ?_⟩
  · let instBA : BooleanAlgebra (ULift.{u} Bool) :=
      booleanAlgebraOfForallIsRegular fun x ↦
        ULift.down_injective (isRegular_of_booleanAlgebra x.down)
    have hqb : @instQuasiBooleanAlgebraOfBooleanAlgebra (ULift.{u} Bool) instBA =
        instQuasiBooleanAlgebraULift :=
      quasiBooleanAlgebra_ext _ _ rfl rfl rfl rfl rfl
    have hsat : Language.SatisfiesEquation (ULift.{u} Bool) p q := by
      have h' := @h (ULift.{u} Bool) instBA
      rwa [hqb] at h'
    exact satisfiesEquation_ulift_iff.mp hsat
  · let K₀ : Set (CategoryTheory.Bundled.{0} langQB.Structure) :=
      {CategoryTheory.Bundled.of (c := langQB.Structure) Bool}
    have hB : ∀ e ∈ Language.finEquationalTheory K₀,
        Language.SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
      satisfiesEquation_booleanAlgebra_of_bool_fin e.1
        (Language.mem_finEquationalTheory_iff.mp he
          (CategoryTheory.Bundled.of (c := langQB.Structure) Bool) rfl) B
    have ht : Language.equationalCongruence K₀ α p q := by
      rw [Language.equationalCongruence_rel]; rintro _ rfl; exact h
    exact Language.satisfiesEquation_of_finEquationalTheory hB ht

/-- Standard completeness of the variety $\mathbb{B}$ of Boolean algebras with respect to
$\mathbf{2}$ (`QB2`): for any universe `u` and terms `p, q`, $\mathbb{B} \models p \approx q$ if
and only if $\mathbf{2} \models p \approx q$. -/
theorem bModels_iff_satisfiesEquation_QB2 {α : Type*} (p q : langQB.Term α) :
    BModels.{u} p q ↔ Language.SatisfiesEquation QB2 p q :=
  (bModels_iff_satisfiesEquation_Bool p q).trans (satisfiesEquation_QB2_iff_Bool p q).symm

/-! ### 6. Standard completeness of $\mathbb{QB}$ with respect to $\mathbf{4}$ and
$\bar{\mathbf{4}}$ -/

/-- Every `langQB`-equation satisfied by $\mathbf{4}$ is satisfied by $\mathbf{2}$ (`QB2`). -/
theorem satisfiesEquation_QB2_of_QB4 {α : Type*} {p q : langQB.Term α}
    (h : Language.SatisfiesEquation QB4 p q) : Language.SatisfiesEquation QB2 p q := by
  let π : QBHom QB4 QB2 := quotChiQB4IsoQB2.toQBHom.comp (chiCon QB4).mkQuot
  have hπ : Function.Surjective π.toLangHom :=
    quotChiQB4IsoQB2.toEquiv.surjective.comp (chiCon QB4).mkQuot_surjective
  exact Language.SatisfiesEquation.of_surjective π.toLangHom hπ h

/-- Every `langQB`-equation satisfied by $\mathbf{4}$ is satisfied by $\mathbf{F}_3$. -/
theorem satisfiesEquation_F3_of_QB4 {α : Type*} {p q : langQB.Term α}
    (h : Language.SatisfiesEquation QB4 p q) : Language.SatisfiesEquation F3 p q := by
  let π : QBHom QB4 F3 := quotTauQB4IsoF3.toQBHom.comp (tauCon QB4).mkQuot
  have hπ : Function.Surjective π.toLangHom :=
    quotTauQB4IsoF3.toEquiv.surjective.comp (tauCon QB4).mkQuot_surjective
  exact Language.SatisfiesEquation.of_surjective π.toLangHom hπ h

/-- The four-element quasi-Boolean algebra $\mathbf{4}$ satisfies `p ≈ q` if and only if both
$\mathbf{2}$ (`QB2`) and $\mathbf{F}_3$ satisfy `p ≈ q`. -/
theorem satisfiesEquation_QB4_iff_QB2_and_F3 {α : Type*} (p q : langQB.Term α) :
    Language.SatisfiesEquation QB4 p q ↔
      Language.SatisfiesEquation QB2 p q ∧ Language.SatisfiesEquation F3 p q :=
  ⟨fun h ↦ ⟨satisfiesEquation_QB2_of_QB4 h, satisfiesEquation_F3_of_QB4 h⟩,
   fun ⟨h2, hf3⟩ ↦ qb4EmbeddingQB2ProdF3.toLangEmbedding.satisfiesEquation
     (satisfiesEquation_prod_qb h2 hf3)⟩

/-- Standard completeness of the variety $\mathbb{QB}$ with respect to $\mathbf{4}$ (`QB4`): for
any universe `u` and terms `p, q`, $\mathbb{QB} \models p \approx q$ if and only if
$\mathbf{4} \models p \approx q$. -/
theorem qbModels_iff_satisfiesEquation_QB4 {α : Type*} (p q : langQB.Term α) :
    QBModels.{u} p q ↔ Language.SatisfiesEquation QB4 p q := by
  refine ⟨fun h ↦ satisfiesEquation_ulift_iff.mp (h (ULift.{u} QB4)), fun h4 Q _ ↦ ?_⟩
  have h2 := satisfiesEquation_QB2_of_QB4 h4
  have hf3 := satisfiesEquation_F3_of_QB4 h4
  have hchiBA : @Language.SatisfiesEquation langQB (QuotChi Q)
      (@instStructureLangQB (QuotChi Q)
        (@instQuasiBooleanAlgebraOfBooleanAlgebra (QuotChi Q) (instBooleanAlgebraQuotChi Q)))
      α p q :=
    (bModels_iff_satisfiesEquation_QB2.{u} p q).mpr h2 (QuotChi Q)
  have hqbEq : @instQuasiBooleanAlgebraOfBooleanAlgebra (QuotChi Q) (instBooleanAlgebraQuotChi Q) =
      QBCon.Quotient.instQuasiBooleanAlgebra (chiCon Q) :=
    quasiBooleanAlgebra_ext _ _ rfl rfl rfl rfl rfl
  have hchi : Language.SatisfiesEquation (QuotChi Q) p q := by rwa [hqbEq] at hchiBA
  have htau : Language.SatisfiesEquation (QuotTau Q) p q :=
    (fqbModels_iff_satisfiesEquation_F3.{u} p q).mpr hf3 (QuotTau Q) (isFlat_quotTau Q)
  exact (subdirectEmbedding Q).toLangEmbedding.satisfiesEquation
    (satisfiesEquation_prod_qb hchi htau)

/-- An identity holds in $\mathbb{QB}$ if and only if it holds in both $\mathbb{B}$ and
$\mathbb{FQB}$. -/
theorem qbModels_iff_bModels_and_fqbModels {α : Type*} (p q : langQB.Term α) :
    QBModels.{u} p q ↔ BModels.{u} p q ∧ FQBModels.{u} p q := by
  rw [qbModels_iff_satisfiesEquation_QB4, satisfiesEquation_QB4_iff_QB2_and_F3,
    bModels_iff_satisfiesEquation_QB2, fqbModels_iff_satisfiesEquation_F3]

/-- The four-element quasi-Boolean algebras $\mathbf{4}$ and $\bar{\mathbf{4}}$ satisfy the exact
same `langQB`-equations. -/
@[grind =] theorem satisfiesEquation_QB4_iff_QB4Bar {α : Type*} (p q : langQB.Term α) :
    Language.SatisfiesEquation QB4 p q ↔ Language.SatisfiesEquation QB4Bar p q :=
  qb4IsoQB4Bar.toLangEquiv.satisfiesEquation_iff

/-- Standard completeness of the variety $\mathbb{QB}$ with respect to $\bar{\mathbf{4}}$
(`QB4Bar`): for any universe `u` and terms `p, q`, $\mathbb{QB} \models p \approx q$ if and only
if $\bar{\mathbf{4}} \models p \approx q$. -/
theorem qbModels_iff_satisfiesEquation_QB4Bar {α : Type*} (p q : langQB.Term α) :
    QBModels.{u} p q ↔ Language.SatisfiesEquation QB4Bar p q :=
  (qbModels_iff_satisfiesEquation_QB4 p q).trans (satisfiesEquation_QB4_iff_QB4Bar p q)

/-! ### 7. Finitary equational axiomatizations and Birkhoff `HSP` variety generation -/

/-- Enumeration of the seventeen finitary equational axioms defining quasi-Boolean algebras over
`langQB`. -/
inductive QBEquationalAxiom : Type
  /-- Commutativity of join `x₀ ∨ x₁ ≈ x₁ ∨ x₀`. -/ | supComm
  /-- Commutativity of meet `x₀ ∧ x₁ ≈ x₁ ∧ x₀`. -/ | infComm
  /-- Associativity of join `x₀ ∨ (x₁ ∨ x₂) ≈ (x₀ ∨ x₁) ∨ x₂`. -/ | supAssoc
  /-- Associativity of meet `x₀ ∧ (x₁ ∧ x₂) ≈ (x₀ ∧ x₁) ∧ x₂`. -/ | infAssoc
  /-- Join-meet absorption up to self-join `x₀ ∨ (x₀ ∧ x₁) ≈ x₀ ∨ x₀`. -/ | supInfSelf
  /-- Meet-join absorption up to self-meet `x₀ ∧ (x₀ ∨ x₁) ≈ x₀ ∧ x₀`. -/ | infSupSelf
  /-- Right absorption of duplicated join `x₀ ∨ (x₁ ∨ x₁) ≈ x₀ ∨ x₁`. -/ | supSupIdemRight
  /-- Right absorption of duplicated meet `x₀ ∧ (x₁ ∧ x₁) ≈ x₀ ∧ x₁`. -/ | infInfIdemRight
  /-- Equality of self-join and self-meet `x₀ ∨ x₀ ≈ x₀ ∧ x₀`. -/ | supSelfEqInfSelf
  /-- Left distributivity of join over meet `x₀ ∨ (x₁ ∧ x₂) ≈ (x₀ ∨ x₁) ∧ (x₀ ∨ x₂)`. -/
  | supInfLeft
  /-- Left distributivity of meet over join `x₀ ∧ (x₁ ∨ x₂) ≈ (x₀ ∧ x₁) ∨ (x₀ ∧ x₂)`. -/
  | infSupLeft
  /-- Join with `1` yields `1`: `x₀ ∨ 1 ≈ 1`. -/ | supTop
  /-- Meet with `0` yields `0`: `x₀ ∧ 0 ≈ 0`. -/ | infBot
  /-- Join with complement yields `1`: `x₀ ∨ x₀* ≈ 1`. -/ | supCompl
  /-- Meet with complement yields `0`: `x₀ ∧ x₀* ≈ 0`. -/ | infCompl
  /-- Complement of self-meet `(x₀ ∧ x₀)* ≈ x₀* ∨ x₀*`. -/ | complInfSelf
  /-- Double complement involution `x₀** ≈ x₀`. -/ | complCompl
  deriving DecidableEq

/-- The finitary `langQB`-equation associated to each `QBEquationalAxiom`. -/
@[expose] def QBEquationalAxiom.toFinEquation : QBEquationalAxiom → langQB.FinEquation
  | .supComm => ⟨2, supTerm (.var 0) (.var 1), supTerm (.var 1) (.var 0)⟩
  | .infComm => ⟨2, infTerm (.var 0) (.var 1), infTerm (.var 1) (.var 0)⟩
  | .supAssoc =>
    ⟨3, supTerm (.var 0) (supTerm (.var 1) (.var 2)), supTerm (supTerm (.var 0) (.var 1)) (.var 2)⟩
  | .infAssoc =>
    ⟨3, infTerm (.var 0) (infTerm (.var 1) (.var 2)), infTerm (infTerm (.var 0) (.var 1)) (.var 2)⟩
  | .supInfSelf => ⟨2, supTerm (.var 0) (infTerm (.var 0) (.var 1)), supTerm (.var 0) (.var 0)⟩
  | .infSupSelf => ⟨2, infTerm (.var 0) (supTerm (.var 0) (.var 1)), infTerm (.var 0) (.var 0)⟩
  | .supSupIdemRight => ⟨2, supTerm (.var 0) (supTerm (.var 1) (.var 1)), supTerm (.var 0) (.var 1)⟩
  | .infInfIdemRight => ⟨2, infTerm (.var 0) (infTerm (.var 1) (.var 1)), infTerm (.var 0) (.var 1)⟩
  | .supSelfEqInfSelf => ⟨1, supTerm (.var 0) (.var 0), infTerm (.var 0) (.var 0)⟩
  | .supInfLeft =>
    ⟨3, supTerm (.var 0) (infTerm (.var 1) (.var 2)),
      infTerm (supTerm (.var 0) (.var 1)) (supTerm (.var 0) (.var 2))⟩
  | .infSupLeft =>
    ⟨3, infTerm (.var 0) (supTerm (.var 1) (.var 2)),
      supTerm (infTerm (.var 0) (.var 1)) (infTerm (.var 0) (.var 2))⟩
  | .supTop => ⟨1, supTerm (.var 0) topTerm, topTerm⟩
  | .infBot => ⟨1, infTerm (.var 0) botTerm, botTerm⟩
  | .supCompl => ⟨1, supTerm (.var 0) (complTerm (.var 0)), topTerm⟩
  | .infCompl => ⟨1, infTerm (.var 0) (complTerm (.var 0)), botTerm⟩
  | .complInfSelf =>
    ⟨1, complTerm (infTerm (.var 0) (.var 0)), supTerm (complTerm (.var 0)) (complTerm (.var 0))⟩
  | .complCompl => ⟨1, complTerm (complTerm (.var 0)), .var 0⟩

/-- Explicit finitary equation set cutting out quasi-Boolean algebras in `langQB`. -/
@[expose] def qbFinEquations : Set langQB.FinEquation := Set.range QBEquationalAxiom.toFinEquation
/-- Definitional unfolding of `qbFinEquations`. -/
theorem qbFinEquations_def : qbFinEquations = Set.range QBEquationalAxiom.toFinEquation := rfl

/-- Nullary finitary flatness equation `1 ≈ 0` over `langQB`. -/
@[expose] def flatFinEquation : langQB.FinEquation := ⟨0, topTerm, botTerm⟩
/-- Definitional unfolding of `flatFinEquation`. -/
theorem flatFinEquation_def : flatFinEquation = ⟨0, topTerm, botTerm⟩ := rfl

/-- Explicit finitary equation set cutting out flat quasi-Boolean algebras in `langQB`. -/
@[expose] def fqbFinEquations : Set langQB.FinEquation := insert flatFinEquation qbFinEquations
/-- Definitional unfolding of `fqbFinEquations`. -/
theorem fqbFinEquations_def : fqbFinEquations = insert flatFinEquation qbFinEquations := rfl

/-- Enumeration of the twelve finitary equational axioms defining Boolean algebras over `langQB`.
-/
inductive BoolEquationalAxiom : Type
  /-- Commutativity of join `x₀ ∨ x₁ ≈ x₁ ∨ x₀`. -/ | supComm
  /-- Commutativity of meet `x₀ ∧ x₁ ≈ x₁ ∧ x₀`. -/ | infComm
  /-- Associativity of join `x₀ ∨ (x₁ ∨ x₂) ≈ (x₀ ∨ x₁) ∨ x₂`. -/ | supAssoc
  /-- Associativity of meet `x₀ ∧ (x₁ ∧ x₂) ≈ (x₀ ∧ x₁) ∧ x₂`. -/ | infAssoc
  /-- Lattice join-meet absorption `x₀ ∨ (x₀ ∧ x₁) ≈ x₀`. -/ | supInfAbsorb
  /-- Lattice meet-join absorption `x₀ ∧ (x₀ ∨ x₁) ≈ x₀`. -/ | infSupAbsorb
  /-- Left distributivity of join over meet `x₀ ∨ (x₁ ∧ x₂) ≈ (x₀ ∨ x₁) ∧ (x₀ ∨ x₂)`. -/
  | supInfLeft
  /-- Left distributivity of meet over join `x₀ ∧ (x₁ ∨ x₂) ≈ (x₀ ∧ x₁) ∨ (x₀ ∧ x₂)`. -/
  | infSupLeft
  /-- Join with `1` yields `1`: `x₀ ∨ 1 ≈ 1`. -/ | supTop
  /-- Meet with `0` yields `0`: `x₀ ∧ 0 ≈ 0`. -/ | infBot
  /-- Join with complement yields `1`: `x₀ ∨ x₀* ≈ 1`. -/ | supCompl
  /-- Meet with complement yields `0`: `x₀ ∧ x₀* ≈ 0`. -/ | infCompl
  deriving DecidableEq

/-- The finitary `langQB`-equation associated to each `BoolEquationalAxiom`. -/
@[expose] def BoolEquationalAxiom.toFinEquation : BoolEquationalAxiom → langQB.FinEquation
  | .supComm => ⟨2, supTerm (.var 0) (.var 1), supTerm (.var 1) (.var 0)⟩
  | .infComm => ⟨2, infTerm (.var 0) (.var 1), infTerm (.var 1) (.var 0)⟩
  | .supAssoc =>
    ⟨3, supTerm (.var 0) (supTerm (.var 1) (.var 2)), supTerm (supTerm (.var 0) (.var 1)) (.var 2)⟩
  | .infAssoc =>
    ⟨3, infTerm (.var 0) (infTerm (.var 1) (.var 2)), infTerm (infTerm (.var 0) (.var 1)) (.var 2)⟩
  | .supInfAbsorb => ⟨2, supTerm (.var 0) (infTerm (.var 0) (.var 1)), .var 0⟩
  | .infSupAbsorb => ⟨2, infTerm (.var 0) (supTerm (.var 0) (.var 1)), .var 0⟩
  | .supInfLeft =>
    ⟨3, supTerm (.var 0) (infTerm (.var 1) (.var 2)),
      infTerm (supTerm (.var 0) (.var 1)) (supTerm (.var 0) (.var 2))⟩
  | .infSupLeft =>
    ⟨3, infTerm (.var 0) (supTerm (.var 1) (.var 2)),
      supTerm (infTerm (.var 0) (.var 1)) (infTerm (.var 0) (.var 2))⟩
  | .supTop => ⟨1, supTerm (.var 0) topTerm, topTerm⟩
  | .infBot => ⟨1, infTerm (.var 0) botTerm, botTerm⟩
  | .supCompl => ⟨1, supTerm (.var 0) (complTerm (.var 0)), topTerm⟩
  | .infCompl => ⟨1, infTerm (.var 0) (complTerm (.var 0)), botTerm⟩

/-- Explicit finitary equation set cutting out Boolean algebras in `langQB`. -/
@[expose] def boolFinEquations : Set langQB.FinEquation :=
  Set.range BoolEquationalAxiom.toFinEquation
/-- Definitional unfolding of `boolFinEquations`. -/
theorem boolFinEquations_def : boolFinEquations = Set.range BoolEquationalAxiom.toFinEquation := rfl

/-- Bundled equational variety $\mathbb{QB}$ of quasi-Boolean algebras in universe `w`. -/
@[expose] def varietyQB : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
  Language.modelsFinEquations qbFinEquations
/-- Definitional unfolding of `varietyQB`. -/
theorem varietyQB_def : varietyQB.{w} = Language.modelsFinEquations qbFinEquations := rfl

/-- Bundled equational subvariety $\mathbb{FQB}$ of flat quasi-Boolean algebras in universe `w`. -/
@[expose] def varietyFQB : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
  Language.modelsFinEquations fqbFinEquations
/-- Definitional unfolding of `varietyFQB`. -/
theorem varietyFQB_def : varietyFQB.{w} = Language.modelsFinEquations fqbFinEquations := rfl

/-- Bundled equational subvariety $\mathbb{B}$ of Boolean algebras in universe `w`. -/
@[expose] def varietyB : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
  Language.modelsFinEquations boolFinEquations
/-- Definitional unfolding of `varietyB`. -/
theorem varietyB_def : varietyB.{w} = Language.modelsFinEquations boolFinEquations := rfl

/-- The class `varietyQB` is an equational variety. -/
theorem isEquationalVariety_varietyQB : Language.IsEquationalVariety varietyQB.{w} :=
  Language.isEquationalVariety_modelsFinEquations qbFinEquations

/-- The class `varietyFQB` is an equational variety. -/
theorem isEquationalVariety_varietyFQB : Language.IsEquationalVariety varietyFQB.{w} :=
  Language.isEquationalVariety_modelsFinEquations fqbFinEquations

/-- The class `varietyB` is an equational variety. -/
theorem isEquationalVariety_varietyB : Language.IsEquationalVariety varietyB.{w} :=
  Language.isEquationalVariety_modelsFinEquations boolFinEquations

section VarietyMembership

@[instance_reducible]
private def maxOfLangQB (A : Type w) [langQB.Structure A] : Max A :=
  ⟨fun x y ↦ Language.Structure.funMap (L := langQB) QBFunc.sup ![x, y]⟩

@[instance_reducible]
private def minOfLangQB (A : Type w) [langQB.Structure A] : Min A :=
  ⟨fun x y ↦ Language.Structure.funMap (L := langQB) QBFunc.inf ![x, y]⟩

@[instance_reducible]
private def complOfLangQB (A : Type w) [langQB.Structure A] : Compl A :=
  ⟨fun x ↦ Language.Structure.funMap (L := langQB) QBFunc.compl ![x]⟩

@[instance_reducible]
private def botOfLangQB (A : Type w) [langQB.Structure A] : Bot A :=
  ⟨Language.Structure.funMap (L := langQB) QBFunc.bot Fin.elim0⟩

@[instance_reducible]
private def topOfLangQB (A : Type w) [langQB.Structure A] : Top A :=
  ⟨Language.Structure.funMap (L := langQB) QBFunc.top Fin.elim0⟩

private theorem structureLangQB_eq_of_ops {A : Type w} (str : langQB.Structure A)
    (inst : QuasiBooleanAlgebra A)
    (hmax : inst.toMax = @maxOfLangQB A str) (hmin : inst.toMin = @minOfLangQB A str)
    (hcompl : inst.toCompl = @complOfLangQB A str) (hbot : inst.toBot = @botOfLangQB A str)
    (htop : inst.toTop = @topOfLangQB A str) : @instStructureLangQB A inst = str := by
  apply Language.Structure.ext
  · funext _ f ts
    cases f with
    | bot =>
      change @Bot.bot A inst.toBot = @Language.Structure.funMap langQB A str 0 QBFunc.bot ts
      rw [hbot]; exact congrArg _ (Subsingleton.elim Fin.elim0 ts)
    | top =>
      change @Top.top A inst.toTop = @Language.Structure.funMap langQB A str 0 QBFunc.top ts
      rw [htop]; exact congrArg _ (Subsingleton.elim Fin.elim0 ts)
    | compl =>
      change @Compl.compl A inst.toCompl (ts 0) =
        @Language.Structure.funMap langQB A str 1 QBFunc.compl ts
      rw [hcompl]; exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
    | sup =>
      change @Max.max A inst.toMax (ts 0) (ts 1) =
        @Language.Structure.funMap langQB A str 2 QBFunc.sup ts
      rw [hmax]; exact congrArg _ (funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
    | inf =>
      change @Min.min A inst.toMin (ts 0) (ts 1) =
        @Language.Structure.funMap langQB A str 2 QBFunc.inf ts
      rw [hmin]; exact congrArg _ (funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  · funext _ r; exact PEmpty.elim r

private theorem satisfies_qbEquationalAxiom (Q : Type w) [QuasiBooleanAlgebra Q] :
    ∀ ax : QBEquationalAxiom,
      Language.SatisfiesEquation Q ax.toFinEquation.2.1 ax.toFinEquation.2.2
  | .supComm => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.sup_comm _ _
  | .infComm => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.inf_comm _ _
  | .supAssoc => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.sup_assoc _ _ _
  | .infAssoc => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.inf_assoc _ _ _
  | .supInfSelf => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.sup_inf_self _ _
  | .infSupSelf => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.inf_sup_self _ _
  | .supSupIdemRight =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.sup_sup_idem_right _ _
  | .infInfIdemRight =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.inf_inf_idem_right _ _
  | .supSelfEqInfSelf =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiLattice.sup_self_eq_inf_self _
  | .supInfLeft =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ DistribQuasiLattice.sup_inf_left _ _ _
  | .infSupLeft =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ DistribQuasiLattice.inf_sup_left _ _ _
  | .supTop => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.sup_top _
  | .infBot => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.inf_bot _
  | .supCompl => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.sup_compl _
  | .infCompl => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.inf_compl _
  | .complInfSelf =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.compl_inf_self _
  | .complCompl => Language.satisfiesEquation_iff.mpr fun _ ↦ QuasiBooleanAlgebra.compl_compl _

private theorem satisfies_boolEquationalAxiom (B : Type w) [BooleanAlgebra B] :
    ∀ ax : BoolEquationalAxiom,
      Language.SatisfiesEquation B ax.toFinEquation.2.1 ax.toFinEquation.2.2
  | .supComm =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_comm _ _
  | .infComm =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_comm _ _
  | .supAssoc =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_assoc _ _ _
  | .infAssoc =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_assoc _ _ _
  | .supInfAbsorb =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_inf_absorb _ _
  | .infSupAbsorb =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_sup_absorb _ _
  | .supInfLeft =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_inf_left _ _ _
  | .infSupLeft =>
    Language.satisfiesEquation_iff.mpr fun _ ↦
      (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_sup_left _ _ _
  | .supTop =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_top _
  | .infBot =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_bot _
  | .supCompl =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ (BooleanAlgebra.isBooleanAlgebraAxioms B).sup_compl _
  | .infCompl =>
    Language.satisfiesEquation_iff.mpr fun _ ↦ (BooleanAlgebra.isBooleanAlgebraAxioms B).inf_compl _

section StructureLocalOps
attribute [local instance] maxOfLangQB minOfLangQB complOfLangQB botOfLangQB topOfLangQB

private theorem eval_sup {A α : Type*} [langQB.Structure A] (t₁ t₂ : langQB.Term α) (v : α → A) :
    (supTerm t₁ t₂).realize v = t₁.realize v ⊔ t₂.realize v :=
  congrArg (Language.Structure.funMap (L := langQB) QBFunc.sup)
    (funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl)

private theorem eval_inf {A α : Type*} [langQB.Structure A] (t₁ t₂ : langQB.Term α) (v : α → A) :
    (infTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v :=
  congrArg (Language.Structure.funMap (L := langQB) QBFunc.inf)
    (funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl)

private theorem eval_compl {A α : Type*} [langQB.Structure A] (t : langQB.Term α) (v : α → A) :
    (complTerm t).realize v = (t.realize v)ᶜ :=
  congrArg (Language.Structure.funMap (L := langQB) QBFunc.compl) (funext fun | ⟨0, _⟩ => rfl)

private theorem eval_bot {A α : Type*} [langQB.Structure A] (v : α → A) :
    (botTerm : langQB.Term α).realize v = ⊥ :=
  congrArg (Language.Structure.funMap (L := langQB) QBFunc.bot) (Subsingleton.elim _ Fin.elim0)

private theorem eval_top {A α : Type*} [langQB.Structure A] (v : α → A) :
    (topTerm : langQB.Term α).realize v = ⊤ :=
  congrArg (Language.Structure.funMap (L := langQB) QBFunc.top) (Subsingleton.elim _ Fin.elim0)

@[instance_reducible]
private def quasiBooleanAlgebraOfSatisfiesAxioms (A : Type w) [langQB.Structure A]
    (h : ∀ ax : QBEquationalAxiom,
      Language.SatisfiesEquation A ax.toFinEquation.2.1 ax.toFinEquation.2.2) :
    QuasiBooleanAlgebra A :=
  let h' (ax) := Language.satisfiesEquation_iff.mp (h ax)
  { sup_comm := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup] using h' .supComm ![x, y]
    inf_comm := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_inf] using h' .infComm ![x, y]
    sup_assoc := fun x y z ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup] using h' .supAssoc ![x, y, z]
    inf_assoc := fun x y z ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_inf] using h' .infAssoc ![x, y, z]
    sup_inf_self := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf] using h' .supInfSelf ![x, y]
    inf_sup_self := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf] using h' .infSupSelf ![x, y]
    sup_sup_idem_right := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup] using h' .supSupIdemRight ![x, y]
    inf_inf_idem_right := fun x y ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_inf] using h' .infInfIdemRight ![x, y]
    sup_self_eq_inf_self := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf] using
        h' .supSelfEqInfSelf ![x]
    sup_inf_left := fun x y z ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf] using h' .supInfLeft ![x, y, z]
    inf_sup_left := fun x y z ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf] using h' .infSupLeft ![x, y, z]
    sup_top := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_top] using h' .supTop ![x]
    inf_bot := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_inf, eval_bot] using h' .infBot ![x]
    sup_compl := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_compl, eval_top] using
        h' .supCompl ![x]
    inf_compl := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_inf, eval_compl, eval_bot] using
        h' .infCompl ![x]
    compl_inf_self := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_sup, eval_inf, eval_compl] using
        h' .complInfSelf ![x]
    compl_compl := fun x ↦ by
      simpa [QBEquationalAxiom.toFinEquation, eval_compl] using h' .complCompl ![x] }

@[instance_reducible]
private def booleanAlgebraOfSatisfiesAxioms (A : Type w) [langQB.Structure A]
    (h : ∀ ax : BoolEquationalAxiom,
      Language.SatisfiesEquation A ax.toFinEquation.2.1 ax.toFinEquation.2.2) :
    BooleanAlgebra A :=
  let h' (ax) := Language.satisfiesEquation_iff.mp (h ax)
  booleanAlgebraOfAxioms
    { sup_comm := fun x y ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup] using h' .supComm ![x, y]
      inf_comm := fun x y ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_inf] using h' .infComm ![x, y]
      sup_assoc := fun x y z ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup] using h' .supAssoc ![x, y, z]
      inf_assoc := fun x y z ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_inf] using h' .infAssoc ![x, y, z]
      sup_inf_absorb := fun x y ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_inf] using
          h' .supInfAbsorb ![x, y]
      inf_sup_absorb := fun x y ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_inf] using
          h' .infSupAbsorb ![x, y]
      sup_inf_left := fun x y z ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_inf] using
          h' .supInfLeft ![x, y, z]
      inf_sup_left := fun x y z ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_inf] using
          h' .infSupLeft ![x, y, z]
      sup_top := fun x ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_top] using h' .supTop ![x]
      inf_bot := fun x ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_inf, eval_bot] using h' .infBot ![x]
      sup_compl := fun x ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_sup, eval_compl, eval_top] using
          h' .supCompl ![x]
      inf_compl := fun x ↦ by
        simpa [BoolEquationalAxiom.toFinEquation, eval_inf, eval_compl, eval_bot] using
          h' .infCompl ![x] }

end StructureLocalOps

/-- A bundled `langQB`-structure `A` belongs to `varietyQB` if and only if `A` carries a
`QuasiBooleanAlgebra` structure whose induced `langQB.Structure` equals `A.str`. -/
theorem mem_varietyQB_iff {A : CategoryTheory.Bundled.{w} langQB.Structure} :
    A ∈ varietyQB.{w} ↔
      ∃ inst : QuasiBooleanAlgebra A, @instStructureLangQB A inst = A.str := by
  rcases A with ⟨Q, str⟩
  change CategoryTheory.Bundled.mk Q str ∈ varietyQB.{w} ↔
    ∃ inst : QuasiBooleanAlgebra Q, @instStructureLangQB Q inst = str
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · rw [varietyQB_def, Language.mem_modelsFinEquations_iff, qbFinEquations_def] at hA
    let inst : QuasiBooleanAlgebra Q :=
      @quasiBooleanAlgebraOfSatisfiesAxioms Q str fun ax ↦ hA ax.toFinEquation ⟨ax, rfl⟩
    exact ⟨inst, structureLangQB_eq_of_ops str inst rfl rfl rfl rfl rfl⟩
  · subst hstr
    rw [varietyQB_def, Language.mem_modelsFinEquations_iff, qbFinEquations_def]
    rintro _ ⟨ax, rfl⟩
    exact @satisfies_qbEquationalAxiom Q inst ax

/-- A bundled `langQB`-structure `A` belongs to `varietyFQB` if and only if `A` carries a flat
`QuasiBooleanAlgebra` structure whose induced `langQB.Structure` equals `A.str`. -/
theorem mem_varietyFQB_iff {A : CategoryTheory.Bundled.{w} langQB.Structure} :
    A ∈ varietyFQB.{w} ↔
      ∃ inst : QuasiBooleanAlgebra A, @IsFlat A inst ∧ @instStructureLangQB A inst = A.str := by
  rcases A with ⟨F, str⟩
  change CategoryTheory.Bundled.mk F str ∈ varietyFQB.{w} ↔
    ∃ inst : QuasiBooleanAlgebra F, @IsFlat F inst ∧ @instStructureLangQB F inst = str
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hflat, hstr⟩ ↦ ?_⟩
  · rw [varietyFQB_def, Language.mem_modelsFinEquations_iff, fqbFinEquations_def] at hA
    have hqb : CategoryTheory.Bundled.mk F str ∈ varietyQB.{w} := by
      rw [varietyQB_def, Language.mem_modelsFinEquations_iff]
      exact fun e he ↦ hA e (Set.mem_insert_of_mem _ he)
    obtain ⟨inst, hstr⟩ : ∃ inst : QuasiBooleanAlgebra F, @instStructureLangQB F inst = str :=
      mem_varietyQB_iff.mp hqb
    subst hstr
    have hflatEq := hA flatFinEquation (Set.mem_insert _ _)
    rw [flatFinEquation_def, Language.satisfiesEquation_iff] at hflatEq
    have htopbot : @Top.top F inst.toTop = @Bot.bot F inst.toBot := hflatEq Fin.elim0
    exact ⟨inst, (@isFlat_iff F inst).mpr htopbot, rfl⟩
  · subst hstr
    rw [varietyFQB_def, Language.mem_modelsFinEquations_iff, fqbFinEquations_def]
    rintro e (rfl | ⟨ax, rfl⟩)
    · rw [flatFinEquation_def, Language.satisfiesEquation_iff]
      exact fun _ ↦ (@isFlat_iff F inst).mp hflat
    · exact @satisfies_qbEquationalAxiom F inst ax

/-- A bundled `langQB`-structure `A` belongs to `varietyB` if and only if `A` carries a
`BooleanAlgebra` structure whose induced `langQB.Structure` equals `A.str`. -/
theorem mem_varietyB_iff {A : CategoryTheory.Bundled.{w} langQB.Structure} :
    A ∈ varietyB.{w} ↔
      ∃ inst : BooleanAlgebra A,
        @instStructureLangQB A (@instQuasiBooleanAlgebraOfBooleanAlgebra A inst) = A.str := by
  rcases A with ⟨B, str⟩
  change CategoryTheory.Bundled.mk B str ∈ varietyB.{w} ↔
    ∃ inst : BooleanAlgebra B,
      @instStructureLangQB B (@instQuasiBooleanAlgebraOfBooleanAlgebra B inst) = str
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · rw [varietyB_def, Language.mem_modelsFinEquations_iff, boolFinEquations_def] at hA
    let inst : BooleanAlgebra B :=
      @booleanAlgebraOfSatisfiesAxioms B str fun ax ↦ hA ax.toFinEquation ⟨ax, rfl⟩
    exact ⟨inst, structureLangQB_eq_of_ops str
      (@instQuasiBooleanAlgebraOfBooleanAlgebra B inst) rfl rfl rfl rfl rfl⟩
  · subst hstr
    rw [varietyB_def, Language.mem_modelsFinEquations_iff, boolFinEquations_def]
    rintro _ ⟨ax, rfl⟩
    exact @satisfies_boolEquationalAxiom B inst ax

/-- Every flat quasi-Boolean algebra in `varietyFQB` belongs to `varietyQB`. -/
theorem varietyFQB_subset_varietyQB : varietyFQB.{w} ⊆ varietyQB.{w} :=
  Language.modelsFinEquations_anti (Set.subset_insert _ _)

/-- Every Boolean algebra in `varietyB` belongs to `varietyQB`. -/
theorem varietyB_subset_varietyQB : varietyB.{w} ⊆ varietyQB.{w} := fun _ hA ↦
  let ⟨inst, hstr⟩ := mem_varietyB_iff.mp hA
  mem_varietyQB_iff.mpr ⟨@instQuasiBooleanAlgebraOfBooleanAlgebra _ inst, hstr⟩

end VarietyMembership

section BirkhoffGeneration

/-- For any quasi-Boolean algebra `Q : Type`, `ULift.{w} Q` belongs to `varietyQB.{w}`. -/
theorem ulift_mem_varietyQB (Q : Type) [QuasiBooleanAlgebra Q] :
    CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} Q) ∈ varietyQB.{w} :=
  mem_varietyQB_iff.mpr ⟨instQuasiBooleanAlgebraULift, rfl⟩

/-- For any flat quasi-Boolean algebra `F : Type`, `ULift.{w} F` belongs to `varietyFQB.{w}`. -/
theorem ulift_mem_varietyFQB (F : Type) [QuasiBooleanAlgebra F] (hF : IsFlat F) :
    CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F) ∈ varietyFQB.{w} :=
  mem_varietyFQB_iff.mpr ⟨instQuasiBooleanAlgebraULift, (isFlat_ulift_iff F).mpr hF, rfl⟩

/-- For any Boolean algebra `B : Type`, `ULift.{w} B` belongs to `varietyB.{w}`. -/
theorem ulift_mem_varietyB (B : Type) [BooleanAlgebra B] :
    CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} B) ∈ varietyB.{w} := by
  let instBA : BooleanAlgebra (ULift.{w} B) :=
    booleanAlgebraOfForallIsRegular fun x ↦
      ULift.down_injective (isRegular_of_booleanAlgebra x.down)
  have hqb : @instQuasiBooleanAlgebraOfBooleanAlgebra (ULift.{w} B) instBA =
      instQuasiBooleanAlgebraULift :=
    quasiBooleanAlgebra_ext _ _ rfl rfl rfl rfl rfl
  exact mem_varietyB_iff.mpr ⟨instBA, congrArg (@instStructureLangQB _) hqb⟩

/-- In any universe `w`, the flat quasi-Boolean algebra `ULift.{w} F3` generates the variety
$\mathbb{FQB}$ under `H`, `S`, and `P`. -/
theorem classHSP_ulift_F3_eq_varietyFQB :
    Language.classHSP
      {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F3)} = varietyFQB.{w} := by
  let K : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
    {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F3)}
  rw [← Language.modelsFinEquations_finEquationalTheory_eq_classHSP K]
  refine Set.Subset.antisymm ?_ ?_
  · have hK : K ⊆ varietyFQB.{w} := by
      rintro _ rfl; exact ulift_mem_varietyFQB F3 F3.isFlat_F3
    rw [varietyFQB_def] at hK ⊢
    exact Language.modelsFinEquations_anti
      (Language.subset_modelsFinEquations_iff_subset_finEquationalTheory.mp hK)
  · rintro ⟨F, str⟩ hA
    obtain ⟨inst, hflat, rfl⟩ :
        ∃ inst : QuasiBooleanAlgebra F, @IsFlat F inst ∧ @instStructureLangQB F inst = str :=
      mem_varietyFQB_iff.mp hA
    rw [Language.mem_modelsFinEquations_iff]
    intro e he
    have hf3 : Language.SatisfiesEquation F3 e.2.1 e.2.2 :=
      satisfiesEquation_ulift_iff.mp
        (Language.mem_finEquationalTheory_iff.mp he
          (CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F3)) rfl)
    let _ : QuasiBooleanAlgebra F := inst
    exact (fqbModels_iff_satisfiesEquation_F3.{w} e.2.1 e.2.2).mpr hf3 F hflat

private theorem classHSP_singleton_eq_of_iff (A B : Type w)
    [langQB.Structure A] [langQB.Structure B]
    (h : ∀ (n : ℕ) (t₁ t₂ : langQB.Term (Fin n)),
      Language.SatisfiesEquation A t₁ t₂ ↔ Language.SatisfiesEquation B t₁ t₂) :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) A} =
      Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) B} := by
  let KA : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
    {CategoryTheory.Bundled.of (c := langQB.Structure) A}
  let KB : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
    {CategoryTheory.Bundled.of (c := langQB.Structure) B}
  have hth : Language.finEquationalTheory KA = Language.finEquationalTheory KB := by
    ext e
    simp only [KA, KB, Language.mem_finEquationalTheory_iff, Set.mem_singleton_iff, forall_eq]
    exact h e.1 e.2.1 e.2.2
  rw [← Language.modelsFinEquations_finEquationalTheory_eq_classHSP KA, hth,
    Language.modelsFinEquations_finEquationalTheory_eq_classHSP KB]

/-- In universe `0`, $\mathbf{F}_3$ generates the variety $\mathbb{FQB}$ under `H`, `S`, and `P`.
-/
theorem classHSP_F3_eq_varietyFQB :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) F3} = varietyFQB.{0} :=
  (classHSP_singleton_eq_of_iff F3 (ULift.{0} F3)
    fun _ _ _ ↦ (satisfiesEquation_ulift_iff (Q := F3)).symm).trans classHSP_ulift_F3_eq_varietyFQB

/-- In any universe `w`, the two-element Boolean algebra `ULift.{w} QB2` generates the variety
$\mathbb{B}$ under `H`, `S`, and `P`. -/
theorem classHSP_ulift_QB2_eq_varietyB :
    Language.classHSP
      {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB2)} = varietyB.{w} := by
  let K : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
    {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB2)}
  rw [← Language.modelsFinEquations_finEquationalTheory_eq_classHSP K]
  refine Set.Subset.antisymm ?_ ?_
  · have hK : K ⊆ varietyB.{w} := by
      rintro _ rfl; exact ulift_mem_varietyB QB2
    rw [varietyB_def] at hK ⊢
    exact Language.modelsFinEquations_anti
      (Language.subset_modelsFinEquations_iff_subset_finEquationalTheory.mp hK)
  · rintro ⟨B, str⟩ hA
    obtain ⟨inst, rfl⟩ : ∃ inst : BooleanAlgebra B,
        @instStructureLangQB B (@instQuasiBooleanAlgebraOfBooleanAlgebra B inst) = str :=
      mem_varietyB_iff.mp hA
    rw [Language.mem_modelsFinEquations_iff]
    intro e he
    have h2 : Language.SatisfiesEquation QB2 e.2.1 e.2.2 :=
      satisfiesEquation_ulift_iff.mp
        (Language.mem_finEquationalTheory_iff.mp he
          (CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB2)) rfl)
    let _ : BooleanAlgebra B := inst
    exact (bModels_iff_satisfiesEquation_QB2.{w} e.2.1 e.2.2).mpr h2 B

/-- In universe `0`, $\mathbf{2}$ (`QB2`) generates the variety $\mathbb{B}$ under `H`, `S`, and
`P`. -/
theorem classHSP_QB2_eq_varietyB :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) QB2} = varietyB.{0} :=
  (classHSP_singleton_eq_of_iff QB2 (ULift.{0} QB2)
    fun _ _ _ ↦ (satisfiesEquation_ulift_iff (Q := QB2)).symm).trans classHSP_ulift_QB2_eq_varietyB

/-- In universe `0`, `Bool` generates the variety $\mathbb{B}$ under `H`, `S`, and `P`. -/
theorem classHSP_Bool_eq_varietyB :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) Bool} = varietyB.{0} :=
  (classHSP_singleton_eq_of_iff Bool QB2
    fun _ t₁ t₂ ↦ (satisfiesEquation_QB2_iff_Bool t₁ t₂).symm).trans classHSP_QB2_eq_varietyB

/-- In any universe `w`, the four-element quasi-Boolean algebra `ULift.{w} QB4` generates the
variety $\mathbb{QB}$ under `H`, `S`, and `P`. -/
theorem classHSP_ulift_QB4_eq_varietyQB :
    Language.classHSP
      {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB4)} = varietyQB.{w} := by
  let K : Set (CategoryTheory.Bundled.{w} langQB.Structure) :=
    {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB4)}
  rw [← Language.modelsFinEquations_finEquationalTheory_eq_classHSP K]
  refine Set.Subset.antisymm ?_ ?_
  · have hK : K ⊆ varietyQB.{w} := by
      rintro _ rfl; exact ulift_mem_varietyQB QB4
    rw [varietyQB_def] at hK ⊢
    exact Language.modelsFinEquations_anti
      (Language.subset_modelsFinEquations_iff_subset_finEquationalTheory.mp hK)
  · rintro ⟨Q, str⟩ hA
    obtain ⟨inst, rfl⟩ : ∃ inst : QuasiBooleanAlgebra Q, @instStructureLangQB Q inst = str :=
      mem_varietyQB_iff.mp hA
    rw [Language.mem_modelsFinEquations_iff]
    intro e he
    have h4 : Language.SatisfiesEquation QB4 e.2.1 e.2.2 :=
      satisfiesEquation_ulift_iff.mp
        (Language.mem_finEquationalTheory_iff.mp he
          (CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB4)) rfl)
    let _ : QuasiBooleanAlgebra Q := inst
    exact (qbModels_iff_satisfiesEquation_QB4.{w} e.2.1 e.2.2).mpr h4 Q

/-- In any universe `w`, the four-element quasi-Boolean algebra `ULift.{w} QB4Bar` generates the
variety $\mathbb{QB}$ under `H`, `S`, and `P`. -/
theorem classHSP_ulift_QB4Bar_eq_varietyQB :
    Language.classHSP
      {CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB4Bar)} = varietyQB.{w} :=
  (classHSP_singleton_eq_of_iff (ULift.{w} QB4Bar) (ULift.{w} QB4) fun _ t₁ t₂ ↦
    (satisfiesEquation_ulift_iff (Q := QB4Bar)).trans
      ((satisfiesEquation_QB4_iff_QB4Bar t₁ t₂).symm.trans
        (satisfiesEquation_ulift_iff (Q := QB4)).symm)).trans classHSP_ulift_QB4_eq_varietyQB

/-- In universe `0`, $\mathbf{4}$ (`QB4`) generates the variety $\mathbb{QB}$ under `H`, `S`, and
`P`. -/
theorem classHSP_QB4_eq_varietyQB :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) QB4} = varietyQB.{0} :=
  (classHSP_singleton_eq_of_iff QB4 (ULift.{0} QB4)
    fun _ _ _ ↦ (satisfiesEquation_ulift_iff (Q := QB4)).symm).trans classHSP_ulift_QB4_eq_varietyQB

/-- In universe `0`, $\bar{\mathbf{4}}$ (`QB4Bar`) generates the variety $\mathbb{QB}$ under `H`,
`S`, and `P`. -/
theorem classHSP_QB4Bar_eq_varietyQB :
    Language.classHSP {CategoryTheory.Bundled.of (c := langQB.Structure) QB4Bar} =
      varietyQB.{0} :=
  (classHSP_singleton_eq_of_iff QB4Bar (ULift.{0} QB4Bar)
    fun _ _ _ ↦ (satisfiesEquation_ulift_iff (Q := QB4Bar)).symm).trans
      classHSP_ulift_QB4Bar_eq_varietyQB

/-- The variety $\mathbb{QB}$ is generated under `H`, `S`, and `P` by the union
$\mathbb{B} \cup \mathbb{FQB}$ of Boolean algebras and flat quasi-Boolean algebras. -/
theorem classHSP_varietyB_union_varietyFQB_eq_varietyQB :
    Language.classHSP (varietyB.{w} ∪ varietyFQB.{w}) = varietyQB.{w} := by
  let U : Set (CategoryTheory.Bundled.{w} langQB.Structure) := varietyB.{w} ∪ varietyFQB.{w}
  rw [← Language.modelsFinEquations_finEquationalTheory_eq_classHSP U]
  refine Set.Subset.antisymm ?_ ?_
  · have hU : U ⊆ varietyQB.{w} :=
      Set.union_subset varietyB_subset_varietyQB varietyFQB_subset_varietyQB
    rw [varietyQB_def] at hU ⊢
    exact Language.modelsFinEquations_anti
      (Language.subset_modelsFinEquations_iff_subset_finEquationalTheory.mp hU)
  · rintro ⟨Q, str⟩ hA
    obtain ⟨inst, rfl⟩ : ∃ inst : QuasiBooleanAlgebra Q, @instStructureLangQB Q inst = str :=
      mem_varietyQB_iff.mp hA
    rw [Language.mem_modelsFinEquations_iff]
    intro e he
    have he' := Language.mem_finEquationalTheory_iff.mp he
    have h2 : Language.SatisfiesEquation QB2 e.2.1 e.2.2 :=
      satisfiesEquation_ulift_iff.mp (he' _ (Or.inl (ulift_mem_varietyB QB2)))
    have hf3 : Language.SatisfiesEquation F3 e.2.1 e.2.2 :=
      satisfiesEquation_ulift_iff.mp (he' _ (Or.inr (ulift_mem_varietyFQB F3 F3.isFlat_F3)))
    have h4 : Language.SatisfiesEquation QB4 e.2.1 e.2.2 :=
      (satisfiesEquation_QB4_iff_QB2_and_F3 e.2.1 e.2.2).mpr ⟨h2, hf3⟩
    let _ : QuasiBooleanAlgebra Q := inst
    exact (qbModels_iff_satisfiesEquation_QB4.{w} e.2.1 e.2.2).mpr h4 Q

/-! ### 8. Proper subvariety separation witnesses -/

/-- `ULift.{w} QB2` belongs to `varietyB` but not to `varietyFQB` (`1 ≠ 0` in $\mathbf{2}$). -/
theorem ulift_QB2_mem_varietyB_and_notMem_varietyFQB :
    CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB2) ∈ varietyB.{w} ∧
      CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} QB2) ∉ varietyFQB.{w} := by
  refine ⟨ulift_mem_varietyB QB2, fun hF ↦ ?_⟩
  rw [varietyFQB_def, Language.mem_modelsFinEquations_iff, fqbFinEquations_def] at hF
  have hflat := satisfiesEquation_ulift_iff.mp (hF flatFinEquation (Set.mem_insert _ _))
  rw [flatFinEquation_def, Language.satisfiesEquation_iff] at hflat
  exact QB2.not_isFlat ((isFlat_iff QB2).mpr (hflat Fin.elim0))

/-- `ULift.{w} F3` belongs to `varietyFQB` but not to `varietyB` (`c ∨ c = 0 ≠ c` in
$\mathbf{F}_3$). -/
theorem ulift_F3_mem_varietyFQB_and_notMem_varietyB :
    CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F3) ∈ varietyFQB.{w} ∧
      CategoryTheory.Bundled.of (c := langQB.Structure) (ULift.{w} F3) ∉ varietyB.{w} := by
  refine ⟨ulift_mem_varietyFQB F3 F3.isFlat_F3, fun hB ↦ ?_⟩
  rw [varietyB_def, Language.mem_modelsFinEquations_iff, boolFinEquations_def] at hB
  have habs := satisfiesEquation_ulift_iff.mp
    (hB BoolEquationalAxiom.supInfAbsorb.toFinEquation ⟨.supInfAbsorb, rfl⟩)
  rw [BoolEquationalAxiom.toFinEquation, Language.satisfiesEquation_iff] at habs
  cases habs ![F3.c, F3.c]

/-- Both $\mathbb{B}$ and $\mathbb{FQB}$ are proper subvarieties of $\mathbb{QB}$ in every
universe `w`. -/
theorem varietyB_ssubset_varietyQB_and_varietyFQB_ssubset_varietyQB :
    varietyB.{w} ⊂ varietyQB.{w} ∧ varietyFQB.{w} ⊂ varietyQB.{w} := by
  refine ⟨⟨varietyB_subset_varietyQB, fun hsub ↦ ?_⟩,
    ⟨varietyFQB_subset_varietyQB, fun hsub ↦ ?_⟩⟩
  · have hmem := ulift_F3_mem_varietyFQB_and_notMem_varietyB.{w}
    exact hmem.2 (hsub (varietyFQB_subset_varietyQB hmem.1))
  · have hmem := ulift_QB2_mem_varietyB_and_notMem_varietyFQB.{w}
    exact hmem.2 (hsub (varietyB_subset_varietyQB hmem.1))

end BirkhoffGeneration

end Papers.arxiv_2510_23094
