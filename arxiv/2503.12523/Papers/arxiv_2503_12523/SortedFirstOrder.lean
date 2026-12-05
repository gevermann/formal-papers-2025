module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.MultiSorted.Basic
public import Papers.arxiv_2503_12523.SortedModalLogic

/-!
# Multi-Sorted First-Order Frame Language and Standard Translation

This module formalizes Section 3.2 and the standard translation of Section 3.3 of
*Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`),
built directly on `PaperLib.ModelTheory.MultiSorted`.

## Main declarations

- `Papers.arxiv_2503_12523.frameLang`, `propLang`, `modelLang`, `frameToModelLHom`,
  `propToModelLHom`: pure first-order language of sorted frames `L¹_s` and propositional expansion
  language `modelLang = frameLang.sum propLang` over `FirstOrder.MSLanguage FrameSort`.
- `Papers.arxiv_2503_12523.preceqOneFormula`, `preceqDualFormula`, `rDiaPrimeFormula`,
  `rDiaDoubleFormula`, `rBoxPrimeFormula`, `rBoxDoubleFormula`, `rNegPrimeFormula`,
  `rNegDoubleFormula`, `tPrimeFormula`, `r111Formula`: defined `frameLang` formulas for polarity
  preorders, Galois duals, and double-dual accessibility relations.
- `Papers.arxiv_2503_12523.SortedFormula.stdTrans`, `SortedFormula.realize_stdTrans`,
  `SortedFormula.realize_stdTrans_var`, `SortedFormula.realize_stdTrans₂`,
  `SortedSequent.validInModel_iff_realize_stdTrans`: standard translation `ST_u`
  (Table `\label{std-trans}`), second-order translation `ST²`, and Proposition
  `\label{std trans prop}` with its sequent validity corollary.

## Source correspondence

- `main.tex`: Section 3.2, Table `\label{std-trans}`,
  Proposition `\label{std trans prop}`, and the ensuing sequent correspondence corollary.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section LanguagesAndStructures

/-- Canonical 2-ary sort profile for `frameLang`. -/
@[reducible] def prof2 (s₁ s₂ : FrameSort) : Fin 2 → FrameSort
  | ⟨0, _⟩ => s₁
  | ⟨1, _⟩ => s₂

/-- Canonical 3-ary sort profile for `frameLang`. -/
@[reducible] def prof3 (s₁ s₂ s₃ : FrameSort) : Fin 3 → FrameSort
  | ⟨0, _⟩ => s₁
  | ⟨1, _⟩ => s₂
  | ⟨2, _⟩ => s₃

/-- Primitive relational symbols of the pure frame language `frameLang`:
`I`, `R^{11}_◇`, `R^{∂∂}_□`, `R^{∂1}_▽`, and `T^{∂1∂}`. -/
inductive FrameRel : (n : ℕ) → (Fin n → FrameSort) → Type
  | I : FrameRel 2 (prof2 .one .dual)
  | rDia : FrameRel 2 (prof2 .one .one)
  | rBox : FrameRel 2 (prof2 .dual .dual)
  | rNeg : FrameRel 2 (prof2 .dual .one)
  | tImp : FrameRel 3 (prof3 .dual .one .dual)

/-- Unary propositional relation symbols `Pᵢ` (sort `1`) and `P^i` (sort `∂`). -/
inductive PropRel : (n : ℕ) → (Fin n → FrameSort) → Type
  | prop (s : FrameSort) (i : ℕ) : PropRel 1 (fun _ ↦ s)

/-- Pure multi-sorted first-order language of sorted frames (Section 3.2). -/
def frameLang : FirstOrder.MSLanguage FrameSort where
  Functions := fun _ _ _ ↦ Empty
  Relations := FrameRel

/-- Propositional predicate signature `(Pᵢ)_{i ∈ ℕ}` and `(P^i)_{i ∈ ℕ}` (Section 3.2). -/
def propLang : FirstOrder.MSLanguage FrameSort where
  Functions := fun _ _ _ ↦ Empty
  Relations := PropRel

/-- Multi-sorted first-order model language `frameLang ⊕ propLang` (Section 3.2). -/
abbrev modelLang : FirstOrder.MSLanguage FrameSort := frameLang.sum propLang

/-- Canonical embedding `frameLang →ᴸ modelLang` from pure frame formulas to model formulas. -/
abbrev frameToModelLHom : frameLang →ᴸ modelLang := LHom.sumInl

/-- Canonical embedding `propLang →ᴸ modelLang`. -/
abbrev propToModelLHom : propLang →ᴸ modelLang := LHom.sumInr

namespace SortedFrame

universe u

/-- Relation interpretation function for `SortedFrame.toMSStructure`. -/
@[reducible] def frameRelMap (F : SortedFrame.{u}) :
    ∀ {n : ℕ} {σ : Fin n → FrameSort}, FrameRel n σ → (∀ i, F.carrier (σ i)) → Prop
  | _, _, .I, x => F.I (x 0) (x 1)
  | _, _, .rDia, x => F.RDia (x 0) (x 1)
  | _, _, .rBox, x => F.RBox (x 0) (x 1)
  | _, _, .rNeg, x => F.RNeg (x 0) (x 1)
  | _, _, .tImp, x => F.TImp (x 0) (x 1) (x 2)

/-- Canonical `frameLang`-structure on `F.carrier`. -/
@[instance_reducible] def toMSStructure (F : SortedFrame.{u}) :
    frameLang.MSStructure F.carrier where
  funMap f := f.elim
  relMap r := Set.ofPred (F.frameRelMap r)

end SortedFrame

namespace SortedModel

universe u

/-- Relation interpretation function for `SortedModel.toPropStructure`. -/
@[reducible] def propRelMap {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {n : ℕ} {σ : Fin n → FrameSort}, PropRel n σ → (∀ i, F.carrier (σ i)) → Prop
  | _, _, .prop s i, x => x 0 ∈ M.valAt s i

/-- Canonical `propLang`-structure on `F.carrier` induced by a `SortedModel F`. -/
@[instance_reducible] def toPropStructure {F : SortedFrame.{u}} (M : SortedModel F) :
    propLang.MSStructure F.carrier where
  funMap f := f.elim
  relMap r := Set.ofPred (M.propRelMap r)

/-- Canonical `modelLang`-structure on `F.carrier` induced by a `SortedModel F`. -/
@[instance_reducible] def toModelStructure {F : SortedFrame.{u}} (M : SortedModel F) :
    modelLang.MSStructure F.carrier :=
  @instMSStructureSum FrameSort frameLang propLang F.carrier F.toMSStructure M.toPropStructure

end SortedModel

end LanguagesAndStructures

section DefinedFrameFormulas

variable {α : FrameSort → Type*}

/-- Build a 1-ary argument tuple for `propLang` / `modelLang` unary predicates. -/
@[reducible] def term1 {L : FirstOrder.MSLanguage FrameSort} {β : FrameSort → Type*}
    {s : FrameSort} (t : L.MSTerm β s) : ∀ i : Fin 1, L.MSTerm β ((fun _ ↦ s) i) :=
  fun _ ↦ t

/-- Build a 2-ary argument tuple for `frameLang` / `modelLang` binary relations. -/
@[reducible] def term2 {L : FirstOrder.MSLanguage FrameSort} {β : FrameSort → Type*}
    {s₁ s₂ : FrameSort} (t₁ : L.MSTerm β s₁) (t₂ : L.MSTerm β s₂) :
    ∀ i : Fin 2, L.MSTerm β (prof2 s₁ s₂ i)
  | ⟨0, _⟩ => t₁
  | ⟨1, _⟩ => t₂

/-- Build a 3-ary argument tuple for `frameLang` / `modelLang` ternary `TImp` relation. -/
@[reducible] def term3 {L : FirstOrder.MSLanguage FrameSort} {β : FrameSort → Type*}
    {s₁ s₂ s₃ : FrameSort} (t₁ : L.MSTerm β s₁) (t₂ : L.MSTerm β s₂) (t₃ : L.MSTerm β s₃) :
    ∀ i : Fin 3, L.MSTerm β (prof3 s₁ s₂ s₃ i)
  | ⟨0, _⟩ => t₁
  | ⟨1, _⟩ => t₂
  | ⟨2, _⟩ => t₃

/-- Shift a `Γ`-term into `s₀ :: Γ`. -/
@[reducible] def shiftTerm {L : FirstOrder.MSLanguage FrameSort} {Γ : List FrameSort}
    {s₀ s : FrameSort} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    L.MSTerm (fun r ↦ α r ⊕ BVar (s₀ :: Γ) r) s :=
  t.relabel fun _ ↦ Sum.map id BVar.succ

/-- Shift a `Γ`-term by two bound variables `s₁ :: s₀ :: Γ`. -/
@[reducible] def shiftTerm2 {L : FirstOrder.MSLanguage FrameSort} {Γ : List FrameSort}
    {s₁ s₀ s : FrameSort} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    L.MSTerm (fun r ↦ α r ⊕ BVar (s₁ :: s₀ :: Γ) r) s :=
  shiftTerm (shiftTerm t)

/-- Bound variable `0` as a term in context `s₀ :: Γ`. -/
@[reducible] def bvar0 {L : FirstOrder.MSLanguage FrameSort} {Γ : List FrameSort}
    (s₀ : FrameSort) : L.MSTerm (fun r ↦ α r ⊕ BVar (s₀ :: Γ) r) s₀ :=
  .var (.inr .zero)

/-- Bound variable `1` as a term in context `s₁ :: s₀ :: Γ`. -/
@[reducible] def bvar1 {L : FirstOrder.MSLanguage FrameSort} {Γ : List FrameSort}
    (s₁ s₀ : FrameSort) : L.MSTerm (fun r ↦ α r ⊕ BVar (s₁ :: s₀ :: Γ) r) s₀ :=
  .var (.inr (.succ .zero))

/-- Atomic `frameLang` formula `t₁ I t₂`. -/
@[reducible] def relIFormula {Γ : List FrameSort}
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  .rel .I (term2 t₁ t₂)

/-- Atomic `frameLang` formula `t₁ R_◇ t₂`. -/
@[reducible] def relRDiaFormula {Γ : List FrameSort}
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  .rel .rDia (term2 t₁ t₂)

/-- Atomic `frameLang` formula `t₁ R_□ t₂`. -/
@[reducible] def relRBoxFormula {Γ : List FrameSort}
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  .rel .rBox (term2 t₁ t₂)

/-- Atomic `frameLang` formula `t₁ R_▽ t₂`. -/
@[reducible] def relRNegFormula {Γ : List FrameSort}
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  .rel .rNeg (term2 t₁ t₂)

/-- Atomic `frameLang` formula `t₁ T t₂ t₃`. -/
@[reducible] def relTImpFormula {Γ : List FrameSort}
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₃ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  .rel .tImp (term3 t₁ t₂ t₃)

/-- Defined `frameLang` formula expressing `t₁ ⪯ t₂` on sort `1`: `∀ y, t₂ I y → t₁ I y`. -/
def preceqOneFormula {Γ : List FrameSort}
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  (relIFormula (shiftTerm t₂) (bvar0 .dual) ⟹
    relIFormula (shiftTerm t₁) (bvar0 .dual)).all .dual

/-- Defined `frameLang` formula expressing `t₁ ⪯ t₂` on sort `∂`: `∀ x, x I t₂ → x I t₁`. -/
def preceqDualFormula {Γ : List FrameSort}
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  (relIFormula (bvar0 .one) (shiftTerm t₂) ⟹
    relIFormula (bvar0 .one) (shiftTerm t₁)).all .one

/-- Defined `frameLang` formula for Galois dual `ty R'_◇ tz`. -/
def rDiaPrimeFormula {Γ : List FrameSort}
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  (relRDiaFormula (bvar0 .one) (shiftTerm tz) ⟹
    ∼(relIFormula (bvar0 .one) (shiftTerm ty))).all .one

/-- Defined `frameLang` formula for double dual `ty R''_◇ tv`. -/
def rDiaDoubleFormula {Γ : List FrameSort}
    (ty tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  (rDiaPrimeFormula (shiftTerm ty) (bvar0 .one) ⟹
    ∼(relIFormula (bvar0 .one) (shiftTerm tv))).all .one

/-- Defined `frameLang` formula for Galois dual `tx R'_□ tv`. -/
def rBoxPrimeFormula {Γ : List FrameSort}
    (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  (relRBoxFormula (bvar0 .dual) (shiftTerm tv) ⟹
    ∼(relIFormula (shiftTerm tx) (bvar0 .dual))).all .dual

/-- Defined `frameLang` formula for double dual `tx R''_□ tz`. -/
def rBoxDoubleFormula {Γ : List FrameSort}
    (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  (rBoxPrimeFormula (shiftTerm tx) (bvar0 .dual) ⟹
    ∼(relIFormula (shiftTerm tz) (bvar0 .dual))).all .dual

/-- Defined `frameLang` formula for Galois dual `tx R'_▽ tz`. -/
def rNegPrimeFormula {Γ : List FrameSort}
    (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  (relRNegFormula (bvar0 .dual) (shiftTerm tz) ⟹
    ∼(relIFormula (shiftTerm tx) (bvar0 .dual))).all .dual

/-- Defined `frameLang` formula for double dual `tx R''_▽ ty`. -/
def rNegDoubleFormula {Γ : List FrameSort}
    (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  (rNegPrimeFormula (shiftTerm tx) (bvar0 .one) ⟹
    ∼(relIFormula (bvar0 .one) (shiftTerm ty))).all .one

/-- Defined `frameLang` formula for Galois dual `tx T' tu ty`. -/
def tPrimeFormula {Γ : List FrameSort}
    (tx tu : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    frameLang.MSBoundedFormula α Γ :=
  (relTImpFormula (bvar0 .dual) (shiftTerm tu) (shiftTerm ty) ⟹
    ∼(relIFormula (shiftTerm tx) (bvar0 .dual))).all .dual

/-- Defined `frameLang` formula for double dual `tu R^{111} tz tx`. -/
def r111Formula {Γ : List FrameSort}
    (tu tz tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    frameLang.MSBoundedFormula α Γ :=
  (tPrimeFormula (shiftTerm tx) (shiftTerm tz) (bvar0 .dual) ⟹
    ∼(relIFormula (shiftTerm tu) (bvar0 .dual))).all .dual

section FrameLangRealization

universe u

variable {F : SortedFrame.{u}} {Γ : List FrameSort}
  {v : ∀ s, α s → F.carrier s} {xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s}

private lemma realize_shiftTerm {s₀ s : FrameSort}
    (t : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) (a : F.carrier s₀) :
    @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
        (fun r ↦ Sum.elim (v r) (fun u ↦ BVar.cons a xs u)) _ (shiftTerm t) =
      @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
        (fun r ↦ Sum.elim (v r) (@xs r)) _ t := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [shiftTerm, MSTerm.realize_relabel]
  congr 1
  funext r x
  cases x <;> rfl

@[simp] lemma realize_relIFormula (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (relIFormula t₁ t₂) v xs ↔
      F.I (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := Iff.rfl

@[simp] lemma realize_relRDiaFormula (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (relRDiaFormula t₁ t₂) v xs ↔
      F.RDia (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := Iff.rfl

@[simp] lemma realize_relRBoxFormula (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (relRBoxFormula t₁ t₂) v xs ↔
      F.RBox (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := Iff.rfl

@[simp] lemma realize_relRNegFormula (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (relRNegFormula t₁ t₂) v xs ↔
      F.RNeg (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := Iff.rfl

@[simp] lemma realize_relTImpFormula (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₃ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (relTImpFormula t₁ t₂ t₃) v xs ↔
      F.TImp (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₃) := Iff.rfl

@[simp] lemma realize_preceqOneFormula (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (preceqOneFormula t₁ t₂) v xs ↔
      preceqOne F.I (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [preceqOneFormula, MSBoundedFormula.realize_all, preceqOne_iff_forall]
  refine forall_congr' fun y ↦ ?_
  simp only [MSBoundedFormula.realize_imp, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_preceqDualFormula (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (preceqDualFormula t₁ t₂) v xs ↔
      preceqDual F.I (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₁)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ t₂) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [preceqDualFormula, MSBoundedFormula.realize_all, preceqDual_iff_forall]
  refine forall_congr' fun x ↦ ?_
  simp only [MSBoundedFormula.realize_imp, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rDiaPrimeFormula (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rDiaPrimeFormula ty tz) v xs ↔
      F.RDia' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ ty)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tz) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rDiaPrimeFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ x : F.Z₁, _
  refine forall_congr' fun x ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_relRDiaFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rDiaDoubleFormula (ty tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rDiaDoubleFormula ty tv) v xs ↔
      F.RDia'' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ ty)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tv) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rDiaDoubleFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ z : F.Z₁, _
  refine forall_congr' fun z ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_rDiaPrimeFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rBoxPrimeFormula (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rBoxPrimeFormula tx tv) v xs ↔
      F.RBox' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tv) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rBoxPrimeFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ y : F.Z₂, _
  refine forall_congr' fun y ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_relRBoxFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rBoxDoubleFormula (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rBoxDoubleFormula tx tz) v xs ↔
      F.RBox'' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tz) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rBoxDoubleFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ w : F.Z₂, _
  refine forall_congr' fun w ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_rBoxPrimeFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rNegPrimeFormula (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rNegPrimeFormula tx tz) v xs ↔
      F.RNeg' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tz) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rNegPrimeFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ y : F.Z₂, _
  refine forall_congr' fun y ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_relRNegFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_rNegDoubleFormula (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (rNegDoubleFormula tx ty) v xs ↔
      F.RNeg'' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ ty) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [rNegDoubleFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ z : F.Z₁, _
  refine forall_congr' fun z ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_rNegPrimeFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_tPrimeFormula (tx tu : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (tPrimeFormula tx tu ty) v xs ↔
      F.T' (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tu)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ ty) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [tPrimeFormula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ w : F.Z₂, _
  refine forall_congr' fun w ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_relTImpFormula, realize_relIFormula, realize_shiftTerm]
  rfl

@[simp] lemma realize_r111Formula (tu tz tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
        (r111Formula tu tz tx) v xs ↔
      F.R111 (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tu)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tz)
        (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun r ↦ Sum.elim (v r) (@xs r)) _ tx) := by
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  rw [r111Formula, MSBoundedFormula.realize_all]
  change _ ↔ ∀ w : F.Z₂, _
  refine forall_congr' fun w ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    realize_tPrimeFormula, realize_relIFormula, realize_shiftTerm]
  rfl

end FrameLangRealization

end DefinedFrameFormulas

section StandardTranslation

universe u

variable {F : SortedFrame.{u}}

/-- Standard translation `ST_u(φ)` from sorted modal logic `SortedFormula` into `modelLang`
(Table `\label{std-trans}`). -/
def SortedFormula.stdTrans {α : FrameSort → Type*} :
    ∀ {s : FrameSort} {Γ : List FrameSort},
      SortedFormula s → (α s ⊕ BVar Γ s) → modelLang.MSBoundedFormula α Γ
  | s, _, .var _ i, u => .rel (propToModelLHom.onRelation (.prop s i)) (term1 (.var u))
  | _, _, .top _, u => .equal (.var u) (.var u)
  | _, _, .bot _, u => ∼(.equal (.var u) (.var u))
  | _, _, .inter φ ψ, u => stdTrans φ u ⊓ stdTrans ψ u
  | _, _, .union φ ψ, u => stdTrans φ u ⊔ stdTrans ψ u
  | .one, _, .prime β, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (relIFormula (.var u') (bvar0 .dual)) ⟹
      ∼(stdTrans β (.inr .zero))).all .dual
  | .dual, _, .prime α, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (relIFormula (bvar0 .one) (.var v')) ⟹
      ∼(stdTrans α (.inr .zero))).all .one
  | .one, _, .diaVert α, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (relRDiaFormula (.var u') (bvar0 .one)) ⊓
      stdTrans α (.inr .zero)).ex .one
  | .one, _, .bboxOne α, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (relRDiaFormula (bvar0 .one) (.var u')) ⟹
      stdTrans α (.inr .zero)).all .one
  | .one, _, .boxMinus α, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (rBoxDoubleFormula (.var u') (bvar0 .one)) ⟹
      stdTrans α (.inr .zero)).all .one
  | .one, _, .bnegPow β, u =>
    let u' := Sum.map id BVar.succ u
    (frameToModelLHom.onBoundedFormula (rNegDoubleFormula (.var u') (bvar0 .dual)) ⟹
      stdTrans β (.inr .zero)).all .dual
  | .one, _, .odot α η, u =>
    let u'' := Sum.map id (fun x ↦ BVar.succ (BVar.succ x)) u
    ((frameToModelLHom.onBoundedFormula (r111Formula (.var u'') (bvar1 .one .one) (bvar0 .one)) ⊓
      (stdTrans α (.inr (.succ .zero)) ⊓ stdTrans η (.inr .zero))).ex .one).ex .one
  | .one, _, .impPow α η, u =>
    let u'' := Sum.map id (fun x ↦ BVar.succ (BVar.succ x)) u
    (((frameToModelLHom.onBoundedFormula
          (r111Formula (bvar0 .one) (bvar1 .one .one) (.var u'')) ⊓
        stdTrans α (.inr (.succ .zero))) ⟹
      stdTrans η (.inr .zero)).all .one).all .one
  | .dual, _, .diaMinus β, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (relRBoxFormula (.var v') (bvar0 .dual)) ⊓
      stdTrans β (.inr .zero)).ex .dual
  | .dual, _, .bboxDual β, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (relRBoxFormula (bvar0 .dual) (.var v')) ⟹
      stdTrans β (.inr .zero)).all .dual
  | .dual, _, .boxVert β, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (rDiaDoubleFormula (.var v') (bvar0 .dual)) ⟹
      stdTrans β (.inr .zero)).all .dual
  | .dual, _, .tdown α, v =>
    let v' := Sum.map id BVar.succ v
    (frameToModelLHom.onBoundedFormula (relRNegFormula (.var v') (bvar0 .one)) ⊓
      stdTrans α (.inr .zero)).ex .one
  | .dual, _, .tright α β, v =>
    let v'' := Sum.map id (fun x ↦ BVar.succ (BVar.succ x)) v
    ((frameToModelLHom.onBoundedFormula
          (relTImpFormula (.var v'') (bvar1 .dual .one) (bvar0 .dual)) ⊓
        (stdTrans α (.inr (.succ .zero)) ⊓ stdTrans β (.inr .zero))).ex .dual).ex .one

@[simp] lemma realize_frameToModel {α : FrameSort → Type*} {Γ : List FrameSort}
    (M : SortedModel F) (φ : frameLang.MSBoundedFormula α Γ)
    (v : ∀ s, α s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (frameToModelLHom.onBoundedFormula φ) v xs ↔
      @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _ φ v xs :=
  @LHom.realize_onBoundedFormula FrameSort frameLang modelLang F.carrier
    F.toMSStructure α M.toModelStructure frameToModelLHom
    (@instIsExpansionOnSumInl FrameSort frameLang propLang F.carrier
      F.toMSStructure M.toPropStructure)
    Γ φ v xs

lemma realize_propAtom {α : FrameSort → Type*} {Γ : List FrameSort}
    (M : SortedModel F) {s : FrameSort} (i : ℕ) (u : α s ⊕ BVar Γ s)
    (v : ∀ t, α t → F.carrier t) (xs : ∀ ⦃t⦄, BVar Γ t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (MSBoundedFormula.rel (propToModelLHom.onRelation (.prop s i)) (term1 (.var u))) v xs ↔
      Sum.elim (v s) (@xs s) u ∈ M.valAt s i := Iff.rfl

private lemma evalVar_cons_succ {α : FrameSort → Type*} {Γ : List FrameSort}
    {s₀ s : FrameSort} {Z : FrameSort → Type*}
    (v : ∀ t, α t → Z t) (xs : ∀ ⦃t⦄, BVar Γ t → Z t) (a : Z s₀) (u : α s ⊕ BVar Γ s) :
    Sum.elim (v s) (fun w ↦ BVar.cons a xs w) (Sum.map id BVar.succ u) =
      Sum.elim (v s) (@xs s) u := by
  cases u <;> rfl

private lemma evalVar_cons2_succ2 {α : FrameSort → Type*} {Γ : List FrameSort}
    {s₀ s₁ s : FrameSort} {Z : FrameSort → Type*}
    (v : ∀ t, α t → Z t) (xs : ∀ ⦃t⦄, BVar Γ t → Z t) (a : Z s₀) (b : Z s₁)
    (u : α s ⊕ BVar Γ s) :
    Sum.elim (v s) (fun w ↦ BVar.cons b (BVar.cons a xs) w)
        (Sum.map id (fun x ↦ BVar.succ (BVar.succ x)) u) =
      Sum.elim (v s) (@xs s) u := by
  cases u <;> rfl

/-- Fundamental adequacy of the standard translation (Proposition `\label{std trans prop}`):
`ST_u(φ)` is realized at `u` iff the world assigned to `u` lies in `[[φ]]_M` (resp. `(|φ|)_M`). -/
theorem SortedFormula.realize_stdTrans {α : FrameSort → Type*} {Γ : List FrameSort}
    {s : FrameSort} (M : SortedModel F) (φ : SortedFormula s) (u : α s ⊕ BVar Γ s)
    (v : ∀ t, α t → F.carrier t) (xs : ∀ ⦃t⦄, BVar Γ t → F.carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _ _
        (φ.stdTrans u) v xs ↔
      Sum.elim (v s) (@xs s) u ∈ φ.evalSet M := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  let _ : frameLang.MSStructure F.carrier := F.toMSStructure
  induction φ generalizing Γ with
  | @var s' i => cases s' <;> exact Iff.rfl
  | @top s' => cases s' <;> simp [SortedFormula.stdTrans]
  | @bot s' => cases s' <;> simp [SortedFormula.stdTrans]
  | @inter s' φ ψ ih₁ ih₂ =>
    cases s' <;> simp [SortedFormula.stdTrans, ih₁, ih₂]
  | @union s' φ ψ ih₁ ih₂ =>
    cases s' <;> simp [SortedFormula.stdTrans, ih₁, ih₂]
  | @prime s' φ ih =>
    cases s'
    · simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
        MSBoundedFormula.realize_not, realize_frameToModel, realize_relIFormula, ih,
        MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, evalVar_cons_succ]
      exact ⟨fun h y hy hI ↦ h y hI hy, fun h y hI hy ↦ h hy hI⟩
    · simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
        MSBoundedFormula.realize_not, realize_frameToModel, realize_relIFormula, ih,
        MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, evalVar_cons_succ]
      exact ⟨fun h x hx hI ↦ h x hI hx, fun h x hI hx ↦ h hx hI⟩
  | diaVert α ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
      realize_frameToModel, realize_relRDiaFormula, ih, evalSet_diaVert,
      SortedFrame.mem_diaVert_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | bboxOne α ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      realize_frameToModel, realize_relRDiaFormula, ih, evalSet_bboxOne,
      SortedFrame.mem_bboxOne_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | boxMinus α ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      realize_frameToModel, realize_rBoxDoubleFormula, ih, evalSet_boxMinus,
      SortedFrame.mem_boxMinus_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | bnegPow β ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      realize_frameToModel, realize_rNegDoubleFormula, ih, evalSet_bnegPow,
      SortedFrame.mem_bnegPow_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | odot α η ih₁ ih₂ =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
      realize_frameToModel, realize_r111Formula, ih₁, ih₂, evalSet_odot,
      SortedFrame.mem_odot_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hR, ha, hb⟩
      refine ⟨a, b, ha, hb, ?_⟩
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hR
    · rintro ⟨a, b, ha, hb, hR⟩
      refine ⟨a, b, ?_, ha, hb⟩
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hR
  | impPow α η ih₁ ih₂ =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      MSBoundedFormula.realize_inf, realize_frameToModel, realize_r111Formula, ih₁, ih₂,
      evalSet_impPow, SortedFrame.mem_impPow_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      BVar.cons_succ]
    refine ⟨?_, ?_⟩
    · intro h z x hx hR
      refine h x z ⟨?_, hx⟩
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hR
    · rintro h x z ⟨hR, hx⟩
      refine h z x hx ?_
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hR
  | diaMinus β ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
      realize_frameToModel, realize_relRBoxFormula, ih, evalSet_diaMinus,
      SortedFrame.mem_diaMinus_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | bboxDual β ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      realize_frameToModel, realize_relRBoxFormula, ih, evalSet_bboxDual,
      SortedFrame.mem_bboxDual_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | boxVert β ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
      realize_frameToModel, realize_rDiaDoubleFormula, ih, evalSet_boxVert,
      SortedFrame.mem_boxVert_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | tdown α ih =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
      realize_frameToModel, realize_relRNegFormula, ih, evalSet_tdown,
      SortedFrame.mem_tdown_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
      evalVar_cons_succ]
  | tright α β ih₁ ih₂ =>
    simp only [SortedFormula.stdTrans, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
      realize_frameToModel, realize_relTImpFormula, ih₁, ih₂, evalSet_tright,
      SortedFrame.mem_tright_iff, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hT, ha, hb⟩
      refine ⟨a, b, ha, hb, ?_⟩
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hT
    · rintro ⟨a, b, ha, hb, hT⟩
      refine ⟨a, b, ?_, ha, hb⟩
      simpa only [Function.comp_apply, evalVar_cons2_succ2] using hT

/-- Proposition `\label{std trans prop}` (single-variable open formula form): `ST_w(φ)` holds at
world `w : F.carrier s` iff `w ∈ φ.evalSet M`. -/
theorem SortedFormula.realize_stdTrans_var {s : FrameSort} (M : SortedModel F)
    (φ : SortedFormula s) (w : F.carrier s) :
    @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
        (φ.stdTrans (α := IndexedVar (fun _ : Unit ↦ s)) (Γ := []) (.inl (.mk ())))
        ((IndexedVar.equivPi (fun _ : Unit ↦ s) F.carrier).symm (fun _ ↦ w)) ↔
      w ∈ φ.evalSet M := by
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [MSFormula.realize_iff, SortedFormula.realize_stdTrans]
  rfl

/-- Proposition `\label{std trans prop}` (second-order quantification form `ST²`): a frame
validates `φ` at world `w` (across all models `M` over `F`) iff `ST²_u(φ)` holds at `w`. -/
theorem SortedFormula.realize_stdTrans₂ (F : SortedFrame.{u}) {s : FrameSort}
    (φ : SortedFormula s) (w : F.carrier s) :
    (∀ M : SortedModel F, w ∈ φ.evalSet M) ↔
      ∀ M : SortedModel F,
        @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
          (φ.stdTrans (α := IndexedVar (fun _ : Unit ↦ s)) (Γ := []) (.inl (.mk ())))
          ((IndexedVar.equivPi (fun _ : Unit ↦ s) F.carrier).symm (fun _ ↦ w)) :=
  forall_congr' fun M ↦ (φ.realize_stdTrans_var M w).symm

/-- Corollary (end of Section 3.3): a sorted modal sequent `seq : SortedSequent s` holds in `M`
iff the first-order implication `ST_u(seq.ant) ⟹ ST_u(seq.cons)` holds at every `w : F.carrier s`.
-/
theorem SortedSequent.validInModel_iff_realize_stdTrans {s : FrameSort} (seq : SortedSequent s)
    (M : SortedModel F) :
    seq.ValidInModel M ↔
      ∀ w : F.carrier s,
        @MSFormula.Realize FrameSort modelLang F.carrier M.toModelStructure _
          ((seq.ant.stdTrans (α := IndexedVar (fun _ : Unit ↦ s)) (Γ := []) (.inl (.mk ())) ⟹
            seq.cons.stdTrans (.inl (.mk ()))))
          ((IndexedVar.equivPi (fun _ : Unit ↦ s) F.carrier).symm (fun _ ↦ w)) := by
  refine forall_congr' fun w ↦ ?_
  let _ : modelLang.MSStructure F.carrier := M.toModelStructure
  rw [MSFormula.realize_iff, MSBoundedFormula.realize_imp,
    ← SortedFormula.realize_stdTrans_var M seq.ant w,
    ← SortedFormula.realize_stdTrans_var M seq.cons w]
  rfl

/-- Finite support `Finset (FrameSort × ℕ)` of propositional variables occurring in `φ`. -/
@[simp] def SortedFormula.vars : ∀ {s : FrameSort}, SortedFormula s → Finset (FrameSort × ℕ)
  | s, .var _ i => {(s, i)}
  | _, .top _ => ∅
  | _, .bot _ => ∅
  | _, .inter φ ψ => φ.vars ∪ ψ.vars
  | _, .union φ ψ => φ.vars ∪ ψ.vars
  | _, .prime φ => φ.vars
  | _, .diaVert α => α.vars
  | _, .bboxOne α => α.vars
  | _, .boxMinus α => α.vars
  | _, .bnegPow β => β.vars
  | _, .odot α η => α.vars ∪ η.vars
  | _, .impPow α η => α.vars ∪ η.vars
  | _, .diaMinus β => β.vars
  | _, .bboxDual β => β.vars
  | _, .boxVert β => β.vars
  | _, .tdown α => α.vars
  | _, .tright α β => α.vars ∪ β.vars

/-- Coincidence lemma: `φ.evalSet` depends only on the variables in `φ.vars`. -/
theorem SortedFormula.evalSet_eq_of_agreeOn (M₁ M₂ : SortedModel F) {s : FrameSort}
    (φ : SortedFormula s) (h : ∀ p ∈ φ.vars, M₁.valAt p.1 p.2 = M₂.valAt p.1 p.2) :
    φ.evalSet M₁ = φ.evalSet M₂ := by
  induction φ with
  | @var s' i =>
    have h0 := h (s', i) (by simp)
    cases s' <;> exact h0
  | @top s' | @bot s' => cases s' <;> rfl
  | inter φ ψ ih₁ ih₂ =>
    rw [evalSet_inter, evalSet_inter,
      ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | union φ ψ ih₁ ih₂ =>
    rw [evalSet_union, evalSet_union,
      ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | @prime s' φ ih =>
    cases s'
    · exact congrArg (polarDual F.I) (ih h)
    · exact congrArg (polarOne F.I) (ih h)
  | diaVert α ih => simp [ih h]
  | bboxOne α ih => simp [ih h]
  | boxMinus α ih => simp [ih h]
  | bnegPow β ih => simp [ih h]
  | odot α η ih₁ ih₂ =>
    simp [ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | impPow α η ih₁ ih₂ =>
    simp [ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]
  | diaMinus β ih => simp [ih h]
  | bboxDual β ih => simp [ih h]
  | boxVert β ih => simp [ih h]
  | tdown α ih => simp [ih h]
  | tright α β ih₁ ih₂ =>
    simp [ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp))]

end StandardTranslation

section FragmentRestrictions

/-- Fragment filter selecting allowed primitive relations in `frameLang` (`allowNeg` for
`R_▽^{∂1}`, `allowImp` for `T^{∂1∂}`). -/
def FrameRel.allows (allowNeg allowImp : Bool) :
    ∀ {n : ℕ} {σ : Fin n → FrameSort}, FrameRel n σ → Bool
  | _, _, .I => true
  | _, _, .rDia => true
  | _, _, .rBox => true
  | _, _, .rNeg => allowNeg
  | _, _, .tImp => allowImp

@[simp] lemma frameRel_allows_I (allowNeg allowImp : Bool) :
    FrameRel.allows allowNeg allowImp .I = true := rfl

@[simp] lemma frameRel_allows_rDia (allowNeg allowImp : Bool) :
    FrameRel.allows allowNeg allowImp .rDia = true := rfl

@[simp] lemma frameRel_allows_rBox (allowNeg allowImp : Bool) :
    FrameRel.allows allowNeg allowImp .rBox = true := rfl

@[simp] lemma frameRel_allows_rNeg (allowNeg allowImp : Bool) :
    FrameRel.allows allowNeg allowImp .rNeg = allowNeg := rfl

@[simp] lemma frameRel_allows_tImp (allowNeg allowImp : Bool) :
    FrameRel.allows allowNeg allowImp .tImp = allowImp := rfl

/-- Syntactic predicate asserting every relation symbol occurring in a `frameLang` bounded formula
satisfies `p`. -/
def FrameOnlyRels (p : ∀ {n σ}, FrameRel n σ → Bool) {α : FrameSort → Type*} :
    ∀ {Γ : List FrameSort}, frameLang.MSBoundedFormula α Γ → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel r _ => p r = true
  | _, .imp φ₁ φ₂ => FrameOnlyRels p φ₁ ∧ FrameOnlyRels p φ₂
  | _, .all _ φ => FrameOnlyRels p φ

/-- Syntactic predicate asserting every `frameLang` relation symbol occurring in a `modelLang`
bounded formula satisfies `p`. -/
def ModelFrameOnlyRels (p : ∀ {n σ}, FrameRel n σ → Bool) {α : FrameSort → Type*} :
    ∀ {Γ : List FrameSort}, modelLang.MSBoundedFormula α Γ → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel (.inl r) _ => p r = true
  | _, .rel (.inr _) _ => True
  | _, .imp φ₁ φ₂ => ModelFrameOnlyRels p φ₁ ∧ ModelFrameOnlyRels p φ₂
  | _, .all _ φ => ModelFrameOnlyRels p φ

@[simp] lemma frameOnlyRels_imp {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : frameLang.MSBoundedFormula α Γ) :
    FrameOnlyRels p (φ₁ ⟹ φ₂) ↔ FrameOnlyRels p φ₁ ∧ FrameOnlyRels p φ₂ := Iff.rfl

@[simp] lemma frameOnlyRels_all {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (s₀ : FrameSort) (φ : frameLang.MSBoundedFormula α (s₀ :: Γ)) :
    FrameOnlyRels p (φ.all s₀) ↔ FrameOnlyRels p φ := Iff.rfl

@[simp] lemma frameOnlyRels_equal {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} {s : FrameSort}
    (t₁ t₂ : frameLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    FrameOnlyRels p (.equal t₁ t₂) := trivial

@[simp] lemma frameOnlyRels_rel {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} {n : ℕ} {σ : Fin n → FrameSort} (r : FrameRel n σ)
    (ts : ∀ i, frameLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    FrameOnlyRels p (.rel r ts) ↔ p r = true := Iff.rfl

@[simp] lemma frameOnlyRels_bot {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} : FrameOnlyRels p (⊥ : frameLang.MSBoundedFormula α Γ) := trivial

@[simp] lemma frameOnlyRels_top {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} : FrameOnlyRels p (⊤ : frameLang.MSBoundedFormula α Γ) :=
  ⟨trivial, trivial⟩

@[simp] lemma frameOnlyRels_not {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ : frameLang.MSBoundedFormula α Γ) :
    FrameOnlyRels p (∼φ) ↔ FrameOnlyRels p φ := by
  change FrameOnlyRels p (φ.imp ⊥) ↔ _
  simp only [FrameOnlyRels, and_true]

@[simp] lemma frameOnlyRels_inf {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : frameLang.MSBoundedFormula α Γ) :
    FrameOnlyRels p (φ₁ ⊓ φ₂) ↔ FrameOnlyRels p φ₁ ∧ FrameOnlyRels p φ₂ := by
  change FrameOnlyRels p ((φ₁.imp φ₂.not).not) ↔ _
  simp only [FrameOnlyRels, and_true]

@[simp] lemma frameOnlyRels_sup {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : frameLang.MSBoundedFormula α Γ) :
    FrameOnlyRels p (φ₁ ⊔ φ₂) ↔ FrameOnlyRels p φ₁ ∧ FrameOnlyRels p φ₂ := by
  change FrameOnlyRels p (φ₁.not.imp φ₂) ↔ _
  simp only [FrameOnlyRels, and_true]

@[simp] lemma frameOnlyRels_ex {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (s₀ : FrameSort) (φ : frameLang.MSBoundedFormula α (s₀ :: Γ)) :
    FrameOnlyRels p (φ.ex s₀) ↔ FrameOnlyRels p φ := by
  change FrameOnlyRels p ((φ.not.all s₀).not) ↔ _
  simp only [FrameOnlyRels, and_true]

@[simp] lemma frameOnlyRels_mapVars {p : ∀ {n σ}, FrameRel n σ → Bool}
    {α β : FrameSort → Type*} {Γ Δ : List FrameSort}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) (φ : frameLang.MSBoundedFormula α Γ) :
    FrameOnlyRels p (φ.mapVars g) ↔ FrameOnlyRels p φ := by
  induction φ generalizing Δ with
  | falsum | equal | rel => rfl
  | imp _ _ ih₁ ih₂ => simp only [MSBoundedFormula.mapVars_imp, FrameOnlyRels, ih₁, ih₂]
  | all _ _ ih => exact ih (BVar.liftVarMap g)

@[simp] lemma modelFrameOnlyRels_imp {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : modelLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (φ₁ ⟹ φ₂) ↔ ModelFrameOnlyRels p φ₁ ∧ ModelFrameOnlyRels p φ₂ := Iff.rfl

@[simp] lemma modelFrameOnlyRels_all {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (s₀ : FrameSort) (φ : modelLang.MSBoundedFormula α (s₀ :: Γ)) :
    ModelFrameOnlyRels p (φ.all s₀) ↔ ModelFrameOnlyRels p φ := Iff.rfl

@[simp] lemma modelFrameOnlyRels_equal {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} {s : FrameSort}
    (t₁ t₂ : modelLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    ModelFrameOnlyRels p (.equal t₁ t₂) := trivial

@[simp] lemma modelFrameOnlyRels_frameRel {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} {n : ℕ} {σ : Fin n → FrameSort} (r : FrameRel n σ)
    (ts : ∀ i, modelLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    ModelFrameOnlyRels p (.rel (.inl r) ts) ↔ p r = true := Iff.rfl

@[simp] lemma modelFrameOnlyRels_propRel {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} {n : ℕ} {σ : Fin n → FrameSort} (r : PropRel n σ)
    (ts : ∀ i, modelLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    ModelFrameOnlyRels p (.rel (.inr r) ts) := trivial

@[simp] lemma modelFrameOnlyRels_bot {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} : ModelFrameOnlyRels p (⊥ : modelLang.MSBoundedFormula α Γ) := trivial

@[simp] lemma modelFrameOnlyRels_top {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} : ModelFrameOnlyRels p (⊤ : modelLang.MSBoundedFormula α Γ) :=
  ⟨trivial, trivial⟩

@[simp] lemma modelFrameOnlyRels_not {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ : modelLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (∼φ) ↔ ModelFrameOnlyRels p φ := by
  change ModelFrameOnlyRels p (φ.imp ⊥) ↔ _
  simp only [ModelFrameOnlyRels, and_true]

@[simp] lemma modelFrameOnlyRels_inf {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : modelLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (φ₁ ⊓ φ₂) ↔ ModelFrameOnlyRels p φ₁ ∧ ModelFrameOnlyRels p φ₂ := by
  change ModelFrameOnlyRels p ((φ₁.imp φ₂.not).not) ↔ _
  simp only [ModelFrameOnlyRels, and_true]

@[simp] lemma modelFrameOnlyRels_sup {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (φ₁ φ₂ : modelLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (φ₁ ⊔ φ₂) ↔ ModelFrameOnlyRels p φ₁ ∧ ModelFrameOnlyRels p φ₂ := by
  change ModelFrameOnlyRels p (φ₁.not.imp φ₂) ↔ _
  simp only [ModelFrameOnlyRels, and_true]

@[simp] lemma modelFrameOnlyRels_ex {p : ∀ {n σ}, FrameRel n σ → Bool} {α : FrameSort → Type*}
    {Γ : List FrameSort} (s₀ : FrameSort) (φ : modelLang.MSBoundedFormula α (s₀ :: Γ)) :
    ModelFrameOnlyRels p (φ.ex s₀) ↔ ModelFrameOnlyRels p φ := by
  change ModelFrameOnlyRels p ((φ.not.all s₀).not) ↔ _
  simp only [ModelFrameOnlyRels, and_true]

@[simp] lemma modelFrameOnlyRels_mapVars {p : ∀ {n σ}, FrameRel n σ → Bool}
    {α β : FrameSort → Type*} {Γ Δ : List FrameSort}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) (φ : modelLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (φ.mapVars g) ↔ ModelFrameOnlyRels p φ := by
  induction φ generalizing Δ with
  | falsum | equal => rfl
  | rel r _ => cases r <;> rfl
  | imp _ _ ih₁ ih₂ => simp only [MSBoundedFormula.mapVars_imp, ModelFrameOnlyRels, ih₁, ih₂]
  | all _ _ ih => exact ih (BVar.liftVarMap g)

@[simp] lemma modelFrameOnlyRels_frameToModel {p : ∀ {n σ}, FrameRel n σ → Bool}
    {α : FrameSort → Type*} {Γ : List FrameSort} (φ : frameLang.MSBoundedFormula α Γ) :
    ModelFrameOnlyRels p (frameToModelLHom.onBoundedFormula φ) ↔ FrameOnlyRels p φ := by
  induction φ with
  | falsum | equal | rel => rfl
  | imp _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | all _ _ ih => exact ih

section DefinedFormulaRels
variable {allowNeg allowImp : Bool} {α : FrameSort → Type*} {Γ : List FrameSort}

lemma frameOnlyRels_relIFormula
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (relIFormula t₁ t₂) := rfl

lemma frameOnlyRels_relRDiaFormula
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (relRDiaFormula t₁ t₂) := rfl

lemma frameOnlyRels_relRBoxFormula
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (relRBoxFormula t₁ t₂) := rfl

lemma frameOnlyRels_relRNegFormula
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (relRNegFormula t₁ t₂) ↔
      allowNeg = true := Iff.rfl

lemma frameOnlyRels_relTImpFormula
    (t₁ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (t₃ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (relTImpFormula t₁ t₂ t₃) ↔
      allowImp = true := Iff.rfl

@[simp] lemma frameOnlyRels_preceqOneFormula
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (preceqOneFormula t₁ t₂) :=
  ⟨rfl, rfl⟩

@[simp] lemma frameOnlyRels_preceqDualFormula
    (t₁ t₂ : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (preceqDualFormula t₁ t₂) :=
  ⟨rfl, rfl⟩

@[simp] lemma frameOnlyRels_rDiaPrimeFormula
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual)
    (tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rDiaPrimeFormula ty tz) :=
  ⟨rfl, rfl, trivial⟩

@[simp] lemma frameOnlyRels_rDiaDoubleFormula
    (ty tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rDiaDoubleFormula ty tv) :=
  ⟨⟨rfl, rfl, trivial⟩, rfl, trivial⟩

@[simp] lemma frameOnlyRels_rBoxPrimeFormula
    (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (tv : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rBoxPrimeFormula tx tv) :=
  ⟨rfl, rfl, trivial⟩

@[simp] lemma frameOnlyRels_rBoxDoubleFormula
    (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rBoxDoubleFormula tx tz) :=
  ⟨⟨rfl, rfl, trivial⟩, rfl, trivial⟩

@[simp] lemma frameOnlyRels_rNegPrimeFormula
    (tx tz : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rNegPrimeFormula tx tz) ↔
      allowNeg = true := by
  simp only [rNegPrimeFormula, FrameOnlyRels, FrameRel.allows, and_true]

@[simp] lemma frameOnlyRels_rNegDoubleFormula
    (tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (rNegDoubleFormula tx ty) ↔
      allowNeg = true := by
  simp only [rNegDoubleFormula, FrameOnlyRels, frameOnlyRels_rNegPrimeFormula,
    FrameRel.allows, and_true]

@[simp] lemma frameOnlyRels_tPrimeFormula
    (tx tu : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one)
    (ty : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .dual) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (tPrimeFormula tx tu ty) ↔
      allowImp = true := by
  simp only [tPrimeFormula, FrameOnlyRels, FrameRel.allows, and_true]

@[simp] lemma frameOnlyRels_r111Formula
    (tu tz tx : frameLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .one) :
    FrameOnlyRels (FrameRel.allows allowNeg allowImp) (r111Formula tu tz tx) ↔
      allowImp = true := by
  simp only [r111Formula, FrameOnlyRels, frameOnlyRels_tPrimeFormula, FrameRel.allows, and_true]

end DefinedFormulaRels

/-- Fragment filter on `SortedFormula s`: `allowNeg` permits `tdown` and `bnegPow`, and `allowImp`
permits `odot`, `impPow`, and `tright`. -/
def SortedFormula.onlyOps (allowNeg allowImp : Bool) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => true
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.onlyOps allowNeg allowImp && ψ.onlyOps allowNeg allowImp
  | _, .union φ ψ => φ.onlyOps allowNeg allowImp && ψ.onlyOps allowNeg allowImp
  | _, .prime φ => φ.onlyOps allowNeg allowImp
  | _, .diaVert α => α.onlyOps allowNeg allowImp
  | _, .bboxOne α => α.onlyOps allowNeg allowImp
  | _, .boxMinus α => α.onlyOps allowNeg allowImp
  | _, .bnegPow β => allowNeg && β.onlyOps allowNeg allowImp
  | _, .odot α η => allowImp && α.onlyOps allowNeg allowImp && η.onlyOps allowNeg allowImp
  | _, .impPow α η => allowImp && α.onlyOps allowNeg allowImp && η.onlyOps allowNeg allowImp
  | _, .diaMinus β => β.onlyOps allowNeg allowImp
  | _, .bboxDual β => β.onlyOps allowNeg allowImp
  | _, .boxVert β => β.onlyOps allowNeg allowImp
  | _, .tdown α => allowNeg && α.onlyOps allowNeg allowImp
  | _, .tright α β => allowImp && α.onlyOps allowNeg allowImp && β.onlyOps allowNeg allowImp

@[simp] lemma SortedFormula.onlyOps_var (allowNeg allowImp : Bool) (s : FrameSort) (i : ℕ) :
    (SortedFormula.var s i).onlyOps allowNeg allowImp = true := rfl

@[simp] lemma SortedFormula.onlyOps_top (allowNeg allowImp : Bool) (s : FrameSort) :
    (SortedFormula.top s).onlyOps allowNeg allowImp = true := rfl

@[simp] lemma SortedFormula.onlyOps_bot (allowNeg allowImp : Bool) (s : FrameSort) :
    (SortedFormula.bot s).onlyOps allowNeg allowImp = true := rfl

@[simp] lemma SortedFormula.onlyOps_closure (allowNeg allowImp : Bool) {s : FrameSort}
    (φ : SortedFormula s) :
    φ.closure.onlyOps allowNeg allowImp = φ.onlyOps allowNeg allowImp := by
  cases s <;> rfl

lemma SortedFormula.onlyOps_inter (allowNeg allowImp : Bool) {s : FrameSort}
    (φ ψ : SortedFormula s) :
    (SortedFormula.inter φ ψ).onlyOps allowNeg allowImp =
      (φ.onlyOps allowNeg allowImp && ψ.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_union (allowNeg allowImp : Bool) {s : FrameSort}
    (φ ψ : SortedFormula s) :
    (SortedFormula.union φ ψ).onlyOps allowNeg allowImp =
      (φ.onlyOps allowNeg allowImp && ψ.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_prime (allowNeg allowImp : Bool) {s : FrameSort}
    (φ : SortedFormula s.flip) :
    (SortedFormula.prime (s := s) φ).onlyOps allowNeg allowImp =
      φ.onlyOps allowNeg allowImp := by
  cases s <;> rfl

lemma SortedFormula.onlyOps_boxMinus (allowNeg allowImp : Bool) (α : SortedFormula .one) :
    (SortedFormula.boxMinus α).onlyOps allowNeg allowImp = α.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_boxVert (allowNeg allowImp : Bool) (β : SortedFormula .dual) :
    (SortedFormula.boxVert β).onlyOps allowNeg allowImp = β.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_bboxOne (allowNeg allowImp : Bool) (α : SortedFormula .one) :
    (SortedFormula.bboxOne α).onlyOps allowNeg allowImp = α.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_bboxDual (allowNeg allowImp : Bool) (β : SortedFormula .dual) :
    (SortedFormula.bboxDual β).onlyOps allowNeg allowImp = β.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_bnegPow (allowNeg allowImp : Bool) (β : SortedFormula .dual) :
    (SortedFormula.bnegPow β).onlyOps allowNeg allowImp =
      (allowNeg && β.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_diaVert (allowNeg allowImp : Bool) (α : SortedFormula .one) :
    (SortedFormula.diaVert α).onlyOps allowNeg allowImp = α.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_diaMinus (allowNeg allowImp : Bool) (β : SortedFormula .dual) :
    (SortedFormula.diaMinus β).onlyOps allowNeg allowImp = β.onlyOps allowNeg allowImp := rfl

lemma SortedFormula.onlyOps_tdown (allowNeg allowImp : Bool) (α : SortedFormula .one) :
    (SortedFormula.tdown α).onlyOps allowNeg allowImp =
      (allowNeg && α.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_odot (allowNeg allowImp : Bool) (α η : SortedFormula .one) :
    (SortedFormula.odot α η).onlyOps allowNeg allowImp =
      (allowImp && α.onlyOps allowNeg allowImp && η.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_impPow (allowNeg allowImp : Bool) (α η : SortedFormula .one) :
    (SortedFormula.impPow α η).onlyOps allowNeg allowImp =
      (allowImp && α.onlyOps allowNeg allowImp && η.onlyOps allowNeg allowImp) := rfl

lemma SortedFormula.onlyOps_tright (allowNeg allowImp : Bool)
    (α : SortedFormula .one) (β : SortedFormula .dual) :
    (SortedFormula.tright α β).onlyOps allowNeg allowImp =
      (allowImp && α.onlyOps allowNeg allowImp && β.onlyOps allowNeg allowImp) := rfl

private lemma dfml_allTranslations_onlyOps_aux (φ : DfMLFormula) :
    (φ.IsImpFree →
      (∀ α ∈ φ.allTranslations, α.onlyOps true false = true) ∧
      (∀ β ∈ φ.allCotranslations, β.onlyOps true false = true)) ∧
    (φ.IsBoxDia →
      (∀ α ∈ φ.allTranslations, α.onlyOps false false = true) ∧
      (∀ β ∈ φ.allCotranslations, β.onlyOps false false = true)) := by
  induction φ with
  | var i | top | bot =>
    refine ⟨fun _ ↦ ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩, fun _ ↦ ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩⟩
    all_goals simp only [DfMLFormula.allTranslations, DfMLFormula.allCotranslations,
      List.mem_singleton] at h; subst h; rfl
  | and φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have i₁ := ih₁.1 h.1; have i₂ := ih₂.1 h.2
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_flatMap, List.mem_map] at hα
        rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
        simp only [SortedFormula.onlyOps, i₁.1 α₁ hα₁, i₂.1 α₂ hα₂, Bool.and_self]
      · simp only [DfMLFormula.allCotranslations, List.mem_flatMap, List.mem_map] at hβ
        rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        simp only [SortedFormula.onlyOps_closure, SortedFormula.onlyOps, i₁.2 β₁ hβ₁,
          i₂.2 β₂ hβ₂, Bool.and_self]
    · have i₁ := ih₁.2 h.1; have i₂ := ih₂.2 h.2
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_flatMap, List.mem_map] at hα
        rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
        simp only [SortedFormula.onlyOps, i₁.1 α₁ hα₁, i₂.1 α₂ hα₂, Bool.and_self]
      · simp only [DfMLFormula.allCotranslations, List.mem_flatMap, List.mem_map] at hβ
        rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        simp only [SortedFormula.onlyOps_closure, SortedFormula.onlyOps, i₁.2 β₁ hβ₁,
          i₂.2 β₂ hβ₂, Bool.and_self]
  | or φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have i₁ := ih₁.1 h.1; have i₂ := ih₂.1 h.2
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_flatMap, List.mem_map] at hα
        rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
        simp only [SortedFormula.onlyOps_closure, SortedFormula.onlyOps, i₁.1 α₁ hα₁,
          i₂.1 α₂ hα₂, Bool.and_self]
      · simp only [DfMLFormula.allCotranslations, List.mem_flatMap, List.mem_map] at hβ
        rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        simp only [SortedFormula.onlyOps, i₁.2 β₁ hβ₁, i₂.2 β₂ hβ₂, Bool.and_self]
    · have i₁ := ih₁.2 h.1; have i₂ := ih₂.2 h.2
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_flatMap, List.mem_map] at hα
        rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
        simp only [SortedFormula.onlyOps_closure, SortedFormula.onlyOps, i₁.1 α₁ hα₁,
          i₂.1 α₂ hα₂, Bool.and_self]
      · simp only [DfMLFormula.allCotranslations, List.mem_flatMap, List.mem_map] at hβ
        rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        simp only [SortedFormula.onlyOps, i₁.2 β₁ hβ₁, i₂.2 β₂ hβ₂, Bool.and_self]
  | box φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have i := ih.1 h
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_append, List.mem_map] at hα
        rcases hα with ⟨β, hβ, rfl⟩ | ⟨α', hα', rfl⟩
        · exact i.2 β hβ
        · exact i.1 α' hα'
      · simp only [DfMLFormula.allCotranslations, List.mem_map] at hβ
        rcases hβ with ⟨β', hβ', rfl⟩
        exact i.2 β' hβ'
    · have i := ih.2 h
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_append, List.mem_map] at hα
        rcases hα with ⟨β, hβ, rfl⟩ | ⟨α', hα', rfl⟩
        · exact i.2 β hβ
        · exact i.1 α' hα'
      · simp only [DfMLFormula.allCotranslations, List.mem_map] at hβ
        rcases hβ with ⟨β', hβ', rfl⟩
        exact i.2 β' hβ'
  | dia φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have i := ih.1 h
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_map] at hα
        rcases hα with ⟨α', hα', rfl⟩
        exact i.1 α' hα'
      · simp only [DfMLFormula.allCotranslations, List.mem_append, List.mem_map] at hβ
        rcases hβ with ⟨α', hα', rfl⟩ | ⟨β', hβ', rfl⟩
        · exact i.1 α' hα'
        · exact i.2 β' hβ'
    · have i := ih.2 h
      refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
      · simp only [DfMLFormula.allTranslations, List.mem_map] at hα
        rcases hα with ⟨α', hα', rfl⟩
        exact i.1 α' hα'
      · simp only [DfMLFormula.allCotranslations, List.mem_append, List.mem_map] at hβ
        rcases hβ with ⟨α', hα', rfl⟩ | ⟨β', hβ', rfl⟩
        · exact i.1 α' hα'
        · exact i.2 β' hβ'
  | wn φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ False.elim h⟩
    have i := ih.1 h
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [DfMLFormula.allTranslations, List.mem_append, List.mem_map] at hα
      rcases hα with ⟨α', hα', rfl⟩ | ⟨β', hβ', rfl⟩
      · simp only [SortedFormula.onlyOps, Bool.true_and]; exact i.1 α' hα'
      · simp only [SortedFormula.onlyOps, Bool.true_and]; exact i.2 β' hβ'
    · simp only [DfMLFormula.allCotranslations, List.mem_map] at hβ
      rcases hβ with ⟨α', hα', rfl⟩
      simp only [SortedFormula.onlyOps_closure, SortedFormula.onlyOps, Bool.true_and]
      exact i.1 α' hα'
  | imp _ _ => exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim h⟩

theorem DfMLFormula.IsImpFree.onlyOps_of_mem_allTranslations {φ : DfMLFormula}
    (h : φ.IsImpFree) {α : SortedFormula .one} (hα : α ∈ φ.allTranslations) :
    α.onlyOps true false = true :=
  (dfml_allTranslations_onlyOps_aux φ).1 h |>.1 α hα

theorem DfMLFormula.IsImpFree.onlyOps_of_mem_allCotranslations {φ : DfMLFormula}
    (h : φ.IsImpFree) {β : SortedFormula .dual} (hβ : β ∈ φ.allCotranslations) :
    β.onlyOps true false = true :=
  (dfml_allTranslations_onlyOps_aux φ).1 h |>.2 β hβ

theorem DfMLFormula.IsBoxDia.onlyOps_of_mem_allTranslations {φ : DfMLFormula}
    (h : φ.IsBoxDia) {α : SortedFormula .one} (hα : α ∈ φ.allTranslations) :
    α.onlyOps false false = true :=
  (dfml_allTranslations_onlyOps_aux φ).2 h |>.1 α hα

theorem DfMLFormula.IsBoxDia.onlyOps_of_mem_allCotranslations {φ : DfMLFormula}
    (h : φ.IsBoxDia) {β : SortedFormula .dual} (hβ : β ∈ φ.allCotranslations) :
    β.onlyOps false false = true :=
  (dfml_allTranslations_onlyOps_aux φ).2 h |>.2 β hβ

theorem SortedFormula.modelFrameOnlyRels_stdTrans {allowNeg allowImp : Bool} :
    ∀ {s : FrameSort} (φ : SortedFormula s), φ.onlyOps allowNeg allowImp = true →
      ∀ {α : FrameSort → Type*} {Γ : List FrameSort} (u : α s ⊕ BVar Γ s),
        ModelFrameOnlyRels (FrameRel.allows allowNeg allowImp) (φ.stdTrans u)
  | _, .var _ _, _, _, _, _ => trivial
  | _, .top _, _, _, _, _ => trivial
  | _, .bot _, _, _, _, _ => by
    simp only [stdTrans, modelFrameOnlyRels_not, ModelFrameOnlyRels]
  | _, .inter φ ψ, h, _, _, u => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, modelFrameOnlyRels_inf]
    exact ⟨modelFrameOnlyRels_stdTrans φ h.1 u, modelFrameOnlyRels_stdTrans ψ h.2 u⟩
  | _, .union φ ψ, h, _, _, u => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, modelFrameOnlyRels_sup]
    exact ⟨modelFrameOnlyRels_stdTrans φ h.1 u, modelFrameOnlyRels_stdTrans ψ h.2 u⟩
  | .one, .prime β, h, _, _, u => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_relIFormula, true_and, and_true]
    exact modelFrameOnlyRels_stdTrans β h (.inr .zero)
  | .dual, .prime α, h, _, _, v => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_relIFormula, true_and, and_true]
    exact modelFrameOnlyRels_stdTrans α h (.inr .zero)
  | .one, .diaVert α, h, _, _, u => by
    simp only [stdTrans, modelFrameOnlyRels_ex, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_relRDiaFormula, true_and]
    exact modelFrameOnlyRels_stdTrans α h (.inr .zero)
  | .one, .bboxOne α, h, _, _, u => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_relRDiaFormula, true_and]
    exact modelFrameOnlyRels_stdTrans α h (.inr .zero)
  | .one, .boxMinus α, h, _, _, u => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_rBoxDoubleFormula, true_and]
    exact modelFrameOnlyRels_stdTrans α h (.inr .zero)
  | .one, .bnegPow β, h, _, _, u => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_rNegDoubleFormula]
    exact ⟨h.1, modelFrameOnlyRels_stdTrans β h.2 (.inr .zero)⟩
  | .one, .odot α η, h, _, _, u => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, modelFrameOnlyRels_ex, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_r111Formula]
    exact ⟨h.1.1, modelFrameOnlyRels_stdTrans α h.1.2 (.inr (.succ .zero)),
      modelFrameOnlyRels_stdTrans η h.2 (.inr .zero)⟩
  | .one, .impPow α η, h, _, _, u => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_r111Formula]
    exact ⟨⟨h.1.1, modelFrameOnlyRels_stdTrans α h.1.2 (.inr (.succ .zero))⟩,
      modelFrameOnlyRels_stdTrans η h.2 (.inr .zero)⟩
  | .dual, .diaMinus β, h, _, _, v => by
    simp only [stdTrans, modelFrameOnlyRels_ex, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_relRBoxFormula, true_and]
    exact modelFrameOnlyRels_stdTrans β h (.inr .zero)
  | .dual, .bboxDual β, h, _, _, v => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_relRBoxFormula, true_and]
    exact modelFrameOnlyRels_stdTrans β h (.inr .zero)
  | .dual, .boxVert β, h, _, _, v => by
    simp only [stdTrans, ModelFrameOnlyRels, modelFrameOnlyRels_frameToModel,
      frameOnlyRels_rDiaDoubleFormula, true_and]
    exact modelFrameOnlyRels_stdTrans β h (.inr .zero)
  | .dual, .tdown α, h, _, _, v => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, modelFrameOnlyRels_ex, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_relRNegFormula]
    exact ⟨h.1, modelFrameOnlyRels_stdTrans α h.2 (.inr .zero)⟩
  | .dual, .tright α β, h, _, _, v => by
    simp only [onlyOps, Bool.and_eq_true] at h
    simp only [stdTrans, modelFrameOnlyRels_ex, modelFrameOnlyRels_inf,
      modelFrameOnlyRels_frameToModel, frameOnlyRels_relTImpFormula]
    exact ⟨h.1.1, modelFrameOnlyRels_stdTrans α h.1.2 (.inr (.succ .zero)),
      modelFrameOnlyRels_stdTrans β h.2 (.inr .zero)⟩

end FragmentRestrictions

end Papers.arxiv_2503_12523
