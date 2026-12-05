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

public import Papers.arxiv_2503_12523.ResiduatedFrame

/-!
# Relational Models, Sorted Modal Companion, and Full Abstraction

This module formalizes Section 2.2.4, Theorem `\label{soundness for DfML}` (Section 2.3),
Section 3.1, and the syntactic translations and Full Abstraction Theorem of Section 3.3 of
*Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`).

## Main declarations

- `Papers.arxiv_2503_12523.DfMLModel`, `DfMLModel.sat`, `DfMLModel.cosat`,
  `DfMLModel.sat_eq_eval_extent`, `DfMLModel.cosat_eq_eval_intent`,
  `DfMLProof.sound_sortedFrame`: relational satisfaction and co-satisfaction for DfML
  (Table `\label{sat}`, Remark `\label{alternative sat}`) and frame soundness
  (Theorem `\label{soundness for DfML}`).
- `Papers.arxiv_2503_12523.SortedFormula`, `SortedModel`, `SortedFormula.evalSet`,
  `SortedSequent`: sorted residuated modal logic `L_s = (L₁, L_∂)` and its powerset semantics
  (Table `\label{sorted sat table}`).
- `Papers.arxiv_2503_12523.DfMLFormula.bullet`, `DfMLFormula.circ`,
  `DfMLFormula.allTranslations`, `DfMLFormula.allCotranslations`,
  `DfMLFormula.fullAbstraction`, `DfMLFormula.fullAbstraction_sequent`: syntactic translations
  `(·)^•` and `(·)^◦` (Table `\label{syntactic translation into sorted}`) and full abstraction
  (Theorem `\label{full abstraction of trans in sorted modal}`).

## Source correspondence

- `main.tex`: Table `\label{sat}`, Remark
  `\label{alternative sat}`, Theorem `\label{soundness for DfML}`, Section
  `\label{modal companions section}`, Table `\label{sorted sat table}`, Table
  `\label{syntactic translation into sorted}`, and Theorem
  `\label{full abstraction of trans in sorted modal}`.

## Formalization Notes

Theorem `\label{full abstraction of trans in sorted modal}` holds unconditionally across all DfML
formulas when the frame satisfies both quasi-seriality `(F0)` and smoothness `(F2)`
(`DfMLFormula.fullAbstraction`). Without `(F0)`, `∅` need not be Galois closed, so
`[[⊥^•]]_M = ∅` can differ from `[[⊥]]_N = closureOne F.I ∅` (and dually for `⊤^◦`); for
`⊥`/`⊤`-free formulas (`DfMLFormula.IsBotTopFree`), full abstraction holds under `(F2)` alone.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section RelationalDfMLSemantics

universe u

/-- A relational model `M = (F, V)` for DfML interprets propositional variables as Galois stable
sets in `ComplexAlgebra F` (`V¹(p) = (V p).extent`, `V^∂(p) = (V p).intent`). -/
@[ext] structure DfMLModel (F : SortedFrame.{u}) : Type u where
  /-- Galois-stable assignment `p ↦ (V¹(p), V^∂(p))`. -/
  val : ℕ → ComplexAlgebra F

namespace DfMLModel

variable {F : SortedFrame.{u}}

/-- Construct a `DfMLModel` from a family of Galois stable subsets of `F.Z₁`. -/
def ofStable (V : ℕ → Set F.Z₁) (hV : ∀ p, IsGaloisOne F.I (V p)) : DfMLModel F :=
  ⟨fun p ↦ ComplexAlgebra.ofGaloisOne (hV p)⟩

/-- Sort-`1` interpretation `V¹(p) ∈ G(Z₁)` of propositional variable `p`. -/
abbrev valOne (M : DfMLModel F) (p : ℕ) : Set F.Z₁ := (M.val p).extent

/-- Sort-`∂` co-interpretation `V^∂(p) = V¹(p)' ∈ G(Z_∂)` of propositional variable `p`. -/
abbrev valDual (M : DfMLModel F) (p : ℕ) : Set F.Z₂ := (M.val p).intent

@[simp] lemma ofStable_valOne (V : ℕ → Set F.Z₁) (hV : ∀ p, IsGaloisOne F.I (V p)) (p : ℕ) :
    (ofStable V hV).valOne p = V p := rfl

/-- Pair `(M.sat φ, M.cosat φ)` computed structurally on `φ : DfMLFormula`. -/
def satPair (M : DfMLModel F) : DfMLFormula → Set F.Z₁ × Set F.Z₂
  | .var i => (M.valOne i, polarOne F.I (M.valOne i))
  | .top => (Set.univ, polarOne F.I Set.univ)
  | .bot => (polarDual F.I Set.univ, Set.univ)
  | .and φ ψ =>
    let p := satPair M φ
    let q := satPair M ψ
    (p.1 ∩ q.1, polarOne F.I (p.1 ∩ q.1))
  | .or φ ψ =>
    let p := satPair M φ
    let q := satPair M ψ
    (polarDual F.I (p.2 ∩ q.2), p.2 ∩ q.2)
  | .box φ =>
    let p := satPair M φ
    (F.boxMinus p.1, polarOne F.I (F.boxMinus p.1))
  | .dia φ =>
    let p := satPair M φ
    (polarDual F.I (F.boxVert p.2), F.boxVert p.2)
  | .wn φ =>
    let p := satPair M φ
    (F.bnegPow p.2, polarOne F.I (F.bnegPow p.2))
  | .imp φ ψ =>
    let p := satPair M φ
    let q := satPair M ψ
    (F.impPow p.1 q.1, polarOne F.I (F.impPow p.1 q.1))

/-- Relational satisfaction set `[[φ]]_M = {x ∈ Z₁ | x ⊩ φ}` from Table `\label{sat}`. -/
def sat (M : DfMLModel F) (φ : DfMLFormula) : Set F.Z₁ := (satPair M φ).1

/-- Relational co-satisfaction (refutation) set `(|φ|)_M = {y ∈ Z_∂ | y ⊩^∂ φ}` from
Table `\label{sat}`. -/
def cosat (M : DfMLModel F) (φ : DfMLFormula) : Set F.Z₂ := (satPair M φ).2

@[simp] lemma sat_var (M : DfMLModel F) (i : ℕ) : M.sat (.var i) = M.valOne i := rfl
@[simp] lemma cosat_var (M : DfMLModel F) (i : ℕ) :
    M.cosat (.var i) = polarOne F.I (M.valOne i) := rfl
@[simp] lemma sat_top (M : DfMLModel F) : M.sat .top = Set.univ := rfl
@[simp] lemma cosat_top (M : DfMLModel F) : M.cosat .top = polarOne F.I Set.univ := rfl
@[simp] lemma cosat_bot (M : DfMLModel F) : M.cosat .bot = Set.univ := rfl
@[simp] lemma sat_bot (M : DfMLModel F) : M.sat .bot = polarDual F.I Set.univ := rfl
@[simp] lemma sat_and (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.sat (.and φ ψ) = M.sat φ ∩ M.sat ψ := rfl
@[simp] lemma cosat_and (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.cosat (.and φ ψ) = polarOne F.I (M.sat φ ∩ M.sat ψ) := rfl
@[simp] lemma cosat_or (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.cosat (.or φ ψ) = M.cosat φ ∩ M.cosat ψ := rfl
@[simp] lemma sat_or (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.sat (.or φ ψ) = polarDual F.I (M.cosat φ ∩ M.cosat ψ) := rfl
@[simp] lemma sat_box (M : DfMLModel F) (φ : DfMLFormula) :
    M.sat (.box φ) = F.boxMinus (M.sat φ) := rfl
@[simp] lemma cosat_box (M : DfMLModel F) (φ : DfMLFormula) :
    M.cosat (.box φ) = polarOne F.I (F.boxMinus (M.sat φ)) := rfl
@[simp] lemma cosat_dia (M : DfMLModel F) (φ : DfMLFormula) :
    M.cosat (.dia φ) = F.boxVert (M.cosat φ) := rfl
@[simp] lemma sat_dia (M : DfMLModel F) (φ : DfMLFormula) :
    M.sat (.dia φ) = polarDual F.I (F.boxVert (M.cosat φ)) := rfl
@[simp] lemma sat_wn (M : DfMLModel F) (φ : DfMLFormula) :
    M.sat (.wn φ) = F.bnegPow (M.cosat φ) := rfl
@[simp] lemma cosat_wn (M : DfMLModel F) (φ : DfMLFormula) :
    M.cosat (.wn φ) = polarOne F.I (F.bnegPow (M.cosat φ)) := rfl
@[simp] lemma sat_imp (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.sat (.imp φ ψ) = F.impPow (M.sat φ) (M.sat ψ) := rfl
@[simp] lemma cosat_imp (M : DfMLModel F) (φ ψ : DfMLFormula) :
    M.cosat (.imp φ ψ) = polarOne F.I (F.impPow (M.sat φ) (M.sat ψ)) := rfl

/-- Fundamental correspondence for relational DfML semantics on smooth frames: Table `\ref{sat}`
satisfaction and co-satisfaction coincide with algebraic evaluation in `ComplexAlgebra F`. -/
theorem sat_and_cosat_eq_eval (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula) :
    let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
    M.sat φ = (φ.eval M.val).extent ∧ M.cosat φ = (φ.eval M.val).intent := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  induction φ with
  | var i =>
    refine ⟨rfl, ?_⟩
    change polarOne F.I (M.val i).extent = (M.val i).intent
    rw [ComplexAlgebra.polarOne_extent]
  | top =>
    refine ⟨?_, ?_⟩
    · simp only [sat_top]
      change Set.univ = (⊤ : ComplexAlgebra F).extent
      exact ComplexAlgebra.extent_top.symm
    · simp only [cosat_top]
      change polarOne F.I Set.univ = (⊤ : ComplexAlgebra F).intent
      rw [← ComplexAlgebra.extent_top (F := F), ComplexAlgebra.polarOne_extent]
  | bot =>
    refine ⟨?_, ?_⟩
    · simp only [sat_bot]
      change polarDual F.I Set.univ = (⊥ : ComplexAlgebra F).extent
      rw [← polarOne_empty (I := F.I), ← closureOne_def, ← ComplexAlgebra.extent_bot (F := F)]
    · simp only [cosat_bot]
      change Set.univ = (⊥ : ComplexAlgebra F).intent
      rfl
  | and φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [sat_and, ih₁.1, ih₂.1]
      exact (ComplexAlgebra.extent_inf _ _).symm
    · simp only [cosat_and, ih₁.1, ih₂.1]
      change polarOne F.I ((φ.eval M.val).extent ∩ (ψ.eval M.val).extent) =
        (φ.eval M.val ⊓ ψ.eval M.val).intent
      rw [← ComplexAlgebra.extent_inf, ComplexAlgebra.polarOne_extent]
  | or φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [sat_or, ih₁.2, ih₂.2]
      change polarDual F.I ((φ.eval M.val).intent ∩ (ψ.eval M.val).intent) =
        (φ.eval M.val ⊔ ψ.eval M.val).extent
      rw [← ComplexAlgebra.polarOne_extent (φ.eval M.val),
        ← ComplexAlgebra.polarOne_extent (ψ.eval M.val), ComplexAlgebra.extent_sup,
        ← polarOne_union, closureOne_def]
    · simp only [cosat_or, ih₁.2, ih₂.2]
      exact (Concept.intent_max (φ.eval M.val).toConcept (ψ.eval M.val).toConcept).symm
  | box φ ih =>
    refine ⟨?_, ?_⟩
    · simp only [sat_box, ih.1]
      change F.boxMinus (φ.eval M.val).extent = (ComplexAlgebra.box (φ.eval M.val)).extent
      rw [ComplexAlgebra.extent_box,
        F.cBox_eq_boxMinus hF.2.1 (ComplexAlgebra.isGaloisOne_extent _)]
    · simp only [cosat_box, ih.1]
      change polarOne F.I (F.boxMinus (φ.eval M.val).extent) =
        (ComplexAlgebra.box (φ.eval M.val)).intent
      rw [← F.cBox_eq_boxMinus hF.2.1 (ComplexAlgebra.isGaloisOne_extent _),
        ← ComplexAlgebra.extent_box, ComplexAlgebra.polarOne_extent]
  | dia φ ih =>
    have hbox : F.boxVert (φ.eval M.val).intent =
        polarOne F.I (F.diaVert (polarDual F.I (φ.eval M.val).intent)) :=
      (F.polarOne_diaVert_polarDual_eq_boxVert hF.1 (ComplexAlgebra.isGaloisDual_intent _)).symm
    refine ⟨?_, ?_⟩
    · simp only [sat_dia, ih.2]
      rw [hbox, ComplexAlgebra.polarDual_intent, ← closureOne_def]
      rfl
    · simp only [cosat_dia, ih.2]
      change F.boxVert (φ.eval M.val).intent = (ComplexAlgebra.dia (φ.eval M.val)).intent
      rw [hbox, ComplexAlgebra.polarDual_intent, ← ComplexAlgebra.polarOne_extent,
        ComplexAlgebra.extent_dia]
      change polarOne F.I (F.diaVert (φ.eval M.val).extent) =
        polarOne F.I (closureOne F.I (F.diaVert (φ.eval M.val).extent))
      rw [polarOne_closureOne]
  | wn φ ih =>
    refine ⟨?_, ?_⟩
    · simp only [sat_wn, ih.2]
      change F.bnegPow (φ.eval M.val).intent = (ComplexAlgebra.wn (φ.eval M.val)).extent
      rw [ComplexAlgebra.extent_wn,
        F.bnegPow_eq_cWN_polarDual hF.2.2.1 (ComplexAlgebra.isGaloisDual_intent _),
        ComplexAlgebra.polarDual_intent]
    · simp only [cosat_wn, ih.2]
      change polarOne F.I (F.bnegPow (φ.eval M.val).intent) =
        (ComplexAlgebra.wn (φ.eval M.val)).intent
      rw [F.bnegPow_eq_cWN_polarDual hF.2.2.1 (ComplexAlgebra.isGaloisDual_intent _),
        ComplexAlgebra.polarDual_intent, ← ComplexAlgebra.extent_wn,
        ComplexAlgebra.polarOne_extent]
  | imp φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [sat_imp, ih₁.1, ih₂.1]
      change F.impPow (φ.eval M.val).extent (ψ.eval M.val).extent =
        (ComplexAlgebra.imp (φ.eval M.val) (ψ.eval M.val)).extent
      rw [ComplexAlgebra.extent_imp,
        F.cImp_eq_impPow hF.2.2.2 _ (ComplexAlgebra.isGaloisOne_extent _)]
    · simp only [cosat_imp, ih₁.1, ih₂.1]
      change polarOne F.I (F.impPow (φ.eval M.val).extent (ψ.eval M.val).extent) =
        (ComplexAlgebra.imp (φ.eval M.val) (ψ.eval M.val)).intent
      rw [← F.cImp_eq_impPow hF.2.2.2 _ (ComplexAlgebra.isGaloisOne_extent _),
        ← ComplexAlgebra.extent_imp, ComplexAlgebra.polarOne_extent]

theorem sat_eq_eval_extent (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula) :
    let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
    M.sat φ = (φ.eval M.val).extent := (M.sat_and_cosat_eq_eval hF φ).1

theorem cosat_eq_eval_intent (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula) :
    let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
    M.cosat φ = (φ.eval M.val).intent := (M.sat_and_cosat_eq_eval hF φ).2

/-- Galois duality between satisfaction and co-satisfaction on smooth frames. -/
theorem mem_sat_iff_polarDual_cosat (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula)
    (x : F.Z₁) : x ∈ M.sat φ ↔ ∀ y ∈ M.cosat φ, ¬ F.I x y := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  rw [M.sat_eq_eval_extent hF φ, M.cosat_eq_eval_intent hF φ,
    ← (φ.eval M.val).polarDual_intent, mem_polarDual_iff]

/-- Galois duality between co-satisfaction and satisfaction on smooth frames. -/
theorem mem_cosat_iff_polarOne_sat (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula)
    (y : F.Z₂) : y ∈ M.cosat φ ↔ ∀ x ∈ M.sat φ, ¬ F.I x y := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  rw [M.sat_eq_eval_extent hF φ, M.cosat_eq_eval_intent hF φ,
    ← (φ.eval M.val).polarOne_extent, mem_polarOne_iff]

/-- Remark `\label{alternative sat}` for implication:
`x ∈ M.sat (φ ↣ ψ) ↔ ∀ u ∈ M.sat φ, ∀ y ∈ M.cosat ψ, F.T' x u y`. -/
theorem mem_sat_imp_iff_T' (hF : F.IsSmooth) (M : DfMLModel F) (φ ψ : DfMLFormula) (x : F.Z₁) :
    x ∈ M.sat (.imp φ ψ) ↔ ∀ u ∈ M.sat φ, ∀ y ∈ M.cosat ψ, F.T' x u y := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  rw [M.sat_eq_eval_extent hF (.imp φ ψ), M.sat_eq_eval_extent hF φ,
    M.cosat_eq_eval_intent hF ψ]
  change x ∈ (ComplexAlgebra.imp (φ.eval M.val) (ψ.eval M.val)).extent ↔ _
  rw [ComplexAlgebra.extent_imp, F.mem_cImp_iff_T', ComplexAlgebra.polarOne_extent]
  exact ⟨fun h u hu y hy ↦ h u y hu hy, fun h u y hu hy ↦ h u hu y hy⟩

/-- Remark `\label{alternative sat}` for weak negation:
`x ∈ M.sat (▼ φ) ↔ ∀ z ∈ M.sat φ, F.RNeg' x z`. -/
theorem mem_sat_wn_iff_RNeg' (hF : F.IsSmooth) (M : DfMLModel F) (φ : DfMLFormula) (x : F.Z₁) :
    x ∈ M.sat (.wn φ) ↔ ∀ z ∈ M.sat φ, F.RNeg' x z := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  rw [M.sat_eq_eval_extent hF (.wn φ), M.sat_eq_eval_extent hF φ]
  change x ∈ (ComplexAlgebra.wn (φ.eval M.val)).extent ↔ _
  rw [ComplexAlgebra.extent_wn, F.mem_cWN_iff_RNeg']

end DfMLModel

/-- Frame validity of a DfML sequent `s` on a sorted frame `F`. -/
def DfMLSequent.ValidOnFrame (s : DfMLSequent) (F : SortedFrame.{u}) : Prop :=
  ∀ M : DfMLModel F, M.sat s.ant ⊆ M.sat s.cons

@[simp, grind =] lemma DfMLSequent.validOnFrame_iff (s : DfMLSequent) (F : SortedFrame.{u}) :
    s.ValidOnFrame F ↔ ∀ M : DfMLModel F, M.sat s.ant ⊆ M.sat s.cons := Iff.rfl

/-- Theorem `Soundness of DfML`: any sequent provable in `DfMLProof`
is valid in every smooth sorted frame (and in particular every Table 2 / extended frame). -/
theorem DfMLProof.sound_sortedFrame {φ ψ : DfMLFormula} (h : DfMLProof φ ψ)
    (F : SortedFrame.{u}) (hF : F.IsSmooth) :
    (DfMLSequent.mk φ ψ).ValidOnFrame F := by
  intro M
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF
  rw [DfMLModel.sat_eq_eval_extent hF M φ, DfMLModel.sat_eq_eval_extent hF M ψ]
  exact ComplexAlgebra.le_iff_extent.mp (h.sound_modalLattice (ComplexAlgebra F) M.val)

end RelationalDfMLSemantics

section SortedModalCompanion

universe u

/-- Syntax of the sorted residuated modal companion logic `L_s = (L₁, L_∂)`
(Section `\label{modal companions section}`). -/
inductive SortedFormula : FrameSort → Type
  | var (s : FrameSort) (i : ℕ) : SortedFormula s
  | top (s : FrameSort) : SortedFormula s
  | bot (s : FrameSort) : SortedFormula s
  | inter {s : FrameSort} (φ ψ : SortedFormula s) : SortedFormula s
  | union {s : FrameSort} (φ ψ : SortedFormula s) : SortedFormula s
  | prime {s : FrameSort} (φ : SortedFormula s.flip) : SortedFormula s
  | diaVert (α : SortedFormula .one) : SortedFormula .one
  | bboxOne (α : SortedFormula .one) : SortedFormula .one
  | boxMinus (α : SortedFormula .one) : SortedFormula .one
  | bnegPow (β : SortedFormula .dual) : SortedFormula .one
  | odot (α η : SortedFormula .one) : SortedFormula .one
  | impPow (α η : SortedFormula .one) : SortedFormula .one
  | diaMinus (β : SortedFormula .dual) : SortedFormula .dual
  | bboxDual (β : SortedFormula .dual) : SortedFormula .dual
  | boxVert (β : SortedFormula .dual) : SortedFormula .dual
  | tdown (α : SortedFormula .one) : SortedFormula .dual
  | tright (α : SortedFormula .one) (β : SortedFormula .dual) : SortedFormula .dual
  deriving DecidableEq, Repr

namespace SortedFormula

/-- Double-priming (Galois closure) operation `φ''` at sort `s`. -/
def closure : ∀ {s : FrameSort}, SortedFormula s → SortedFormula s
  | .one, α => .prime (.prime α)
  | .dual, β => .prime (.prime β)

lemma closure_one (α : SortedFormula .one) :
    closure α = .prime (s := .one) (.prime (s := .dual) α) := rfl

lemma closure_dual (β : SortedFormula .dual) :
    closure β = .prime (s := .dual) (.prime (s := .one) β) := rfl

/-- Syntactic predicate asserting that a sorted formula has no `.bot` or `.top`. -/
@[simp] def IsBotTopFree : ∀ {s : FrameSort}, SortedFormula s → Prop
  | _, .var _ _ => True
  | _, .top _ => False
  | _, .bot _ => False
  | _, .inter φ ψ => φ.IsBotTopFree ∧ ψ.IsBotTopFree
  | _, .union φ ψ => φ.IsBotTopFree ∧ ψ.IsBotTopFree
  | _, .prime φ => φ.IsBotTopFree
  | _, .diaVert α => α.IsBotTopFree
  | _, .bboxOne α => α.IsBotTopFree
  | _, .boxMinus α => α.IsBotTopFree
  | _, .bnegPow β => β.IsBotTopFree
  | _, .odot α η => α.IsBotTopFree ∧ η.IsBotTopFree
  | _, .impPow α η => α.IsBotTopFree ∧ η.IsBotTopFree
  | _, .diaMinus β => β.IsBotTopFree
  | _, .bboxDual β => β.IsBotTopFree
  | _, .boxVert β => β.IsBotTopFree
  | _, .tdown α => α.IsBotTopFree
  | _, .tright α β => α.IsBotTopFree ∧ β.IsBotTopFree

end SortedFormula

/-- A sorted model `M = (F, V₁, V_∂)` assigns arbitrary subsets of `Z₁` and `Z_∂` to variables
of sort `1` and `∂`. -/
@[ext] structure SortedModel (F : SortedFrame.{u}) : Type u where
  /-- Assignment of sort-`1` variables `Pᵢ`. -/
  valOne : ℕ → Set F.Z₁
  /-- Assignment of sort-`∂` variables `P^i`. -/
  valDual : ℕ → Set F.Z₂

namespace SortedModel

variable {F : SortedFrame.{u}}

/-- Interpretation of propositional variable `(s, i)` in `M`. -/
def valAt (M : SortedModel F) : ∀ s : FrameSort, ℕ → Set (F.carrier s)
  | .one, i => M.valOne i
  | .dual, i => M.valDual i

@[simp] lemma valAt_one (M : SortedModel F) (i : ℕ) : M.valAt .one i = M.valOne i := rfl
@[simp] lemma valAt_dual (M : SortedModel F) (i : ℕ) : M.valAt .dual i = M.valDual i := rfl

end SortedModel

namespace SortedFormula

variable {F : SortedFrame.{u}}

/-- Sorted powerset interpretation `[[α]]_M ⊆ Z₁` / `(|β|)_M ⊆ Z_∂` from
Table `\label{sorted sat table}`. -/
def evalSet (M : SortedModel F) : ∀ {s : FrameSort}, SortedFormula s → Set (F.carrier s)
  | .one, .var .one i => M.valOne i
  | .dual, .var .dual i => M.valDual i
  | .one, .top _ => Set.univ
  | .dual, .top _ => Set.univ
  | .one, .bot _ => ∅
  | .dual, .bot _ => ∅
  | .one, .inter α η => evalSet M α ∩ evalSet M η
  | .dual, .inter β δ => evalSet M β ∩ evalSet M δ
  | .one, .union α η => evalSet M α ∪ evalSet M η
  | .dual, .union β δ => evalSet M β ∪ evalSet M δ
  | .one, .prime β => polarDual F.I (evalSet M β)
  | .dual, .prime α => polarOne F.I (evalSet M α)
  | .one, .diaVert α => F.diaVert (evalSet M α)
  | .one, .bboxOne α => F.bboxOne (evalSet M α)
  | .one, .boxMinus α => F.boxMinus (evalSet M α)
  | .one, .bnegPow β => F.bnegPow (evalSet M β)
  | .one, .odot α η => F.odot (evalSet M α) (evalSet M η)
  | .one, .impPow α η => F.impPow (evalSet M α) (evalSet M η)
  | .dual, .diaMinus β => F.diaMinus (evalSet M β)
  | .dual, .bboxDual β => F.bboxDual (evalSet M β)
  | .dual, .boxVert β => F.boxVert (evalSet M β)
  | .dual, .tdown α => F.tdown (evalSet M α)
  | .dual, .tright α β => F.tright (evalSet M α) (evalSet M β)

@[simp] lemma evalSet_var_one (M : SortedModel F) (i : ℕ) :
    evalSet M (.var .one i) = M.valOne i := rfl
@[simp] lemma evalSet_var_dual (M : SortedModel F) (i : ℕ) :
    evalSet M (.var .dual i) = M.valDual i := rfl
@[simp] lemma evalSet_top (M : SortedModel F) (s : FrameSort) :
    evalSet M (.top s) = Set.univ := by cases s <;> rfl
@[simp] lemma evalSet_bot (M : SortedModel F) (s : FrameSort) :
    evalSet M (.bot s) = ∅ := by cases s <;> rfl
@[simp] lemma evalSet_inter (M : SortedModel F) {s : FrameSort} (φ ψ : SortedFormula s) :
    evalSet M (.inter φ ψ) = evalSet M φ ∩ evalSet M ψ := by cases s <;> rfl
@[simp] lemma evalSet_union (M : SortedModel F) {s : FrameSort} (φ ψ : SortedFormula s) :
    evalSet M (.union φ ψ) = evalSet M φ ∪ evalSet M ψ := by cases s <;> rfl
@[simp] lemma evalSet_prime_one (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.prime (s := .one) β) = polarDual F.I (evalSet M β) := rfl
@[simp] lemma evalSet_prime_dual (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.prime (s := .dual) α) = polarOne F.I (evalSet M α) := rfl
@[simp] lemma evalSet_closure_one (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (closure α) = closureOne F.I (evalSet M α) := rfl
@[simp] lemma evalSet_closure_dual (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (closure β) = closureDual F.I (evalSet M β) := rfl
@[simp] lemma evalSet_diaVert (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.diaVert α) = F.diaVert (evalSet M α) := rfl
@[simp] lemma evalSet_bboxOne (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.bboxOne α) = F.bboxOne (evalSet M α) := rfl
@[simp] lemma evalSet_boxMinus (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.boxMinus α) = F.boxMinus (evalSet M α) := rfl
@[simp] lemma evalSet_bnegPow (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.bnegPow β) = F.bnegPow (evalSet M β) := rfl
@[simp] lemma evalSet_odot (M : SortedModel F) (α η : SortedFormula .one) :
    evalSet M (.odot α η) = F.odot (evalSet M α) (evalSet M η) := rfl
@[simp] lemma evalSet_impPow (M : SortedModel F) (α η : SortedFormula .one) :
    evalSet M (.impPow α η) = F.impPow (evalSet M α) (evalSet M η) := rfl
@[simp] lemma evalSet_diaMinus (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.diaMinus β) = F.diaMinus (evalSet M β) := rfl
@[simp] lemma evalSet_bboxDual (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.bboxDual β) = F.bboxDual (evalSet M β) := rfl
@[simp] lemma evalSet_boxVert (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.boxVert β) = F.boxVert (evalSet M β) := rfl
@[simp] lemma evalSet_tdown (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.tdown α) = F.tdown (evalSet M α) := rfl
@[simp] lemma evalSet_tright (M : SortedModel F) (α : SortedFormula .one)
    (β : SortedFormula .dual) :
    evalSet M (.tright α β) = F.tright (evalSet M α) (evalSet M β) := rfl

lemma evalSet_prime_eq_galoisAt_one (M : SortedModel F) (β : SortedFormula .dual) :
    evalSet M (.prime (s := .one) β) = galoisAt (Z := F.carrier) F.I .dual (evalSet M β) := rfl

lemma evalSet_prime_eq_galoisAt_dual (M : SortedModel F) (α : SortedFormula .one) :
    evalSet M (.prime (s := .dual) α) = galoisAt (Z := F.carrier) F.I .one (evalSet M α) := rfl

lemma evalSet_closure_eq_closureAt (M : SortedModel F) {s : FrameSort} (φ : SortedFormula s) :
    evalSet M (closure φ) = closureAt (Z := F.carrier) F.I s (evalSet M φ) := by
  cases s <;> rfl

end SortedFormula

/-- A sorted modal sequent `φ ≤_s ψ` of sort `s ∈ {1, ∂}`. -/
@[ext] structure SortedSequent (s : FrameSort) : Type where
  /-- Antecedent sorted formula. -/
  ant : SortedFormula s
  /-- Consequent sorted formula. -/
  cons : SortedFormula s
  deriving DecidableEq, Repr

/-- Validity of a sorted modal sequent in a sorted model `M`. -/
def SortedSequent.ValidInModel {s : FrameSort} (seq : SortedSequent s)
    {F : SortedFrame.{u}} (M : SortedModel F) : Prop :=
  seq.ant.evalSet M ⊆ seq.cons.evalSet M

@[simp, grind =] lemma SortedSequent.validInModel_iff {s : FrameSort} (seq : SortedSequent s)
    {F : SortedFrame.{u}} (M : SortedModel F) :
    seq.ValidInModel M ↔ seq.ant.evalSet M ⊆ seq.cons.evalSet M := Iff.rfl

end SortedModalCompanion

section FullAbstractionTranslation

universe u

namespace DfMLFormula

/-- Syntactic predicate asserting that a `DfMLFormula` contains no `.top` or `.bot`. -/
@[simp] def IsBotTopFree : DfMLFormula → Prop
  | .var _ => True
  | .top => False
  | .bot => False
  | .and φ ψ => φ.IsBotTopFree ∧ ψ.IsBotTopFree
  | .or φ ψ => φ.IsBotTopFree ∧ ψ.IsBotTopFree
  | .box φ => φ.IsBotTopFree
  | .dia φ => φ.IsBotTopFree
  | .wn φ => φ.IsBotTopFree
  | .imp φ ψ => φ.IsBotTopFree ∧ ψ.IsBotTopFree

mutual
  /-- Canonical syntactic translation `φ^• ∈ L₁`
  (Table `\label{syntactic translation into sorted}`). -/
  def bullet : DfMLFormula → SortedFormula .one
    | .var i => .closure (.var .one i)
    | .top => .top .one
    | .bot => .bot .one
    | .and φ ψ => .inter φ.bullet ψ.bullet
    | .or φ ψ => .closure (.union φ.bullet ψ.bullet)
    | .box φ => .prime (.diaMinus φ.circ)
    | .dia φ => .closure (.diaVert φ.bullet)
    | .wn φ => .prime (.tdown φ.bullet)
    | .imp φ ψ => .prime (.tright φ.bullet ψ.circ)

  /-- Canonical syntactic co-translation `φ^∘ ∈ L_∂`
  (Table `\label{syntactic translation into sorted}`). -/
  def circ : DfMLFormula → SortedFormula .dual
    | .var i => .prime (.var .one i)
    | .top => .bot .dual
    | .bot => .top .dual
    | .and φ ψ => .closure (.union φ.circ ψ.circ)
    | .or φ ψ => .inter φ.circ ψ.circ
    | .box φ => .closure (.diaMinus φ.circ)
    | .dia φ => .prime (.diaVert φ.bullet)
    | .wn φ => .closure (.tdown φ.bullet)
    | .imp φ ψ => .closure (.tright φ.bullet ψ.circ)
end

mutual
  /-- Finite list of all equivalent translations `φ^• ∈ L₁` allowed by
  Table `\label{syntactic translation into sorted}` (including box-restricted and `↣` forms). -/
  def allTranslations : DfMLFormula → List (SortedFormula .one)
    | .var i => [.closure (.var .one i)]
    | .top => [.top .one]
    | .bot => [.bot .one]
    | .and φ ψ =>
      (allTranslations φ).flatMap fun α ↦ (allTranslations ψ).map fun η ↦ .inter α η
    | .or φ ψ =>
      (allTranslations φ).flatMap fun α ↦ (allTranslations ψ).map fun η ↦ .closure (.union α η)
    | .box φ =>
      ((allCotranslations φ).map fun β ↦ .prime (.diaMinus β)) ++
        ((allTranslations φ).map fun α ↦ .boxMinus α)
    | .dia φ => (allTranslations φ).map fun α ↦ .closure (.diaVert α)
    | .wn φ =>
      ((allTranslations φ).map fun α ↦ .prime (.tdown α)) ++
        ((allCotranslations φ).map fun β ↦ .bnegPow β)
    | .imp φ ψ =>
      ((allTranslations φ).flatMap fun α ↦
        (allCotranslations ψ).map fun β ↦ .prime (.tright α β)) ++
      ((allTranslations φ).flatMap fun α ↦ (allTranslations ψ).map fun η ↦ .impPow α η)

  /-- Finite list of all equivalent co-translations `φ^∘ ∈ L_∂` allowed by
  Table `\label{syntactic translation into sorted}`. -/
  def allCotranslations : DfMLFormula → List (SortedFormula .dual)
    | .var i => [.prime (.var .one i)]
    | .top => [.bot .dual]
    | .bot => [.top .dual]
    | .and φ ψ =>
      (allCotranslations φ).flatMap fun β ↦ (allCotranslations ψ).map fun δ ↦
        .closure (.union β δ)
    | .or φ ψ =>
      (allCotranslations φ).flatMap fun β ↦ (allCotranslations ψ).map fun δ ↦ .inter β δ
    | .box φ => (allCotranslations φ).map fun β ↦ .closure (.diaMinus β)
    | .dia φ =>
      ((allTranslations φ).map fun α ↦ .prime (.diaVert α)) ++
        ((allCotranslations φ).map fun β ↦ .boxVert β)
    | .wn φ => (allTranslations φ).map fun α ↦ .closure (.tdown α)
    | .imp φ ψ =>
      (allTranslations φ).flatMap fun α ↦ (allCotranslations ψ).map fun β ↦
        .closure (.tright α β)
end

private lemma bullet_and_circ_mem_all (φ : DfMLFormula) :
    φ.bullet ∈ φ.allTranslations ∧ φ.circ ∈ φ.allCotranslations := by
  induction φ with
  | var i => simp [bullet, circ, allTranslations, allCotranslations]
  | top | bot => simp [bullet, circ, allTranslations, allCotranslations]
  | and φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations, List.mem_flatMap]
      exact ⟨φ.bullet, ih₁.1, List.mem_map.mpr ⟨ψ.bullet, ih₂.1, rfl⟩⟩
    · rw [circ, allCotranslations, List.mem_flatMap]
      exact ⟨φ.circ, ih₁.2, List.mem_map.mpr ⟨ψ.circ, ih₂.2, rfl⟩⟩
  | or φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations, List.mem_flatMap]
      exact ⟨φ.bullet, ih₁.1, List.mem_map.mpr ⟨ψ.bullet, ih₂.1, rfl⟩⟩
    · rw [circ, allCotranslations, List.mem_flatMap]
      exact ⟨φ.circ, ih₁.2, List.mem_map.mpr ⟨ψ.circ, ih₂.2, rfl⟩⟩
  | box φ ih =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨φ.circ, ih.2, rfl⟩)
    · rw [circ, allCotranslations]
      exact List.mem_map.mpr ⟨φ.circ, ih.2, rfl⟩
  | dia φ ih =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations]
      exact List.mem_map.mpr ⟨φ.bullet, ih.1, rfl⟩
    · rw [circ, allCotranslations, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨φ.bullet, ih.1, rfl⟩)
  | wn φ ih =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨φ.bullet, ih.1, rfl⟩)
    · rw [circ, allCotranslations]
      exact List.mem_map.mpr ⟨φ.bullet, ih.1, rfl⟩
  | imp φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [bullet, allTranslations, List.mem_append, List.mem_flatMap]
      exact .inl ⟨φ.bullet, ih₁.1, List.mem_map.mpr ⟨ψ.circ, ih₂.2, rfl⟩⟩
    · rw [circ, allCotranslations, List.mem_flatMap]
      exact ⟨φ.bullet, ih₁.1, List.mem_map.mpr ⟨ψ.circ, ih₂.2, rfl⟩⟩

theorem bullet_mem_allTranslations (φ : DfMLFormula) : φ.bullet ∈ φ.allTranslations :=
  (bullet_and_circ_mem_all φ).1

theorem circ_mem_allCotranslations (φ : DfMLFormula) : φ.circ ∈ φ.allCotranslations :=
  (bullet_and_circ_mem_all φ).2

end DfMLFormula

/-- Induced DfML model `N = (F, V̄)` of a sorted model `M = (F, V₁, V_∂)` given by setting
`V̄¹(pᵢ) = V₁(Pᵢ)''` (Section `\label{lang section}`). -/
def SortedModel.toDfMLModel {F : SortedFrame.{u}} (M : SortedModel F) : DfMLModel F :=
  DfMLModel.ofStable (fun p ↦ closureOne F.I (M.valOne p))
    (fun p ↦ isGaloisOne_closureOne (M.valOne p))

@[simp] lemma SortedModel.toDfMLModel_valOne {F : SortedFrame.{u}} (M : SortedModel F) (p : ℕ) :
    M.toDfMLModel.valOne p = closureOne F.I (M.valOne p) := rfl

namespace DfMLFormula

variable {F : SortedFrame.{u}}

private lemma allTranslations_sound_aux (hF2 : F.IsSmooth) (M : SortedModel F) (φ : DfMLFormula)
    (hguard : φ.IsBotTopFree ∨ F.IsQuasiSerial) :
    (∀ α ∈ φ.allTranslations, α.evalSet M = M.toDfMLModel.sat φ) ∧
    (∀ β ∈ φ.allCotranslations, β.evalSet M = M.toDfMLModel.cosat φ) := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF2
  induction φ with
  | var i =>
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_singleton] at hα; subst hα
      simp [closureOne_def]
    · simp only [allCotranslations, List.mem_singleton] at hβ; subst hβ; simp
  | top =>
    have hF0 : F.IsQuasiSerial := hguard.resolve_left id
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_singleton] at hα; subst hα; simp
    · simp only [allCotranslations, List.mem_singleton] at hβ; subst hβ
      simp only [SortedFormula.evalSet_bot, DfMLModel.cosat_top]
      change ∅ = (⊥ : GaloisDual F.I).extent
      rw [eq_comm]
      exact (galoisDual_bot_extent_eq_empty_iff (I := F.I)).mpr hF0.2
  | bot =>
    have hF0 : F.IsQuasiSerial := hguard.resolve_left id
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_singleton] at hα; subst hα
      simp only [SortedFormula.evalSet_bot, DfMLModel.sat_bot]
      change ∅ = (⊥ : GaloisOne F.I).extent
      rw [eq_comm]
      exact (galoisOne_bot_extent_eq_empty_iff (I := F.I)).mpr hF0.1
    · simp only [allCotranslations, List.mem_singleton] at hβ; subst hβ; simp
  | and φ ψ ih₁ ih₂ =>
    have ihφ := ih₁ (hguard.imp And.left id)
    have ihψ := ih₂ (hguard.imp And.right id)
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_flatMap, List.mem_map] at hα
      rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
      simp [ihφ.1 α₁ hα₁, ihψ.1 α₂ hα₂]
    · simp only [allCotranslations, List.mem_flatMap, List.mem_map] at hβ
      rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
      simp only [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_union,
        ihφ.2 β₁ hβ₁, ihψ.2 β₂ hβ₂]
      rw [DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel φ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel ψ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel (.and φ ψ)]
      change closureDual F.I
          ((φ.eval M.toDfMLModel.val).intent ∪ (ψ.eval M.toDfMLModel.val).intent) =
        (φ.eval M.toDfMLModel.val ⊓ ψ.eval M.toDfMLModel.val).intent
      rw [← (φ.eval M.toDfMLModel.val ⊓ ψ.eval M.toDfMLModel.val).polarOne_extent,
        ComplexAlgebra.extent_inf,
        polarOne_inter_of_isGaloisOne (ComplexAlgebra.isGaloisOne_extent _)
          (ComplexAlgebra.isGaloisOne_extent _),
        ComplexAlgebra.polarOne_extent, ComplexAlgebra.polarOne_extent]
  | or φ ψ ih₁ ih₂ =>
    have ihφ := ih₁ (hguard.imp And.left id)
    have ihψ := ih₂ (hguard.imp And.right id)
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_flatMap, List.mem_map] at hα
      rcases hα with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
      simp only [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_union,
        ihφ.1 α₁ hα₁, ihψ.1 α₂ hα₂]
      rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
        DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel ψ,
        DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel (.or φ ψ)]
      change closureOne F.I
          ((φ.eval M.toDfMLModel.val).extent ∪ (ψ.eval M.toDfMLModel.val).extent) =
        (φ.eval M.toDfMLModel.val ⊔ ψ.eval M.toDfMLModel.val).extent
      exact (ComplexAlgebra.extent_sup _ _).symm
    · simp only [allCotranslations, List.mem_flatMap, List.mem_map] at hβ
      rcases hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
      simp [ihφ.2 β₁ hβ₁, ihψ.2 β₂ hβ₂]
  | box φ ih =>
    have ihφ := ih hguard
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_append, List.mem_map] at hα
      rcases hα with ⟨β, hβ, rfl⟩ | ⟨α', hα', rfl⟩
      · simp only [SortedFormula.evalSet_prime_one, SortedFormula.evalSet_diaMinus, ihφ.2 β hβ]
        rw [DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel φ,
          DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel (.box φ)]
        change polarDual F.I (F.diaMinus (φ.eval M.toDfMLModel.val).intent) =
          (ComplexAlgebra.box (φ.eval M.toDfMLModel.val)).extent
        rw [ComplexAlgebra.extent_box]
        change polarDual F.I (F.diaMinus (φ.eval M.toDfMLModel.val).intent) =
          polarDual F.I (F.diaMinus (polarOne F.I (φ.eval M.toDfMLModel.val).extent))
        rw [ComplexAlgebra.polarOne_extent]
      · simp [ihφ.1 α' hα']
    · simp only [allCotranslations, List.mem_map] at hβ
      rcases hβ with ⟨β', hβ', rfl⟩
      simp only [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_diaMinus, ihφ.2 β' hβ']
      rw [DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel φ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel (.box φ)]
      change closureDual F.I (F.diaMinus (φ.eval M.toDfMLModel.val).intent) =
        (ComplexAlgebra.box (φ.eval M.toDfMLModel.val)).intent
      rw [← (ComplexAlgebra.box (φ.eval M.toDfMLModel.val)).polarOne_extent,
        ComplexAlgebra.extent_box]
      change polarOne F.I (polarDual F.I (F.diaMinus (φ.eval M.toDfMLModel.val).intent)) =
        polarOne F.I (polarDual F.I (F.diaMinus (polarOne F.I (φ.eval M.toDfMLModel.val).extent)))
      rw [ComplexAlgebra.polarOne_extent]
  | dia φ ih =>
    have ihφ := ih hguard
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_map] at hα
      rcases hα with ⟨α', hα', rfl⟩
      simp only [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_diaVert, ihφ.1 α' hα']
      rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
        DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel (.dia φ)]
      rfl
    · simp only [allCotranslations, List.mem_append, List.mem_map] at hβ
      rcases hβ with ⟨α', hα', rfl⟩ | ⟨β', hβ', rfl⟩
      · simp only [SortedFormula.evalSet_prime_dual, SortedFormula.evalSet_diaVert, ihφ.1 α' hα']
        rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
          DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel (.dia φ)]
        change polarOne F.I (F.diaVert (φ.eval M.toDfMLModel.val).extent) =
          (ComplexAlgebra.dia (φ.eval M.toDfMLModel.val)).intent
        rw [← (ComplexAlgebra.dia (φ.eval M.toDfMLModel.val)).polarOne_extent,
          ComplexAlgebra.extent_dia]
        change polarOne F.I (F.diaVert (φ.eval M.toDfMLModel.val).extent) =
          polarOne F.I (closureOne F.I (F.diaVert (φ.eval M.toDfMLModel.val).extent))
        rw [polarOne_closureOne]
      · simp [ihφ.2 β' hβ']
  | wn φ ih =>
    have ihφ := ih hguard
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_append, List.mem_map] at hα
      rcases hα with ⟨α', hα', rfl⟩ | ⟨β', hβ', rfl⟩
      · simp only [SortedFormula.evalSet_prime_one, SortedFormula.evalSet_tdown, ihφ.1 α' hα']
        rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
          DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel (.wn φ)]
        rfl
      · simp [ihφ.2 β' hβ']
    · simp only [allCotranslations, List.mem_map] at hβ
      rcases hβ with ⟨α', hα', rfl⟩
      simp only [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_tdown, ihφ.1 α' hα']
      rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel (.wn φ)]
      change closureDual F.I (F.tdown (φ.eval M.toDfMLModel.val).extent) =
        (ComplexAlgebra.wn (φ.eval M.toDfMLModel.val)).intent
      rw [← (ComplexAlgebra.wn (φ.eval M.toDfMLModel.val)).polarOne_extent,
        ComplexAlgebra.extent_wn]
      rfl
  | imp φ ψ ih₁ ih₂ =>
    have ihφ := ih₁ (hguard.imp And.left id)
    have ihψ := ih₂ (hguard.imp And.right id)
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · simp only [allTranslations, List.mem_append, List.mem_flatMap, List.mem_map] at hα
      rcases hα with ⟨α', hα', β', hβ', rfl⟩ | ⟨α₁, hα₁, α₂, hα₂, rfl⟩
      · simp only [SortedFormula.evalSet_prime_one, SortedFormula.evalSet_tright,
          ihφ.1 α' hα', ihψ.2 β' hβ']
        rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
          DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel ψ,
          DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel (.imp φ ψ)]
        change polarDual F.I
            (F.tright (φ.eval M.toDfMLModel.val).extent (ψ.eval M.toDfMLModel.val).intent) =
          (ComplexAlgebra.imp (φ.eval M.toDfMLModel.val) (ψ.eval M.toDfMLModel.val)).extent
        rw [ComplexAlgebra.extent_imp]
        change polarDual F.I
            (F.tright (φ.eval M.toDfMLModel.val).extent (ψ.eval M.toDfMLModel.val).intent) =
          polarDual F.I (F.tright (φ.eval M.toDfMLModel.val).extent
            (polarOne F.I (ψ.eval M.toDfMLModel.val).extent))
        rw [ComplexAlgebra.polarOne_extent]
      · simp [ihφ.1 α₁ hα₁, ihψ.1 α₂ hα₂]
    · simp only [allCotranslations, List.mem_flatMap, List.mem_map] at hβ
      rcases hβ with ⟨α', hα', β', hβ', rfl⟩
      simp only [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_tright,
        ihφ.1 α' hα', ihψ.2 β' hβ']
      rw [DfMLModel.sat_eq_eval_extent hF2 M.toDfMLModel φ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel ψ,
        DfMLModel.cosat_eq_eval_intent hF2 M.toDfMLModel (.imp φ ψ)]
      change closureDual F.I
          (F.tright (φ.eval M.toDfMLModel.val).extent (ψ.eval M.toDfMLModel.val).intent) =
        (ComplexAlgebra.imp (φ.eval M.toDfMLModel.val) (ψ.eval M.toDfMLModel.val)).intent
      rw [← (ComplexAlgebra.imp (φ.eval M.toDfMLModel.val)
          (ψ.eval M.toDfMLModel.val)).polarOne_extent,
        ComplexAlgebra.extent_imp]
      change polarOne F.I (polarDual F.I
          (F.tright (φ.eval M.toDfMLModel.val).extent (ψ.eval M.toDfMLModel.val).intent)) =
        polarOne F.I (polarDual F.I (F.tright (φ.eval M.toDfMLModel.val).extent
          (polarOne F.I (ψ.eval M.toDfMLModel.val).extent)))
      rw [ComplexAlgebra.polarOne_extent]

/-- Generalized full abstraction over all translation choices in
Table `\label{syntactic translation into sorted}`, assuming `(F0)` (`F.IsQuasiSerial`) and
`(F2)` (`F.IsSmooth`). -/
theorem allTranslations_sound_of_isQuasiSerial_isSmooth (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth)
    (M : SortedModel F) (φ : DfMLFormula) :
    (∀ α ∈ φ.allTranslations, α.evalSet M = M.toDfMLModel.sat φ) ∧
    (∀ β ∈ φ.allCotranslations, β.evalSet M = M.toDfMLModel.cosat φ) :=
  allTranslations_sound_aux hF2 M φ (Or.inr hF0)

/-- Without `(F0)`, full abstraction holds under `(F2)` (`F.IsSmooth`) for every `⊥`/`⊤`-free
DfML formula (`DfMLFormula.IsBotTopFree`). -/
theorem allTranslations_sound_of_isSmooth_botTopFree (hF2 : F.IsSmooth) (M : SortedModel F)
    {φ : DfMLFormula} (hbt : φ.IsBotTopFree) :
    (∀ α ∈ φ.allTranslations, α.evalSet M = M.toDfMLModel.sat φ) ∧
    (∀ β ∈ φ.allCotranslations, β.evalSet M = M.toDfMLModel.cosat φ) :=
  allTranslations_sound_aux hF2 M φ (Or.inl hbt)

/-- Theorem `Full Abstraction`: for every
quasi-serial smooth frame `F`, any `SortedModel F`, and any `φ : DfMLFormula`,
`(1)` `φ^•`, `N.sat φ`, `(φ^∘)'`, and `φ^•''` coincide;
`(2)` `φ^∘`, `N.cosat φ`, `(φ^•)'`, and `φ^∘''` coincide. -/
theorem fullAbstraction (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth) (M : SortedModel F)
    (φ : DfMLFormula) :
    (φ.bullet.evalSet M = M.toDfMLModel.sat φ ∧
      M.toDfMLModel.sat φ = (SortedFormula.prime (s := .one) φ.circ).evalSet M ∧
      (SortedFormula.prime (s := .one) φ.circ).evalSet M = (φ.bullet.closure).evalSet M) ∧
    (φ.circ.evalSet M = M.toDfMLModel.cosat φ ∧
      M.toDfMLModel.cosat φ = (SortedFormula.prime (s := .dual) φ.bullet).evalSet M ∧
      (SortedFormula.prime (s := .dual) φ.bullet).evalSet M = (φ.circ.closure).evalSet M) := by
  have h := allTranslations_sound_of_isQuasiSerial_isSmooth hF0 hF2 M φ
  have h1 : φ.bullet.evalSet M = M.toDfMLModel.sat φ := h.1 _ φ.bullet_mem_allTranslations
  have h2 : φ.circ.evalSet M = M.toDfMLModel.cosat φ := h.2 _ φ.circ_mem_allCotranslations
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF2
  have hp1 : (SortedFormula.prime (s := .one) φ.circ).evalSet M = M.toDfMLModel.sat φ := by
    simp only [SortedFormula.evalSet_prime_one, h2]
    rw [M.toDfMLModel.sat_eq_eval_extent hF2 φ, M.toDfMLModel.cosat_eq_eval_intent hF2 φ,
      ComplexAlgebra.polarDual_intent]
  have hp2 : (SortedFormula.prime (s := .dual) φ.bullet).evalSet M = M.toDfMLModel.cosat φ := by
    simp only [SortedFormula.evalSet_prime_dual, h1]
    rw [M.toDfMLModel.sat_eq_eval_extent hF2 φ, M.toDfMLModel.cosat_eq_eval_intent hF2 φ,
      ComplexAlgebra.polarOne_extent]
  have hc1 : (φ.bullet.closure).evalSet M = M.toDfMLModel.sat φ := by
    simp only [SortedFormula.evalSet_closure_one, h1]
    rw [M.toDfMLModel.sat_eq_eval_extent hF2 φ]
    exact isGaloisOne_iff.mp (ComplexAlgebra.isGaloisOne_extent _)
  have hc2 : (φ.circ.closure).evalSet M = M.toDfMLModel.cosat φ := by
    simp only [SortedFormula.evalSet_closure_dual, h2]
    rw [M.toDfMLModel.cosat_eq_eval_intent hF2 φ]
    exact isGaloisDual_iff.mp (ComplexAlgebra.isGaloisDual_intent _)
  exact ⟨⟨h1, hp1.symm, hp1.trans hc1.symm⟩, ⟨h2, hp2.symm, hp2.trans hc2.symm⟩⟩

/-- Part 3 of Theorem `\label{full abstraction of trans in sorted modal}`: sequent validity
equivalence under arbitrary translation choices `(α, η)` and `(β, δ)`. -/
theorem fullAbstraction_sequent (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth) (M : SortedModel F)
    {φ ψ : DfMLFormula} {α η : SortedFormula .one} {β δ : SortedFormula .dual}
    (hα : α ∈ φ.allTranslations) (hη : η ∈ ψ.allTranslations)
    (hβ : β ∈ ψ.allCotranslations) (hδ : δ ∈ φ.allCotranslations) :
    ((α.evalSet M ⊆ η.evalSet M ↔ M.toDfMLModel.sat φ ⊆ M.toDfMLModel.sat ψ) ∧
      (M.toDfMLModel.sat φ ⊆ M.toDfMLModel.sat ψ ↔ β.evalSet M ⊆ δ.evalSet M)) := by
  have hφ := allTranslations_sound_of_isQuasiSerial_isSmooth hF0 hF2 M φ
  have hψ := allTranslations_sound_of_isQuasiSerial_isSmooth hF0 hF2 M ψ
  rw [hφ.1 α hα, hψ.1 η hη, hψ.2 β hβ, hφ.2 δ hδ]
  refine ⟨Iff.rfl, ?_⟩
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF2
  rw [M.toDfMLModel.sat_eq_eval_extent hF2 φ, M.toDfMLModel.sat_eq_eval_extent hF2 ψ,
    M.toDfMLModel.cosat_eq_eval_intent hF2 ψ, M.toDfMLModel.cosat_eq_eval_intent hF2 φ]
  change (φ.eval M.toDfMLModel.val).toConcept.extent ⊆
      (ψ.eval M.toDfMLModel.val).toConcept.extent ↔
    (ψ.eval M.toDfMLModel.val).toConcept.intent ⊆
      (φ.eval M.toDfMLModel.val).toConcept.intent
  exact Concept.intent_subset_intent_iff.symm

/-- For every `DfMLModel N`, there exists a `SortedModel M` whose induced `toDfMLModel` agrees
with `N`. -/
theorem exists_sortedModel_toDfMLModel (N : DfMLModel F) :
    ∃ M : SortedModel F, M.toDfMLModel = N := by
  refine ⟨⟨N.valOne, N.valDual⟩, DfMLModel.ext <| funext fun p ↦ ComplexAlgebra.extent_injective ?_⟩
  change closureOne F.I (N.val p).extent = (N.val p).extent
  exact isGaloisOne_iff.mp (ComplexAlgebra.isGaloisOne_extent (N.val p))

end DfMLFormula

end FullAbstractionTranslation

end Papers.arxiv_2503_12523
