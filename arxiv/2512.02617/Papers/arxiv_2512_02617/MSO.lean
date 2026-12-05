module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Extended Relational Structures and Monadic Second-Order Logic (MSO)

This module formalizes extended relational vocabularies and finite structures (supporting both
element relation symbols and set predicate symbols, `main.tex:252-265`), structure isomorphisms,
overlay embeddings (`A ⊑ B`), and syntax and semantics of monadic second-order logic (`MSO`).

## Main definitions

- `ExtVocab`, `VocabHom`, `ExtVocab.sum`, `ExtVocab.addColors`, `ExtVocab.addCopies`:
  extended relational vocabularies and standard vocabulary extensions.
- `ExtStructure`, `ExtIso`, `ExtStructure.overlay`, `IsSubstructureOf`: finite extended
  relational structures, isomorphisms, and overlay substructures.
- `MSOFormula`, `MSOSentence`, `MSOFormula.Realize`, `MSOFormula.Models`, `MSOFormula.qRank`,
  `MSOFormula.rename`, `MSOFormula.mapVocab`: syntax, quantifier depth, and semantics of `MSO`.

## Main results

- `MSOFormula.realize_rename`, `MSOFormula.realize_iff_of_iso`, `MSOFormula.models_iff_of_iso`:
  variable-renaming and isomorphism invariance of `MSO` satisfaction.
-/

public section

namespace Papers.arxiv_2512_02617

universe u v w

/-! ### Extended Relational Vocabularies and Structures -/

/-- An extended relational vocabulary consists of element relation symbols and set predicate
symbols indexed by their arities (`main.tex:253`). -/
structure ExtVocab where
  /-- Element relation symbols of each arity. -/
  Rel : ℕ → Type
  /-- Set predicate symbols of each arity. -/
  SetPred : ℕ → Type

/-- A morphism (embedding) between extended relational vocabularies. -/
structure VocabHom (L₁ L₂ : ExtVocab) where
  /-- Action on element relation symbols. -/
  rel : ∀ {k : ℕ}, L₁.Rel k → L₂.Rel k
  /-- Action on set predicate symbols. -/
  setPred : ∀ {k : ℕ}, L₁.SetPred k → L₂.SetPred k

/-- Identity vocabulary morphism. -/
@[expose] def VocabHom.id (L : ExtVocab) : VocabHom L L where
  rel := _root_.id
  setPred := _root_.id

/-- Composition of vocabulary morphisms. -/
@[expose] def VocabHom.comp {L₁ L₂ L₃ : ExtVocab}
    (g : VocabHom L₂ L₃) (f : VocabHom L₁ L₂) : VocabHom L₁ L₃ where
  rel R := g.rel (f.rel R)
  setPred P := g.setPred (f.setPred P)

/-- The disjoint sum (union) of two extended relational vocabularies. -/
@[expose] def ExtVocab.sum (L₁ L₂ : ExtVocab) : ExtVocab where
  Rel k := L₁.Rel k ⊕ L₂.Rel k
  SetPred k := L₁.SetPred k ⊕ L₂.SetPred k

/-- Left inclusion into a sum vocabulary. -/
@[expose] def VocabHom.inl (L₁ L₂ : ExtVocab) : VocabHom L₁ (L₁.sum L₂) where
  rel := Sum.inl
  setPred := Sum.inl

/-- Right inclusion into a sum vocabulary. -/
@[expose] def VocabHom.inr (L₁ L₂ : ExtVocab) : VocabHom L₂ (L₁.sum L₂) where
  rel := Sum.inr
  setPred := Sum.inr

/-- Relation symbols obtained by adding `k` unary colour predicates to `L`. -/
inductive AddColorsRel (L : ExtVocab) (k : ℕ) : ℕ → Type
  | old {n : ℕ} (R : L.Rel n) : AddColorsRel L k n
  | col (i : Fin k) : AddColorsRel L k 1

/-- Vocabulary obtained by adding `k` unary colour predicates to `L`. -/
@[expose] def ExtVocab.addColors (L : ExtVocab) (k : ℕ) : ExtVocab where
  Rel := AddColorsRel L k
  SetPred := L.SetPred

/-- Relation symbols obtained by adding `k + 1` binary copy predicates (`copy_0, ..., copy_k`)
to `L`. -/
inductive AddCopiesRel (L : ExtVocab) (k : ℕ) : ℕ → Type
  | old {n : ℕ} (R : L.Rel n) : AddCopiesRel L k n
  | copy (i : Fin (k + 1)) : AddCopiesRel L k 2

/-- Vocabulary obtained by adding `k + 1` binary copy predicates (`copy_0, ..., copy_k`) to `L`. -/
@[expose] def ExtVocab.addCopies (L : ExtVocab) (k : ℕ) : ExtVocab where
  Rel := AddCopiesRel L k
  SetPred := L.SetPred

/-- Inclusion of `L` into `L.addColors k`. -/
@[expose] def VocabHom.toAddColors (L : ExtVocab) (k : ℕ) : VocabHom L (L.addColors k) where
  rel := AddColorsRel.old
  setPred := _root_.id

/-- Inclusion of `L` into `L.addCopies k`. -/
@[expose] def VocabHom.toAddCopies (L : ExtVocab) (k : ℕ) : VocabHom L (L.addCopies k) where
  rel := AddCopiesRel.old
  setPred := _root_.id

/-- An extended relational structure over a vocabulary `L` with a finite universe. -/
structure ExtStructure (L : ExtVocab) : Type (u + 1) where
  /-- The underlying finite universe. -/
  Univ : Type u
  /-- Finiteness witness for the universe. -/
  [fintypeUniv : Fintype Univ]
  /-- Interpretation of element relation symbols. -/
  relMap : ∀ {k : ℕ}, L.Rel k → (Fin k → Univ) → Prop
  /-- Interpretation of set predicate symbols. -/
  setPredMap : ∀ {k : ℕ}, L.SetPred k → (Fin k → Set Univ) → Prop

instance instFintypeExtStructureUniv {L : ExtVocab} (A : ExtStructure.{u} L) :
    Fintype A.Univ := A.fintypeUniv

/-- An isomorphism between two extended relational structures over the same vocabulary `L`. -/
structure ExtIso {L : ExtVocab} (A : ExtStructure.{u} L) (B : ExtStructure.{v} L) where
  /-- Underlying bijection between universes. -/
  toEquiv : A.Univ ≃ B.Univ
  /-- Preservation of element relations. -/
  map_rel : ∀ {k : ℕ} (R : L.Rel k) (xs : Fin k → A.Univ),
    B.relMap R (toEquiv ∘ xs) ↔ A.relMap R xs
  /-- Preservation of set predicates. -/
  map_setPred : ∀ {k : ℕ} (P : L.SetPred k) (Xs : Fin k → Set A.Univ),
    B.setPredMap P (fun i ↦ toEquiv '' Xs i) ↔ A.setPredMap P Xs

/-- Reflexive isomorphism. -/
@[expose] def ExtIso.refl {L : ExtVocab} (A : ExtStructure.{u} L) : ExtIso A A where
  toEquiv := Equiv.refl A.Univ
  map_rel _ _ := Iff.rfl
  map_setPred P Xs := by
    have h : (fun i ↦ (Equiv.refl A.Univ) '' Xs i) = Xs := by
      funext i
      simp
    rw [h]

/-- Inverse isomorphism. -/
@[expose] def ExtIso.symm {L : ExtVocab} {A : ExtStructure.{u} L} {B : ExtStructure.{v} L}
    (e : ExtIso A B) : ExtIso B A where
  toEquiv := e.toEquiv.symm
  map_rel R xs := by
    have h := e.map_rel R (e.toEquiv.symm ∘ xs)
    have hcomp : (e.toEquiv ∘ (e.toEquiv.symm ∘ xs)) = xs := by
      funext i
      simp
    rw [hcomp] at h
    exact h.symm
  map_setPred P Xs := by
    have h := e.map_setPred P (fun i ↦ e.toEquiv.symm '' Xs i)
    have himg : (fun i ↦ e.toEquiv '' (e.toEquiv.symm '' Xs i)) = Xs := by
      funext i
      ext y
      simp
    rw [himg] at h
    exact h.symm

/-- Composition of isomorphisms. -/
@[expose] def ExtIso.trans {L : ExtVocab} {A : ExtStructure.{u} L} {B : ExtStructure.{v} L}
    {C : ExtStructure.{w} L} (e₁ : ExtIso A B) (e₂ : ExtIso B C) : ExtIso A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel R xs := (e₂.map_rel R (e₁.toEquiv ∘ xs)).trans (e₁.map_rel R xs)
  map_setPred P Xs := by
    have h1 := e₂.map_setPred P (fun i ↦ e₁.toEquiv '' Xs i)
    have himg : (fun i ↦ e₂.toEquiv '' (e₁.toEquiv '' Xs i)) =
        (fun i ↦ (e₁.toEquiv.trans e₂.toEquiv) '' Xs i) := by
      funext i
      ext z
      simp [Set.image_image]
    rw [himg] at h1
    exact h1.trans (e₁.map_setPred P Xs)

/-- Overlay union `A ⊔ B` of an `L₁`-structure `A` embedded into an `L₂`-structure `B` along
an injection `f : A.Univ ↪ B.Univ` (`main.tex:254`). -/
@[expose] def ExtStructure.overlay {L₁ L₂ : ExtVocab}
    (A : ExtStructure.{u} L₁) (B : ExtStructure.{u} L₂) (f : A.Univ ↪ B.Univ) :
    ExtStructure.{u} (L₁.sum L₂) where
  Univ := B.Univ
  fintypeUniv := B.fintypeUniv
  relMap
    | Sum.inl R, xs => ∃ ys : Fin _ → A.Univ, (f ∘ ys = xs) ∧ A.relMap R ys
    | Sum.inr R, xs => B.relMap R xs
  setPredMap
    | Sum.inl P, Xs => ∃ Ys : Fin _ → Set A.Univ,
        (∀ i, f '' Ys i = Xs i) ∧ A.setPredMap P Ys
    | Sum.inr P, Xs => B.setPredMap P Xs

/-- `A` is embedded as a substructure (`A ⊑ B`) inside `B` along a vocabulary morphism `ι`. -/
def IsSubstructureOf {L₁ L₂ : ExtVocab} (ι : VocabHom L₁ L₂)
    (A : ExtStructure.{u} L₁) (B : ExtStructure.{u} L₂) : Prop :=
  ∃ f : A.Univ ↪ B.Univ,
    (∀ {k : ℕ} (R : L₁.Rel k) (xs : Fin k → B.Univ),
      B.relMap (ι.rel R) xs ↔ ∃ ys : Fin k → A.Univ, f ∘ ys = xs ∧ A.relMap R ys) ∧
    (∀ {k : ℕ} (P : L₁.SetPred k) (Xs : Fin k → Set B.Univ),
      B.setPredMap (ι.setPred P) Xs ↔
        ∃ Ys : Fin k → Set A.Univ, (∀ i, f '' Ys i = Xs i) ∧ A.setPredMap P Ys)

theorem isSubstructureOf_overlay {L₁ L₂ : ExtVocab}
    (A : ExtStructure.{u} L₁) (B : ExtStructure.{u} L₂) (f : A.Univ ↪ B.Univ) :
    IsSubstructureOf (VocabHom.inl L₁ L₂) A (A.overlay B f) :=
  ⟨f, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- If `A ⊑ B` and `B ≃ C`, then `A ⊑ C`. -/
theorem IsSubstructureOf.of_iso {L₁ L₂ : ExtVocab} {ι : VocabHom L₁ L₂}
    {A : ExtStructure.{u} L₁} {B C : ExtStructure.{u} L₂}
    (h : IsSubstructureOf ι A B) (e : ExtIso B C) : IsSubstructureOf ι A C := by
  rcases h with ⟨f, hrel, hset⟩
  refine ⟨f.trans e.toEquiv.toEmbedding, ?_, ?_⟩
  · intro k R xs
    have h1 := e.symm.map_rel (ι.rel R) xs
    rw [← h1, hrel]
    constructor
    · rintro ⟨ys, hys, hA⟩
      refine ⟨ys, ?_, hA⟩
      funext i
      have hi : f (ys i) = e.toEquiv.symm (xs i) := congr_fun hys i
      exact (e.toEquiv.eq_symm_apply).1 hi
    · rintro ⟨ys, hys, hA⟩
      refine ⟨ys, ?_, hA⟩
      funext i
      have hi : e.toEquiv (f (ys i)) = xs i := congr_fun hys i
      exact (e.toEquiv.eq_symm_apply).2 hi
  · intro k P Xs
    have h1 := e.symm.map_setPred (ι.setPred P) Xs
    rw [← h1, hset]
    constructor
    · rintro ⟨Ys, hYs, hA⟩
      refine ⟨Ys, ?_, hA⟩
      intro i
      ext z
      have hi : f '' Ys i = e.toEquiv.symm '' Xs i := hYs i
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hmem : f a ∈ e.toEquiv.symm '' Xs i := by
          rw [← hi]
          exact ⟨a, ha, rfl⟩
        rcases hmem with ⟨y, hy, hyf⟩
        have heq : e.toEquiv (f a) = y := (e.toEquiv.eq_symm_apply).1 hyf.symm
        simpa [heq] using hy
      · intro hz
        have hmem : e.toEquiv.symm z ∈ f '' Ys i := by
          rw [hi]
          exact ⟨z, hz, rfl⟩
        rcases hmem with ⟨a, ha, hfa⟩
        exact ⟨a, ha, (e.toEquiv.eq_symm_apply).1 hfa⟩
    · rintro ⟨Ys, hYs, hA⟩
      refine ⟨Ys, ?_, hA⟩
      intro i
      ext z
      have hi : (f.trans e.toEquiv.toEmbedding) '' Ys i = Xs i := hYs i
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hmem : e.toEquiv (f a) ∈ Xs i := by
          rw [← hi]
          exact ⟨a, ha, rfl⟩
        exact ⟨e.toEquiv (f a), hmem, by simp [ExtIso.symm]⟩
      · rintro ⟨y, hy, rfl⟩
        have hmem : y ∈ (f.trans e.toEquiv.toEmbedding) '' Ys i := by
          rw [hi]
          exact hy
        rcases hmem with ⟨a, ha, hya⟩
        refine ⟨a, ha, ?_⟩
        exact (e.toEquiv.eq_symm_apply).2 hya

/-! ### Monadic Second-Order Logic (MSO) Syntax and Semantics -/

/-- Formulas of monadic second-order logic (`MSO`) over an extended relational vocabulary `L`
with `m` free element variables and `n` free set variables. -/
inductive MSOFormula (L : ExtVocab) : ℕ → ℕ → Type
  | eq {m n : ℕ} (x y : Fin m) : MSOFormula L m n
  | mem {m n : ℕ} (x : Fin m) (X : Fin n) : MSOFormula L m n
  | rel {m n k : ℕ} (R : L.Rel k) (xs : Fin k → Fin m) : MSOFormula L m n
  | setPred {m n k : ℕ} (P : L.SetPred k) (Xs : Fin k → Fin n) : MSOFormula L m n
  | falsum {m n : ℕ} : MSOFormula L m n
  | imp {m n : ℕ} (φ ψ : MSOFormula L m n) : MSOFormula L m n
  | ex {m n : ℕ} (φ : MSOFormula L (m + 1) n) : MSOFormula L m n
  | exSet {m n : ℕ} (φ : MSOFormula L m (n + 1)) : MSOFormula L m n

/-- An `MSO`-sentence over `L` is a formula with no free element or set variables. -/
abbrev MSOSentence (L : ExtVocab) : Type := MSOFormula L 0 0

namespace MSOFormula

/-- Semantics (satisfaction) of an `MSO` formula in an `L`-structure `A` under element assignment
`v` and set assignment `V`. -/
@[expose] def Realize {L : ExtVocab} (A : ExtStructure.{u} L) :
    {m n : ℕ} → MSOFormula L m n → (Fin m → A.Univ) → (Fin n → Set A.Univ) → Prop
  | _, _, eq x y, v, _ => v x = v y
  | _, _, mem x X, v, V => v x ∈ V X
  | _, _, rel R xs, v, _ => A.relMap R (v ∘ xs)
  | _, _, setPred P Xs, _, V => A.setPredMap P (V ∘ Xs)
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, V => φ.Realize A v V → ψ.Realize A v V
  | _, _, ex φ, v, V => ∃ a : A.Univ, φ.Realize A (Fin.snoc v a) V
  | _, _, exSet φ, v, V => ∃ S : Set A.Univ, φ.Realize A v (Fin.snoc V S)

/-- Sentence satisfaction `A ⊨ φ`. -/
@[expose] def Models {L : ExtVocab} (A : ExtStructure.{u} L) (φ : MSOSentence L) : Prop :=
  φ.Realize A Fin.elim0 Fin.elim0

@[simp] theorem models_iff_realize {L : ExtVocab} (A : ExtStructure.{u} L) (φ : MSOSentence L) :
    φ.Models A ↔ φ.Realize A Fin.elim0 Fin.elim0 := Iff.rfl

@[simp] theorem realize_eq {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (x y : Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (eq x y : MSOFormula L m n).Realize A v V ↔ v x = v y := Iff.rfl

@[simp] theorem realize_mem {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (x : Fin m) (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (mem x X : MSOFormula L m n).Realize A v V ↔ v x ∈ V X := Iff.rfl

@[simp] theorem realize_rel {L : ExtVocab} (A : ExtStructure.{u} L) {m n k : ℕ}
    (R : L.Rel k) (xs : Fin k → Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (rel R xs : MSOFormula L m n).Realize A v V ↔ A.relMap R (v ∘ xs) := Iff.rfl

@[simp] theorem realize_setPred {L : ExtVocab} (A : ExtStructure.{u} L) {m n k : ℕ}
    (P : L.SetPred k) (Xs : Fin k → Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (setPred P Xs : MSOFormula L m n).Realize A v V ↔ A.setPredMap P (V ∘ Xs) := Iff.rfl

@[simp] theorem realize_falsum {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (falsum : MSOFormula L m n).Realize A v V ↔ False := Iff.rfl

@[simp] theorem realize_imp {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ ψ : MSOFormula L m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (imp φ ψ).Realize A v V ↔ (φ.Realize A v V → ψ.Realize A v V) := Iff.rfl

@[simp] theorem realize_ex {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L (m + 1) n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (ex φ).Realize A v V ↔ ∃ a : A.Univ, φ.Realize A (Fin.snoc v a) V := Iff.rfl

@[simp] theorem realize_exSet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m (n + 1)) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (exSet φ).Realize A v V ↔ ∃ S : Set A.Univ, φ.Realize A v (Fin.snoc V S) := Iff.rfl

/-- Quantifier depth of an `MSO` formula (counting both element and set quantifiers). -/
def qRank {L : ExtVocab} : {m n : ℕ} → MSOFormula L m n → ℕ
  | _, _, eq _ _ => 0
  | _, _, mem _ _ => 0
  | _, _, rel _ _ => 0
  | _, _, setPred _ _ => 0
  | _, _, falsum => 0
  | _, _, imp φ ψ => max φ.qRank ψ.qRank
  | _, _, ex φ => φ.qRank + 1
  | _, _, exSet φ => φ.qRank + 1

@[simp] theorem qRank_imp {L : ExtVocab} {m n : ℕ} (φ ψ : MSOFormula L m n) :
    (imp φ ψ).qRank = max φ.qRank ψ.qRank := by rfl

@[simp] theorem qRank_ex {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L (m + 1) n) :
    (ex φ).qRank = φ.qRank + 1 := by rfl

@[simp] theorem qRank_exSet {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L m (n + 1)) :
    (exSet φ).qRank = φ.qRank + 1 := by rfl

/-- Derived logical negation. -/
def not {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L m n) : MSOFormula L m n :=
  imp φ falsum

/-- Derived truth constant. -/
def top {L : ExtVocab} {m n : ℕ} : MSOFormula L m n :=
  not falsum

/-- Derived conjunction. -/
def and {L : ExtVocab} {m n : ℕ} (φ ψ : MSOFormula L m n) : MSOFormula L m n :=
  not (imp φ (not ψ))

/-- Derived disjunction. -/
def or {L : ExtVocab} {m n : ℕ} (φ ψ : MSOFormula L m n) : MSOFormula L m n :=
  imp (not φ) ψ

/-- Derived biconditional. -/
def iff {L : ExtVocab} {m n : ℕ} (φ ψ : MSOFormula L m n) : MSOFormula L m n :=
  and (imp φ ψ) (imp ψ φ)

/-- Derived universal element quantifier. -/
def all {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L (m + 1) n) : MSOFormula L m n :=
  not (ex (not φ))

/-- Derived universal set quantifier. -/
def allSet {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L m (n + 1)) : MSOFormula L m n :=
  not (exSet (not φ))

/-- Finite conjunction over a list of formulas. -/
def bigAnd {L : ExtVocab} {m n : ℕ} : List (MSOFormula L m n) → MSOFormula L m n
  | [] => top
  | φ :: l => and φ (bigAnd l)

/-- Finite disjunction over a list of formulas. -/
def bigOr {L : ExtVocab} {m n : ℕ} : List (MSOFormula L m n) → MSOFormula L m n
  | [] => falsum
  | φ :: l => or φ (bigOr l)

@[simp] theorem realize_not {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (not φ).Realize A v V ↔ ¬ φ.Realize A v V := Iff.rfl

@[simp] theorem realize_top {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (top : MSOFormula L m n).Realize A v V ↔ True := by
  simp [top]

@[simp] theorem realize_and {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ ψ : MSOFormula L m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (and φ ψ).Realize A v V ↔ φ.Realize A v V ∧ ψ.Realize A v V := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp] theorem realize_or {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ ψ : MSOFormula L m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (or φ ψ).Realize A v V ↔ φ.Realize A v V ∨ ψ.Realize A v V := by
  simp only [or, realize_imp, realize_not]
  tauto

@[simp] theorem realize_iff {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ ψ : MSOFormula L m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (iff φ ψ).Realize A v V ↔ (φ.Realize A v V ↔ ψ.Realize A v V) := by
  simp only [iff, realize_and, realize_imp]
  tauto

@[simp] theorem realize_all {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L (m + 1) n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (all φ).Realize A v V ↔ ∀ a : A.Univ, φ.Realize A (Fin.snoc v a) V := by
  simp only [all, realize_not, realize_ex]
  push Not
  rfl

@[simp] theorem realize_allSet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m (n + 1)) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (allSet φ).Realize A v V ↔ ∀ S : Set A.Univ, φ.Realize A v (Fin.snoc V S) := by
  simp only [allSet, realize_not, realize_exSet]
  push Not
  rfl

@[simp] theorem realize_bigAnd {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (l : List (MSOFormula L m n)) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (bigAnd l).Realize A v V ↔ ∀ φ ∈ l, φ.Realize A v V := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih => simp [bigAnd, ih]

@[simp] theorem realize_bigOr {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (l : List (MSOFormula L m n)) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (bigOr l).Realize A v V ↔ ∃ φ ∈ l, φ.Realize A v V := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih => simp [bigOr, ih]

/-- Lift an index map `Fin m → Fin m'` to `Fin (m + 1) → Fin (m' + 1)` fixing the last index. -/
def liftFin {m m' : ℕ} (f : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last m')

private theorem snoc_comp_liftFin {α : Type*} {m m' : ℕ} (f : Fin m → Fin m')
    (v : Fin m' → α) (a : α) :
    (Fin.snoc v a) ∘ (liftFin f) = Fin.snoc (v ∘ f) a := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftFin]
  · intro j
    simp [liftFin]

/-- Simultaneous renaming of free element and set variables in an `MSO` formula. -/
def rename {L : ExtVocab} : {m n m' n' : ℕ} →
    (Fin m → Fin m') → (Fin n → Fin n') → MSOFormula L m n → MSOFormula L m' n'
  | _, _, _, _, f, _, eq x y => eq (f x) (f y)
  | _, _, _, _, f, g, mem x X => mem (f x) (g X)
  | _, _, _, _, f, _, rel R xs => rel R (f ∘ xs)
  | _, _, _, _, _, g, setPred P Xs => setPred P (g ∘ Xs)
  | _, _, _, _, _, _, falsum => falsum
  | _, _, _, _, f, g, imp φ ψ => imp (φ.rename f g) (ψ.rename f g)
  | _, _, _, _, f, g, ex φ => ex (φ.rename (liftFin f) g)
  | _, _, _, _, f, g, exSet φ => exSet (φ.rename f (liftFin g))

@[simp] theorem realize_rename {L : ExtVocab} (A : ExtStructure.{u} L) {m n m' n' : ℕ}
    (f : Fin m → Fin m') (g : Fin n → Fin n') (φ : MSOFormula L m n)
    (v : Fin m' → A.Univ) (V : Fin n' → Set A.Univ) :
    (φ.rename f g).Realize A v V ↔ φ.Realize A (v ∘ f) (V ∘ g) := by
  induction φ generalizing m' n' with
  | eq x y => rfl
  | mem x X => rfl
  | rel R xs => rfl
  | setPred P Xs => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp only [rename, realize_imp, ih₁, ih₂]
  | ex φ ih =>
    simp only [rename, realize_ex]
    refine exists_congr fun a ↦ ?_
    rw [ih, snoc_comp_liftFin]
  | exSet φ ih =>
    simp only [rename, realize_exSet]
    refine exists_congr fun S ↦ ?_
    rw [ih, snoc_comp_liftFin]

/-- Translate an `MSO` formula along a vocabulary morphism. -/
@[expose] def mapVocab {L₁ L₂ : ExtVocab} (ι : VocabHom L₁ L₂) :
    {m n : ℕ} → MSOFormula L₁ m n → MSOFormula L₂ m n
  | _, _, eq x y => eq x y
  | _, _, mem x X => mem x X
  | _, _, rel R xs => rel (ι.rel R) xs
  | _, _, setPred P Xs => setPred (ι.setPred P) Xs
  | _, _, falsum => falsum
  | _, _, imp φ ψ => imp (φ.mapVocab ι) (ψ.mapVocab ι)
  | _, _, ex φ => ex (φ.mapVocab ι)
  | _, _, exSet φ => exSet (φ.mapVocab ι)

/-- Satisfaction of an `MSO` formula is preserved by structure isomorphisms. -/
theorem realize_iff_of_iso {L : ExtVocab} {A : ExtStructure.{u} L} {B : ExtStructure.{v} L}
    (e : ExtIso A B) {m n : ℕ} (φ : MSOFormula L m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    φ.Realize B (e.toEquiv ∘ v) (fun i ↦ e.toEquiv '' V i) ↔ φ.Realize A v V := by
  induction φ with
  | eq x y => simp [e.toEquiv.injective.eq_iff]
  | mem x X => simp
  | rel R xs =>
    have hcomp : (e.toEquiv ∘ v) ∘ xs = e.toEquiv ∘ (v ∘ xs) := rfl
    simp only [realize_rel, hcomp]
    exact e.map_rel R (v ∘ xs)
  | setPred P Xs =>
    have hcomp : (fun i ↦ e.toEquiv '' V i) ∘ Xs = fun i ↦ e.toEquiv '' (V ∘ Xs) i := rfl
    simp only [realize_setPred, hcomp]
    exact e.map_setPred P (V ∘ Xs)
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp only [realize_imp, ih₁, ih₂]
  | ex φ ih =>
    simp only [realize_ex]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨e.toEquiv.symm b, ?_⟩
      let v' : Fin _ → A.Univ := Fin.snoc v (e.toEquiv.symm b)
      have hsnoc : Fin.snoc (e.toEquiv ∘ v) b = e.toEquiv ∘ v' := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      rw [hsnoc] at hb
      exact (ih v' V).1 hb
    · rintro ⟨a, ha⟩
      refine ⟨e.toEquiv a, ?_⟩
      let v' : Fin _ → A.Univ := Fin.snoc v a
      have hsnoc : Fin.snoc (e.toEquiv ∘ v) (e.toEquiv a) = e.toEquiv ∘ v' := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      rw [hsnoc]
      exact (ih v' V).2 ha
  | exSet φ ih =>
    simp only [realize_exSet]
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨e.toEquiv.symm '' T, ?_⟩
      let V' : Fin _ → Set A.Univ := Fin.snoc V (e.toEquiv.symm '' T)
      have hsnoc : Fin.snoc (fun i ↦ e.toEquiv '' V i) T = fun i ↦ e.toEquiv '' V' i := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [V', Set.image_image]
        · intro j
          simp [V']
      rw [hsnoc] at hT
      exact (ih v V').1 hT
    · rintro ⟨S, hS⟩
      refine ⟨e.toEquiv '' S, ?_⟩
      let V' : Fin _ → Set A.Univ := Fin.snoc V S
      have hsnoc : Fin.snoc (fun i ↦ e.toEquiv '' V i) (e.toEquiv '' S) =
          fun i ↦ e.toEquiv '' V' i := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [V']
        · intro j
          simp [V']
      rw [hsnoc]
      exact (ih v V').2 hS

/-- Sentence satisfaction is invariant under structure isomorphism. -/
theorem models_iff_of_iso {L : ExtVocab} {A : ExtStructure.{u} L} {B : ExtStructure.{v} L}
    (e : ExtIso A B) (φ : MSOSentence L) :
    φ.Models B ↔ φ.Models A := by
  have h := realize_iff_of_iso e φ Fin.elim0 Fin.elim0
  have hv : e.toEquiv ∘ (Fin.elim0 : Fin 0 → A.Univ) = Fin.elim0 := by
    funext i
    exact i.elim0
  have hV : (fun i : Fin 0 ↦ e.toEquiv '' (Fin.elim0 i : Set A.Univ)) = Fin.elim0 := by
    funext i
    exact i.elim0
  rw [hv, hV] at h
  exact h

/-! ### Convenience Set Formulas -/

/-- Formula expressing `X ⊆ Y`. -/
def subset {L : ExtVocab} {m n : ℕ} (X Y : Fin n) : MSOFormula L m n :=
  all (imp (mem (Fin.last m) X) (mem (Fin.last m) Y))

@[simp] theorem realize_subset {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X Y : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (subset X Y : MSOFormula L m n).Realize A v V ↔ V X ⊆ V Y := by
  simp [subset, Set.subset_def]

/-- Formula expressing `X = Y`. -/
def eqSet {L : ExtVocab} {m n : ℕ} (X Y : Fin n) : MSOFormula L m n :=
  and (subset X Y) (subset Y X)

@[simp] theorem realize_eqSet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X Y : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (eqSet X Y : MSOFormula L m n).Realize A v V ↔ V X = V Y := by
  simp [eqSet, Set.Subset.antisymm_iff]

/-- Formula expressing `Disjoint X Y`. -/
def disjointSet {L : ExtVocab} {m n : ℕ} (X Y : Fin n) : MSOFormula L m n :=
  all (not (and (mem (Fin.last m) X) (mem (Fin.last m) Y)))

@[simp] theorem realize_disjointSet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X Y : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (disjointSet X Y : MSOFormula L m n).Realize A v V ↔ Disjoint (V X) (V Y) := by
  simp [disjointSet, Set.disjoint_left]

/-- Formula expressing `X = ∅`. -/
def emptySet {L : ExtVocab} {m n : ℕ} (X : Fin n) : MSOFormula L m n :=
  all (not (mem (Fin.last m) X))

@[simp] theorem realize_emptySet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (emptySet X : MSOFormula L m n).Realize A v V ↔ V X = ∅ := by
  simp [emptySet, Set.eq_empty_iff_forall_notMem]

/-- Formula expressing `X.Nonempty`. -/
def nonemptySet {L : ExtVocab} {m n : ℕ} (X : Fin n) : MSOFormula L m n :=
  ex (mem (Fin.last m) X)

@[simp] theorem realize_nonemptySet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (nonemptySet X : MSOFormula L m n).Realize A v V ↔ (V X).Nonempty := by
  simp [nonemptySet, Set.Nonempty]

/-- Formula expressing `X = Set.univ`. -/
def univSet {L : ExtVocab} {m n : ℕ} (X : Fin n) : MSOFormula L m n :=
  all (mem (Fin.last m) X)

@[simp] theorem realize_univSet {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (univSet X : MSOFormula L m n).Realize A v V ↔ V X = Set.univ := by
  simp [univSet, Set.eq_univ_iff_forall]

/-- Formula expressing `X = {x}`. -/
def isSingletonOf {L : ExtVocab} {m n : ℕ} (x : Fin m) (X : Fin n) : MSOFormula L m n :=
  all (iff (mem (Fin.last m) X) (eq (Fin.last m) x.castSucc))

@[simp] theorem realize_isSingletonOf {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (x : Fin m) (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (isSingletonOf x X : MSOFormula L m n).Realize A v V ↔ V X = {v x} := by
  simp [isSingletonOf, Set.ext_iff]

/-- Formula expressing `∃ a, X = {a}`. -/
def isSingleton {L : ExtVocab} {m n : ℕ} (X : Fin n) : MSOFormula L m n :=
  ex (isSingletonOf (Fin.last m) X)

@[simp] theorem realize_isSingleton {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (X : Fin n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (isSingleton X : MSOFormula L m n).Realize A v V ↔ ∃ a : A.Univ, V X = {a} := by
  simp [isSingleton]

/-- Formula expressing `∃! x, φ(..., x)`. -/
def exUnique {L : ExtVocab} {m n : ℕ} (φ : MSOFormula L (m + 1) n) : MSOFormula L m n :=
  ex (and φ
    (all (imp (φ.rename (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))) _root_.id)
      (eq (Fin.last (m + 1)) (Fin.last m).castSucc))))

@[simp] theorem realize_exUnique {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L (m + 1) n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (exUnique φ).Realize A v V ↔ ∃! a : A.Univ, φ.Realize A (Fin.snoc v a) V := by
  simp only [exUnique, realize_ex, realize_and, realize_all, realize_imp, realize_rename,
    realize_eq]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
  have hcomp :
      Fin.snoc (Fin.snoc v a) b ∘ Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc) (Fin.last (m + 1))
        = Fin.snoc v b := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  rw [hcomp]
  simp

end MSOFormula

end Papers.arxiv_2512_02617
end
