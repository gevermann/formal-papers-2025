module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2509_24024.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Logics over Finite Words and Benchmark Languages

Logical formalisms and benchmark languages used throughout `arXiv:2509.24024`:

- First-order logic with arbitrary monadic numerical predicates (`FOMon`,
  `main.tex:220-221, 516-529`) and its modular fragment (`FOMod`, `main.tex:520, 587-591`), built on
  Mathlib's `FirstOrder.Language` matching `Cslib.Logic.WordMSO.wordLanguage`;
- Past Linear Temporal Logic with monadic numerical predicates and modular counting (`PastLTLMod`),
  together with its pure-past (`IsPastLTL`), monadic (`IsPastLTLMon`), and modular-counting
  (`IsLTLMod`) fragments;
- Counting LTL (`CountingFormula`, `CountingTerm`, `main.tex:642-656`) and its strict-past
  counting fragment `K_t[#]` (`IsKtHash`, `main.tex:649-656`);
- Benchmark languages: `parityLang` (`main.tex:167`), `majorityLang` (`main.tex:512`),
  `palindromeLang` (`main.tex:597`), and `dyck1Lang` (`main.tex:650-653`).
-/

public section

namespace Papers.arxiv_2509_24024

open FirstOrder Language

/-! ### First-order logic with monadic numerical predicates (`FO[Mon]`, `main.tex:516-529`) -/

/-- Relation symbols for first-order logic over finite words extended with arbitrary
monadic (unary) numerical predicates (`main.tex:220-221, 516-521`). -/
inductive WordMonRel (α : Type) : ℕ → Type
  /-- Strict linear order `<` on positions. -/
  | lt : WordMonRel α 2
  /-- Unary letter predicate `Q_a(x)`. -/
  | letter (a : α) : WordMonRel α 1
  /-- Unary numerical predicate `U(x)` for `U ⊆ ℕ`. -/
  | mon (U : Set ℕ) : WordMonRel α 1

/-- First-order vocabulary for words over `α` with arbitrary monadic numerical predicates. -/
@[expose]
def wordMonLanguage (α : Type) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := WordMonRel α

/-- Canonical structure of a finite word `w : List α` in `wordMonLanguage α`. -/
@[expose, instance_reducible]
def wordMonStructure {α : Type} (w : List α) :
    (wordMonLanguage α).Structure (Fin w.length) where
  funMap f := Empty.elim f
  RelMap
    | .lt, xs => xs 0 < xs 1
    | .letter a, xs => w[xs 0] = a
    | .mon U, xs => (xs 0).val ∈ U

/-- Language defined by a sentence `φ : (wordMonLanguage α).Sentence`. -/
@[expose]
def FOMon.language {α : Type} (φ : (wordMonLanguage α).Sentence) : _root_.Language α :=
  { w | let _ := wordMonStructure w; φ.Realize (Fin w.length) }

/-- A language `L` is definable in `FO[Mon]` (`main.tex:516-525`). -/
@[expose]
def FOMonDefinable {α : Type} (L : _root_.Language α) : Prop :=
  ∃ φ : (wordMonLanguage α).Sentence, FOMon.language φ = L

/-- Modular unary numerical predicate `Mod^d_r = { n : ℕ | n % d = r % d }` (`main.tex:520`). -/
@[expose]
def modPred (d r : ℕ) : Set ℕ := { n : ℕ | n % d = r % d }

/-- A formula in `wordMonLanguage α` uses only modular predicates `Mod^d_r` (`d ≥ 1`). -/
@[expose]
def WordMonFormula.IsMod {α : Type} :
    {n : ℕ} → (wordMonLanguage α).BoundedFormula Empty n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel (.lt) _ => True
  | _, .rel (.letter _) _ => True
  | _, .rel (.mon U) _ => ∃ d r : ℕ, 0 < d ∧ U = modPred d r
  | _, .imp φ ψ => WordMonFormula.IsMod φ ∧ WordMonFormula.IsMod ψ
  | _, .all φ => WordMonFormula.IsMod φ

/-- A language `L` is definable in `FO[Mod]` (`main.tex:587-590`). -/
@[expose]
def FOModDefinable {α : Type} (L : _root_.Language α) : Prop :=
  ∃ φ : (wordMonLanguage α).Sentence, WordMonFormula.IsMod φ ∧ FOMon.language φ = L

theorem FOModDefinable.foMonDefinable {α : Type} {L : _root_.Language α}
    (h : FOModDefinable L) : FOMonDefinable L :=
  let ⟨φ, _, hφ⟩ := h; ⟨φ, hφ⟩

/-- Inclusion of `Cslib.Logic.WordMSO.wordLanguage α` into `wordMonLanguage α`. -/
def wordToMonLHom (α : Type) :
    Cslib.Logic.WordMSO.wordLanguage α →ᴸ wordMonLanguage α where
  onFunction {_} f := Empty.elim f
  onRelation
    | _, .lt => .lt
    | _, .letter a => .letter a

theorem realize_onBoundedFormula_wordToMon {α : Type} (w : List α) :
    ∀ {k : ℕ} (φ : (Cslib.Logic.WordMSO.wordLanguage α).BoundedFormula Empty k)
      (xs : Fin k → Fin w.length),
      (let _ := wordMonStructure w;
        ((wordToMonLHom α).onBoundedFormula φ).Realize Empty.elim xs) ↔
      (let _ := Cslib.Logic.WordMSO.wordStructure w; φ.Realize Empty.elim xs) := by
  intro k φ
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    have ht : ∀ (t : (Cslib.Logic.WordMSO.wordLanguage α).Term (Empty ⊕ Fin _)),
        (let _ := wordMonStructure w;
          ((wordToMonLHom α).onTerm t).realize (Sum.elim Empty.elim xs)) =
        (let _ := Cslib.Logic.WordMSO.wordStructure w;
          t.realize (Sum.elim Empty.elim xs)) := by
      intro t
      cases t with
      | var v => rfl
      | func f _ => exact Empty.elim f
    dsimp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.Realize]
    rw [ht t₁, ht t₂]
  | rel R ts =>
    intro xs
    have ht : ∀ (i : Fin _),
        (let _ := wordMonStructure w;
          ((wordToMonLHom α).onTerm (ts i)).realize (Sum.elim Empty.elim xs)) =
        (let _ := Cslib.Logic.WordMSO.wordStructure w;
          (ts i).realize (Sum.elim Empty.elim xs)) := by
      intro i
      cases ts i with
      | var v => rfl
      | func f _ => exact Empty.elim f
    dsimp only [LHom.onBoundedFormula, BoundedFormula.Realize]
    cases R with
    | lt =>
      have hr := Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb w
        (fun i => (let _ := Cslib.Logic.WordMSO.wordStructure w;
          (ts i).realize (Sum.elim Empty.elim xs)))
      change (let _ := wordMonStructure w;
        ((wordToMonLHom α).onTerm (ts 0)).realize (Sum.elim Empty.elim xs) <
        ((wordToMonLHom α).onTerm (ts 1)).realize (Sum.elim Empty.elim xs)) ↔
        @FirstOrder.Language.Structure.RelMap _ _ (Cslib.Logic.WordMSO.wordStructure w) _
          Cslib.Logic.WordMSO.wordLanguage.ltSymb _
      rw [hr]
      dsimp only at ht ⊢
      rw [ht 0, ht 1]
    | letter a =>
      have hr := Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w a
        (fun i => (let _ := Cslib.Logic.WordMSO.wordStructure w;
          (ts i).realize (Sum.elim Empty.elim xs)))
      change (let _ := wordMonStructure w;
        w[((wordToMonLHom α).onTerm (ts 0)).realize (Sum.elim Empty.elim xs)] = a) ↔
        @FirstOrder.Language.Structure.RelMap _ _ (Cslib.Logic.WordMSO.wordStructure w) _
          (Cslib.Logic.WordMSO.wordLanguage.letterSymb a) _
      rw [hr]
      simp [ht 0]
  | imp φ ψ ih₁ ih₂ =>
    intro xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    intro xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

theorem foDefinable_imp_foMonDefinable {α : Type} {L : _root_.Language α}
    (h : Cslib.Logic.WordMSO.FODefinable L) : FOMonDefinable L := by
  obtain ⟨φ, rfl⟩ := Cslib.Logic.WordMSO.foDefinable_iff_exists_sentence.mp h
  refine ⟨(wordToMonLHom α).onSentence φ, ?_⟩
  ext w
  simp only [FOMon.language, Cslib.Logic.WordMSO.WordFO.language,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    LHom.onSentence, LHom.onFormula]
  have hd1 : (default : Empty → Fin w.length) = Empty.elim := funext fun e => Empty.elim e
  have hd2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := funext fun i => Fin.elim0 i
  change (let _ := wordMonStructure w;
      BoundedFormula.Realize ((wordToMonLHom α).onBoundedFormula φ) default default) ↔
    (let _ := Cslib.Logic.WordMSO.wordStructure w;
      BoundedFormula.Realize φ default default)
  rw [hd1, hd2]
  exact realize_onBoundedFormula_wordToMon w φ Fin.elim0

/-- Collect the finite list of monadic predicates occurring in a `wordMonLanguage` formula. -/
def WordMonFormula.monPreds {α : Type} :
    {n : ℕ} → (wordMonLanguage α).BoundedFormula Empty n → List (Set ℕ)
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel (.lt) _ => []
  | _, .rel (.letter _) _ => []
  | _, .rel (.mon U) _ => [U]
  | _, .imp φ ψ => WordMonFormula.monPreds φ ++ WordMonFormula.monPreds ψ
  | _, .all φ => WordMonFormula.monPreds φ

/-- Tag each position `i` of `w : List α` with the truth values of a finite family of
monadic numerical predicates `preds : Fin m → Set ℕ`. -/
noncomputable def tagWord {α : Type} {m : ℕ} (preds : Fin m → Set ℕ) (w : List α) :
    List (α × (Fin m → Bool)) := by
  classical
  exact List.ofFn fun i : Fin w.length => (w[i], fun k => decide (i.val ∈ preds k))

@[simp]
theorem length_tagWord {α : Type} {m : ℕ} (preds : Fin m → Set ℕ) (w : List α) :
    (tagWord preds w).length = w.length := by
  classical
  simp [tagWord]

theorem getElem_tagWord {α : Type} {m : ℕ} (preds : Fin m → Set ℕ) (w : List α)
    (i : ℕ) (hi : i < (tagWord preds w).length) :
    have hi' : i < w.length := by simpa using hi
    (tagWord preds w)[i]'hi = (w[i]'hi', fun k => by classical exact decide (i ∈ preds k)) := by
  classical
  simp [tagWord]

/-- Lift a term of `wordMonLanguage α` into `wordLanguage (α × (Fin m → Bool))`. -/
def WordMonFormula.liftTerm {α : Type} {m k : ℕ} :
    (wordMonLanguage α).Term (Empty ⊕ Fin k) →
    (Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool))).Term (Empty ⊕ Fin k)
  | .var v => .var v
  | .func f _ => Empty.elim f

/-- Translate a `wordMonLanguage α` formula whose monadic predicates lie in `preds : Fin m → Set ℕ`
into a pure `Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool))` formula. -/
noncomputable def WordMonFormula.toTaggedWordFO {α : Type} [Fintype α] {m : ℕ}
    (preds : Fin m → Set ℕ) :
    {k : ℕ} → (φ : (wordMonLanguage α).BoundedFormula Empty k) →
    (∀ U ∈ WordMonFormula.monPreds φ, ∃ j : Fin m, preds j = U) →
    (Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool))).BoundedFormula Empty k
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, _ => .equal (liftTerm t₁) (liftTerm t₂)
  | _, .rel (.lt) ts, _ =>
    .rel Cslib.Logic.WordMSO.wordLanguage.ltSymb (fun i => liftTerm (ts i))
  | _, .rel (.letter a) ts, _ =>
    (Finset.univ : Finset (Fin m → Bool)).toList.foldr
      (fun b acc =>
        (.rel (Cslib.Logic.WordMSO.wordLanguage.letterSymb (a, b))
          (fun i => liftTerm (ts i))) ⊔ acc)
      .falsum
  | _, .rel (.mon U) ts, hU =>
    let j : Fin m := (hU U (by simp [WordMonFormula.monPreds])).choose
    let good : List (α × (Fin m → Bool)) :=
      (Finset.univ.filter (fun p : α × (Fin m → Bool) => p.2 j = true)).toList
    good.foldr
      (fun p acc =>
        (.rel (Cslib.Logic.WordMSO.wordLanguage.letterSymb p)
          (fun i => liftTerm (ts i))) ⊔ acc)
      .falsum
  | _, .imp φ ψ, h =>
    .imp (toTaggedWordFO preds φ (fun U hU => h U (by simp [WordMonFormula.monPreds, hU])))
      (toTaggedWordFO preds ψ (fun U hU => h U (by simp [WordMonFormula.monPreds, hU])))
  | _, .all φ, h =>
    .all (toTaggedWordFO preds φ (fun U hU => h U (by simpa [WordMonFormula.monPreds] using hU)))

private theorem realize_foldr_sup {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α' : Type*} {k : ℕ} (l : List α') (f : α' → L.BoundedFormula Empty k)
    (xs : Fin k → M) :
    (l.foldr (fun a acc => f a ⊔ acc) .falsum).Realize Empty.elim xs ↔
      ∃ a ∈ l, (f a).Realize Empty.elim xs := by
  induction l with
  | nil => exact ⟨False.elim, fun ⟨_, h, _⟩ => List.not_mem_nil h⟩
  | cons a t ih =>
    simp only [List.foldr_cons, BoundedFormula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]

theorem WordMonFormula.realize_toTaggedWordFO {α : Type} [Fintype α] {m : ℕ}
    (preds : Fin m → Set ℕ) (w : List α) :
    ∀ {k : ℕ} (φ : (wordMonLanguage α).BoundedFormula Empty k)
      (hU : ∀ U ∈ WordMonFormula.monPreds φ, ∃ j : Fin m, preds j = U)
      (xs : Fin k → Fin w.length),
      (let _ := Cslib.Logic.WordMSO.wordStructure (tagWord preds w);
        (toTaggedWordFO preds φ hU).Realize Empty.elim
          (fun i => Fin.cast (length_tagWord preds w).symm (xs i))) ↔
      (let _ := wordMonStructure w; φ.Realize Empty.elim xs) := by
  classical
  intro k φ hU
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    have ht : ∀ (t : (wordMonLanguage α).Term (Empty ⊕ Fin _)),
        (let _ := Cslib.Logic.WordMSO.wordStructure (tagWord preds w);
          (liftTerm (m := m) t).realize
            (Sum.elim Empty.elim (fun i => Fin.cast (length_tagWord preds w).symm (xs i)))) =
        Fin.cast (length_tagWord preds w).symm
          (let _ := wordMonStructure w; t.realize (Sum.elim Empty.elim xs)) := by
      intro t
      cases t with
      | var v =>
        cases v with
        | inl e => exact Empty.elim e
        | inr i => rfl
      | func f _ => exact Empty.elim f
    simp only [toTaggedWordFO]
    change _ = _ ↔ _ = _
    rw [ht t₁, ht t₂]
    exact ⟨fun h => Fin.ext (congrArg (fun x : Fin (tagWord preds w).length => x.val) h),
      fun h => by rw [h]⟩
  | rel R ts =>
    intro xs
    have ht : ∀ (i : Fin _),
        (let _ := Cslib.Logic.WordMSO.wordStructure (tagWord preds w);
          (liftTerm (m := m) (ts i)).realize
            (Sum.elim Empty.elim (fun j => Fin.cast (length_tagWord preds w).symm (xs j)))) =
        Fin.cast (length_tagWord preds w).symm
          (let _ := wordMonStructure w; (ts i).realize (Sum.elim Empty.elim xs)) := by
      intro i
      cases ts i with
      | var v =>
        cases v with
        | inl e => exact Empty.elim e
        | inr j => rfl
      | func f _ => exact Empty.elim f
    cases R with
    | lt =>
      simp only [toTaggedWordFO]
      dsimp only [BoundedFormula.Realize]
      rw [Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb]
      change _ < _ ↔ _ < _
      rw [ht 0, ht 1]
      rfl
    | letter a =>
      simp only [toTaggedWordFO, realize_foldr_sup, Finset.mem_toList, Finset.mem_univ, true_and]
      have hrel : ∀ b : Fin m → Bool,
          @BoundedFormula.Realize (Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool)))
            (Fin (tagWord preds w).length)
            (Cslib.Logic.WordMSO.wordStructure (tagWord preds w)) Empty _
            (BoundedFormula.rel (Cslib.Logic.WordMSO.wordLanguage.letterSymb (a, b))
              (fun i => liftTerm (ts i)))
            Empty.elim (fun i => Fin.cast (length_tagWord preds w).symm (xs i)) ↔
          (tagWord preds w)[Fin.cast (length_tagWord preds w).symm
            (let _ := wordMonStructure w; (ts 0).realize (Sum.elim Empty.elim xs))] = (a, b) := by
        intro b
        dsimp only [BoundedFormula.Realize]
        rw [Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb]
        simp [ht 0]
      simp_rw [hrel]
      dsimp only [BoundedFormula.Realize]
      set idx : Fin w.length :=
        (let _ := wordMonStructure w; (ts 0).realize (Sum.elim Empty.elim xs))
      have hget : (tagWord preds w)[Fin.cast (length_tagWord preds w).symm idx] =
          (w[idx], fun r => decide (idx.val ∈ preds r)) := by
        exact getElem_tagWord preds w idx.val (by simp)
      change (∃ b, (tagWord preds w)[Fin.cast (length_tagWord preds w).symm idx] = (a, b)) ↔
        w[idx] = a
      constructor
      · rintro ⟨b, hb⟩
        rw [hget] at hb
        exact congrArg Prod.fst hb
      · intro ha
        refine ⟨fun r => decide (idx.val ∈ preds r), ?_⟩
        rw [hget]
        exact Prod.ext ha rfl
    | mon U =>
      simp only [toTaggedWordFO, realize_foldr_sup, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hrel : ∀ p : α × (Fin m → Bool),
          @BoundedFormula.Realize (Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool)))
            (Fin (tagWord preds w).length)
            (Cslib.Logic.WordMSO.wordStructure (tagWord preds w)) Empty _
            (BoundedFormula.rel (Cslib.Logic.WordMSO.wordLanguage.letterSymb p)
              (fun i => liftTerm (ts i)))
            Empty.elim (fun i => Fin.cast (length_tagWord preds w).symm (xs i)) ↔
          (tagWord preds w)[Fin.cast (length_tagWord preds w).symm
            (let _ := wordMonStructure w; (ts 0).realize (Sum.elim Empty.elim xs))] = p := by
        intro p
        dsimp only [BoundedFormula.Realize]
        rw [Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb]
        simp [ht 0]
      simp_rw [hrel]
      dsimp only [BoundedFormula.Realize]
      set idx : Fin w.length :=
        (let _ := wordMonStructure w; (ts 0).realize (Sum.elim Empty.elim xs))
      set j : Fin m := (hU U (by simp [WordMonFormula.monPreds])).choose
      have hj : preds j = U := (hU U (by simp [WordMonFormula.monPreds])).choose_spec
      have hget : (tagWord preds w)[Fin.cast (length_tagWord preds w).symm idx] =
          (w[idx], fun r => decide (idx.val ∈ preds r)) := by
        exact getElem_tagWord preds w idx.val (by simp)
      change (∃ p : α × (Fin m → Bool), p.2 j = true ∧
          (tagWord preds w)[Fin.cast (length_tagWord preds w).symm idx] = p) ↔ idx.val ∈ U
      constructor
      · rintro ⟨⟨a, b⟩, hbj, hab⟩
        rw [hget] at hab
        have h2 := congrFun (congrArg Prod.snd hab) j
        rw [hbj] at h2
        rw [← hj]
        exact of_decide_eq_true h2
      · intro hmem
        refine ⟨(w[idx], fun r => decide (idx.val ∈ preds r)), ?_, ?_⟩
        · exact decide_eq_true (by rwa [hj])
        · rw [hget]
  | imp φ ψ ih₁ ih₂ =>
    intro xs
    simp only [toTaggedWordFO, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    intro xs
    simp only [toTaggedWordFO, BoundedFormula.realize_all]
    constructor
    · intro h a
      have ha := h (Fin.cast (length_tagWord preds w).symm a)
      have hsnoc : Fin.snoc (α := fun _ => Fin (tagWord preds w).length)
          (fun i => Fin.cast (length_tagWord preds w).symm (xs i))
          (Fin.cast (length_tagWord preds w).symm a) =
          (fun i => Fin.cast (length_tagWord preds w).symm
            (Fin.snoc (α := fun _ => Fin w.length) xs a i)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc] at ha
      exact (ih _ (Fin.snoc xs a)).mp ha
    · intro h a
      let a' : Fin w.length := Fin.cast (length_tagWord preds w) a
      have hU' : ∀ U ∈ WordMonFormula.monPreds φ, ∃ j : Fin m, preds j = U :=
        fun U hmem => hU U (by simpa [WordMonFormula.monPreds] using hmem)
      have ha' := (ih hU' (Fin.snoc xs a')).mpr (h a')
      have hsnoc : Fin.snoc (α := fun _ => Fin (tagWord preds w).length)
          (fun i => Fin.cast (length_tagWord preds w).symm (xs i)) a =
          (fun i => Fin.cast (length_tagWord preds w).symm
            (Fin.snoc (α := fun _ => Fin w.length) xs a' i)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [a']
      rw [hsnoc]
      exact ha'

/-- Every `FO[Mon]` sentence over a finite alphabet reduces to a pure `WordFO` sentence
over the finite tagged alphabet `α × (Fin m → Bool)`. -/
theorem foMon_reduces_to_tagged_wordFO {α : Type} [Finite α]
    (φ : (wordMonLanguage α).Sentence) :
    ∃ (m : ℕ) (preds : Fin m → Set ℕ)
      (ψ : (Cslib.Logic.WordMSO.wordLanguage (α × (Fin m → Bool))).Sentence),
      ∀ w : List α, w ∈ FOMon.language φ ↔
        tagWord preds w ∈ Cslib.Logic.WordMSO.WordFO.language ψ := by
  have := Fintype.ofFinite α
  let L := WordMonFormula.monPreds φ
  have hmem : ∀ U ∈ WordMonFormula.monPreds φ, ∃ j : Fin L.length, L[j] = U := fun U hU => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
    exact ⟨⟨i, hi⟩, rfl⟩
  refine ⟨L.length, fun i => L[i], WordMonFormula.toTaggedWordFO (fun i => L[i]) φ hmem, ?_⟩
  intro w
  have h := WordMonFormula.realize_toTaggedWordFO (fun i => L[i]) w φ hmem Fin.elim0
  have heq : (fun i : Fin 0 => Fin.cast (length_tagWord (fun i => L[i]) w).symm (Fin.elim0 i)) =
      Fin.elim0 := funext fun i => Fin.elim0 i
  rw [heq] at h
  simp only [FOMon.language, Cslib.Logic.WordMSO.WordFO.language,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  have hd1 : (default : Empty → Fin w.length) = Empty.elim := funext fun e => Empty.elim e
  have hd2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := funext fun i => Fin.elim0 i
  have hd3 : (default : Empty → Fin (tagWord (fun i => L[i]) w).length) = Empty.elim :=
    funext fun e => Empty.elim e
  have hd4 : (default : Fin 0 → Fin (tagWord (fun i => L[i]) w).length) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  change (let _ := wordMonStructure w; BoundedFormula.Realize φ default default) ↔
    (let _ := Cslib.Logic.WordMSO.wordStructure (tagWord (fun i => L[i]) w);
      BoundedFormula.Realize (WordMonFormula.toTaggedWordFO (fun i => L[i]) φ hmem)
        default default)
  rw [hd1, hd2, hd3, hd4]
  exact h.symm

/-! ### Past-LTL with monadic predicates and modular counting (`PastLTLMod`) -/

/-- Past Linear Temporal Logic over finite words extended with unary numerical predicates
and strict-past modular counting `modCount p r φ` (`#_{j < i}[φ] ≡ r (mod p)`). -/
inductive PastLTLMod (α : Type*) : Type _
  /-- Letter test `Q_a` at current position. -/
  | letter (a : α) : PastLTLMod α
  /-- Unary numerical predicate `U(i)` at current position `i`. -/
  | mon (U : Set ℕ) : PastLTLMod α
  /-- Falsum `⊥`. -/
  | falsum : PastLTLMod α
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : PastLTLMod α) : PastLTLMod α
  /-- Yesterday `Y φ`: `i > 0` and `φ` holds at `i - 1`. -/
  | prev (φ : PastLTLMod α) : PastLTLMod α
  /-- Strict Since `φ S ψ`: `∃ j < i, ψ(j) ∧ ∀ k ∈ (j, i), φ(k)`. -/
  | since (φ ψ : PastLTLMod α) : PastLTLMod α
  /-- Modular strict-past counting: `#{j < i | φ(j)} % p = r % p` (for `p > 0`). -/
  | modCount (p r : ℕ) (φ : PastLTLMod α) : PastLTLMod α

namespace PastLTLMod

/-- Logical negation `¬ φ` in `PastLTLMod`. -/
@[expose] def not {α : Type*} (φ : PastLTLMod α) : PastLTLMod α := .imp φ .falsum

/-- Logical truth `⊤` in `PastLTLMod`. -/
@[expose] def top {α : Type*} : PastLTLMod α := not .falsum

/-- Logical disjunction `φ ∨ ψ` in `PastLTLMod`. -/
@[expose] def or {α : Type*} (φ ψ : PastLTLMod α) : PastLTLMod α := .imp (not φ) ψ

/-- Logical conjunction `φ ∧ ψ` in `PastLTLMod`. -/
@[expose] def and {α : Type*} (φ ψ : PastLTLMod α) : PastLTLMod α := not (.imp φ (not ψ))

/-- Strict-past operator `O φ` ("at some strictly earlier position, `φ` holds"). -/
@[expose] def once {α : Type*} (φ : PastLTLMod α) : PastLTLMod α := .since top φ

/-- Disjunction of a list of `PastLTLMod` formulas. -/
@[expose] def anyList {α : Type*} : List (PastLTLMod α) → PastLTLMod α
  | [] => .falsum
  | φ :: fs => or φ (anyList fs)

/-- Semantics of `PastLTLMod` at position `i : Fin w.length` of a word `w : List α`. -/
@[expose]
def eval {α : Type*} (w : List α) : PastLTLMod α → Fin w.length → Prop
  | .letter a, i => w[i] = a
  | .mon U, i => i.val ∈ U
  | .falsum, _ => False
  | .imp φ ψ, i => eval w φ i → eval w ψ i
  | .prev φ, i => ∃ h : 0 < i.val, eval w φ ⟨i.val - 1, by omega⟩
  | .since φ ψ, i =>
      ∃ j : Fin w.length, j < i ∧ eval w ψ j ∧
        ∀ k : Fin w.length, j < k → k < i → eval w φ k
  | .modCount p r φ, i => by
      classical
      exact (Finset.univ.filter (fun j : Fin w.length => j < i ∧ eval w φ j)).card % p = r % p

@[simp]
theorem eval_not {α : Type*} (w : List α) (φ : PastLTLMod α) (i : Fin w.length) :
    eval w (not φ) i ↔ ¬ eval w φ i := Iff.rfl

@[simp]
theorem eval_top {α : Type*} (w : List α) (i : Fin w.length) :
    eval w top i := fun h => h

@[simp]
theorem eval_or {α : Type*} (w : List α) (φ ψ : PastLTLMod α) (i : Fin w.length) :
    eval w (or φ ψ) i ↔ eval w φ i ∨ eval w ψ i := by
  simp [or, eval, not, or_iff_not_imp_left]

@[simp]
theorem eval_and {α : Type*} (w : List α) (φ ψ : PastLTLMod α) (i : Fin w.length) :
    eval w (and φ ψ) i ↔ eval w φ i ∧ eval w ψ i := by
  simp [and, eval, not]

@[simp]
theorem eval_once {α : Type*} (w : List α) (φ : PastLTLMod α) (i : Fin w.length) :
    eval w (once φ) i ↔ ∃ j : Fin w.length, j < i ∧ eval w φ j := by
  simp [once, eval]

theorem eval_anyList {α : Type*} (w : List α) (l : List (PastLTLMod α)) (i : Fin w.length) :
    eval w (anyList l) i ↔ ∃ φ ∈ l, eval w φ i := by
  induction l with
  | nil => simp [anyList, eval]
  | cons φ fs ih => simp [anyList, ih]

/-- Pure Past-LTL fragment (no `mon` and no `modCount`). -/
@[expose]
def IsPurePast {α : Type*} : PastLTLMod α → Prop
  | .letter _ => True
  | .mon _ => False
  | .falsum => True
  | .imp φ ψ => φ.IsPurePast ∧ ψ.IsPurePast
  | .prev φ => φ.IsPurePast
  | .since φ ψ => φ.IsPurePast ∧ ψ.IsPurePast
  | .modCount _ _ _ => False

/-- Monadic Past-LTL fragment (`LTL[Mon]`, no `modCount`). -/
@[expose]
def IsMonPast {α : Type*} : PastLTLMod α → Prop
  | .letter _ => True
  | .mon _ => True
  | .falsum => True
  | .imp φ ψ => φ.IsMonPast ∧ ψ.IsMonPast
  | .prev φ => φ.IsMonPast
  | .since φ ψ => φ.IsMonPast ∧ ψ.IsMonPast
  | .modCount _ _ _ => False

/-- Well-formed modular Past-LTL fragment (all `modCount` moduli positive). -/
@[expose]
def IsModValid {α : Type*} : PastLTLMod α → Prop
  | .letter _ => True
  | .mon _ => True
  | .falsum => True
  | .imp φ ψ => φ.IsModValid ∧ ψ.IsModValid
  | .prev φ => φ.IsModValid
  | .since φ ψ => φ.IsModValid ∧ ψ.IsModValid
  | .modCount p _ φ => 0 < p ∧ φ.IsModValid

/-- Language of a `(acceptEmpty, φ)` pair: `acceptEmpty` decides `[]`, and `φ` is evaluated
at the last position `w.length - 1` of nonempty words. -/
@[expose]
def language {α : Type*} (acceptEmpty : Bool) (φ : PastLTLMod α) : _root_.Language α :=
  { w | if h : w.length = 0 then acceptEmpty = true else eval w φ ⟨w.length - 1, by omega⟩ }

/-- Pure Past-LTL definability. -/
@[expose]
def PurePastDefinable {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (b : Bool) (φ : PastLTLMod α), φ.IsPurePast ∧ language b φ = L

/-- Monadic Past-LTL definability. -/
@[expose]
def MonPastDefinable {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (b : Bool) (φ : PastLTLMod α), φ.IsMonPast ∧ language b φ = L

/-- Modular-counting Past-LTL definability. -/
@[expose]
def ModPastDefinable {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ (b : Bool) (φ : PastLTLMod α), φ.IsModValid ∧ language b φ = L

end PastLTLMod

/-! ### Counting LTL and `K_t[#]` (`main.tex:642-662`) -/

universe u

mutual
/-- Counting LTL formulas with unary numerical predicates (`main.tex:642-662`). -/
inductive CountingFormula (α : Type u) : Type u
  | letter (a : α) : CountingFormula α
  | mon (U : Set ℕ) : CountingFormula α
  | falsum : CountingFormula α
  | imp (φ ψ : CountingFormula α) : CountingFormula α
  | prev (φ : CountingFormula α) : CountingFormula α
  | next (φ : CountingFormula α) : CountingFormula α
  | since (φ ψ : CountingFormula α) : CountingFormula α
  | until (φ ψ : CountingFormula α) : CountingFormula α
  | le (t₁ t₂ : CountingTerm α) : CountingFormula α

/-- Linear counting terms `c | ←#[φ] | →#[φ] | C + C' | C - C'` (`main.tex:644`). -/
inductive CountingTerm (α : Type u) : Type u
  | const (c : ℤ) : CountingTerm α
  | leftCount (φ : CountingFormula α) : CountingTerm α
  | rightCount (φ : CountingFormula α) : CountingTerm α
  | add (t₁ t₂ : CountingTerm α) : CountingTerm α
  | sub (t₁ t₂ : CountingTerm α) : CountingTerm α
end

mutual
/-- Semantics of `CountingFormula` on `w · EOS` at position `i : Fin (w.length + 1)`.
At `i = Fin.last w.length` (`EOS`), all letter predicates `letter a` are false, while
`leftCount` ranges over all word positions `0, ..., w.length - 1` (`main.tex:650-653`). -/
@[expose]
noncomputable def CountingFormula.eval {α : Type*} (w : List α) :
    CountingFormula α → Fin (w.length + 1) → Prop
  | .letter a, i => ∃ h : i.val < w.length, w[i.val]'h = a
  | .mon U, i => i.val ∈ U
  | .falsum, _ => False
  | .imp φ ψ, i => φ.eval w i → ψ.eval w i
  | .prev φ, i => ∃ h : 0 < i.val, φ.eval w ⟨i.val - 1, by omega⟩
  | .next φ, i => ∃ h : i.val + 1 < w.length + 1, φ.eval w ⟨i.val + 1, h⟩
  | .since φ ψ, i =>
      ∃ j : Fin (w.length + 1), j < i ∧ ψ.eval w j ∧
        ∀ k : Fin (w.length + 1), j < k → k < i → φ.eval w k
  | .until φ ψ, i =>
      ∃ j : Fin (w.length + 1), i < j ∧ ψ.eval w j ∧
        ∀ k : Fin (w.length + 1), i < k → k < j → φ.eval w k
  | .le t₁ t₂, i => t₁.eval w i ≤ t₂.eval w i

/-- Semantics of `CountingTerm` on `w · EOS` at position `i : Fin (w.length + 1)`. -/
@[expose]
noncomputable def CountingTerm.eval {α : Type*} (w : List α) :
    CountingTerm α → Fin (w.length + 1) → ℤ
  | .const c, _ => c
  | .leftCount φ, i => by
      classical
      exact ((Finset.univ.filter (fun j : Fin (w.length + 1) => j < i ∧ φ.eval w j)).card : ℤ)
  | .rightCount φ, i => by
      classical
      exact ((Finset.univ.filter (fun j : Fin (w.length + 1) => i < j ∧ φ.eval w j)).card : ℤ)
  | .add t₁ t₂, i => t₁.eval w i + t₂.eval w i
  | .sub t₁ t₂, i => t₁.eval w i - t₂.eval w i
end

/-- Language accepted by a `CountingFormula` evaluated at the `EOS` position `Fin.last w.length`. -/
@[expose]
def CountingFormula.language {α : Type*} (φ : CountingFormula α) : _root_.Language α :=
  { w | φ.eval w (Fin.last w.length) }

/-- Definability in Counting LTL extended with unary numerical predicates (`main.tex:659`). -/
@[expose]
def CountingLTLMonDefinable {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ φ : CountingFormula α, φ.language = L

mutual
/-- Membership in the `K_t[#]` fragment (`main.tex:649-654`): no temporal operators,
no monadic numerical predicates, and no `rightCount` terms. -/
@[expose]
def CountingFormula.IsKtHash {α : Type*} : CountingFormula α → Prop
  | .letter _ => True
  | .mon _ => False
  | .falsum => True
  | .imp φ ψ => φ.IsKtHash ∧ ψ.IsKtHash
  | .prev _ => False
  | .next _ => False
  | .since _ _ => False
  | .until _ _ => False
  | .le t₁ t₂ => t₁.IsKtHash ∧ t₂.IsKtHash

/-- `K_t[#]` restriction on counting terms (forbids `rightCount`). -/
@[expose]
def CountingTerm.IsKtHash {α : Type*} : CountingTerm α → Prop
  | .const _ => True
  | .leftCount φ => φ.IsKtHash
  | .rightCount _ => False
  | .add t₁ t₂ => t₁.IsKtHash ∧ t₂.IsKtHash
  | .sub t₁ t₂ => t₁.IsKtHash ∧ t₂.IsKtHash
end

/-- Definability in the `K_t[#]` fragment (`main.tex:649-660, 738-740`). -/
@[expose]
def KtHashDefinable {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ φ : CountingFormula α, φ.IsKtHash ∧ φ.language = L

/-! ### Benchmark languages (`main.tex:167, 512, 597, 650-653`) -/

/-- `PARITY := { w ∈ Bool* | |w|_true ≡ 0 (mod 2) }` (`main.tex:167`). -/
@[expose]
def parityLang : _root_.Language Bool :=
  { w | w.count true % 2 = 0 }

/-- `MAJ := { w ∈ Bool* | |w|_true ≥ |w|_false }` (`main.tex:512`). -/
@[expose]
def majorityLang : _root_.Language Bool :=
  { w | w.count false ≤ w.count true }

/-- `Palindrome := { w ∈ α* | w = w.reverse }` (`main.tex:597`). -/
@[expose]
def palindromeLang (α : Type*) : _root_.Language α :=
  { w | w = w.reverse }

/-- `Dyck-1` over `Bool` (`true` = `(`, `false` = `)`) (`main.tex:650-653`):
equal total counts of `(` and `)`, and every prefix has at least as many `(` as `)`. -/
@[expose]
def dyck1Lang : _root_.Language Bool :=
  { w | w.count true = w.count false ∧
      ∀ k ≤ w.length, (w.take k).count false ≤ (w.take k).count true }

private theorem foldl_bne_eq_decide_count_mod_two (w : List Bool) (init : Bool) :
    w.foldl bne init = (init ^^ decide (w.count true % 2 = 1)) := by
  induction w generalizing init with
  | nil => simp
  | cons b bs ih =>
    cases b
    · rw [List.foldl_cons, List.count_cons_of_ne (by decide)]
      cases init <;> simp [ih]
    · rw [List.foldl_cons, List.count_cons_self]
      by_cases hp : bs.count true % 2 = 1
      · have hp2 : (bs.count true + 1) % 2 ≠ 1 := by omega
        cases init <;> simp [ih, hp, hp2]
      · have hp2 : (bs.count true + 1) % 2 = 1 := by omega
        cases init <;> simp [ih, hp, hp2]

/-- `parityLang` is the complement of `_root_.Language.ofSlices Cslib.parity`. -/
theorem parityLang_eq_compl_cslib :
    parityLang = (_root_.Language.ofSlices Cslib.parity)ᶜ := by
  ext w
  change w.count true % 2 = 0 ↔ w ∉ _root_.Language.ofSlices Cslib.parity
  rw [_root_.Language.mem_ofSlices, ← Cslib.foldl_bne_eq_parity,
    foldl_bne_eq_decide_count_mod_two]
  simp only [Bool.false_xor, decide_eq_true_eq]
  omega

/-- `majorityLang` equals `_root_.Language.ofSlices Cslib.majority`. -/
theorem majorityLang_eq_cslib :
    majorityLang = _root_.Language.ofSlices Cslib.majority := by
  ext w
  change w.count false ≤ w.count true ↔ w ∈ _root_.Language.ofSlices Cslib.majority
  rw [_root_.Language.mem_ofSlices]
  change w.count false ≤ w.count true ↔
    Cslib.majority w.length (fun i => w[i]) = true
  rw [Cslib.majority_eq_true_iff]
  have hcnt : Cslib.BitString.weight (fun i : Fin w.length => w[i]) = w.count true := by
    rw [← Cslib.BitString.count_true_ofFn]
    simp
  have htot : ∀ l : List Bool, l.count true + l.count false = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      cases b
      · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]
        omega
      · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]
        omega
  have htotw := htot w
  rw [hcnt]
  omega

/-! ### Semantic evaluation API for `PastLTLMod` and `CountingFormula` -/

theorem PastLTLMod.eval_letter {α : Type*} (w : List α) (a : α) (i : Fin w.length) :
    PastLTLMod.eval w (.letter a) i ↔ w[i] = a := Iff.rfl

theorem PastLTLMod.eval_mon {α : Type*} (w : List α) (U : Set ℕ) (i : Fin w.length) :
    PastLTLMod.eval w (.mon U) i ↔ i.val ∈ U := Iff.rfl

theorem PastLTLMod.eval_falsum {α : Type*} (w : List α) (i : Fin w.length) :
    PastLTLMod.eval w .falsum i ↔ False := Iff.rfl

theorem PastLTLMod.eval_imp {α : Type*} (w : List α) (φ ψ : PastLTLMod α) (i : Fin w.length) :
    PastLTLMod.eval w (.imp φ ψ) i ↔ (PastLTLMod.eval w φ i → PastLTLMod.eval w ψ i) := Iff.rfl

theorem PastLTLMod.eval_prev {α : Type*} (w : List α) (φ : PastLTLMod α) (i : Fin w.length) :
    PastLTLMod.eval w (.prev φ) i ↔
      ∃ h : 0 < i.val, PastLTLMod.eval w φ ⟨i.val - 1, by omega⟩ := Iff.rfl

theorem PastLTLMod.eval_since {α : Type*} (w : List α) (φ ψ : PastLTLMod α) (i : Fin w.length) :
    PastLTLMod.eval w (.since φ ψ) i ↔
      ∃ j : Fin w.length, j < i ∧ PastLTLMod.eval w ψ j ∧
        ∀ k : Fin w.length, j < k → k < i → PastLTLMod.eval w φ k := Iff.rfl

theorem PastLTLMod.eval_modCount {α : Type*} (w : List α) (p r : ℕ) (φ : PastLTLMod α)
    (i : Fin w.length) :
    PastLTLMod.eval w (.modCount p r φ) i ↔ by
      classical
      exact (Finset.univ.filter (fun j : Fin w.length => j < i ∧ PastLTLMod.eval w φ j)).card % p =
        r % p := Iff.rfl

theorem PastLTLMod.isMonPast_letter {α : Type*} (a : α) :
    (PastLTLMod.letter a).IsMonPast := trivial

theorem PastLTLMod.isMonPast_mon {α : Type*} (U : Set ℕ) :
    (PastLTLMod.mon (α := α) U).IsMonPast := trivial

theorem PastLTLMod.isMonPast_falsum {α : Type*} :
    (PastLTLMod.falsum (α := α)).IsMonPast := trivial

theorem PastLTLMod.isMonPast_imp {α : Type*} {φ ψ : PastLTLMod α} :
    (PastLTLMod.imp φ ψ).IsMonPast ↔ φ.IsMonPast ∧ ψ.IsMonPast := Iff.rfl

theorem PastLTLMod.isMonPast_prev {α : Type*} {φ : PastLTLMod α} :
    (PastLTLMod.prev φ).IsMonPast ↔ φ.IsMonPast := Iff.rfl

theorem PastLTLMod.isMonPast_since {α : Type*} {φ ψ : PastLTLMod α} :
    (PastLTLMod.since φ ψ).IsMonPast ↔ φ.IsMonPast ∧ ψ.IsMonPast := Iff.rfl

theorem PastLTLMod.isMonPast_not {α : Type*} {φ : PastLTLMod α} (h : φ.IsMonPast) :
    (PastLTLMod.not φ).IsMonPast := ⟨h, trivial⟩

theorem PastLTLMod.isMonPast_and {α : Type*} {φ ψ : PastLTLMod α}
    (hφ : φ.IsMonPast) (hψ : ψ.IsMonPast) : (PastLTLMod.and φ ψ).IsMonPast :=
  ⟨⟨hφ, ⟨hψ, trivial⟩⟩, trivial⟩

theorem PastLTLMod.isMonPast_or {α : Type*} {φ ψ : PastLTLMod α}
    (hφ : φ.IsMonPast) (hψ : ψ.IsMonPast) : (PastLTLMod.or φ ψ).IsMonPast :=
  ⟨⟨hφ, trivial⟩, hψ⟩

theorem PastLTLMod.isModValid_letter {α : Type*} (a : α) :
    (PastLTLMod.letter a).IsModValid := trivial

theorem PastLTLMod.isModValid_mon {α : Type*} (U : Set ℕ) :
    (PastLTLMod.mon (α := α) U).IsModValid := trivial

theorem PastLTLMod.isModValid_falsum {α : Type*} :
    (PastLTLMod.falsum (α := α)).IsModValid := trivial

theorem PastLTLMod.isModValid_modCount {α : Type*} {p r : ℕ} {φ : PastLTLMod α}
    (hp : 0 < p) (hφ : φ.IsModValid) : (PastLTLMod.modCount p r φ).IsModValid :=
  ⟨hp, hφ⟩

theorem PastLTLMod.isModValid_not {α : Type*} {φ : PastLTLMod α} (h : φ.IsModValid) :
    (PastLTLMod.not φ).IsModValid := ⟨h, trivial⟩

theorem PastLTLMod.isModValid_and {α : Type*} {φ ψ : PastLTLMod α}
    (hφ : φ.IsModValid) (hψ : ψ.IsModValid) : (PastLTLMod.and φ ψ).IsModValid :=
  ⟨⟨hφ, ⟨hψ, trivial⟩⟩, trivial⟩

theorem PastLTLMod.isModValid_or {α : Type*} {φ ψ : PastLTLMod α}
    (hφ : φ.IsModValid) (hψ : ψ.IsModValid) : (PastLTLMod.or φ ψ).IsModValid :=
  ⟨⟨hφ, trivial⟩, hψ⟩

theorem CountingFormula.eval_letter {α : Type*} (w : List α) (a : α) (i : Fin (w.length + 1)) :
    (CountingFormula.letter a).eval w i ↔ ∃ h : i.val < w.length, w[i.val]'h = a := Iff.rfl

theorem CountingFormula.eval_mon {α : Type*} (w : List α) (U : Set ℕ) (i : Fin (w.length + 1)) :
    (CountingFormula.mon (α := α) U).eval w i ↔ i.val ∈ U := Iff.rfl

theorem CountingFormula.eval_falsum {α : Type*} (w : List α) (i : Fin (w.length + 1)) :
    (CountingFormula.falsum (α := α)).eval w i ↔ False := Iff.rfl

theorem CountingFormula.eval_imp {α : Type*} (w : List α) (φ ψ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.imp φ ψ).eval w i ↔ (φ.eval w i → ψ.eval w i) := Iff.rfl

theorem CountingFormula.eval_prev {α : Type*} (w : List α) (φ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.prev φ).eval w i ↔
      ∃ h : 0 < i.val, φ.eval w ⟨i.val - 1, by omega⟩ := Iff.rfl

theorem CountingFormula.eval_next {α : Type*} (w : List α) (φ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.next φ).eval w i ↔
      ∃ h : i.val + 1 < w.length + 1, φ.eval w ⟨i.val + 1, h⟩ := Iff.rfl

theorem CountingFormula.eval_since {α : Type*} (w : List α) (φ ψ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.since φ ψ).eval w i ↔
      ∃ j : Fin (w.length + 1), j < i ∧ ψ.eval w j ∧
        ∀ k : Fin (w.length + 1), j < k → k < i → φ.eval w k := Iff.rfl

theorem CountingFormula.eval_until {α : Type*} (w : List α) (φ ψ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.until φ ψ).eval w i ↔
      ∃ j : Fin (w.length + 1), i < j ∧ ψ.eval w j ∧
        ∀ k : Fin (w.length + 1), i < k → k < j → φ.eval w k := Iff.rfl

theorem CountingFormula.eval_le {α : Type*} (w : List α) (t₁ t₂ : CountingTerm α)
    (i : Fin (w.length + 1)) :
    (CountingFormula.le t₁ t₂).eval w i ↔ t₁.eval w i ≤ t₂.eval w i := Iff.rfl

theorem CountingTerm.eval_const {α : Type*} (w : List α) (c : ℤ) (i : Fin (w.length + 1)) :
    (CountingTerm.const (α := α) c).eval w i = c := rfl

theorem CountingTerm.eval_leftCount {α : Type*} (w : List α) (φ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingTerm.leftCount φ).eval w i = by
      classical
      exact ((Finset.univ.filter (fun j : Fin (w.length + 1) => j < i ∧ φ.eval w j)).card : ℤ) :=
  rfl

theorem CountingTerm.eval_rightCount {α : Type*} (w : List α) (φ : CountingFormula α)
    (i : Fin (w.length + 1)) :
    (CountingTerm.rightCount φ).eval w i = by
      classical
      exact ((Finset.univ.filter (fun j : Fin (w.length + 1) => i < j ∧ φ.eval w j)).card : ℤ) :=
  rfl

theorem CountingTerm.eval_add {α : Type*} (w : List α) (t₁ t₂ : CountingTerm α)
    (i : Fin (w.length + 1)) :
    (CountingTerm.add t₁ t₂).eval w i = t₁.eval w i + t₂.eval w i := rfl

theorem CountingTerm.eval_sub {α : Type*} (w : List α) (t₁ t₂ : CountingTerm α)
    (i : Fin (w.length + 1)) :
    (CountingTerm.sub t₁ t₂).eval w i = t₁.eval w i - t₂.eval w i := rfl

end Papers.arxiv_2509_24024
