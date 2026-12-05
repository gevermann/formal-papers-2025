module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Mathlib.Computability.Reduce
public import TauCeti.Computability.RE
public import Papers.arxiv_2501_00489.Filtration
public import Papers.arxiv_2501_00489.Intuitionistic
import Mathlib.Data.List.OfFn

/-!
# Many-Valued Modal Logic: Computable Coding and List Sequents

List-backed representations of modal and propositional sequents (`ListSequent`, `ListPropSequent`),
prefix token coding (`FormulaToken`, `Formula.toTokens`, `validFormulaTokens`, `parseFormulaTokens`)
yielding `Primcodable` instances for `Formula S P` and `PropFormula S P`, and `Computable` list
combinators for Karniel and Kaminski's many-valued modal logics, formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2501_00489.ListSequent`, `Papers.arxiv_2501_00489.ListSequent.toSequent`,
  `Papers.arxiv_2501_00489.toTheoryList`, `Papers.arxiv_2501_00489.listSetEq`,
  `Papers.arxiv_2501_00489.listSeqEq`: list-backed modal sequents and theories with computable
  set-equality checks.
- `Papers.arxiv_2501_00489.ListPropSequent`,
  `Papers.arxiv_2501_00489.ListPropSequent.toPropSequent`,
  `Papers.arxiv_2501_00489.toPropTheoryList`,
  `Papers.arxiv_2501_00489.ListPropSequent.boxTranslate`,
  `Papers.arxiv_2501_00489.ListPropSequent.boxTranslateMod`: list-backed propositional sequents
  and their G\"odel box translations.
- `Papers.arxiv_2501_00489.FormulaToken`, `Papers.arxiv_2501_00489.Formula.toTokens`,
  `Papers.arxiv_2501_00489.validFormulaTokens`,
  `Papers.arxiv_2501_00489.parseFormulaTokens`,
  `Papers.arxiv_2501_00489.primcodableFormula`,
  `Papers.arxiv_2501_00489.primcodablePropFormula`: prefix token encoding and primitive
  recursive coding API for formulas, sequents, and translations.

## Source correspondence

- Section 2: effective representation of formulas, labelled formulas, and
  finite sequents.
- Section 5, Corollary 25: effective coding of
  formulas, sequents, finite theories, and truth tables for strong decidability.
- Section 7, Definition 30 and
  Remark 33: effective G\"odel translations on list sequents.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP

section ListSequents

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- A list-backed finite modal sequent $\Gamma \rightarrow \Delta$ of labelled formulas, suitable
for effective coding and decision procedures. -/
@[ext]
structure ListSequent {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV) where
  /-- Antecedent list $\Gamma$ of labelled modal formulas. -/
  antecedent : List (LabelledFormula S P)
  /-- Succedent list $\Delta$ of labelled modal formulas. -/
  succedent : List (LabelledFormula S P)

instance instDecidableEqListSequent [DecidableEq V] [DecidableEq S.Conn] [DecidableEq P] :
    DecidableEq (ListSequent S P) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  exact if ha : a₁ = a₂ then
    if hb : b₁ = b₂ then isTrue (by subst ha hb; rfl)
    else isFalse (fun h ↦ hb (congrArg ListSequent.succedent h))
  else isFalse (fun h ↦ ha (congrArg ListSequent.antecedent h))

namespace ListSequent

/-- Convert a list-backed modal sequent to a `Sequent S P`. -/
def toSequent (s : ListSequent S P) : Sequent S P where
  antecedent := {lf | lf ∈ s.antecedent}
  antecedent_finite := s.antecedent.finite_toSet
  succedent := {lf | lf ∈ s.succedent}
  succedent_finite := s.succedent.finite_toSet

lemma toSequent_def (s : ListSequent S P) :
    s.toSequent =
      ⟨{lf | lf ∈ s.antecedent}, s.antecedent.finite_toSet,
        {lf | lf ∈ s.succedent}, s.succedent.finite_toSet⟩ :=
  rfl

@[simp, grind =]
theorem antecedent_toSequent (s : ListSequent S P) :
    s.toSequent.antecedent = {lf | lf ∈ s.antecedent} := rfl

@[simp, grind =]
theorem succedent_toSequent (s : ListSequent S P) :
    s.toSequent.succedent = {lf | lf ∈ s.succedent} := rfl

end ListSequent

/-- Convert a finite list of list-backed modal sequents into a `Set (Sequent S P)`. -/
def toTheoryList (Th : List (ListSequent S P)) : Set (Sequent S P) :=
  ListSequent.toSequent '' {s | s ∈ Th}

lemma toTheoryList_def (Th : List (ListSequent S P)) :
    toTheoryList Th = ListSequent.toSequent '' {s | s ∈ Th} := rfl

@[simp, grind =]
theorem mem_toTheoryList_iff {Th : List (ListSequent S P)} {s : Sequent S P} :
    s ∈ toTheoryList Th ↔ ∃ s' ∈ Th, s'.toSequent = s := Iff.rfl

theorem toTheoryList_finite (Th : List (ListSequent S P)) : (toTheoryList Th).Finite :=
  Th.finite_toSet.image ListSequent.toSequent

/-- Decidable Boolean check for equality of the underlying sets of two lists. -/
def listSetEq {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : Bool :=
  l₁.all (fun x ↦ decide (x ∈ l₂)) && l₂.all (fun x ↦ decide (x ∈ l₁))

lemma listSetEq_def {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listSetEq l₁ l₂ = (l₁.all (fun x ↦ decide (x ∈ l₂)) && l₂.all (fun x ↦ decide (x ∈ l₁))) :=
  rfl

@[simp, grind =]
theorem listSetEq_iff {α : Type*} [DecidableEq α] {l₁ l₂ : List α} :
    listSetEq l₁ l₂ = true ↔ ({x | x ∈ l₁} : Set α) = {x | x ∈ l₂} := by
  simp only [listSetEq_def, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Set.ext_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨fun hx ↦ h₁ x hx, fun hx ↦ h₂ x hx⟩,
    fun h ↦ ⟨fun x hx ↦ (h x).mp hx, fun x hx ↦ (h x).mpr hx⟩⟩

/-- Decidable Boolean check that two `ListSequent`s denote the same `Sequent S P`. -/
def listSeqEq [DecidableEq V] [DecidableEq S.Conn] [DecidableEq P]
    (s₁ s₂ : ListSequent S P) : Bool :=
  listSetEq s₁.antecedent s₂.antecedent && listSetEq s₁.succedent s₂.succedent

lemma listSeqEq_def [DecidableEq V] [DecidableEq S.Conn] [DecidableEq P]
    (s₁ s₂ : ListSequent S P) :
    listSeqEq s₁ s₂ =
      (listSetEq s₁.antecedent s₂.antecedent && listSetEq s₁.succedent s₂.succedent) := rfl

@[simp, grind =]
theorem listSeqEq_iff [DecidableEq V] [DecidableEq S.Conn] [DecidableEq P]
    {s₁ s₂ : ListSequent S P} :
    listSeqEq s₁ s₂ = true ↔ s₁.toSequent = s₂.toSequent := by
  simp only [listSeqEq_def, Bool.and_eq_true, listSetEq_iff, Sequent.ext_iff,
    ListSequent.antecedent_toSequent, ListSequent.succedent_toSequent]

theorem exists_list_of_finite {α : Type*} {s : Set α} (hs : s.Finite) :
    ∃ l : List α, ({x | x ∈ l} : Set α) = s := by
  classical
  exact ⟨hs.toFinset.toList, by ext x; simp⟩

theorem exists_listSequent_of_sequent (s : Sequent S P) :
    ∃ s' : ListSequent S P, s'.toSequent = s := by
  obtain ⟨la, ha⟩ := exists_list_of_finite s.antecedent_finite
  obtain ⟨ls, hs⟩ := exists_list_of_finite s.succedent_finite
  exact ⟨⟨la, ls⟩, Sequent.ext ha hs⟩

/-- A list-backed finite modal-free propositional sequent $\Gamma \rightarrow \Delta$ in
`mvIL`. -/
@[ext]
structure ListPropSequent {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV) where
  /-- Antecedent list $\Gamma$ of labelled propositional formulas. -/
  antecedent : List (LabelledPropFormula S P)
  /-- Succedent list $\Delta$ of labelled propositional formulas. -/
  succedent : List (LabelledPropFormula S P)

namespace ListPropSequent

/-- Convert a list-backed propositional sequent to a `PropSequent S P`. -/
def toPropSequent (s : ListPropSequent S P) : PropSequent S P where
  antecedent := {lf | lf ∈ s.antecedent}
  antecedent_finite := s.antecedent.finite_toSet
  succedent := {lf | lf ∈ s.succedent}
  succedent_finite := s.succedent.finite_toSet

lemma toPropSequent_def (s : ListPropSequent S P) :
    s.toPropSequent =
      ⟨{lf | lf ∈ s.antecedent}, s.antecedent.finite_toSet,
        {lf | lf ∈ s.succedent}, s.succedent.finite_toSet⟩ := rfl

@[simp, grind =]
theorem antecedent_toPropSequent (s : ListPropSequent S P) :
    s.toPropSequent.antecedent = {lf | lf ∈ s.antecedent} := rfl

@[simp, grind =]
theorem succedent_toPropSequent (s : ListPropSequent S P) :
    s.toPropSequent.succedent = {lf | lf ∈ s.succedent} := rfl

/-- G\"odel box translation $\Gamma^t \rightarrow \Delta^t$ of a list-backed propositional
sequent. -/
def boxTranslate (s : ListPropSequent S P) : ListSequent S P where
  antecedent := s.antecedent.map LabelledPropFormula.boxTranslate
  succedent := s.succedent.map LabelledPropFormula.boxTranslate

lemma boxTranslate_def (s : ListPropSequent S P) :
    s.boxTranslate =
      ⟨s.antecedent.map LabelledPropFormula.boxTranslate,
        s.succedent.map LabelledPropFormula.boxTranslate⟩ := rfl

@[simp, grind =]
theorem antecedent_boxTranslate (s : ListPropSequent S P) :
    s.boxTranslate.antecedent = s.antecedent.map LabelledPropFormula.boxTranslate := rfl

@[simp, grind =]
theorem succedent_boxTranslate (s : ListPropSequent S P) :
    s.boxTranslate.succedent = s.succedent.map LabelledPropFormula.boxTranslate := rfl

theorem toSequent_boxTranslate (s : ListPropSequent S P) :
    s.boxTranslate.toSequent = s.toPropSequent.boxTranslate := by
  ext lf <;> simp

/-- Optimized G\"odel translation of a list-backed propositional sequent omitting outer $\Box$
before monotonic connectives in `M_conn`. -/
noncomputable def boxTranslateMod (M_conn : Set S.Conn) (s : ListPropSequent S P) :
    ListSequent S P where
  antecedent := s.antecedent.map (LabelledPropFormula.boxTranslateMod M_conn)
  succedent := s.succedent.map (LabelledPropFormula.boxTranslateMod M_conn)

lemma boxTranslateMod_def (M_conn : Set S.Conn) (s : ListPropSequent S P) :
    s.boxTranslateMod M_conn =
      ⟨s.antecedent.map (LabelledPropFormula.boxTranslateMod M_conn),
        s.succedent.map (LabelledPropFormula.boxTranslateMod M_conn)⟩ := rfl

@[simp, grind =]
theorem antecedent_boxTranslateMod (M_conn : Set S.Conn) (s : ListPropSequent S P) :
    (s.boxTranslateMod M_conn).antecedent =
      s.antecedent.map (LabelledPropFormula.boxTranslateMod M_conn) := rfl

@[simp, grind =]
theorem succedent_boxTranslateMod (M_conn : Set S.Conn) (s : ListPropSequent S P) :
    (s.boxTranslateMod M_conn).succedent =
      s.succedent.map (LabelledPropFormula.boxTranslateMod M_conn) := rfl

theorem toSequent_boxTranslateMod (M_conn : Set S.Conn) (s : ListPropSequent S P) :
    (s.boxTranslateMod M_conn).toSequent = s.toPropSequent.boxTranslateMod M_conn := by
  ext lf <;> simp

end ListPropSequent

/-- Convert a finite list of list-backed propositional sequents into a `Set (PropSequent S P)`. -/
def toPropTheoryList (Th : List (ListPropSequent S P)) : Set (PropSequent S P) :=
  ListPropSequent.toPropSequent '' {s | s ∈ Th}

lemma toPropTheoryList_def (Th : List (ListPropSequent S P)) :
    toPropTheoryList Th = ListPropSequent.toPropSequent '' {s | s ∈ Th} := rfl

@[simp, grind =]
theorem mem_toPropTheoryList_iff {Th : List (ListPropSequent S P)} {s : PropSequent S P} :
    s ∈ toPropTheoryList Th ↔ ∃ s' ∈ Th, s'.toPropSequent = s := Iff.rfl

theorem toPropTheoryList_finite (Th : List (ListPropSequent S P)) :
    (toPropTheoryList Th).Finite :=
  Th.finite_toSet.image ListPropSequent.toPropSequent

theorem toTheoryList_map_boxTranslate (Th : List (ListPropSequent S P)) :
    toTheoryList (Th.map ListPropSequent.boxTranslate) =
      boxTranslateTheory (toPropTheoryList Th) := by
  ext seq
  simp only [mem_toTheoryList_iff, List.mem_map, mem_boxTranslateTheory_iff,
    mem_toPropTheoryList_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.toPropSequent, ⟨s, hs, rfl⟩, (s.toSequent_boxTranslate).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.boxTranslate, ⟨s, hs, rfl⟩, s.toSequent_boxTranslate⟩

theorem toTheoryList_map_boxTranslateMod (M_conn : Set S.Conn)
    (Th : List (ListPropSequent S P)) :
    toTheoryList (Th.map (ListPropSequent.boxTranslateMod M_conn)) =
      boxTranslateModTheory M_conn (toPropTheoryList Th) := by
  ext seq
  simp only [mem_toTheoryList_iff, List.mem_map, mem_boxTranslateModTheory_iff,
    mem_toPropTheoryList_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.toPropSequent, ⟨s, hs, rfl⟩, (s.toSequent_boxTranslateMod M_conn).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.boxTranslateMod M_conn, ⟨s, hs, rfl⟩, s.toSequent_boxTranslateMod M_conn⟩

end ListSequents

section ComputableListCombinators

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem computable_ite {c : α → Prop} [DecidablePred c] {f g : α → σ}
    (hc : ComputablePred c) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if c a then f a else g a :=
  (Computable.cond hc.decide hf hg).of_eq fun a ↦ by simp

omit [Primcodable β] [Primcodable σ] in
private theorem nat_rec_list_foldl {l : List β} {init : σ} {k : σ → β → σ} (n : ℕ) :
    Nat.rec (motive := fun _ ↦ σ) init
      (fun i s ↦ Option.casesOn (motive := fun _ ↦ σ) (l[i]?) s (fun b ↦ k s b)) n =
      (l.take n).foldl k init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < l.length
    · dsimp only
      rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append]
      simp [ih]
    · have hle : l.length ≤ n := Nat.le_of_not_lt h
      dsimp only
      rw [List.getElem?_eq_none hle, List.take_of_length_le (hle.trans (Nat.le_succ n))]
      rw [List.take_of_length_le hle] at ih
      exact ih

/-- `List.foldl` with computable list, initial value, and step function is computable. -/
theorem computable_list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hget : Computable fun p : α × ℕ × σ ↦ (f p.1)[p.2.1]? :=
    Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hbranch : Computable₂ fun (p : α × ℕ × σ) (b : β) ↦ h p.1 (p.2.2, b) :=
    Computable₂.mk <| hh.comp (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) ↦
      Option.casesOn (motive := fun _ ↦ σ) ((f a)[p.1]?) p.2 (fun b ↦ h a (p.2, b)) :=
    Computable₂.mk <| Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hbranch
  refine (Computable.nat_rec (Computable.list_length.comp hf) hg hstep).of_eq fun a ↦ ?_
  dsimp only
  rw [nat_rec_list_foldl, List.take_length]

/-- `List.foldr` with computable list, initial value, and step function is computable. -/
theorem computable_list_foldr {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a) := by
  have hf' : Computable fun a ↦ (f a).reverse := Computable.list_reverse.comp hf
  have hh' : Computable₂ fun (a : α) (p : σ × β) ↦ h a (p.2, p.1) :=
    hh.comp Computable.fst (Computable.pair (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))
  exact (computable_list_foldl hf' hg hh').of_eq fun a ↦ by simp [List.foldl_reverse]

/-- `List.map` with computable list and element function is computable. -/
theorem computable_list_map {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) := by
  refine (computable_list_foldr hf (Computable.const [])
    (Computable.list_cons.comp
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

/-- `List.all` with computable list and Boolean test is computable. -/
theorem computable_list_all {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).all (p a) := by
  refine (computable_list_foldr hf (Computable.const true)
    (Primrec.and.to_comp.comp
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

/-- `List.any` with computable list and Boolean test is computable. -/
theorem computable_list_any {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).any (p a) := by
  refine (computable_list_foldr hf (Computable.const false)
    (Primrec.or.to_comp.comp
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

/-- `List.filter` with computable list and Boolean test is computable. -/
theorem computable_list_filter {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  refine (computable_list_foldr hf (Computable.const [])
    (Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.filter_cons, Bool.cond_eq_ite] at ih ⊢
    cases hpb : p a b <;> simp [ih]

/-- `List.flatMap` with computable outer list and inner list function is computable. -/
theorem computable_list_flatMap {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).flatMap (g a) := by
  refine (computable_list_foldr hf (Computable.const [])
    (Computable.list_append.comp
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

theorem primrec_list_all {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

theorem primrec_list_any {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons b l ih => simp [ih]

end ComputableListCombinators

section TokenCoding

/-- Prefix token alphabet for serializing modal and propositional formulas. -/
inductive FormulaToken {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP)
  | var (p : P) : FormulaToken S P
  | conn (c : S.Conn) : FormulaToken S P
  | box : FormulaToken S P
  | dia : FormulaToken S P

instance instDecidableEqFormulaToken {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    [DecidableEq S.Conn] [DecidableEq P] : DecidableEq (FormulaToken S P) := by
  intro a b
  cases a with
  | var p => cases b with
    | var q => exact if h : p = q then isTrue (congrArg FormulaToken.var h)
        else isFalse (fun heq ↦ h (FormulaToken.var.inj heq))
    | _ => exact isFalse (by intro h; cases h)
  | conn c₁ => cases b with
    | conn c₂ => exact if h : c₁ = c₂ then isTrue (congrArg FormulaToken.conn h)
        else isFalse (fun heq ↦ h (FormulaToken.conn.inj heq))
    | _ => exact isFalse (by intro h; cases h)
  | box => cases b with
    | box => exact isTrue rfl
    | _ => exact isFalse (by intro h; cases h)
  | dia => cases b with
    | dia => exact isTrue rfl
    | _ => exact isFalse (by intro h; cases h)

/-- Canonical equivalence between `FormulaToken S P` and `P ⊕ (S.Conn ⊕ Bool)`. -/
def formulaTokenEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    FormulaToken S P ≃ P ⊕ (S.Conn ⊕ Bool) where
  toFun
    | .var p => .inl p
    | .conn c => .inr (.inl c)
    | .box => .inr (.inr false)
    | .dia => .inr (.inr true)
  invFun
    | .inl p => .var p
    | .inr (.inl c) => .conn c
    | .inr (.inr false) => .box
    | .inr (.inr true) => .dia
  left_inv t := by cases t <;> rfl
  right_inv x := by rcases x with p | c | b <;> [rfl; rfl; (cases b <;> rfl)]

@[instance_reducible]
instance instPrimcodableFormulaToken {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] : Primcodable (FormulaToken S P) :=
  Primcodable.ofEquiv (P ⊕ (S.Conn ⊕ Bool)) (formulaTokenEquiv S P)

/-- Boolean predicate identifying propositional (modal-free) tokens. -/
def FormulaToken.isProp {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    FormulaToken S P → Bool
  | .var _ => true
  | .conn _ => true
  | .box => false
  | .dia => false

/-- Boolean test whether a token is `.box`. -/
def FormulaToken.isBox {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    FormulaToken S P → Bool
  | .box => true
  | _ => false

/-- Boolean test whether a token is `.dia`. -/
def FormulaToken.isDia {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    FormulaToken S P → Bool
  | .dia => true
  | _ => false

lemma primrec_formulaToken_casesOn {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    {α σ : Type} [Primcodable S.Conn] [Primcodable P] [Primcodable α] [Primcodable σ]
    {f : α → FormulaToken S P}
    {fv : α → P → σ} {fc : α → S.Conn → σ} {fb fd : α → σ}
    (hf : Primrec f) (hfv : Primrec₂ fv) (hfc : Primrec₂ fc)
    (hfb : Primrec fb) (hfd : Primrec fd) :
    Primrec fun a ↦ match f a with
      | .var p => fv a p
      | .conn c => fc a c
      | .box => fb a
      | .dia => fd a := by
  have heq : (fun a ↦ match f a with
      | .var p => fv a p
      | .conn c => fc a c
      | .box => fb a
      | .dia => fd a) =
      fun a ↦ Sum.casesOn (formulaTokenEquiv S P (f a)) (fv a)
        (fun x ↦ Sum.casesOn x (fc a) (fun b ↦ cond b (fd a) (fb a))) := by
    funext a; cases f a <;> rfl
  rw [heq]
  have hto : Primrec (formulaTokenEquiv S P) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
  have hfc' : Primrec₂ (fun (p : α × (S.Conn ⊕ Bool)) (c : S.Conn) ↦ fc p.1 c) :=
    hfc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.sumCasesOn (hto.comp hf) hfv
    (Primrec.sumCasesOn Primrec.snd hfc'
      (Primrec.cond Primrec.snd (hfd.comp (Primrec.fst.comp Primrec.fst))
        (hfb.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂

lemma computable_formulaToken_casesOn {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    {α σ : Type} [Primcodable S.Conn] [Primcodable P] [Primcodable α] [Primcodable σ]
    {f : α → FormulaToken S P}
    {fv : α → P → σ} {fc : α → S.Conn → σ} {fb fd : α → σ}
    (hf : Computable f) (hfv : Computable₂ fv) (hfc : Computable₂ fc)
    (hfb : Computable fb) (hfd : Computable fd) :
    Computable fun a ↦ match f a with
      | .var p => fv a p
      | .conn c => fc a c
      | .box => fb a
      | .dia => fd a := by
  have heq : (fun a ↦ match f a with
      | .var p => fv a p
      | .conn c => fc a c
      | .box => fb a
      | .dia => fd a) =
      fun a ↦ Sum.casesOn (formulaTokenEquiv S P (f a)) (fv a)
        (fun x ↦ Sum.casesOn x (fc a) (fun b ↦ cond b (fd a) (fb a))) := by
    funext a; cases f a <;> rfl
  rw [heq]
  have hto : Computable (formulaTokenEquiv S P) :=
    (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)).to_comp
  have hfc' : Computable₂ (fun (p : α × (S.Conn ⊕ Bool)) (c : S.Conn) ↦ fc p.1 c) :=
    hfc.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact Computable.sumCasesOn (hto.comp hf) hfv
    (Computable.sumCasesOn Computable.snd hfc'
      (Computable.cond Computable.snd (hfd.comp (Computable.fst.comp Computable.fst))
        (hfb.comp (Computable.fst.comp Computable.fst))).to₂).to₂

lemma primrec_formulaToken_isProp {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] :
    Primrec (FormulaToken.isProp (S := S) (P := P)) :=
  (primrec_formulaToken_casesOn Primrec.id (Primrec₂.const true) (Primrec₂.const true)
    (Primrec.const false) (Primrec.const false)).of_eq fun t ↦ by cases t <;> rfl

lemma primrec_formulaToken_isBox {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] :
    Primrec (FormulaToken.isBox (S := S) (P := P)) :=
  (primrec_formulaToken_casesOn Primrec.id (Primrec₂.const false) (Primrec₂.const false)
    (Primrec.const true) (Primrec.const false)).of_eq fun t ↦ by cases t <;> rfl

lemma primrec_formulaToken_isDia {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] :
    Primrec (FormulaToken.isDia (S := S) (P := P)) :=
  (primrec_formulaToken_casesOn Primrec.id (Primrec₂.const false) (Primrec₂.const false)
    (Primrec.const false) (Primrec.const true)).of_eq fun t ↦ by cases t <;> rfl

lemma primrec_formulaToken_var {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] :
    Primrec (FormulaToken.var (S := S) (P := P)) :=
  Primrec.encode_iff.mp ((Primrec.encode.comp Primrec.sumInl).of_eq fun _ ↦ rfl)

lemma primrec_formulaToken_conn {V : Type uV} {S : PropSignature.{0, uV} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] :
    Primrec (FormulaToken.conn (S := S) (P := P)) :=
  Primrec.encode_iff.mp
    ((Primrec.encode.comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ ↦ rfl)

/-- Prefix serialization of a modal formula into a list of tokens. -/
def Formula.toTokens {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    Formula S P → List (FormulaToken S P)
  | .var p => [.var p]
  | .conn c args => .conn c :: (List.ofFn fun i ↦ (args i).toTokens).flatten
  | .box φ => .box :: φ.toTokens
  | .dia φ => .dia :: φ.toTokens

@[simp, grind =]
theorem Formula.toTokens_var {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (p : P) : (Formula.var p : Formula S P).toTokens = [.var p] := rfl

@[simp, grind =]
theorem Formula.toTokens_conn {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (c : S.Conn) (args : Fin (S.arity c) → Formula S P) :
    (Formula.conn c args).toTokens =
      .conn c :: (List.ofFn fun i ↦ (args i).toTokens).flatten := rfl

@[simp, grind =]
theorem Formula.toTokens_box {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : (Formula.box φ).toTokens = .box :: φ.toTokens := rfl

@[simp, grind =]
theorem Formula.toTokens_dia {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : (Formula.dia φ).toTokens = .dia :: φ.toTokens := rfl

/-- Stack-height transition function used by `validFormulaTokens` when scanning prefix tokens
from right to left. -/
def stackStep {V : Type uV} (S : PropSignature.{uC, uV} V) {P : Type uP}
    (t : FormulaToken S P) : Option ℕ → Option ℕ
  | none => none
  | some h => match t with
    | .var _ => some (h + 1)
    | .conn c => if S.arity c ≤ h then some (h - S.arity c + 1) else none
    | .box => if 1 ≤ h then some h else none
    | .dia => if 1 ≤ h then some h else none

/-- Boolean validator recognizing valid prefix token sequences of well-formed modal formulas. -/
def validFormulaTokens {V : Type uV} (S : PropSignature.{uC, uV} V) {P : Type uP}
    (ts : List (FormulaToken S P)) : Bool :=
  ts.foldr (stackStep S) (some 0) == some 1

/-- Right-to-left stack-machine step reconstructing a list of parsed `Formula S P`s from prefix
tokens. -/
def parseStep {V : Type uV} (S : PropSignature.{uC, uV} V) {P : Type uP}
    (t : FormulaToken S P) : Option (List (Formula S P)) → Option (List (Formula S P))
  | none => none
  | some stk => match t with
    | .var p => some (.var p :: stk)
    | .conn c =>
      if h : S.arity c ≤ stk.length then
        let args : Fin (S.arity c) → Formula S P :=
          fun i ↦ stk[i.1]'(Nat.lt_of_lt_of_le i.2 h)
        some (.conn c args :: stk.drop (S.arity c))
      else
        none
    | .box => match stk with
      | φ :: rest => some (.box φ :: rest)
      | [] => none
    | .dia => match stk with
      | φ :: rest => some (.dia φ :: rest)
      | [] => none

/-- Parse a prefix token list into a modal formula when well-formed. -/
def parseFormulaTokens {V : Type uV} (S : PropSignature.{uC, uV} V) {P : Type uP}
    (ts : List (FormulaToken S P)) : Option (Formula S P) :=
  match ts.foldr (parseStep S) (some []) with
  | some [φ] => some φ
  | _ => none

private theorem foldr_parseStep_toTokens_aux {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} :
    ∀ (φ : Formula S P) (stk : List (Formula S P)),
      φ.toTokens.foldr (parseStep S) (some stk) = some (φ :: stk)
  | .var _, _ => rfl
  | .box φ, stk => by
    rw [Formula.toTokens_box, List.foldr_cons, foldr_parseStep_toTokens_aux φ stk]; rfl
  | .dia φ, stk => by
    rw [Formula.toTokens_dia, List.foldr_cons, foldr_parseStep_toTokens_aux φ stk]; rfl
  | .conn c args, stk => by
    have hflat : ∀ (n : ℕ) (f : Fin n → Formula S P),
        (∀ i, ∀ s, (f i).toTokens.foldr (parseStep S) (some s) = some (f i :: s)) →
        ∀ s, (List.ofFn fun i ↦ (f i).toTokens).flatten.foldr (parseStep S) (some s) =
          some (List.ofFn f ++ s) := by
      intro n
      induction n with
      | zero => intro f _ s; simp
      | succ n ih =>
        intro f hf s
        rw [List.ofFn_succ, List.flatten_cons, List.foldr_append,
          ih (fun j ↦ f j.succ) (fun j s' ↦ hf j.succ s') s,
          hf 0 (List.ofFn (fun j ↦ f j.succ) ++ s)]
        simp [List.ofFn_succ]
    have hsub := hflat (S.arity c) args (fun i s ↦ foldr_parseStep_toTokens_aux (args i) s) stk
    rw [Formula.toTokens_conn, List.foldr_cons, hsub]
    dsimp only [parseStep]
    have hlen : S.arity c ≤ (List.ofFn args ++ stk).length := by simp
    split_ifs
    have hdrop : (List.ofFn args ++ stk).drop (S.arity c) = stk := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
    have harg : (fun i : Fin (S.arity c) ↦
        (List.ofFn args ++ stk)[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)) = args := by
      funext i; rw [List.getElem_append_left (by simp), List.getElem_ofFn]
    rw [harg, hdrop]

theorem foldr_parseStep_toTokens {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) (stk : List (Formula S P)) :
    φ.toTokens.foldr (parseStep S) (some stk) = some (φ :: stk) :=
  foldr_parseStep_toTokens_aux φ stk

@[simp]
theorem parseFormulaTokens_toTokens {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : parseFormulaTokens S φ.toTokens = some φ := by
  simp [parseFormulaTokens, foldr_parseStep_toTokens]

theorem foldr_parseStep_length {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (ts : List (FormulaToken S P)) (stk : List (Formula S P)) :
    (ts.foldr (parseStep S) (some stk)).map List.length =
      ts.foldr (stackStep S) (some stk.length) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldr_cons]
    cases h : ts.foldr (parseStep S) (some stk) with
    | none => rw [← ih, h]; rfl
    | some stk' =>
      have h' : ts.foldr (stackStep S) (some stk.length) = some stk'.length := by
        rw [← ih, h]; rfl
      rw [h']
      cases t with
      | var _ => rfl
      | conn _ => dsimp only [parseStep, stackStep]; split_ifs <;> simp [Nat.add_comm]
      | box => cases stk' <;> rfl
      | dia => cases stk' <;> rfl

@[simp]
theorem validFormulaTokens_toTokens {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : validFormulaTokens S φ.toTokens = true := by
  have hlen := foldr_parseStep_length (S := S) φ.toTokens []
  rw [foldr_parseStep_toTokens] at hlen
  simpa [validFormulaTokens] using hlen.symm

private theorem flatTokens_append_cons {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} (ts : List (FormulaToken S P)) (stk stk' : List (Formula S P))
    (h : ts.foldr (parseStep S) (some stk) = some stk') :
    ts ++ (stk.map Formula.toTokens).flatten = (stk'.map Formula.toTokens).flatten := by
  induction ts generalizing stk' with
  | nil => simp only [List.foldr_nil, Option.some.injEq] at h; subst h; rfl
  | cons t ts ih =>
    simp only [List.foldr_cons] at h
    cases hmid : ts.foldr (parseStep S) (some stk) with
    | none => rw [hmid] at h; cases h
    | some mid =>
      rw [hmid] at h
      have hts := ih mid hmid
      cases t with
      | var _ => simp only [parseStep, Option.some.injEq] at h; subst h; simpa using hts
      | box => cases mid with | nil => cases h | cons _ _ =>
        simp only [parseStep, Option.some.injEq] at h; subst h; simpa using hts
      | dia => cases mid with | nil => cases h | cons _ _ =>
        simp only [parseStep, Option.some.injEq] at h; subst h; simpa using hts
      | conn c =>
        dsimp only [parseStep] at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h; subst h
        have htake : List.ofFn (fun i : Fin (S.arity c) ↦ mid[i.1]'(Nat.lt_of_lt_of_le i.2 hc)) =
            mid.take (S.arity c) := by
          apply List.ext_getElem
          · simp [hc]
          · intro j hj₁ hj₂; simp [List.getElem_ofFn]
        have hflat_mid : (mid.map Formula.toTokens).flatten =
            (List.ofFn fun i : Fin (S.arity c) ↦
              (mid[i.1]'(Nat.lt_of_lt_of_le i.2 hc)).toTokens).flatten ++
              ((mid.drop (S.arity c)).map Formula.toTokens).flatten := by
          conv_lhs => rw [← List.take_append_drop (S.arity c) mid, List.map_append,
            List.flatten_append, ← htake]
          rw [List.map_ofFn]; rfl
        simp only [List.cons_append, List.map_cons, List.flatten_cons, Formula.toTokens_conn,
          ← hflat_mid, ← hts]

theorem parseFormulaTokens_eq_some_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {ts : List (FormulaToken S P)} {φ : Formula S P} :
    parseFormulaTokens S ts = some φ ↔ validFormulaTokens S ts = true ∧ φ.toTokens = ts := by
  constructor
  · intro h
    dsimp only [parseFormulaTokens] at h
    cases hf : ts.foldr (parseStep S) (some []) with
    | none => rw [hf] at h; cases h
    | some stk =>
      rw [hf] at h
      rcases stk with _ | ⟨ψ, _ | _⟩
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        have hlen := foldr_parseStep_length (S := S) ts []
        rw [hf] at hlen
        have hflat := flatTokens_append_cons ts [] [ψ] hf
        exact ⟨by simpa [validFormulaTokens] using hlen.symm, by simpa using hflat.symm⟩
      · cases h
  · rintro ⟨_, rfl⟩; exact parseFormulaTokens_toTokens φ

theorem validFormulaTokens_iff_exists_parse {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} {ts : List (FormulaToken S P)} :
    validFormulaTokens S ts = true ↔ ∃ φ : Formula S P, parseFormulaTokens S ts = some φ := by
  constructor
  · intro hv
    have hlen := foldr_parseStep_length (S := S) ts []
    simp only [validFormulaTokens, beq_iff_eq] at hv
    change Option.map List.length (ts.foldr (parseStep S) (some [])) =
      ts.foldr (stackStep S) (some 0) at hlen
    rw [hv] at hlen
    cases hf : ts.foldr (parseStep S) (some []) with
    | none => rw [hf] at hlen; cases hlen
    | some stk =>
      rw [hf] at hlen
      rcases stk with _ | ⟨φ, _ | _⟩
      · cases hlen
      · exact ⟨φ, by simp [parseFormulaTokens, hf]⟩
      · cases hlen
  · rintro ⟨φ, hφ⟩; exact (parseFormulaTokens_eq_some_iff.mp hφ).1

theorem toTokens_injective {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    Function.Injective (Formula.toTokens (S := S) (P := P)) := by
  intro φ ψ h
  have h' := congrArg (parseFormulaTokens S) h
  simpa using h'

/-- Equivalence between `Formula S P` and valid prefix token lists. -/
def formulaEquivTokens {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Formula S P ≃ {ts : List (FormulaToken S P) // validFormulaTokens S ts = true} where
  toFun φ := ⟨φ.toTokens, validFormulaTokens_toTokens φ⟩
  invFun ts := (parseFormulaTokens S ts.1).get
    (Option.isSome_iff_exists.mpr (validFormulaTokens_iff_exists_parse.mp ts.2))
  left_inv φ := by apply Option.some_injective; rw [Option.some_get, parseFormulaTokens_toTokens]
  right_inv ts := by
    apply Subtype.ext
    have hget : parseFormulaTokens S ts.1 = some ((parseFormulaTokens S ts.1).get
        (Option.isSome_iff_exists.mpr (validFormulaTokens_iff_exists_parse.mp ts.2))) := by simp
    exact (parseFormulaTokens_eq_some_iff.mp hget).2

theorem primrec_validFormulaTokens {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] (hArity : Primrec S.arity) :
    Primrec (validFormulaTokens S (P := P)) := by
  have hstep : Primrec fun p : FormulaToken S P × Option ℕ ↦ stackStep S p.1 p.2 := by
    have hcases : Primrec fun p : FormulaToken S P × Option ℕ ↦
        Option.casesOn (motive := fun _ ↦ Option ℕ) p.2 none fun h ↦ match p.1 with
          | .var _ => some (h + 1)
          | .conn c => if S.arity c ≤ h then some (h - S.arity c + 1) else none
          | .box => if 1 ≤ h then some h else none
          | .dia => if 1 ≤ h then some h else none := by
      refine Primrec.option_casesOn Primrec.snd (Primrec.const none) ?_
      refine primrec_formulaToken_casesOn (Primrec.fst.comp Primrec.fst)
        (Primrec.option_some.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
        ?_ ?_ ?_
      · refine (Primrec.ite (Primrec.nat_le.comp (hArity.comp Primrec.snd)
            (Primrec.snd.comp Primrec.fst))
          (Primrec.option_some.comp (Primrec.succ.comp (Primrec.nat_sub.comp
            (Primrec.snd.comp Primrec.fst) (hArity.comp Primrec.snd))))
          (Primrec.const none)).to₂
      · exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd)
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
      · exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd)
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
    exact hcases.of_eq fun ⟨t, acc⟩ ↦ by cases acc <;> cases t <;> rfl
  have hfold : Primrec fun ts : List (FormulaToken S P) ↦ ts.foldr (stackStep S) (some 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const (some 0)) (hstep.comp Primrec.snd).to₂
  have hdec : Primrec fun ts : List (FormulaToken S P) ↦
      decide (ts.foldr (stackStep S) (some 0) = some 1) :=
    PrimrecPred.decide (Primrec.eq.comp hfold (Primrec.const (some 1)))
  refine hdec.of_eq fun ts ↦ ?_
  rw [Bool.eq_iff_iff]
  simp [validFormulaTokens]

lemma primrecPred_validFormulaTokens {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] (hArity : Primrec S.arity) :
    PrimrecPred fun ts : List (FormulaToken S P) ↦ validFormulaTokens S ts = true :=
  Primrec.eq.comp (primrec_validFormulaTokens hArity) (Primrec.const true)

/-- Primitive-recursive coding `Primcodable (Formula S P)` induced by valid prefix token lists,
given `[Primcodable S.Conn]`, `[Primcodable P]`, and `Primrec S.arity`. -/
@[instance_reducible]
def primcodableFormula {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] (hArity : Primrec S.arity) :
    Primcodable (Formula S P) :=
  let _ := Primcodable.subtype (primrecPred_validFormulaTokens (P := P) hArity)
  Primcodable.ofEquiv {ts : List (FormulaToken S P) // validFormulaTokens S ts = true}
    (formulaEquivTokens S P)

lemma isPropFormula_toFormula_all_isProp {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} :
    ∀ ψ : PropFormula S P, ψ.toFormula.toTokens.all (FormulaToken.isProp (S := S) (P := P)) = true
  | .var _ => rfl
  | .conn _ args => by
    simp only [PropFormula.toFormula_conn, Formula.toTokens_conn, List.all_cons,
      FormulaToken.isProp, Bool.true_and, List.all_eq_true, List.mem_flatten, List.mem_ofFn]
    rintro t ⟨l, ⟨i, rfl⟩, ht⟩
    have hi := isPropFormula_toFormula_all_isProp (args i)
    simp only [List.all_eq_true] at hi
    exact hi t ht

private lemma isPropFormula_of_all_isProp {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} :
    ∀ φ : Formula S P, φ.toTokens.all (FormulaToken.isProp (S := S) (P := P)) = true →
      φ.IsPropFormula
  | .var p, _ => Formula.isPropFormula_var p
  | .conn c args, h => by
    refine Formula.isPropFormula_conn_iff.mpr fun i ↦ isPropFormula_of_all_isProp (args i) ?_
    simp only [Formula.toTokens_conn, List.all_cons, FormulaToken.isProp, Bool.true_and,
      List.all_eq_true, List.mem_flatten, List.mem_ofFn] at h ⊢
    intro t ht
    exact h t ⟨(args i).toTokens, ⟨i, rfl⟩, ht⟩
  | .box _, h => by simp [Formula.toTokens_box, FormulaToken.isProp] at h
  | .dia _, h => by simp [Formula.toTokens_dia, FormulaToken.isProp] at h

theorem isPropFormula_iff_toTokens_all_isProp {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} {φ : Formula S P} :
    φ.IsPropFormula ↔ φ.toTokens.all (FormulaToken.isProp (S := S) (P := P)) = true :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ isPropFormula_toFormula_all_isProp ψ, isPropFormula_of_all_isProp φ⟩

/-- Extract the underlying `PropFormula S P` from a modal formula satisfying `IsPropFormula`. -/
def formulaToPropFormula {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    ∀ φ : Formula S P, φ.IsPropFormula → PropFormula S P
  | .var p, _ => .var p
  | .conn c args, h =>
    .conn c (fun i ↦ formulaToPropFormula (args i) (Formula.isPropFormula_conn_iff.mp h i))
  | .box φ, h => absurd h (Formula.not_isPropFormula_box φ)
  | .dia φ, h => absurd h (Formula.not_isPropFormula_dia φ)

theorem toFormula_formulaToPropFormula {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} :
    ∀ (φ : Formula S P) (h : φ.IsPropFormula), (formulaToPropFormula φ h).toFormula = φ
  | .var _, _ => rfl
  | .conn c args, h => by
    simp only [formulaToPropFormula, PropFormula.toFormula_conn]
    congr 1; funext i; exact toFormula_formulaToPropFormula (args i) _
  | .box φ, h => absurd h (Formula.not_isPropFormula_box φ)
  | .dia φ, h => absurd h (Formula.not_isPropFormula_dia φ)

/-- Equivalence between `PropFormula S P` and modal-free valid prefix token lists. -/
def propFormulaEquivTokens {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    PropFormula S P ≃
      {ts : List (FormulaToken S P) //
        validFormulaTokens S ts = true ∧ ts.all FormulaToken.isProp = true} where
  toFun ψ := ⟨ψ.toFormula.toTokens, validFormulaTokens_toTokens _,
    isPropFormula_toFormula_all_isProp ψ⟩
  invFun ts :=
    let φ := (formulaEquivTokens S P).symm ⟨ts.1, ts.2.1⟩
    have htok : φ.toTokens = ts.1 :=
      congrArg Subtype.val ((formulaEquivTokens S P).apply_symm_apply ⟨ts.1, ts.2.1⟩)
    formulaToPropFormula φ (isPropFormula_iff_toTokens_all_isProp.mpr (htok ▸ ts.2.2))
  left_inv ψ := by
    apply PropFormula.toFormula_injective
    rw [toFormula_formulaToPropFormula]
    exact (formulaEquivTokens S P).symm_apply_apply ψ.toFormula
  right_inv ts := by
    apply Subtype.ext
    dsimp only
    rw [toFormula_formulaToPropFormula]
    exact congrArg Subtype.val ((formulaEquivTokens S P).apply_symm_apply ⟨ts.1, ts.2.1⟩)

lemma primrecPred_validPropTokens {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] (hArity : Primrec S.arity) :
    PrimrecPred fun ts : List (FormulaToken S P) ↦
      validFormulaTokens S ts = true ∧ ts.all FormulaToken.isProp = true :=
  PrimrecPred.and (primrecPred_validFormulaTokens hArity)
    (Primrec.eq.comp
      (primrec_list_all Primrec.id (primrec_formulaToken_isProp.comp Primrec.snd).to₂)
      (Primrec.const true))

/-- Primitive-recursive coding `Primcodable (PropFormula S P)` induced by valid modal-free
prefix token lists, given `[Primcodable S.Conn]`, `[Primcodable P]`, and `Primrec S.arity`. -/
@[instance_reducible]
def primcodablePropFormula {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable S.Conn] [Primcodable P] (hArity : Primrec S.arity) :
    Primcodable (PropFormula S P) :=
  let _ := Primcodable.subtype (primrecPred_validPropTokens (P := P) hArity)
  Primcodable.ofEquiv _ (propFormulaEquivTokens S P)

/-- Equivalence between `ListSequent S P` and pairs of labelled-formula lists. -/
def listSequentEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    ListSequent S P ≃ List (LabelledFormula S P) × List (LabelledFormula S P) where
  toFun s := (s.antecedent, s.succedent)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `ListPropSequent S P` and pairs of labelled propositional formula
lists. -/
def listPropSequentEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    ListPropSequent S P ≃ List (LabelledPropFormula S P) × List (LabelledPropFormula S P) where
  toFun s := (s.antecedent, s.succedent)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
instance instPrimcodableListSequent {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable (Formula S P)] : Primcodable (ListSequent S P) :=
  Primcodable.ofEquiv (List (LabelledFormula S P) × List (LabelledFormula S P))
    (listSequentEquiv S P)

@[instance_reducible]
instance instPrimcodableListPropSequent {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable (PropFormula S P)] : Primcodable (ListPropSequent S P) :=
  Primcodable.ofEquiv (List (LabelledPropFormula S P) × List (LabelledPropFormula S P))
    (listPropSequentEquiv S P)

section FormulaPrimrecAPI

variable {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
variable [Primcodable S.Conn] [Primcodable P]

theorem primrec_toTokens (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.toTokens (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)

theorem primrec_parseFormulaTokens (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (parseFormulaTokens S (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  refine Primrec.encode_iff.mp ?_
  have h1 : Primrec fun ts : List (FormulaToken S P) ↦
      Encodable.encode (if validFormulaTokens S ts = true then some ts else none) :=
    Primrec.encode.comp (Primrec.ite (primrecPred_validFormulaTokens hArity)
      (Primrec.option_some.comp Primrec.id) (Primrec.const none))
  refine h1.of_eq fun ts ↦ ?_
  by_cases hv : validFormulaTokens S ts = true
  · obtain ⟨φ, hφ⟩ := validFormulaTokens_iff_exists_parse.mp hv
    have htok := (parseFormulaTokens_eq_some_iff.mp hφ).2
    rw [hφ]
    split_ifs
    change (Encodable.encode ts).succ = (Encodable.encode φ).succ
    rw [← htok]
    rfl
  · have hnone : parseFormulaTokens S ts = none := by
      cases hp : parseFormulaTokens S ts with
      | none => rfl
      | some φ => exact absurd (parseFormulaTokens_eq_some_iff.mp hp).1 hv
    rw [hnone]
    split_ifs
    rfl

private theorem primrec_ofTokens_fn {α : Type} [Primcodable α] (hArity : Primrec S.arity)
    {f : α → List (FormulaToken S P)} {g : α → Formula S P}
    (hf : Primrec f) (hg : ∀ a, (g a).toTokens = f a) :
    let _ := primcodableFormula (P := P) hArity
    Primrec g := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.encode_iff.mp
    ((Primrec.encode.comp hf).of_eq fun a ↦ congrArg Encodable.encode (hg a).symm)

private theorem computable_ofTokens_fn {α : Type} [Primcodable α] (hArity : Primrec S.arity)
    {f : α → List (FormulaToken S P)} {g : α → Formula S P}
    (hf : Computable f) (hg : ∀ a, (g a).toTokens = f a) :
    let _ := primcodableFormula (P := P) hArity
    Computable g := by
  let _ := primcodableFormula (P := P) hArity
  exact Computable.encode_iff.mp
    ((Computable.encode.comp hf).of_eq fun a ↦ congrArg Encodable.encode (hg a).symm)

theorem primrec_formula_var (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.var (S := S) (P := P)) :=
  primrec_ofTokens_fn hArity
    (Primrec.list_cons.comp primrec_formulaToken_var (Primrec.const [])) (fun _ ↦ rfl)

theorem primrec_formula_box (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.box (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact primrec_ofTokens_fn hArity
    (Primrec.list_cons.comp (Primrec.const FormulaToken.box) (primrec_toTokens hArity))
    (fun _ ↦ rfl)

theorem primrec_formula_dia (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.dia (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact primrec_ofTokens_fn hArity
    (Primrec.list_cons.comp (Primrec.const FormulaToken.dia) (primrec_toTokens hArity))
    (fun _ ↦ rfl)

/-- Extract the immediate subformula under $\Box$ when `φ = .box ψ`. -/
def Formula.matchBox {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    Formula S P → Option (Formula S P)
  | .box ψ => some ψ
  | _ => none

/-- Extract the immediate subformula under $\Diamond$ when `φ = .dia ψ`. -/
def Formula.matchDia {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    Formula S P → Option (Formula S P)
  | .dia ψ => some ψ
  | _ => none

@[simp, grind =]
theorem Formula.matchBox_eq_some_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {φ ψ : Formula S P} : φ.matchBox = some ψ ↔ φ = .box ψ := by
  cases φ <;> simp [Formula.matchBox]

@[simp, grind =]
theorem Formula.matchDia_eq_some_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {φ ψ : Formula S P} : φ.matchDia = some ψ ↔ φ = .dia ψ := by
  cases φ <;> simp [Formula.matchDia]

theorem primrec_formula_matchBox (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.matchBox (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  have htok := primrec_toTokens (S := S) (P := P) hArity
  have hflag : Primrec fun φ : Formula S P ↦
      Option.casesOn (motive := fun _ ↦ Bool) φ.toTokens.head? false FormulaToken.isBox :=
    Primrec.option_casesOn (Primrec.list_head?.comp htok) (Primrec.const false)
      (primrec_formulaToken_isBox.comp Primrec.snd).to₂
  refine (Primrec.cond hflag
    ((primrec_parseFormulaTokens hArity).comp (Primrec.list_tail.comp htok))
    (Primrec.const none)).of_eq fun φ ↦ ?_
  cases φ <;> simp [Formula.matchBox, FormulaToken.isBox]

theorem primrec_formula_matchDia (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (Formula.matchDia (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  have htok := primrec_toTokens (S := S) (P := P) hArity
  have hflag : Primrec fun φ : Formula S P ↦
      Option.casesOn (motive := fun _ ↦ Bool) φ.toTokens.head? false FormulaToken.isDia :=
    Primrec.option_casesOn (Primrec.list_head?.comp htok) (Primrec.const false)
      (primrec_formulaToken_isDia.comp Primrec.snd).to₂
  refine (Primrec.cond hflag
    ((primrec_parseFormulaTokens hArity).comp (Primrec.list_tail.comp htok))
    (Primrec.const none)).of_eq fun φ ↦ ?_
  cases φ <;> simp [Formula.matchDia, FormulaToken.isDia]

/-- Construct `.conn c args` from a connective `c` and a list of argument formulas `args`,
returning `none` when `args.length ≠ S.arity c`. -/
def formulaConnOfList {V : Type uV} (S : PropSignature.{uC, uV} V) {P : Type uP}
    (c : S.Conn) (args : List (Formula S P)) : Option (Formula S P) :=
  if h : args.length = S.arity c then
    some (.conn c fun i ↦ args[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm))
  else
    none

theorem formulaConnOfList_eq_some_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {c : S.Conn} {args : List (Formula S P)} {φ : Formula S P} :
    formulaConnOfList S c args = some φ ↔
      ∃ h : args.length = S.arity c,
        Formula.conn c (fun i ↦ args[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)) = φ := by
  rw [formulaConnOfList]
  split_ifs with h <;> simp [h]

theorem primrec₂_formulaConnOfList (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (formulaConnOfList S (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  have htok := primrec_toTokens (S := S) (P := P) hArity
  have hcond : PrimrecPred fun p : S.Conn × List (Formula S P) ↦ p.2.length = S.arity p.1 :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (hArity.comp Primrec.fst)
  have hlist : Primrec fun p : S.Conn × List (Formula S P) ↦
      .conn p.1 :: ((p.2.map Formula.toTokens).flatten) :=
    Primrec.list_cons.comp (primrec_formulaToken_conn.comp Primrec.fst)
      (Primrec.list_flatten.comp (Primrec.list_map Primrec.snd (htok.comp Primrec.snd).to₂))
  refine (Primrec.ite hcond ((primrec_parseFormulaTokens hArity).comp hlist)
    (Primrec.const none)).of_eq ?_
  rintro ⟨c, args⟩
  dsimp only
  rw [formulaConnOfList]
  split_ifs with h
  · have hofFn : (List.ofFn fun i : Fin (S.arity c) ↦
        (args[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)).toTokens) = args.map Formula.toTokens := by
      apply List.ext_getElem
      · simp [h]
      · intro j hj₁ hj₂; simp [List.getElem_ofFn]
    rw [parseFormulaTokens_eq_some_iff]
    refine ⟨?_, ?_⟩
    · rw [← hofFn]
      exact validFormulaTokens_toTokens (.conn c fun i ↦ args[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm))
    · simp [Formula.toTokens_conn, hofFn]
  · rfl

theorem primrec_propFormula_toFormula (hArity : Primrec S.arity) :
    let _ := primcodablePropFormula (P := P) hArity
    let _ := primcodableFormula (P := P) hArity
    Primrec (PropFormula.toFormula (S := S) (P := P)) := by
  let _ := primcodablePropFormula (P := P) hArity
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.encode_iff.mp ((Primrec.encode (α := PropFormula S P)).of_eq fun _ ↦ rfl)

private theorem list_flatMap_flatten {α β : Type*} (f : α → List β) (l : List (List α)) :
    l.flatten.flatMap f = (l.map (·.flatMap f)).flatten := by
  induction l with | nil => rfl | cons x xs ih => simp [List.flatMap_append, ih]

private def boxToken {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    FormulaToken S P → List (FormulaToken S P)
  | .var p => [.box, .var p]
  | .conn c => [.box, .conn c]
  | .box => [.box]
  | .dia => [.dia]

private theorem toTokens_boxTranslate {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP} :
    ∀ ψ : PropFormula S P,
      ψ.boxTranslate.toTokens = ψ.toFormula.toTokens.flatMap boxToken
  | .var _ => rfl
  | .conn _ args => by
    simp only [PropFormula.boxTranslate_conn, Formula.toTokens_box, Formula.toTokens_conn,
      PropFormula.toFormula_conn, List.flatMap_cons, boxToken, List.cons_append, List.nil_append,
      List.cons.injEq, true_and]
    rw [list_flatMap_flatten, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.getElem_ofFn, Function.comp_apply]
      exact toTokens_boxTranslate (args ⟨j, by simpa using hj₁⟩)

theorem primrec_propFormula_boxTranslate (hArity : Primrec S.arity) :
    let _ := primcodablePropFormula (P := P) hArity
    let _ := primcodableFormula (P := P) hArity
    Primrec (PropFormula.boxTranslate (S := S) (P := P)) := by
  let _ := primcodablePropFormula (P := P) hArity
  let _ := primcodableFormula (P := P) hArity
  have hboxTok : Primrec (boxToken (S := S) (P := P)) :=
    (primrec_formulaToken_casesOn Primrec.id
      (Primrec.list_cons.comp (Primrec.const FormulaToken.box)
        (Primrec.list_cons.comp (primrec_formulaToken_var.comp Primrec.snd)
          (Primrec.const []))).to₂
      (Primrec.list_cons.comp (Primrec.const FormulaToken.box)
        (Primrec.list_cons.comp (primrec_formulaToken_conn.comp Primrec.snd)
          (Primrec.const []))).to₂
      (Primrec.const [FormulaToken.box]) (Primrec.const [FormulaToken.dia])).of_eq
      fun t ↦ by cases t <;> rfl
  have htok : Primrec fun ψ : PropFormula S P ↦ ψ.toFormula.toTokens.flatMap boxToken :=
    Primrec.list_flatMap ((primrec_toTokens hArity).comp (primrec_propFormula_toFormula hArity))
      (hboxTok.comp Primrec.snd).to₂
  exact primrec_ofTokens_fn hArity htok toTokens_boxTranslate

theorem primrec_listPropSequent_boxTranslate [Primcodable V] (hArity : Primrec S.arity) :
    let _ := primcodablePropFormula (P := P) hArity
    let _ := primcodableFormula (P := P) hArity
    Primrec (ListPropSequent.boxTranslate (S := S) (P := P)) := by
  let _ := primcodablePropFormula (P := P) hArity
  let _ := primcodableFormula (P := P) hArity
  have hpair : Primrec (LabelledPropFormula.boxTranslate (S := S) (P := P)) :=
    (Primrec.pair ((primrec_propFormula_boxTranslate hArity).comp Primrec.fst) Primrec.snd).of_eq
      fun ⟨_, _⟩ ↦ rfl
  have hproj : Primrec (listPropSequentEquiv S P) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
  have hseq : Primrec fun s : ListPropSequent S P ↦
      (s.antecedent.map LabelledPropFormula.boxTranslate,
        s.succedent.map LabelledPropFormula.boxTranslate) :=
    Primrec.pair
      (Primrec.list_map (Primrec.fst.comp hproj) (hpair.comp Primrec.snd).to₂)
      (Primrec.list_map (Primrec.snd.comp hproj) (hpair.comp Primrec.snd).to₂)
  exact Primrec.encode_iff.mp ((Primrec.encode.comp hseq).of_eq fun _ ↦ rfl)

private def boxModToken {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (M_conn : Set S.Conn) [DecidablePred (· ∈ M_conn)] :
    FormulaToken S P → List (FormulaToken S P)
  | .var p => [.box, .var p]
  | .conn c => if c ∈ M_conn then [.conn c] else [.box, .conn c]
  | .box => [.box]
  | .dia => [.dia]

private theorem toTokens_boxTranslateMod {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} (M_conn : Set S.Conn) [DecidablePred (· ∈ M_conn)] :
    ∀ ψ : PropFormula S P,
      (ψ.boxTranslateMod M_conn).toTokens =
        ψ.toFormula.toTokens.flatMap (boxModToken M_conn)
  | .var _ => rfl
  | .conn c args => by
    by_cases hc : c ∈ M_conn
    · simp only [PropFormula.boxTranslateMod_conn_mem hc, Formula.toTokens_conn,
        PropFormula.toFormula_conn, List.flatMap_cons, boxModToken, hc, reduceIte]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
      rw [list_flatMap_flatten, List.map_ofFn]
      congr 1; apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂; simp only [List.getElem_ofFn, Function.comp_apply]
        exact toTokens_boxTranslateMod M_conn (args ⟨j, by simpa using hj₁⟩)
    · simp only [PropFormula.boxTranslateMod_conn_not_mem hc, Formula.toTokens_box,
        Formula.toTokens_conn, PropFormula.toFormula_conn, List.flatMap_cons, boxModToken,
        hc, reduceIte]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
      rw [list_flatMap_flatten, List.map_ofFn]
      congr 1; apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂; simp only [List.getElem_ofFn, Function.comp_apply]
        exact toTokens_boxTranslateMod M_conn (args ⟨j, by simpa using hj₁⟩)

theorem computable_propFormula_boxTranslateMod (hArity : Primrec S.arity)
    {M_conn : Set S.Conn} (hM : ComputablePred fun c ↦ c ∈ M_conn) :
    let _ := primcodablePropFormula (P := P) hArity
    let _ := primcodableFormula (P := P) hArity
    Computable (PropFormula.boxTranslateMod (S := S) (P := P) M_conn) := by
  let _ := primcodablePropFormula (P := P) hArity
  let _ := primcodableFormula (P := P) hArity
  obtain ⟨decM, hcompM⟩ := hM
  let _ : DecidablePred (· ∈ M_conn) := decM
  have hcompPred : ComputablePred fun c : S.Conn ↦ c ∈ M_conn := ⟨decM, hcompM⟩
  have hconn : Computable fun c : S.Conn ↦
      if c ∈ M_conn then [FormulaToken.conn (P := P) c]
      else [FormulaToken.box, FormulaToken.conn c] :=
    computable_ite hcompPred
      (Computable.list_cons.comp primrec_formulaToken_conn.to_comp (Computable.const []))
      (Computable.list_cons.comp (Computable.const FormulaToken.box)
        (Computable.list_cons.comp primrec_formulaToken_conn.to_comp (Computable.const [])))
  have hmodTok : Computable (boxModToken (P := P) M_conn) :=
    (computable_formulaToken_casesOn Computable.id
      (Computable.list_cons.comp (Computable.const FormulaToken.box)
        (Computable.list_cons.comp (primrec_formulaToken_var.to_comp.comp Computable.snd)
          (Computable.const []))).to₂
      (hconn.comp Computable.snd).to₂
      (Computable.const [FormulaToken.box]) (Computable.const [FormulaToken.dia])).of_eq
      fun t ↦ by cases t <;> rfl
  have htok : Computable fun ψ : PropFormula S P ↦
      ψ.toFormula.toTokens.flatMap (boxModToken M_conn) :=
    computable_list_flatMap
      ((primrec_toTokens hArity).to_comp.comp (primrec_propFormula_toFormula hArity).to_comp)
      (hmodTok.comp Computable.snd).to₂
  exact computable_ofTokens_fn hArity htok (toTokens_boxTranslateMod M_conn)

theorem computable_listPropSequent_boxTranslateMod [Primcodable V] (hArity : Primrec S.arity)
    {M_conn : Set S.Conn} (hM : ComputablePred fun c ↦ c ∈ M_conn) :
    let _ := primcodablePropFormula (P := P) hArity
    let _ := primcodableFormula (P := P) hArity
    Computable (ListPropSequent.boxTranslateMod (S := S) (P := P) M_conn) := by
  let _ := primcodablePropFormula (P := P) hArity
  let _ := primcodableFormula (P := P) hArity
  have hpair : Computable (LabelledPropFormula.boxTranslateMod (S := S) (P := P) M_conn) :=
    (Computable.pair ((computable_propFormula_boxTranslateMod hArity hM).comp Computable.fst)
      Computable.snd).of_eq fun ⟨_, _⟩ ↦ rfl
  have hproj : Computable (listPropSequentEquiv S P) :=
    (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)).to_comp
  have hante : Computable fun s : ListPropSequent S P ↦
      s.antecedent.map (LabelledPropFormula.boxTranslateMod M_conn) :=
    computable_list_map (Computable.fst.comp hproj) (hpair.comp Computable.snd).to₂
  have hsucc : Computable fun s : ListPropSequent S P ↦
      s.succedent.map (LabelledPropFormula.boxTranslateMod M_conn) :=
    computable_list_map (Computable.snd.comp hproj) (hpair.comp Computable.snd).to₂
  exact Computable.encode_iff.mp
    ((Computable.encode.comp (Computable.pair hante hsucc)).of_eq fun _ ↦ rfl)

theorem primrec_list_mem {α : Type} [Primcodable α] :
    PrimrecRel (fun (x : α) (l : List α) ↦ x ∈ l) := by
  classical
  refine Primrec₂.primrecRel (Primrec₂.mk ?_)
  have heq : (fun p : α × List α ↦ decide (p.1 ∈ p.2)) =
      fun p : α × List α ↦ p.2.any (fun y ↦ p.1 == y) := by
    funext ⟨x, l⟩
    rw [Bool.eq_iff_iff]
    simp
  rw [heq]
  exact primrec_list_any Primrec.snd
    (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_listSetEq {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (listSetEq (α := α)) := by
  have hmem := primrec_list_mem (α := α)
  have hmem' : Primrec₂ fun (p : List α × List α) (x : α) ↦ decide (x ∈ p.2) :=
    Primrec₂.mk <| (PrimrecRel.decide hmem).comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hall : Primrec₂ fun (l₁ l₂ : List α) ↦ l₁.all (fun x ↦ decide (x ∈ l₂)) :=
    Primrec₂.mk <| primrec_list_all Primrec.fst hmem'
  exact (Primrec.and.comp hall (hall.comp Primrec.snd Primrec.fst)).of_eq fun ⟨_, _⟩ ↦ rfl

theorem primrec_listSequent_antecedent [Primcodable V] (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (ListSequent.antecedent (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.fst.comp
    (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl) : Primrec (listSequentEquiv S P))

theorem primrec_listSequent_succedent [Primcodable V] (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec (ListSequent.succedent (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.snd.comp
    (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl) : Primrec (listSequentEquiv S P))

theorem primrec₂_listSequent_mk [Primcodable V] (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (ListSequent.mk (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec.encode_iff.mp ((Primrec.encode.comp₂ Primrec₂.pair).of_eq fun _ _ ↦ rfl)

theorem primrec₂_listSeqEq [Primcodable V] [DecidableEq V] [DecidableEq S.Conn] [DecidableEq P]
    (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (listSeqEq (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  have ha := primrec_listSequent_antecedent (V := V) (S := S) (P := P) hArity
  have hs := primrec_listSequent_succedent (V := V) (S := S) (P := P) hArity
  exact (Primrec.and.comp
    (primrec_listSetEq.comp (ha.comp Primrec.fst) (ha.comp Primrec.snd))
    (primrec_listSetEq.comp (hs.comp Primrec.fst) (hs.comp Primrec.snd))).of_eq
    fun ⟨_, _⟩ ↦ rfl

end FormulaPrimrecAPI

end TokenCoding

end Papers.arxiv_2501_00489
