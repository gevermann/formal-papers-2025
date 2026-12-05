module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02062.Compiler
public import Papers.arxiv_2510_02062.SyntaxEncoding

import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Data.List.Sublists

/-!
# Gödel Encodings and Computable Closure Combinators for Semiskolemian Presentations

Encodes syntactic `SkolemPresentation` and `SemiskolemPresentation` objects as Gödel-code lists
`List (List ℕ × ℕ)` via `FirstOrder.Language.encodeBoundedFormula` over `Language.presburger`,
and constructs computable code-level mirrors of all syntactic closure combinators from
`Compiler.lean` together with exact commutation theorems for Łukasz Kamiński's *Definable sets in
Skolem arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`, lines 190–196).

## Main declarations

- `encodePresentation`, `encodePresentation_injective`, `encodeSemiskolem`,
  `encodeSemiskolem_injective`: injective Gödel encodings of `SkolemPresentation` and
  `SemiskolemPresentation`.
- `compileTermEqCode`, `computable_compileTermEqCode`, `encodeSemiskolem_compileTermEq`:
  computable code-level equality presentation compiler.
- `optionNatList`, `isCorrectMatchingCodeList`, `interSkolemCode`, `computable_interSkolemCode`,
  `encodeSemiskolem_interSkolemPresentation`, `interSemiskolemCode`,
  `computable_interSemiskolemCode`, `encodeSemiskolem_interSemiskolemPresentation`: computable
  code-level intersection over correct index matchings.
- `complSkolemCode`, `computable_complSkolemCode`, `encodeSemiskolem_complSkolemPresentation`,
  `complSemiskolemCode`, `computable_complSemiskolemCode`,
  `encodeSemiskolem_complSemiskolemPresentation`: computable code-level complementation.
- `projLastSkolemCode`, `computable_projLastSkolemCode`,
  `encodeSemiskolem_projLastSkolemPresentation`, `projLastSemiskolemCode`,
  `computable_projLastSemiskolemCode`, `encodeSemiskolem_projLastSemiskolemPresentation`:
  computable code-level coordinate projection using `decidePresburgerZeroCode`.
- `computable_list_flatMap`, `computable_list_filter`, `computable_list_all`,
  `computable_list_any`: computable list combinators shared with `Main.lean`.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`, Definable sets —
Main Theorem `\label{thm:main}`, lines 190–196).

## Formalization Notes

None in this module (mirrors the repaired `IsCorrectMatching` and `projLastSkolemPresentation`
combinators from `Closure.lean` and `Compiler.lean`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder FirstOrder.Language
open scoped Papers.arxiv_2510_02062

/-! ## Section 1: Gödel Encodings of Presentations and Computable List Primitives -/

section PresentationEncoding

/-- Encodes a `SkolemPresentation d` as the pair of Gödel-code list of `clauses` and Gödel code of
`defaultClause` in `Language.presburger`. -/
def encodePresentation {d : ℕ} (P : SkolemPresentation d) : List ℕ × ℕ :=
  (P.clauses.map encodeBoundedFormula, encodeBoundedFormula P.defaultClause)

lemma encodePresentation_def {d : ℕ} (P : SkolemPresentation d) :
    encodePresentation P =
      (P.clauses.map encodeBoundedFormula, encodeBoundedFormula P.defaultClause) := by rfl

@[simp, grind =] lemma encodePresentation_mk {d : ℕ}
    (clauses : List (Language.presburger.BoundedFormula Empty d))
    (defaultClause : Language.presburger.BoundedFormula Empty d) :
    encodePresentation ⟨clauses, defaultClause⟩ =
      (clauses.map encodeBoundedFormula, encodeBoundedFormula defaultClause) := by rfl

/-- `encodePresentation` is injective on `SkolemPresentation d`. -/
theorem encodePresentation_injective {d : ℕ} :
    Function.Injective (encodePresentation (d := d)) := by
  rintro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
  simp only [encodePresentation_mk, Prod.mk.injEq] at h
  exact SkolemPresentation.ext
    (encodeBoundedFormula_injective.list_map h.1) (encodeBoundedFormula_injective h.2)

/-- Encodes a `SemiskolemPresentation d` by mapping `encodePresentation` across its disjuncts. -/
def encodeSemiskolem {d : ℕ} (S : SemiskolemPresentation d) : List (List ℕ × ℕ) :=
  S.map encodePresentation

lemma encodeSemiskolem_def {d : ℕ} (S : SemiskolemPresentation d) :
    encodeSemiskolem S = S.map encodePresentation := by rfl

@[simp, grind =] lemma encodeSemiskolem_nil {d : ℕ} :
    encodeSemiskolem ([] : SemiskolemPresentation d) = [] := by rfl

@[simp, grind =] lemma encodeSemiskolem_cons {d : ℕ}
    (P : SkolemPresentation d) (S : SemiskolemPresentation d) :
    encodeSemiskolem (P :: S) = encodePresentation P :: encodeSemiskolem S := by rfl

@[simp, grind =] lemma encodeSemiskolem_append {d : ℕ}
    (S T : SemiskolemPresentation d) :
    encodeSemiskolem (S ++ T) = encodeSemiskolem S ++ encodeSemiskolem T :=
  List.map_append

/-- `encodeSemiskolem` is injective on `SemiskolemPresentation d`. -/
theorem encodeSemiskolem_injective {d : ℕ} :
    Function.Injective (encodeSemiskolem (d := d)) :=
  encodePresentation_injective.list_map

private lemma primrec_sublists' {α : Type*} [Primcodable α] :
    Primrec (List.sublists' : List α → List (List α)) := by
  have hstep : Primrec₂ fun (a : α) (acc : List (List α)) ↦ acc ++ acc.map (List.cons a) :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_map Primrec.snd
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const ([ [] ] : List (List α)))
    (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    change List.foldr (fun (a : α) (acc : List (List α)) ↦ acc ++ acc.map (List.cons a))
        [ [] ] (a :: l) = (a :: l).sublists'
    rw [List.foldr_cons]
    exact (congrArg (fun t ↦ t ++ t.map (List.cons a)) ih).trans (List.sublists'_cons a l).symm

private lemma primrec_sublists {α : Type*} [Primcodable α] :
    Primrec (List.sublists : List α → List (List α)) :=
  (Primrec.list_map (primrec_sublists'.comp Primrec.list_reverse)
    (Primrec.list_reverse.comp Primrec.snd).to₂).of_eq fun l ↦ (List.sublists_eq_sublists' l).symm

private lemma primrec_list_product {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.product : List α → List β → List (α × β)) :=
  ((Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂).of_eq fun _ ↦ rfl).to₂

private lemma primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) := by
  have h : Primrec fun p : ℕ × α ↦ List.replicate p.1 p.2 := by
    refine (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
      fun ⟨n, a⟩ ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl
  exact h.to₂

/-- Computable `List.flatMap` combinator for `Computable` functions. -/
lemma computable_list_flatMap {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).flatMap (g a) :=
  Primrec.list_flatten.to_comp.comp (Computable.list_map hf hg)

/-- Computable `List.filter` combinator for `Computable` functions. -/
lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  have hg : Computable₂ fun (a : α) (b : β) ↦ if p a b = true then [b] else ([] : List β) := by
    have hg1 : Computable fun x : α × β ↦ if p x.1 x.2 = true then [x.2] else ([] : List β) :=
      (Computable.cond (hp.comp Computable.fst Computable.snd)
        (Computable.list_cons.comp Computable.snd (Computable.const []))
        (Computable.const [])).of_eq fun ⟨a, b⟩ ↦ by
        dsimp only; cases p a b <;> rfl
    exact hg1.to₂
  refine (computable_list_flatMap hf hg).of_eq fun a ↦ ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b s ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases p a b <;> rfl

/-- Computable `List.all` combinator for `Computable` functions. -/
lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).all (p a) := by
  have hpair : Computable fun a : α ↦ (f a).map (a, ·) :=
    Computable.list_map hf Computable.id.to₂
  have hop : Computable₂ fun (x : α × β) (acc : Bool) ↦ p x.1 x.2 && acc :=
    (Primrec.and.to_comp.comp
      (hp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      Computable.snd).to₂
  refine ((Computable.list_foldr hop true).comp hpair).of_eq fun a ↦ ?_
  generalize f a = l; induction l with | nil => rfl | cons b s ih => simp [ih]

/-- Computable `List.any` combinator for `Computable` functions. -/
lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).any (p a) := by
  have hpair : Computable fun a : α ↦ (f a).map (a, ·) :=
    Computable.list_map hf Computable.id.to₂
  have hop : Computable₂ fun (x : α × β) (acc : Bool) ↦ p x.1 x.2 || acc :=
    (Primrec.or.to_comp.comp
      (hp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      Computable.snd).to₂
  refine ((Computable.list_foldr hop false).comp hpair).of_eq fun a ↦ ?_
  generalize f a = l; induction l with | nil => rfl | cons b s ih => simp [ih]

private lemma primrec_list_mem_beq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    Primrec fun a ↦ (l a).any fun b ↦ decide (x a = b) := by
  refine (Primrec.list_foldr hl (Primrec.const false)
    (Primrec.or.comp
      ((Primrec.eq (α := β)).decide.comp (hx.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  generalize l a = s; induction s with | nil => simp | cons b s ih => simp [ih]

end PresentationEncoding

/-! ## Section 2: Computable Gödel-Code Closure Combinators -/

section CodeCombinators

private lemma mulTermToPresburgerTerm_eq_presTermOfMulTerm {d : ℕ}
    (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    mulTermToPresburgerTerm t = presTermOfMulTerm t := by
  induction t with
  | var _ => rw [mulTermToPresburgerTerm_var, presTermOfMulTerm_var]
  | func f ts ih =>
    cases f
    change mulTermToPresburgerTerm (.func MulLanguageFunc.mul ts) =
      presTermOfMulTerm (.func (mulLanguageOp : mulLanguage.Functions 2) ts)
    rw [mulTermToPresburgerTerm_mul, presTermOfMulTerm_func_two, ih 0, ih 1]

/-- Compiles atomic equality term codes `t₁Code`, `t₂Code` into a singleton encoded presentation. -/
def compileTermEqCode (t₁Code t₂Code : ℕ) : List (List ℕ × ℕ) :=
  [([], equalCode (mulTermCodeToPresburgerTermCode t₁Code)
    (mulTermCodeToPresburgerTermCode t₂Code))]

lemma compileTermEqCode_def (t₁Code t₂Code : ℕ) :
    compileTermEqCode t₁Code t₂Code =
      [([], equalCode (mulTermCodeToPresburgerTermCode t₁Code)
        (mulTermCodeToPresburgerTermCode t₂Code))] := by rfl

/-- `compileTermEqCode` is binary computable. -/
theorem computable_compileTermEqCode : Computable₂ compileTermEqCode := by
  have heq := primrec₂_equalCode.to_comp.comp
    (computable_mulTermCodeToPresburgerTermCode.comp Computable.fst)
    (computable_mulTermCodeToPresburgerTermCode.comp Computable.snd)
  exact (Computable.list_cons.comp ((Computable.const ([] : List ℕ)).pair heq)
    (Computable.const [])).to₂

/-- `compileTermEqCode` commutes with `encodeSemiskolem` and `compileTermEq`. -/
theorem encodeSemiskolem_compileTermEq {d : ℕ} (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    encodeSemiskolem (compileTermEq t₁ t₂) =
      compileTermEqCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [compileTermEq_def, compileTermEqCode_def, encodeSemiskolem_cons, encodeSemiskolem_nil,
    encodePresentation_mk, List.map_nil, encodeBoundedFormula_bdEqual,
    mulTermCodeToPresburgerTermCode_encodeTerm, mulTermCodeToPresburgerTermCode_encodeTerm,
    mulTermToPresburgerTerm_eq_presTermOfMulTerm, mulTermToPresburgerTerm_eq_presTermOfMulTerm]

/-- Duplicate-free enumeration `none :: (List.range k).map some` of bounded `Option ℕ` indices. -/
def optionNatList (k : ℕ) : List (Option ℕ) :=
  none :: (List.range k).map some

lemma optionNatList_def (k : ℕ) :
    optionNatList k = none :: (List.range k).map some := by rfl

private lemma optionNatList_eq_map (k : ℕ) :
    optionNatList k = (optionFinList k).map (Option.map Fin.val) := by
  have hfin : (List.finRange k).map Fin.val = List.range k :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [optionNatList_def, optionFinList_def, List.map_cons, Option.map_none, ← hfin, List.map_map,
    List.map_map]
  rfl

private lemma primrec_optionNatList : Primrec optionNatList :=
  Primrec.list_cons.comp (Primrec.const none)
    (Primrec.list_map Primrec.list_range (Primrec.option_some.comp Primrec.snd).to₂)

/-- Executable Boolean test checking whether `L : List (Option ℕ × Option ℕ)` encodes a correct
index matching for lengths `n` and `m`. -/
def isCorrectMatchingCodeList (n m : ℕ) (L : List (Option ℕ × Option ℕ)) : Bool :=
  !decide ((none, none) ∈ L) &&
    ((List.range n).all fun i ↦ (optionNatList m).any fun j ↦ decide ((some i, j) ∈ L) &&
      (optionNatList m).all fun j' ↦ decide ((some i, j') ∈ L → j' = j)) &&
    ((List.range m).all fun j ↦ (optionNatList n).any fun i ↦ decide ((i, some j) ∈ L) &&
      (optionNatList n).all fun i' ↦ decide ((i', some j) ∈ L → i' = i))

lemma isCorrectMatchingCodeList_def (n m : ℕ) (L : List (Option ℕ × Option ℕ)) :
    isCorrectMatchingCodeList n m L =
      (!decide ((none, none) ∈ L) &&
        ((List.range n).all fun i ↦ (optionNatList m).any fun j ↦ decide ((some i, j) ∈ L) &&
          (optionNatList m).all fun j' ↦ decide ((some i, j') ∈ L → j' = j)) &&
        ((List.range m).all fun j ↦ (optionNatList n).any fun i ↦ decide ((i, some j) ∈ L) &&
          (optionNatList n).all fun i' ↦ decide ((i', some j) ∈ L → i' = i))) := by rfl

private lemma any_decide_eq_decide_mem (x : Option ℕ × Option ℕ)
    (L : List (Option ℕ × Option ℕ)) :
    (L.any fun b ↦ decide (x = b)) = decide (x ∈ L) := by
  induction L with
  | nil => simp
  | cons b s ih => simp [ih]

private lemma primrec_memPair :
    Primrec fun p : (Option ℕ × Option ℕ) × List (Option ℕ × Option ℕ) ↦ decide (p.1 ∈ p.2) :=
  (primrec_list_mem_beq Primrec.fst Primrec.snd).of_eq fun ⟨x, L⟩ ↦
    any_decide_eq_decide_mem x L

private lemma primrec_optionNat_eq :
    PrimrecRel ((· = ·) : Option ℕ → Option ℕ → Prop) :=
  Primrec.eq (α := Option ℕ)

private lemma primrec_leftImplies :
    Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide ((some q.1.2.1, q.2) ∈ q.1.1.2 → q.2 = q.1.2.2) := by
  have hmem : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide ((some q.1.2.1, q.2) ∈ q.1.1.2) :=
    primrec_memPair.comp
      (((Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have heq : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide (q.2 = q.1.2.2) :=
    primrec_optionNat_eq.decide.comp Primrec.snd
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.or.comp (Primrec.not.comp hmem) heq).of_eq
    fun ⟨⟨⟨_, L⟩, i, j⟩, j'⟩ ↦ by
      by_cases hm : (some i, j') ∈ L <;> by_cases hj : j' = j <;> simp [hm, hj]

private lemma primrec_rightImplies :
    Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide ((q.2, some q.1.2.1) ∈ q.1.1.2 → q.2 = q.1.2.2) := by
  have hmem : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide ((q.2, some q.1.2.1) ∈ q.1.1.2) :=
    primrec_memPair.comp
      ((Primrec.snd.pair
        (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have heq : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ) × Option ℕ ↦
      decide (q.2 = q.1.2.2) :=
    primrec_optionNat_eq.decide.comp Primrec.snd
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.or.comp (Primrec.not.comp hmem) heq).of_eq
    fun ⟨⟨⟨_, L⟩, j, i⟩, i'⟩ ↦ by
      by_cases hm : (i', some j) ∈ L <;> by_cases hi : i' = i <;> simp [hm, hi]

private lemma primrec_allOptionNat {R : Type*} [Primcodable R]
    {m : R → ℕ} {f : R → Option ℕ → Bool}
    (hm : Primrec m) (hf : Primrec₂ f) :
    Primrec fun r : R ↦ (optionNatList (m r)).all (f r) := by
  let hop : Primrec₂ fun (x : R × Option ℕ) (acc : Bool) ↦ f x.1 x.2 && acc :=
    (Primrec.and.comp (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.snd).to₂
  have hpair : Primrec fun r : R ↦ (optionNatList (m r)).map (r, ·) :=
    Primrec.list_map (primrec_optionNatList.comp hm) Primrec.id.to₂
  refine ((Primrec.list_foldr hpair (Primrec.const true)
    (hop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun r ↦ ?_)
  generalize optionNatList (m r) = s
  induction s with | nil => rfl | cons _ _ ih => simp [ih]

private lemma primrec_leftUniqueClause :
    Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      decide ((some q.1.2, q.2) ∈ q.1.1.2) &&
        (optionNatList q.1.1.1).all fun j' ↦ decide ((some q.1.2, j') ∈ q.1.1.2 → j' = q.2) := by
  let S := (ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ
  have hm : Primrec fun p : S ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hf : Primrec₂ fun (p : S) (j' : Option ℕ) ↦
      decide ((some p.2.1, j') ∈ p.1.2 → j' = p.2.2) :=
    primrec_leftImplies.to₂
  have hall : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      (optionNatList q.1.1.1).all fun j' ↦ decide ((some q.1.2, j') ∈ q.1.1.2 → j' = q.2) :=
    (primrec_allOptionNat hm hf).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hmem0 : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      decide ((some q.1.2, q.2) ∈ q.1.1.2) :=
    primrec_memPair.comp
      (((Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.and.comp hmem0 hall

private lemma primrec_rightUniqueClause :
    Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      decide ((q.2, some q.1.2) ∈ q.1.1.2) &&
        (optionNatList q.1.1.1).all fun i' ↦ decide ((i', some q.1.2) ∈ q.1.1.2 → i' = q.2) := by
  let S := (ℕ × List (Option ℕ × Option ℕ)) × ℕ × Option ℕ
  have hm : Primrec fun p : S ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hf : Primrec₂ fun (p : S) (i' : Option ℕ) ↦
      decide ((i', some p.2.1) ∈ p.1.2 → i' = p.2.2) :=
    primrec_rightImplies.to₂
  have hall : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      (optionNatList q.1.1.1).all fun i' ↦ decide ((i', some q.1.2) ∈ q.1.1.2 → i' = q.2) :=
    (primrec_allOptionNat hm hf).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hmem0 : Primrec fun q : ((ℕ × List (Option ℕ × Option ℕ)) × ℕ) × Option ℕ ↦
      decide ((q.2, some q.1.2) ∈ q.1.1.2) :=
    primrec_memPair.comp
      ((Primrec.snd.pair (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.and.comp hmem0 hall

private lemma computable_isCorrectMatchingCodeList :
    Computable fun x : (ℕ × ℕ) × List (Option ℕ × Option ℕ) ↦
      isCorrectMatchingCodeList x.1.1 x.1.2 x.2 := by
  let X := (ℕ × ℕ) × List (Option ℕ × Option ℕ)
  have hnot00 : Computable fun x : X ↦ !decide (((none : Option ℕ), (none : Option ℕ)) ∈ x.2) :=
    (Primrec.not.comp
      (primrec_memPair.comp ((Primrec.const (none, none)).pair Primrec.snd))).to_comp
  have hany_j : Computable₂ fun (x : X) (i : ℕ) ↦
      (optionNatList x.1.2).any fun j ↦ decide ((some i, j) ∈ x.2) &&
        (optionNatList x.1.2).all fun j' ↦ decide ((some i, j') ∈ x.2 → j' = j) :=
    computable_list_any
      (primrec_optionNatList.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
      (primrec_leftUniqueClause.comp
        ((((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to_comp.to₂
  have hall_i : Computable fun x : X ↦
      (List.range x.1.1).all fun i ↦ (optionNatList x.1.2).any fun j ↦
        decide ((some i, j) ∈ x.2) &&
        (optionNatList x.1.2).all fun j' ↦ decide ((some i, j') ∈ x.2 → j' = j) :=
    computable_list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)).to_comp hany_j
  have hany_i : Computable₂ fun (x : X) (j : ℕ) ↦
      (optionNatList x.1.1).any fun i ↦ decide ((i, some j) ∈ x.2) &&
        (optionNatList x.1.1).all fun i' ↦ decide ((i', some j) ∈ x.2 → i' = i) :=
    computable_list_any
      (primrec_optionNatList.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
      (primrec_rightUniqueClause.comp
        ((((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to_comp.to₂
  have hall_j : Computable fun x : X ↦
      (List.range x.1.2).all fun j ↦ (optionNatList x.1.1).any fun i ↦
        decide ((i, some j) ∈ x.2) &&
        (optionNatList x.1.1).all fun i' ↦ decide ((i', some j) ∈ x.2 → i' = i) :=
    computable_list_all (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)).to_comp hany_i
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hnot00 hall_i) hall_j).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma isCorrectMatchingCodeList_map {n m : ℕ}
    (L : List (Option (Fin n) × Option (Fin m))) :
    isCorrectMatchingCodeList n m (L.map (Prod.map (Option.map Fin.val) (Option.map Fin.val))) =
      isCorrectMatchingList n m L := by
  let f : Option (Fin n) × Option (Fin m) → Option ℕ × Option ℕ :=
    Prod.map (Option.map Fin.val) (Option.map Fin.val)
  have hinj : Function.Injective f :=
    (Option.map_injective Fin.val_injective).prodMap (Option.map_injective Fin.val_injective)
  have hmem : ∀ (a : Option (Fin n)) (b : Option (Fin m)),
      ((Option.map Fin.val a, Option.map Fin.val b) ∈ L.map f) ↔ (a, b) ∈ L :=
    fun a b ↦ List.mem_map_of_injective hinj (a := (a, b))
  have hfin : ∀ k, List.range k = (List.finRange k).map Fin.val := fun k ↦
    (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm
  rw [isCorrectMatchingCodeList_def, isCorrectMatchingList_def]
  have h00 : (((none : Option ℕ), (none : Option ℕ)) ∈ L.map f) ↔ (none, none) ∈ L :=
    hmem none none
  simp only [show (L.map (Prod.map (Option.map Fin.val) (Option.map Fin.val))) = L.map f from rfl,
    h00, hfin n, hfin m, optionNatList_eq_map, List.all_map, List.any_map]
  have hp1 : ((fun i : ℕ ↦ (optionFinList m).any
        ((fun j : Option ℕ ↦ decide ((some i, j) ∈ L.map f) && (optionFinList m).all
          ((fun j' : Option ℕ ↦ decide ((some i, j') ∈ L.map f → j' = j)) ∘
            Option.map Fin.val)) ∘
        Option.map Fin.val)) ∘ Fin.val) =
      fun i : Fin n ↦ (optionFinList m).any fun j ↦ decide ((some i, j) ∈ L) &&
        (optionFinList m).all fun j' ↦ decide ((some i, j') ∈ L → j' = j) := by
    ext i
    refine List.any_congr rfl fun j ↦ ?_
    have h₁ : ((some i.1, Option.map Fin.val j) ∈ L.map f) ↔ (some i, j) ∈ L := hmem (some i) j
    simp only [Function.comp_apply, h₁]
    congr 1
    exact List.all_congr rfl fun j' ↦ by
      have h₂ : ((some i.1, Option.map Fin.val j') ∈ L.map f) ↔ (some i, j') ∈ L :=
        hmem (some i) j'
      simp only [Function.comp_apply, h₂,
        (Option.map_injective (Fin.val_injective (n := m))).eq_iff]
  have hp2 : ((fun j : ℕ ↦ (optionFinList n).any
        ((fun i : Option ℕ ↦ decide ((i, some j) ∈ L.map f) && (optionFinList n).all
          ((fun i' : Option ℕ ↦ decide ((i', some j) ∈ L.map f → i' = i)) ∘
            Option.map Fin.val)) ∘
        Option.map Fin.val)) ∘ Fin.val) =
      fun j : Fin m ↦ (optionFinList n).any fun i ↦ decide ((i, some j) ∈ L) &&
        (optionFinList n).all fun i' ↦ decide ((i', some j) ∈ L → i' = i) := by
    ext j
    refine List.any_congr rfl fun i ↦ ?_
    have h₁ : ((Option.map Fin.val i, some j.1) ∈ L.map f) ↔ (i, some j) ∈ L := hmem i (some j)
    simp only [Function.comp_apply, h₁]
    congr 1
    exact List.all_congr rfl fun i' ↦ by
      have h₂ : ((Option.map Fin.val i', some j.1) ∈ L.map f) ↔ (i', some j) ∈ L :=
        hmem i' (some j)
      simp only [Function.comp_apply, h₂,
        (Option.map_injective (Fin.val_injective (n := n))).eq_iff]
  rw [hp1, hp2]

/-- Gödel-code intersection of two encoded `SkolemPresentation`s. -/
def interSkolemCode (P Q : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  (((optionNatList P.1.length ×ˢ optionNatList Q.1.length).sublists).filter
    (isCorrectMatchingCodeList P.1.length Q.1.length)).map fun L ↦
      (L.map fun p ↦ andCode (p.1.elim P.2 fun i ↦ P.1.getD i 0)
          (p.2.elim Q.2 fun j ↦ Q.1.getD j 0),
        andCode P.2 Q.2)

lemma interSkolemCode_def (P Q : List ℕ × ℕ) :
    interSkolemCode P Q =
      (((optionNatList P.1.length ×ˢ optionNatList Q.1.length).sublists).filter
        (isCorrectMatchingCodeList P.1.length Q.1.length)).map fun L ↦
          (L.map fun p ↦ andCode (p.1.elim P.2 fun i ↦ P.1.getD i 0)
              (p.2.elim Q.2 fun j ↦ Q.1.getD j 0),
            andCode P.2 Q.2) := by rfl

/-- `interSkolemCode` is binary computable. -/
theorem computable_interSkolemCode : Computable₂ interSkolemCode := by
  let A := (List ℕ × ℕ) × (List ℕ × ℕ)
  have hPlen : Primrec fun a : A ↦ a.1.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hQlen : Primrec fun a : A ↦ a.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hsubs : Primrec fun a : A ↦
      (optionNatList a.1.1.length ×ˢ optionNatList a.2.1.length).sublists :=
    primrec_sublists.comp (primrec_list_product.comp
      (primrec_optionNatList.comp hPlen) (primrec_optionNatList.comp hQlen))
  have hpred : Computable₂ fun (a : A) (L : List (Option ℕ × Option ℕ)) ↦
      isCorrectMatchingCodeList a.1.1.length a.2.1.length L :=
    (computable_isCorrectMatchingCodeList.comp
      (((hPlen.comp Primrec.fst).pair (hQlen.comp Primrec.fst)).pair Primrec.snd).to_comp).to₂
  have hfilt := computable_list_filter hsubs.to_comp hpred
  have hselP : Primrec fun x : A × (Option ℕ × Option ℕ) ↦
      x.2.1.elim x.1.1.2 fun i ↦ x.1.1.1.getD i 0 :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.list_getD 0).comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd).to₂).of_eq fun ⟨_, o, _⟩ ↦ by cases o <;> rfl
  have hselQ : Primrec fun x : A × (Option ℕ × Option ℕ) ↦
      x.2.2.elim x.1.2.2 fun j ↦ x.1.2.1.getD j 0 :=
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      ((Primrec.list_getD 0).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd).to₂).of_eq fun ⟨_, _, o⟩ ↦ by cases o <;> rfl
  have hcl : Primrec₂ fun (a : A) (L : List (Option ℕ × Option ℕ)) ↦
      (L.map fun p ↦ andCode (p.1.elim a.1.2 fun i ↦ a.1.1.getD i 0)
          (p.2.elim a.2.2 fun j ↦ a.2.1.getD j 0),
        andCode a.1.2 a.2.2) :=
    ((Primrec.list_map Primrec.snd
      (primrec₂_andCode.comp
        (hselP.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
        (hselQ.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).to₂).pair
      (primrec₂_andCode.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Computable.list_map hfilt hcl.to_comp.to₂).to₂

/-- `interSkolemCode` commutes with `encodePresentation`, `encodeSemiskolem`, and
`interSkolemPresentation`. -/
theorem encodeSemiskolem_interSkolemPresentation {d : ℕ} (P Q : SkolemPresentation d) :
    encodeSemiskolem (interSkolemPresentation P Q) =
      interSkolemCode (encodePresentation P) (encodePresentation Q) := by
  let f : Option (Fin P.clauses.length) × Option (Fin Q.clauses.length) → Option ℕ × Option ℕ :=
    Prod.map (Option.map Fin.val) (Option.map Fin.val)
  have hprod : optionNatList P.clauses.length ×ˢ optionNatList Q.clauses.length =
      (optionFinList P.clauses.length ×ˢ optionFinList Q.clauses.length).map f := by
    rw [optionNatList_eq_map, optionNatList_eq_map]
    change (List.map (Option.map Fin.val) (optionFinList P.clauses.length)).product
        (List.map (Option.map Fin.val) (optionFinList Q.clauses.length)) =
      List.map f ((optionFinList P.clauses.length).product (optionFinList Q.clauses.length))
    rw [List.product, List.product, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [List.map_map, List.map_map]; rfl
  rw [interSkolemPresentation_def, encodeSemiskolem_def, List.map_map, interSkolemCode_def]
  simp only [encodePresentation_def, List.length_map]
  rw [hprod, List.sublists_map, List.filter_map]
  have hpred : (isCorrectMatchingCodeList P.clauses.length Q.clauses.length ∘ List.map f) =
      isCorrectMatchingList P.clauses.length Q.clauses.length :=
    funext isCorrectMatchingCodeList_map
  rw [hpred, List.map_map]
  refine List.map_congr_left fun L _ ↦ ?_
  simp only [Function.comp_apply, encodePresentation_mk, List.map_map, encodeBoundedFormula_inf,
    Prod.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨a, b⟩ _ ↦ ?_
  have ha : (a.map Fin.val).elim (encodeBoundedFormula P.defaultClause)
        (fun i ↦ (P.clauses.map encodeBoundedFormula).getD i 0) =
      encodeBoundedFormula (a.elim P.defaultClause fun i ↦ P.clauses[i.1]) := by
    cases a with
    | none => rfl
    | some i => simp [List.getD_eq_getElem?_getD, i.2]
  have hb : (b.map Fin.val).elim (encodeBoundedFormula Q.defaultClause)
        (fun j ↦ (Q.clauses.map encodeBoundedFormula).getD j 0) =
      encodeBoundedFormula (b.elim Q.defaultClause fun j ↦ Q.clauses[j.1]) := by
    cases b with
    | none => rfl
    | some j => simp [List.getD_eq_getElem?_getD, j.2]
  change encodeBoundedFormula ((a.elim P.defaultClause fun i ↦ P.clauses[i.1]) ⊓
      (b.elim Q.defaultClause fun j ↦ Q.clauses[j.1])) =
    andCode ((a.map Fin.val).elim (encodeBoundedFormula P.defaultClause)
        (fun i ↦ (P.clauses.map encodeBoundedFormula).getD i 0))
      ((b.map Fin.val).elim (encodeBoundedFormula Q.defaultClause)
        (fun j ↦ (Q.clauses.map encodeBoundedFormula).getD j 0))
  rw [encodeBoundedFormula_inf, ha, hb]

/-- Gödel-code intersection of two encoded `SemiskolemPresentation`s. -/
def interSemiskolemCode (S T : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  S.flatMap fun P ↦ T.flatMap fun Q ↦ interSkolemCode P Q

lemma interSemiskolemCode_def (S T : List (List ℕ × ℕ)) :
    interSemiskolemCode S T = S.flatMap fun P ↦ T.flatMap fun Q ↦ interSkolemCode P Q := by rfl

/-- `interSemiskolemCode` is binary computable. -/
theorem computable_interSemiskolemCode : Computable₂ interSemiskolemCode := by
  have hinner : Computable₂ fun (ST : List (List ℕ × ℕ) × List (List ℕ × ℕ)) (P : List ℕ × ℕ) ↦
      ST.2.flatMap fun Q ↦ interSkolemCode P Q :=
    (computable_list_flatMap (Computable.snd.comp Computable.fst)
      (computable_interSkolemCode.comp (Computable.snd.comp Computable.fst)
        Computable.snd).to₂).to₂
  exact (computable_list_flatMap Computable.fst hinner).to₂

/-- `interSemiskolemCode` commutes with `encodeSemiskolem` and `interSemiskolemPresentation`. -/
theorem encodeSemiskolem_interSemiskolemPresentation {d : ℕ} (S T : SemiskolemPresentation d) :
    encodeSemiskolem (interSemiskolemPresentation S T) =
      interSemiskolemCode (encodeSemiskolem S) (encodeSemiskolem T) := by
  rw [interSemiskolemPresentation_def, interSemiskolemCode_def, encodeSemiskolem_def,
    List.map_flatMap]
  conv_rhs => rw [encodeSemiskolem_def, encodeSemiskolem_def, List.flatMap_map]
  refine List.flatMap_congr fun P _ ↦ ?_
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun Q _ ↦ encodeSemiskolem_interSkolemPresentation P Q

/-- Gödel-code complement of a single encoded `SkolemPresentation`. -/
def complSkolemCode (P : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  let n := P.1.length; let subs := (List.range n).sublists
  (List.replicate (n + 1) (negCode P.2), topCode) ::
    (((List.range (n + 1)).flatMap fun k ↦
        (subs.filter fun I ↦ decide (I.length = n - k + 1)).map fun I ↦
          (List.replicate k
            (andCode (negCode P.2) ((I.map fun i ↦ negCode (P.1.getD i 0)).foldr andCode topCode)),
            topCode)) ++
      (subs.flatMap fun I ↦
        let γ := (I.map fun i ↦ P.1.getD i 0).foldr orCode falsumCode
        (List.range I.length).map fun k ↦ (List.replicate k γ, negCode γ)))

lemma complSkolemCode_def (P : List ℕ × ℕ) :
    complSkolemCode P =
      (let n := P.1.length; let subs := (List.range n).sublists
        (List.replicate (n + 1) (negCode P.2), topCode) ::
          (((List.range (n + 1)).flatMap fun k ↦
              (subs.filter fun I ↦ decide (I.length = n - k + 1)).map fun I ↦
                (List.replicate k
                  (andCode (negCode P.2)
                    ((I.map fun i ↦ negCode (P.1.getD i 0)).foldr andCode topCode)),
                  topCode)) ++
            (subs.flatMap fun I ↦
              let γ := (I.map fun i ↦ P.1.getD i 0).foldr orCode falsumCode
              (List.range I.length).map fun k ↦ (List.replicate k γ, negCode γ)))) := by rfl

/-- `complSkolemCode` is computable (indeed primitive recursive). -/
theorem computable_complSkolemCode : Computable complSkolemCode := by
  have hn : Primrec fun P : List ℕ × ℕ ↦ P.1.length := Primrec.list_length.comp Primrec.fst
  have hsubs : Primrec fun P : List ℕ × ℕ ↦ (List.range P.1.length).sublists :=
    primrec_sublists.comp (Primrec.list_range.comp hn)
  have hhead : Primrec fun P : List ℕ × ℕ ↦
      (List.replicate (P.1.length + 1) (negCode P.2), topCode) :=
    (primrec_list_replicate.comp (Primrec.succ.comp hn)
      (primrec_negCode.comp Primrec.snd)).pair (Primrec.const topCode)
  have hbeta : Primrec fun x : ((List ℕ × ℕ) × ℕ) × List ℕ ↦
      andCode (negCode x.1.1.2)
        ((x.2.map fun i ↦ negCode (x.1.1.1.getD i 0)).foldr andCode topCode) :=
    primrec₂_andCode.comp (primrec_negCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_foldr
        (Primrec.list_map Primrec.snd
          (primrec_negCode.comp
            ((Primrec.list_getD 0).comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              Primrec.snd)).to₂)
        (Primrec.const topCode)
        (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to₂)
  have hfiltA : Computable fun p : (List ℕ × ℕ) × ℕ ↦
      ((List.range p.1.1.length).sublists).filter fun I ↦
        decide (I.length = p.1.1.length - p.2 + 1) :=
    computable_list_filter (hsubs.comp Primrec.fst).to_comp
      (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.nat_sub.comp
          (hn.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)))).to_comp.to₂
  have hpartA : Computable fun P : List ℕ × ℕ ↦
      (List.range (P.1.length + 1)).flatMap fun k ↦
        (((List.range P.1.length).sublists).filter fun I ↦
          decide (I.length = P.1.length - k + 1)).map fun I ↦
            (List.replicate k
              (andCode (negCode P.2)
                ((I.map fun i ↦ negCode (P.1.getD i 0)).foldr andCode topCode)),
              topCode) :=
    computable_list_flatMap (Primrec.list_range.comp (Primrec.succ.comp hn)).to_comp
      (Computable.list_map hfiltA
        ((primrec_list_replicate.comp (Primrec.snd.comp Primrec.fst) hbeta).pair
          (Primrec.const topCode)).to_comp.to₂).to₂
  have hgamma : Primrec fun x : (List ℕ × ℕ) × List ℕ ↦
      (x.2.map fun i ↦ x.1.1.getD i 0).foldr orCode falsumCode :=
    Primrec.list_foldr
      (Primrec.list_map Primrec.snd
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.const falsumCode)
      (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hpartB : Primrec fun P : List ℕ × ℕ ↦
      ((List.range P.1.length).sublists).flatMap fun I ↦
        let γ := (I.map fun i ↦ P.1.getD i 0).foldr orCode falsumCode
        (List.range I.length).map fun k ↦ (List.replicate k γ, negCode γ) :=
    Primrec.list_flatMap hsubs
      (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
        ((primrec_list_replicate.comp Primrec.snd (hgamma.comp Primrec.fst)).pair
          (primrec_negCode.comp (hgamma.comp Primrec.fst))).to₂).to₂
  exact Computable.list_cons.comp hhead.to_comp
    (Primrec.list_append.to_comp.comp hpartA hpartB.to_comp)

private lemma encodeBoundedFormula_foldr_inf_presburger {k : ℕ}
    (l : List (Language.presburger.BoundedFormula Empty k)) :
    encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf, ih]

private lemma encodeBoundedFormula_foldr_sup_presburger {k : ℕ}
    (l : List (Language.presburger.BoundedFormula Empty k)) :
    encodeBoundedFormula (l.foldr (· ⊔ ·) ⊥) =
      (l.map encodeBoundedFormula).foldr orCode falsumCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_sup, ih]

/-- `complSkolemCode` commutes with `encodePresentation`, `encodeSemiskolem`, and
`complSkolemPresentation`. -/
theorem encodeSemiskolem_complSkolemPresentation {d : ℕ} (P : SkolemPresentation d) :
    encodeSemiskolem (complSkolemPresentation P) = complSkolemCode (encodePresentation P) := by
  have hfin : List.range P.clauses.length = (List.finRange P.clauses.length).map Fin.val :=
    (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm
  rw [complSkolemPresentation_def, complSkolemCode_def, encodeSemiskolem_cons,
    encodeSemiskolem_append]
  simp only [encodePresentation_def, List.length_map, List.map_replicate,
    encodeBoundedFormula_not, encodeBoundedFormula_top]
  congr 1; congr 1
  · rw [encodeSemiskolem_def, List.map_flatMap]
    refine List.flatMap_congr fun k _ ↦ ?_
    rw [hfin, List.sublists_map, List.filter_map]
    have hlen_pred : ((fun I : List ℕ ↦ decide (I.length = P.clauses.length - k + 1)) ∘
        List.map Fin.val) = fun I : List (Fin P.clauses.length) ↦
          decide (I.length = P.clauses.length - k + 1) := by ext I; simp
    rw [hlen_pred, List.map_map, List.map_map]
    refine List.map_congr_left fun I _ ↦ ?_
    simp only [Function.comp_apply, encodePresentation_mk, List.map_replicate,
      encodeBoundedFormula_inf, encodeBoundedFormula_not,
      encodeBoundedFormula_foldr_inf_presburger, encodeBoundedFormula_top, List.map_map]
    congr 3
    refine congrArg (List.foldr andCode topCode) (List.map_congr_left fun i _ ↦ ?_)
    simp [List.getD_eq_getElem?_getD, i.2]
  · rw [encodeSemiskolem_def, hfin, List.sublists_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun I _ ↦ ?_
    rw [List.map_map]
    have hγ : encodeBoundedFormula ((I.map fun j ↦ P.clauses[j.1]).foldr (· ⊔ ·) ⊥) =
        ((I.map Fin.val).map fun j ↦
          (P.clauses.map encodeBoundedFormula).getD j 0).foldr orCode falsumCode := by
      rw [encodeBoundedFormula_foldr_sup_presburger, List.map_map, List.map_map]
      refine congrArg (List.foldr orCode falsumCode) (List.map_congr_left fun j _ ↦ ?_)
      simp [List.getD_eq_getElem?_getD, j.2]
    let γf : Language.presburger.BoundedFormula Empty d :=
      (I.map fun j ↦ P.clauses[j.1]).foldr (· ⊔ ·) ⊥
    have hmap : List.map (encodePresentation ∘
        fun k ↦ (⟨List.replicate k γf, γf.not⟩ : SkolemPresentation d)) (List.range I.length) =
      List.map (fun k ↦ (List.replicate k (encodeBoundedFormula γf),
          negCode (encodeBoundedFormula γf))) (List.range (I.map Fin.val).length) := by
      rw [List.length_map]
      refine List.map_congr_left fun k _ ↦ ?_
      simp [Function.comp_apply, List.map_replicate]
    rw [hmap]
    refine List.map_congr_left fun k _ ↦ ?_
    change (List.replicate k (encodeBoundedFormula γf), negCode (encodeBoundedFormula γf)) =
      (List.replicate k (((I.map Fin.val).map fun j ↦
          (P.clauses.map encodeBoundedFormula).getD j 0).foldr orCode falsumCode),
        negCode (((I.map Fin.val).map fun j ↦
          (P.clauses.map encodeBoundedFormula).getD j 0).foldr orCode falsumCode))
    rw [← hγ]

/-- Gödel-code complement of an encoded `SemiskolemPresentation` via De Morgan fold. -/
def complSemiskolemCode (S : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  S.foldr (fun P acc ↦ interSemiskolemCode (complSkolemCode P) acc) [([], topCode)]

lemma complSemiskolemCode_def (S : List (List ℕ × ℕ)) :
    complSemiskolemCode S =
      S.foldr (fun P acc ↦ interSemiskolemCode (complSkolemCode P) acc) [([], topCode)] := by rfl

/-- `complSemiskolemCode` is computable. -/
theorem computable_complSemiskolemCode : Computable complSemiskolemCode :=
  Computable.list_foldr
    (computable_interSemiskolemCode.comp
      (computable_complSkolemCode.comp Computable.fst) Computable.snd).to₂
    [([], topCode)]

/-- `complSemiskolemCode` commutes with `encodeSemiskolem` and `complSemiskolemPresentation`. -/
theorem encodeSemiskolem_complSemiskolemPresentation {d : ℕ} (S : SemiskolemPresentation d) :
    encodeSemiskolem (complSemiskolemPresentation S) =
      complSemiskolemCode (encodeSemiskolem S) := by
  induction S with
  | nil =>
    rw [complSemiskolemPresentation_def, List.foldr_nil, encodeSemiskolem_cons,
      encodeSemiskolem_nil, encodePresentation_mk, List.map_nil, encodeBoundedFormula_top,
      complSemiskolemCode_def]
    rfl
  | cons P L ih =>
    rw [complSemiskolemPresentation_def, List.foldr_cons, ← complSemiskolemPresentation_def,
      encodeSemiskolem_interSemiskolemPresentation, encodeSemiskolem_complSkolemPresentation, ih,
      encodeSemiskolem_cons]
    conv_rhs => rw [complSemiskolemCode_def, List.foldr_cons]
    rfl

private lemma zeroTupleFormula_eq_isZeroVecFormula (d : ℕ) :
    zeroTupleFormula d = isZeroVecFormula d := by
  rw [zeroTupleFormula_def, isZeroVecFormula_def]

/-- Gödel-code projection of an encoded `SkolemPresentation (d + 1)` along `Fin.last d`. -/
noncomputable def projLastSkolemCode (d : ℕ) (P : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  let n := P.1.length
  (((List.range n).sublists).filter fun J ↦ (List.range n).all fun i ↦
      decide (i ∈ J) || decidePresburgerZeroCode d (exCode (P.1.getD i 0))).map fun J ↦
    (J.map fun j ↦ andCode (exCode (P.1.getD j 0)) (negCode (zeroTupleFormulaCode d)),
      exCode P.2)

lemma projLastSkolemCode_def (d : ℕ) (P : List ℕ × ℕ) :
    projLastSkolemCode d P =
      (let n := P.1.length
      (((List.range n).sublists).filter fun J ↦ (List.range n).all fun i ↦
          decide (i ∈ J) || decidePresburgerZeroCode d (exCode (P.1.getD i 0))).map fun J ↦
        (J.map fun j ↦ andCode (exCode (P.1.getD j 0)) (negCode (zeroTupleFormulaCode d)),
          exCode P.2)) := by rfl

/-- `projLastSkolemCode` is binary computable. -/
theorem computable_projLastSkolemCode : Computable₂ projLastSkolemCode := by
  let A := ℕ × (List ℕ × ℕ)
  have hd : Primrec fun a : A ↦ a.1 := Primrec.fst
  have hn : Primrec fun a : A ↦ a.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hsubs : Primrec fun a : A ↦ (List.range a.2.1.length).sublists :=
    primrec_sublists.comp (Primrec.list_range.comp hn)
  have hmemNat : Primrec fun p : (A × List ℕ) × ℕ ↦ decide (p.2 ∈ p.1.2) :=
    (primrec_list_mem_beq Primrec.snd (Primrec.snd.comp Primrec.fst)).of_eq fun ⟨⟨_, L⟩, i⟩ ↦ by
      induction L with
      | nil => simp
      | cons b s ih => simp [ih]
  have hallPred : Computable fun x : A × List ℕ ↦
      (List.range x.1.2.1.length).all fun i ↦
        decide (i ∈ x.2) || decidePresburgerZeroCode x.1.1 (exCode (x.1.2.1.getD i 0)) :=
    computable_list_all (Primrec.list_range.comp (hn.comp Primrec.fst)).to_comp
      (Primrec.or.to_comp.comp hmemNat.to_comp
        (computable_decidePresburgerZeroCode.comp
          (hd.comp (Primrec.fst.comp Primrec.fst)).to_comp
          (primrec_exCode.comp ((Primrec.list_getD 0).comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd)).to_comp)).to₂
  have hfilt := computable_list_filter hsubs.to_comp hallPred.to₂
  have hcl : Primrec₂ fun (a : A) (J : List ℕ) ↦
      (J.map fun j ↦ andCode (exCode (a.2.1.getD j 0)) (negCode (zeroTupleFormulaCode a.1)),
        exCode a.2.2) :=
    ((Primrec.list_map Primrec.snd
      (primrec₂_andCode.comp
        (primrec_exCode.comp ((Primrec.list_getD 0).comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd))
        (primrec_negCode.comp (primrec_zeroTupleFormulaCode.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to₂).pair
      (primrec_exCode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Computable.list_map hfilt hcl.to_comp.to₂).to₂

/-- `projLastSkolemCode d` commutes with `encodePresentation`, `encodeSemiskolem`, and
`projLastSkolemPresentation`. -/
theorem encodeSemiskolem_projLastSkolemPresentation {d : ℕ} (P : SkolemPresentation (d + 1)) :
    encodeSemiskolem (projLastSkolemPresentation P) =
      projLastSkolemCode d (encodePresentation P) := by
  have hfin : List.range P.clauses.length = (List.finRange P.clauses.length).map Fin.val :=
    (List.ext_getElem (by simp) fun _ _ _ ↦ by simp).symm
  rw [projLastSkolemPresentation_def, projLastSkolemCode_def, encodeSemiskolem_def, List.map_map]
  simp only [encodePresentation_def, List.length_map]
  rw [hfin, List.sublists_map, List.filter_map]
  have hpred : ((fun J : List ℕ ↦ ((List.finRange P.clauses.length).map Fin.val).all fun i ↦
        decide (i ∈ J) || decidePresburgerZeroCode d
          (exCode ((P.clauses.map encodeBoundedFormula).getD i 0))) ∘ List.map Fin.val) =
      fun J : List (Fin P.clauses.length) ↦ (List.finRange P.clauses.length).all fun i ↦
        decide (i ∈ J) || Language.presburger.evalBoundedFormula (P.clauses[i.1]).ex 0 := by
    ext J; rw [Function.comp_apply, List.all_map]
    change (List.finRange P.clauses.length).all (fun i : Fin P.clauses.length ↦
        decide (i.1 ∈ J.map Fin.val) ||
          decidePresburgerZeroCode d (exCode ((P.clauses.map encodeBoundedFormula).getD i.1 0))) =
      (List.finRange P.clauses.length).all fun i ↦
        decide (i ∈ J) || Language.presburger.evalBoundedFormula (P.clauses[i.1]).ex 0
    refine List.all_congr rfl fun i ↦ ?_
    have hmem : (i.1 ∈ J.map Fin.val) ↔ i ∈ J := List.mem_map_of_injective Fin.val_injective
    have hget : (P.clauses.map encodeBoundedFormula).getD i.1 0 =
        encodeBoundedFormula P.clauses[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
    simp only [hmem, hget, ← encodeBoundedFormula_ex, decidePresburgerZeroCode_encodeBoundedFormula]
  rw [hpred, List.map_map]
  refine List.map_congr_left fun J _ ↦ ?_
  simp only [Function.comp_apply, encodePresentation_mk, List.map_map, encodeBoundedFormula_ex,
    Prod.mk.injEq, and_true]
  refine List.map_congr_left fun j _ ↦ ?_
  have hget : (P.clauses.map encodeBoundedFormula).getD j.1 0 =
      encodeBoundedFormula P.clauses[j.1] := by simp [List.getD_eq_getElem?_getD, j.2]
  simp only [Function.comp_apply, hget, encodeBoundedFormula_inf, encodeBoundedFormula_ex,
    encodeBoundedFormula_not, ← zeroTupleFormula_eq_isZeroVecFormula,
    encodeBoundedFormula_zeroTupleFormula]

/-- Gödel-code projection of an encoded `SemiskolemPresentation (d + 1)` along `Fin.last d`. -/
noncomputable def projLastSemiskolemCode (d : ℕ) (S : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  S.flatMap (projLastSkolemCode d)

lemma projLastSemiskolemCode_def (d : ℕ) (S : List (List ℕ × ℕ)) :
    projLastSemiskolemCode d S = S.flatMap (projLastSkolemCode d) := by rfl

/-- `projLastSemiskolemCode` is binary computable. -/
theorem computable_projLastSemiskolemCode : Computable₂ projLastSemiskolemCode :=
  (computable_list_flatMap Computable.snd
    (computable_projLastSkolemCode.comp (Computable.fst.comp Computable.fst)
      Computable.snd).to₂).to₂

/-- `projLastSemiskolemCode d` commutes with `encodeSemiskolem` and
`projLastSemiskolemPresentation`. -/
theorem encodeSemiskolem_projLastSemiskolemPresentation {d : ℕ}
    (S : SemiskolemPresentation (d + 1)) :
    encodeSemiskolem (projLastSemiskolemPresentation S) =
      projLastSemiskolemCode d (encodeSemiskolem S) := by
  rw [projLastSemiskolemPresentation_def, projLastSemiskolemCode_def, encodeSemiskolem_def,
    List.map_flatMap]
  conv_rhs => rw [encodeSemiskolem_def, List.flatMap_map]
  exact List.flatMap_congr fun P _ ↦ encodeSemiskolem_projLastSkolemPresentation P

end CodeCombinators

end Papers.arxiv_2510_02062
