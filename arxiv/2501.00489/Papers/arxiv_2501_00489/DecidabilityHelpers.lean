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

public import Papers.arxiv_2501_00489.DecidabilityCoding
import Mathlib.Data.List.OfFn

/-!
# Many-Valued Modal Logic: Computable Truth Tables and List-Backed Sequent Helpers

List-based truth-table evaluation `evalTableList` (with `primrec_arity_of_finite` and
`primrec₂_evalTableList_of_finite`), reusable primitive-recursive list/RE helpers
(`rePred_exists_primcodable`, `primrec_list_filter`, `primrec_list_find?`, `primrec_list_zip`,
`primrec_list_getLast?`), and list-backed modal sequent operations (`listComplInterval`,
`listComplSingleton`, `listLabelSlice`, `listLabelAtLeast`, `listCrossSet`, `listExtAxiom`)
together with their set-correspondence and primitive-recursiveness theorems, formalized in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2501_00489.evalTableList`,
  `Papers.arxiv_2501_00489.primrec_arity_of_finite`,
  `Papers.arxiv_2501_00489.primrec₂_evalTableList_of_finite`: truth-table list evaluator and
  primitive recursiveness for finite signatures.
- `Papers.arxiv_2501_00489.rePred_exists_primcodable`,
  `Papers.arxiv_2501_00489.primrec_list_filter`,
  `Papers.arxiv_2501_00489.primrec_list_find?`,
  `Papers.arxiv_2501_00489.primrec_list_zip`,
  `Papers.arxiv_2501_00489.primrec_list_getLast?`: primitive-recursive and RE helpers.
- `Papers.arxiv_2501_00489.listComplInterval`,
  `Papers.arxiv_2501_00489.listComplSingleton`,
  `Papers.arxiv_2501_00489.listLabelSlice`,
  `Papers.arxiv_2501_00489.listLabelAtLeast`,
  `Papers.arxiv_2501_00489.listCrossSet`,
  `Papers.arxiv_2501_00489.listExtAxiom`: list-backed modal sequent operations and axiom
  schema instances with `Primrec` proofs.

## Source correspondence

- Section 2, Section 4, and Section 5: effective truth-table evaluation and finite list
  representations of sequent
  calculus rules and axiom schemas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP

section TruthTableEvaluation

/-- Evaluate connective `c`'s truth table on a list of truth values `vals`, returning `none` when
`vals.length ≠ S.arity c`. -/
def evalTableList {V : Type uV} (S : PropSignature.{uC, uV} V)
    (c : S.Conn) (vals : List V) : Option V :=
  if h : vals.length = S.arity c then
    some (S.table c (fun i : Fin (S.arity c) ↦ vals[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)))
  else
    none

lemma evalTableList_def {V : Type uV} (S : PropSignature.{uC, uV} V)
    (c : S.Conn) (vals : List V) :
    evalTableList S c vals =
      if h : vals.length = S.arity c then
        some (S.table c (fun i : Fin (S.arity c) ↦ vals[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)))
      else none := rfl

@[simp]
theorem evalTableList_ofFn {V : Type uV} (S : PropSignature.{uC, uV} V)
    (c : S.Conn) (vals : Fin (S.arity c) → V) :
    evalTableList S c (List.ofFn vals) = some (S.table c vals) := by
  rw [evalTableList_def]
  split_ifs with h
  · congr 2; funext i; exact List.getElem_ofFn (f := vals) _
  · exact absurd (List.length_ofFn (f := vals)) h

theorem evalTableList_eq_some_iff {V : Type uV} {S : PropSignature.{uC, uV} V}
    {c : S.Conn} {vals : List V} {v : V} :
    evalTableList S c vals = some v ↔
      ∃ h : vals.length = S.arity c,
        S.table c (fun i : Fin (S.arity c) ↦ vals[i.1]'(Nat.lt_of_lt_of_eq i.2 h.symm)) = v := by
  rw [evalTableList_def]
  split_ifs with h <;> simp [h]

/-- For a finite connective signature, `S.arity` is primitive recursive. -/
theorem primrec_arity_of_finite {V : Type uV} (S : PropSignature.{0, uV} V)
    [Primcodable S.Conn] [Finite S.Conn] : Primrec S.arity :=
  Primrec.dom_finite S.arity

private theorem primrec_evalTableList_fixed {V : Type} [Primcodable V] [Finite V]
    (S : PropSignature.{0, 0} V) (c : S.Conn) :
    Primrec (evalTableList S c) := by
  classical
  let lookupFn : List V → Fin (S.arity c) → Option V := fun vals i ↦ vals[i.1]?
  have hlookup : Primrec lookupFn :=
    Primrec.fin_curry.mpr
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fin_val.comp Primrec.snd))
  let evalOpt : (Fin (S.arity c) → Option V) → Option V := fun f ↦
    if h : ∀ i, (f i).isSome then some (S.table c (fun i ↦ (f i).get (h i))) else none
  have hevalOpt : Primrec evalOpt := Primrec.dom_finite evalOpt
  have hlen : PrimrecPred fun vals : List V ↦ vals.length = S.arity c :=
    Primrec.eq.comp Primrec.list_length (Primrec.const (S.arity c))
  refine (Primrec.ite hlen (hevalOpt.comp hlookup) (Primrec.const none)).of_eq fun vals ↦ ?_
  rw [evalTableList_def]
  split_ifs with h
  · have his : ∀ i : Fin (S.arity c), (lookupFn vals i).isSome := fun i ↦ by
      simp [lookupFn, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.2 h.symm)]
    dsimp only [evalOpt]
    split_ifs
    congr 2; funext i
    simp [lookupFn, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.2 h.symm)]
  · rfl

private theorem primrec₂_evalTableList_on_list {V : Type} [Primcodable V] [Finite V]
    (S : PropSignature.{0, 0} V) [Primcodable S.Conn] :
    ∀ cs : List S.Conn, ∃ f : S.Conn → List V → Option V,
      Primrec₂ f ∧ ∀ c ∈ cs, ∀ vals, f c vals = evalTableList S c vals
  | [] => ⟨fun _ _ ↦ none, Primrec₂.const none, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | c₀ :: cs => by
    classical
    obtain ⟨f', hf', hspec⟩ := primrec₂_evalTableList_on_list S cs
    let f : S.Conn → List V → Option V := fun c vals ↦
      if c = c₀ then evalTableList S c₀ vals else f' c vals
    refine ⟨f, Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const c₀))
      ((primrec_evalTableList_fixed S c₀).comp Primrec.snd) hf', fun c hc vals ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp [f]
    · dsimp only [f]
      split_ifs with heq
      · subst heq; rfl
      · exact hspec c hc' vals

/-- For a finite connective signature over a finite truth-value carrier, `evalTableList S` is
primitive recursive. -/
theorem primrec₂_evalTableList_of_finite {V : Type} [Primcodable V] [Finite V]
    (S : PropSignature.{0, 0} V) [Primcodable S.Conn] [Finite S.Conn] :
    Primrec₂ (evalTableList S) := by
  obtain ⟨cs, _, hmem⟩ := Finite.exists_univ_list S.Conn
  obtain ⟨f, hf, hspec⟩ := primrec₂_evalTableList_on_list S cs
  exact hf.of_eq fun c vals ↦ hspec c (hmem c) vals

end TruthTableEvaluation

section PrimrecHelpers

theorem rePred_exists_primcodable {α β : Type} [Primcodable α] [Primcodable β]
    {q : α → β → Prop} (hp : ComputablePred fun x : α × β ↦ q x.1 x.2) :
    REPred fun a ↦ ∃ b : β, q a b := by
  classical
  have hcomp : Computable fun x : (α × ℕ) × β ↦ decide (q x.1.1 x.2) :=
    hp.decide.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hd : ComputablePred fun p : α × ℕ ↦ ∃ b : β, Encodable.decode p.2 = some b ∧ q p.1 b :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd)
      (Computable.computablePred hcomp)
  refine (ComputablePred.rePred_exists
    (p := fun a n ↦ ∃ b : β, Encodable.decode n = some b ∧ q a b) hd).of_eq fun a ↦ ?_
  exact ⟨fun ⟨_, b, _, hb⟩ ↦ ⟨b, hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨Encodable.encode b, b, Encodable.encodek b, hb⟩⟩

theorem primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.filter_cons, Bool.cond_eq_ite] at ih ⊢
    cases hpb : p a b <;> simp [ih]

theorem primrec_list_find? {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).find? (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const none)
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.find?_cons, Bool.cond_eq_ite] at ih ⊢
    cases hpb : p a b <;> simp [ih]

theorem primrec_list_zip {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.zip : List α → List β → List (α × β)) := by
  have hmin : Primrec fun p : List α × List β ↦ min p.1.length p.2.length :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hfmap : Primrec fun p : List α × List β ↦
      (List.range (min p.1.length p.2.length)).filterMap
        (fun i ↦ p.1[i]?.bind fun a ↦ p.2[i]?.map (a, ·)) :=
    Primrec.listFilterMap (Primrec.list_range.comp hmin)
      (Primrec.option_bind (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.option_map
          (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  refine hfmap.to₂.of_eq fun l₁ l₂ ↦ ?_
  have htake : ∀ n ≤ min l₁.length l₂.length,
      (List.range n).filterMap (fun i ↦ l₁[i]?.bind fun a ↦ l₂[i]?.map (a, ·)) =
        (l₁.zip l₂).take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < min l₁.length l₂.length := hn
      have h1 : n < l₁.length := lt_of_lt_of_le hn' (Nat.min_le_left _ _)
      have h2 : n < l₂.length := lt_of_lt_of_le hn' (Nat.min_le_right _ _)
      have h12 : n < (l₁.zip l₂).length := by simpa [List.length_zip] using hn'
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        ih (Nat.le_of_lt hn')]
      simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.bind_some,
        Option.map_some, List.take_add_one, List.getElem?_eq_getElem h12, Option.toList_some,
        List.getElem_zip]
  rw [htake _ (le_refl _), ← List.length_zip, List.take_length]

theorem primrec_list_getLast? {α : Type} [Primcodable α] :
    Primrec (List.getLast? : List α → Option α) :=
  (Primrec.list_getElem?.comp Primrec.list_reverse (Primrec.const 0)).of_eq fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a _ => simp

theorem primrec_list_mem_bool {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ fun (a : α) (l : List α) ↦ decide (a ∈ l) :=
  (primrec_list_any Primrec.snd (Primrec.beq.comp₂ Primrec₂.right
    (Primrec.fst.comp Primrec.fst).to₂)).to₂.of_eq fun a l ↦
    Bool.eq_iff_iff.mpr (by
      simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun h ↦ ⟨a, h, rfl⟩⟩)

end PrimrecHelpers

section ListSyntaxHelpers

/-- List of truth values outside `[i, j]` drawn from `vs`. -/
def listComplInterval {V : Type uV} [LinearOrder V] (vs : List V) (i j : V) : List V :=
  vs.filter fun v ↦ !(decide (i ≤ v) && decide (v ≤ j))

/-- List of truth values distinct from `k` drawn from `vs`. -/
def listComplSingleton {V : Type uV} [DecidableEq V] (vs : List V) (k : V) : List V :=
  vs.filter fun v ↦ decide (v ≠ k)

/-- List of labelled formulas `(φ, k)` for `k ∈ ks`. -/
def listLabelSlice {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) (ks : List V) : List (LabelledFormula S P) :=
  ks.map fun k ↦ (φ, k)

/-- List of labelled formulas `(φ, v)` with `k ≤ v` drawn from `vs`. -/
def listLabelAtLeast {V : Type uV} [LinearOrder V] {S : PropSignature.{uC, uV} V} {P : Type uP}
    (vs : List V) (φ : Formula S P) (k : V) : List (LabelledFormula S P) :=
  listLabelSlice φ (vs.filter fun v ↦ decide (k ≤ v))

/-- List representation of the cross set $\Gamma^\times$ using truth-value enumeration `vs`. -/
def listCrossSet {V : Type uV} [LinearOrder V] {S : PropSignature.{uC, uV} V} {P : Type uP}
    [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (Γ : List (LabelledFormula S P)) : List (LabelledFormula S P) :=
  Γ.flatMap fun lf ↦
    match lf.1.matchBox with
    | some ψ =>
      Γ.flatMap fun lf' ↦
        match lf'.1.matchDia with
        | some ψ' => if ψ = ψ' then listLabelSlice ψ (listComplInterval vs lf.2 lf'.2) else []
        | none => []
    | none => []

theorem setOf_listComplInterval {V : Type uV} [LinearOrder V]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs) (i j : V) :
    {v | v ∈ listComplInterval vs i j} = complInterval i j := by
  ext v; simp [listComplInterval, hvs v, mem_complInterval_iff]

theorem setOf_listComplSingleton {V : Type uV} [DecidableEq V]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs) (k : V) :
    {v | v ∈ listComplSingleton vs k} = complSingleton k := by
  ext v; simp [listComplSingleton, hvs v, mem_complSingleton_iff]

theorem setOf_listLabelSlice {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) (ks : List V) :
    {lf | lf ∈ listLabelSlice φ ks} = labelSlice φ {k | k ∈ ks} := by
  ext ⟨ψ, v⟩; simp [listLabelSlice, eq_comm, and_comm]

theorem setOf_listLabelAtLeast {V : Type uV} [LinearOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {vs : List V} (hvs : ∀ v : V, v ∈ vs) (φ : Formula S P) (k : V) :
    {lf | lf ∈ listLabelAtLeast vs φ k} = labelAtLeast φ k := by
  ext ⟨ψ, v⟩; simp [listLabelAtLeast, listLabelSlice, hvs v, eq_comm, and_comm]

@[simp]
theorem mem_listComplSingleton_iff {V : Type uV} [DecidableEq V]
    {vs : List V} {k v : V} :
    v ∈ listComplSingleton vs k ↔ v ∈ vs ∧ v ≠ k := by
  simp [listComplSingleton]

@[simp]
theorem mem_listLabelSlice_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {φ : Formula S P} {ks : List V} {lf : LabelledFormula S P} :
    lf ∈ listLabelSlice φ ks ↔ lf.1 = φ ∧ lf.2 ∈ ks := by
  simp only [listLabelSlice, List.mem_map]
  exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨rfl, hk⟩, fun ⟨h1, h2⟩ ↦ ⟨lf.2, h2, Prod.ext h1.symm rfl⟩⟩

theorem setOf_listCrossSet {V : Type uV} [LinearOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP} [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs) (Γ : List (LabelledFormula S P)) :
    {lf | lf ∈ listCrossSet vs Γ} = crossSet {lf | lf ∈ Γ} := by
  ext ⟨ψ, v⟩
  simp only [Set.mem_ofPred_eq, listCrossSet, List.mem_flatMap, mem_crossSet_iff]
  constructor
  · rintro ⟨⟨φ₁, i⟩, h₁, hmem⟩
    cases hbox : φ₁.matchBox with
    | none => simp [hbox] at hmem
    | some χ =>
      rw [Formula.matchBox_eq_some_iff] at hbox
      subst hbox
      have hbx : (Formula.box χ : Formula S P).matchBox = some χ := rfl
      rw [hbx] at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨⟨φ₂, j⟩, h₂, hmem'⟩
      cases hdia : φ₂.matchDia with
      | none => simp [hdia] at hmem'
      | some χ' =>
        rw [Formula.matchDia_eq_some_iff] at hdia
        subst hdia
        have hdx : (Formula.dia χ' : Formula S P).matchDia = some χ' := rfl
        rw [hdx] at hmem'
        by_cases heq : χ = χ'
        · subst heq
          simp only [↓reduceIte, listLabelSlice, List.mem_map, listComplInterval,
            List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hmem'
          rcases hmem' with ⟨w, ⟨_, hni⟩, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simp only [not_le] at hni
          exact ⟨i, j, h₁, h₂, mem_complInterval_iff.mpr hni⟩
        · simp [heq] at hmem'
  · rintro ⟨i, j, h₁, h₂, hv⟩
    refine ⟨(.box ψ, i), h₁, ?_⟩
    have hbx : (Formula.box ψ : Formula S P).matchBox = some ψ := rfl
    rw [hbx, List.mem_flatMap]
    refine ⟨(.dia ψ, j), h₂, ?_⟩
    have hdx : (Formula.dia ψ : Formula S P).matchDia = some ψ := rfl
    rw [hdx]
    simp only [↓reduceIte, listLabelSlice, List.mem_map, listComplInterval,
      List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rw [mem_complInterval_iff] at hv
    refine ⟨v, ⟨hvs v, ?_⟩, rfl⟩
    rcases hv with hlt | hgt
    · exact Or.inl (not_le_of_gt hlt)
    · exact Or.inr (not_le_of_gt hgt)

/-- List-backed instances of the characteristic extension axiom schemes for `L : LogicKind`. -/
def listExtAxiom {V : Type uV} [LinearOrder V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (vs : List V) (L : LogicKind) (tag : ℕ) (φ : Formula S P) (k : V) :
    Option (ListSequent S P) :=
  match L with
  | .mvk => none
  | .mvd => if tag = 0 then some ⟨[(.box φ, ⊤)], [(.dia φ, ⊤)]⟩ else none
  | .mvt =>
    if tag = 0 then some ⟨[(.box φ, k)], listLabelAtLeast vs φ k⟩
    else if tag = 1 then some ⟨[(φ, k)], listLabelAtLeast vs (.dia φ) k⟩
    else none
  | .mvk4 =>
    if tag = 0 then some ⟨[(.box φ, k)], listLabelAtLeast vs (.box (.box φ)) k⟩
    else if tag = 1 then some ⟨[(.dia (.dia φ), k)], listLabelAtLeast vs (.dia φ) k⟩
    else none
  | .mvs4 =>
    if tag = 0 then some ⟨[(.box φ, k)], listLabelAtLeast vs φ k⟩
    else if tag = 1 then some ⟨[(φ, k)], listLabelAtLeast vs (.dia φ) k⟩
    else if tag = 2 then some ⟨[(.box φ, k)], listLabelAtLeast vs (.box (.box φ)) k⟩
    else if tag = 3 then some ⟨[(.dia (.dia φ), k)], listLabelAtLeast vs (.dia φ) k⟩
    else none
  | .mvb =>
    if tag = 0 then some ⟨[(φ, k)], listLabelAtLeast vs (.box (.dia φ)) k⟩
    else if tag = 1 then some ⟨[(.dia (.box φ), k)], listLabelAtLeast vs φ k⟩
    else none
  | .mvs5 =>
    if tag = 0 then some ⟨[(.box φ, k)], listLabelAtLeast vs φ k⟩
    else if tag = 1 then some ⟨[(φ, k)], listLabelAtLeast vs (.dia φ) k⟩
    else if tag = 2 then some ⟨[(.dia φ, k)], listLabelAtLeast vs (.box (.dia φ)) k⟩
    else if tag = 3 then some ⟨[(.dia (.box φ), k)], listLabelAtLeast vs (.box φ) k⟩
    else none

theorem listExtAxiom_sound {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {tag : ℕ} {φ : Formula S P} {k : V} {s : ListSequent S P}
    (h : listExtAxiom vs L tag φ k = some s) : s.toSequent ∈ extAxioms L := by
  have hmk : ∀ (a : LabelledFormula S P) (ψ : Formula S P) (m : V),
      ({ antecedent := [a], succedent := listLabelAtLeast vs ψ m } : ListSequent S P).toSequent =
        ⟨{a}, Set.finite_singleton a, labelAtLeast ψ m, labelAtLeast_finite ψ m⟩ := by
    intro a ψ m; ext x <;> simp [setOf_listLabelAtLeast hvs]
  cases L <;> dsimp only [listExtAxiom] at h
  · cases h
  · split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    have htot : (extTotal φ : Sequent S P) = Sequent.singleton (.box φ, ⊤) (.dia φ, ⊤) := rfl
    refine ⟨φ, ?_⟩; rw [htot]; ext x <;> simp
  · split_ifs at h with h0 h1
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
  · split_ifs at h with h0 h1
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
  · split_ifs at h with h0 h1 h2 h3
    · simp only [Option.some.injEq] at h; subst h; left; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; left; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
    · simp only [Option.some.injEq] at h; subst h; right; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; right; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
  · split_ifs at h with h0 h1
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
  · split_ifs at h with h0 h1 h2 h3
    · simp only [Option.some.injEq] at h; subst h; left; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; left; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩
    · simp only [Option.some.injEq] at h; subst h; right; rw [hmk]; exact ⟨φ, k, Or.inl rfl⟩
    · simp only [Option.some.injEq] at h; subst h; right; rw [hmk]; exact ⟨φ, k, Or.inr rfl⟩

theorem listExtAxiom_complete {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {s : Sequent S P} (hs : s ∈ extAxioms L) :
    ∃ tag φ k s', listExtAxiom vs L tag φ k = some s' ∧ s'.toSequent = s := by
  have heq : ∀ (a : LabelledFormula S P) (ψ : Formula S P) (m : V),
      ({ antecedent := [a], succedent := listLabelAtLeast vs ψ m } : ListSequent S P).toSequent =
        ⟨{a}, Set.finite_singleton a, labelAtLeast ψ m, labelAtLeast_finite ψ m⟩ := by
    intro a ψ m; ext x <;> simp [setOf_listLabelAtLeast hvs]
  cases L
  · exact False.elim (Set.notMem_empty _ hs)
  · rcases hs with ⟨φ, h⟩
    have htot : (extTotal φ : Sequent S P) = Sequent.singleton (.box φ, ⊤) (.dia φ, ⊤) := rfl
    refine ⟨0, φ, ⊤, _, rfl, ?_⟩
    rw [h, htot]; ext x <;> simp
  · rcases hs with ⟨φ, k, h | h⟩
    · exact ⟨0, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨1, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
  · rcases hs with ⟨φ, k, h | h⟩
    · exact ⟨0, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨1, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
  · rcases hs with ⟨φ, k, h | h⟩ | ⟨φ, k, h | h⟩
    · exact ⟨0, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨1, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨2, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨3, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
  · rcases hs with ⟨φ, k, h | h⟩
    · exact ⟨0, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨1, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
  · rcases hs with ⟨φ, k, h | h⟩ | ⟨φ, k, h | h⟩
    · exact ⟨0, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨1, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨2, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩
    · exact ⟨3, φ, k, _, rfl, (heq _ _ _).trans h.symm⟩

end ListSyntaxHelpers

section ListSyntaxPrimrec

variable {V : Type} [LinearOrder V] [Finite V] [Primcodable V]
variable {S : PropSignature.{0, 0} V} [Primcodable S.Conn]
variable {P : Type} [Primcodable P]

lemma primrec_listComplInterval (vs : List V) :
    Primrec fun p : V × V ↦ listComplInterval vs p.1 p.2 := by
  have hle : PrimrecPred fun p : V × V ↦ p.1 ≤ p.2 := ⟨inferInstance, Primrec.dom_finite _⟩
  exact primrec_list_filter (Primrec.const vs)
    (Primrec.not.comp (Primrec.and.comp
      (hle.decide.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (hle.decide.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))).to₂

omit [LinearOrder V] in
lemma primrec_listComplSingleton (vs : List V) [DecidableEq V] :
    Primrec (listComplSingleton vs) := by
  have hne : PrimrecPred fun p : V × V ↦ p.2 ≠ p.1 := ⟨inferInstance, Primrec.dom_finite _⟩
  exact primrec_list_filter (Primrec.const vs) hne.decide.to₂

omit [LinearOrder V] [Finite V] in
lemma primrec₂_listLabelSlice (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (listLabelSlice (S := S) (P := P)) := by
  let _ := primcodableFormula (P := P) hArity
  exact Primrec₂.mk <| Primrec.list_map Primrec.snd
    (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

lemma primrec₂_listLabelAtLeast (hArity : Primrec S.arity) (vs : List V) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (listLabelAtLeast (S := S) (P := P) vs) := by
  let _ := primcodableFormula (P := P) hArity
  have hle : PrimrecPred fun p : V × V ↦ p.1 ≤ p.2 := ⟨inferInstance, Primrec.dom_finite _⟩
  have hfilt : Primrec fun k : V ↦ vs.filter fun v ↦ decide (k ≤ v) :=
    primrec_list_filter (Primrec.const vs) hle.decide.to₂
  exact Primrec₂.mk <| (primrec₂_listLabelSlice hArity).comp Primrec.fst (hfilt.comp Primrec.snd)

lemma primrec_listCrossSet (hArity : Primrec S.arity) (vs : List V) :
    let _ := primcodableFormula (P := P) hArity
    let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
    let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
    Primrec (listCrossSet (S := S) (P := P) vs) := by
  let _ := primcodableFormula (P := P) hArity
  let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
  let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
  have hmb := primrec_formula_matchBox (S := S) (P := P) hArity
  have hmd := primrec_formula_matchDia (S := S) (P := P) hArity
  have hslice := primrec₂_listLabelSlice (S := S) (P := P) hArity
  have hci := primrec_listComplInterval vs
  let Ctx := Formula S P × V
  let InnerArg := Ctx × LabelledFormula S P
  have hbranch : Primrec₂ fun (a : InnerArg) (ψ' : Formula S P) ↦
      if a.1.1 = ψ' then listLabelSlice a.1.1 (listComplInterval vs a.1.2 a.2.2) else [] := by
    refine Primrec₂.mk ?_
    have hψ : Primrec fun q : InnerArg × Formula S P ↦ q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec fun q : InnerArg × Formula S P ↦ q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hj : Primrec fun q : InnerArg × Formula S P ↦ q.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact Primrec.ite (Primrec.eq.comp hψ Primrec.snd)
      (hslice.comp hψ (hci.comp (Primrec.pair hi hj))) (Primrec.const [])
  have hinner : Primrec₂ fun (ctx : Ctx) (lf' : LabelledFormula S P) ↦
      match lf'.1.matchDia with
      | some ψ' => if ctx.1 = ψ' then listLabelSlice ctx.1 (listComplInterval vs ctx.2 lf'.2)
          else []
      | none => [] :=
    Primrec₂.mk <| (Primrec.option_casesOn (hmd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const []) hbranch).of_eq fun p ↦ by cases p.2.1.matchDia <;> rfl
  have houter : Primrec₂ fun (Γ : List (LabelledFormula S P)) (lf : LabelledFormula S P) ↦
      match lf.1.matchBox with
      | some ψ => Γ.flatMap fun (lf' : LabelledFormula S P) ↦ match lf'.1.matchDia with
          | some ψ' => if ψ = ψ' then listLabelSlice ψ (listComplInterval vs lf.2 lf'.2) else []
          | none => []
      | none => [] := by
    refine Primrec₂.mk <| (Primrec.option_casesOn (hmb.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const []) ?_).of_eq fun p ↦ by cases p.2.1.matchBox <;> rfl
    have hΓ : Primrec fun q : (List (LabelledFormula S P) × LabelledFormula S P) ×
        Formula S P ↦ q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hi : Primrec fun q : (List (LabelledFormula S P) × LabelledFormula S P) ×
        Formula S P ↦ q.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_flatMap hΓ (hinner.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (hi.comp Primrec.fst)) Primrec.snd).to₂).to₂
  exact Primrec.list_flatMap Primrec.id houter

lemma primrec_listExtAxiom [BoundedOrder V]
    (hArity : Primrec S.arity) (vs : List V) (L : LogicKind) :
    let _ := primcodableFormula (P := P) hArity
    Primrec fun p : ℕ × Formula S P × V ↦ listExtAxiom vs L p.1 p.2.1 p.2.2 := by
  let _ := primcodableFormula (P := P) hArity
  have hbox := primrec_formula_box (S := S) (P := P) hArity
  have hdia := primrec_formula_dia (S := S) (P := P) hArity
  have hmk := primrec₂_listSequent_mk (V := V) (S := S) (P := P) hArity
  have hlat := primrec₂_listLabelAtLeast (S := S) (P := P) hArity vs
  have htag : Primrec (fun p : ℕ × Formula S P × V ↦ p.1) := Primrec.fst
  have hφ : Primrec (fun p : ℕ × Formula S P × V ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun p : ℕ × Formula S P × V ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hsing : ∀ {f : ℕ × Formula S P × V → Formula S P} {g : ℕ × Formula S P × V → V}
      {h : ℕ × Formula S P × V → Formula S P},
      Primrec f → Primrec g → Primrec h →
      Primrec fun p ↦ some (ListSequent.mk [(f p, g p)] (listLabelAtLeast vs (h p) (g p))) :=
    fun hf hg hh ↦ Primrec.option_some.comp (hmk.comp
      (Primrec.list_cons.comp (Primrec.pair hf hg) (Primrec.const [])) (hlat.comp hh hg))
  cases L
  · exact Primrec.const none
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.option_some.comp (hmk.comp
        (Primrec.list_cons.comp (Primrec.pair (hbox.comp hφ) (Primrec.const ⊤)) (Primrec.const []))
        (Primrec.list_cons.comp (Primrec.pair (hdia.comp hφ) (Primrec.const ⊤))
          (Primrec.const []))))
      (Primrec.const none)
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hsing (hbox.comp hφ) hk hφ)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (hsing hφ hk (hdia.comp hφ))
        (Primrec.const none))
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (hsing (hbox.comp hφ) hk (hbox.comp (hbox.comp hφ)))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (hsing (hdia.comp (hdia.comp hφ)) hk (hdia.comp hφ))
        (Primrec.const none))
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hsing (hbox.comp hφ) hk hφ)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (hsing hφ hk (hdia.comp hφ))
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
          (hsing (hbox.comp hφ) hk (hbox.comp (hbox.comp hφ)))
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
            (hsing (hdia.comp (hdia.comp hφ)) hk (hdia.comp hφ))
            (Primrec.const none))))
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (hsing hφ hk (hbox.comp (hdia.comp hφ)))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (hsing (hdia.comp (hbox.comp hφ)) hk hφ)
        (Primrec.const none))
  · exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hsing (hbox.comp hφ) hk hφ)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (hsing hφ hk (hdia.comp hφ))
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
          (hsing (hdia.comp hφ) hk (hbox.comp (hdia.comp hφ)))
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
            (hsing (hdia.comp (hbox.comp hφ)) hk (hbox.comp hφ))
            (Primrec.const none))))

end ListSyntaxPrimrec

end Papers.arxiv_2501_00489
