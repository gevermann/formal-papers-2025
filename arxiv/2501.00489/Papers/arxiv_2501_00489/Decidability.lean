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

public import Papers.arxiv_2501_00489.DecidabilityProofs
import Mathlib.Data.List.OfFn

/-!
# Many-Valued Modal Logic: Strong Decidability of Modal Logics and `mvIL`

Variable-support coincidence invariance (`Formula.varsList`, `ListSequent.varsList`,
`kripkeModel_eval_eq_of_eq_on_varsList`), recursively enumerable finite Kripke countermodel search
(`FinKripkeWitness`, `evalTokenStep`, `evalFormulaList`, `checkCountermodel`) via the finite
model property, Post's theorem yielding strong decidability of all seven many-valued modal logics
from finite theories (Corollary 25), strong decidability of `mvIL` via the G\"odel box translation
and its monotonic-connective optimization (consequence of Theorem 32 and Remark 33), and concrete
three-valued Łukasiewicz decidability benchmarks, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.Formula.varsList`,
  `Papers.arxiv_2501_00489.ListSequent.varsList`,
  `Papers.arxiv_2501_00489.kripkeModel_eval_eq_of_eq_on_varsList`: variable occurrence lists and
  valuation-coincidence invariance.
- `Papers.arxiv_2501_00489.FinKripkeWitness`,
  `Papers.arxiv_2501_00489.evalFormulaList`,
  `Papers.arxiv_2501_00489.checkCountermodel`,
  `Papers.arxiv_2501_00489.rePred_not_logicDerivable_listSequent`: finite Kripke countermodel
  evaluator and recursive enumerability of underivability from finite theories.
- `Papers.arxiv_2501_00489.computablePred_logicDerivable_listSequent`,
  `Papers.arxiv_2501_00489.computablePred_semanticallyEntailsIn_listSequent`: Corollary 25
  (strong decidability of `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`).
- `Papers.arxiv_2501_00489.computablePred_intuitionisticEntails_listPropSequent`,
  `Papers.arxiv_2501_00489.computablePred_intuitionisticEntails_of_monotone`: strong decidability
  of many-valued intuitionistic logic `mvIL` (prose following Theorem 32) via `boxTranslate` and
  `boxTranslateMod` (Remark 33).

## Source correspondence

- Section 5, Corollary 25: strong decidability of
  `L(Σ)` for finite `Σ` via proof enumeration and finite countermodel enumeration.
- Section 7: strong decidability of `mvIL` from finite theories
  following Theorem 32 via G\"odel translation into `mv-S4`, and Remark 33 for monotonic
  connectives.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP uW

section VariableSupport

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The list of propositional variables occurring in a modal formula `φ`. -/
def Formula.varsList : Formula S P → List P
  | .var p => [p]
  | .conn _ args => (List.ofFn fun i ↦ (args i).varsList).flatten
  | .box φ => φ.varsList
  | .dia φ => φ.varsList

/-- The list of propositional variables occurring in a list-backed modal sequent `s`. -/
def ListSequent.varsList (s : ListSequent S P) : List P :=
  s.antecedent.flatMap (fun lf ↦ lf.1.varsList) ++
    s.succedent.flatMap (fun lf ↦ lf.1.varsList)

/-- Valuation-coincidence invariance: if two Kripke models share the same world carrier and
accessibility relation and their atomic valuations agree on all variables in `φ.varsList`, then
they assign identical truth values to `φ` at every world. -/
theorem kripkeModel_eval_eq_of_eq_on_varsList
    {W : Type uW} (hne : Nonempty W) (rel : SetRel W W) (val₁ val₂ : W → P → V)
    (φ : Formula S P)
    (hagree : ∀ p ∈ φ.varsList, ∀ u : W, val₁ u p = val₂ u p) (u : W) :
    ({ World := W, world_nonempty := hne, rel := rel, val := val₁ } : KripkeModel S P).eval φ u =
      ({ World := W, world_nonempty := hne, rel := rel, val := val₂ } :
        KripkeModel S P).eval φ u := by
  induction φ generalizing u with
  | var p => exact hagree p (by simp [Formula.varsList]) u
  | conn c args ih =>
    simp only [KripkeModel.eval_conn]
    congr 1; funext i
    refine ih i (fun p hp w ↦ hagree p ?_ w) u
    simp only [Formula.varsList, List.mem_flatten, List.mem_ofFn]
    exact ⟨(args i).varsList, ⟨i, rfl⟩, hp⟩
  | box φ ih =>
    simp only [KripkeModel.eval_box]
    congr 1; ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (ih hagree v).symm⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, ih hagree v⟩
  | dia φ ih =>
    simp only [KripkeModel.eval_dia]
    congr 1; ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (ih hagree v).symm⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, ih hagree v⟩

end VariableSupport

section FiniteCountermodelSearch

/-- Explicit finite Kripke witness on `Fin (m + 1)` with edge list and atomic valuation table. -/
structure FinKripkeWitness (V : Type uV) (P : Type uP) : Type (max uV uP) where
  /-- World-count predecessor (`worldCount = m + 1`). -/
  m : ℕ
  /-- Accessibility edges `(u, v)` on `Fin (m + 1)`. -/
  edges : List (ℕ × ℕ)
  /-- Finite valuation table mapping `((u, p), v)` to truth values. -/
  valTable : List ((ℕ × P) × V)

/-- Equivalence coding `FinKripkeWitness V P` as a triple `(m, edges, valTable)`. -/
def finKripkeWitnessEquiv (V : Type uV) (P : Type uP) :
    FinKripkeWitness V P ≃ ℕ × List (ℕ × ℕ) × List ((ℕ × P) × V) where
  toFun w := (w.m, w.edges, w.valTable)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
instance instPrimcodableFinKripkeWitness {V P : Type} [Primcodable V] [Primcodable P] :
    Primcodable (FinKripkeWitness V P) :=
  Primcodable.ofEquiv _ (finKripkeWitnessEquiv V P)

/-- Look up the valuation of `(u, p)` in a finite table, defaulting to `v₀`. -/
def lookupVal {V : Type uV} {P : Type uP} [DecidableEq P]
    (v₀ : V) (tbl : List ((ℕ × P) × V)) (u : ℕ) (p : P) : V :=
  match tbl.find? (fun entry ↦ decide (entry.1 = (u, p))) with
  | some entry => entry.2
  | none => v₀

/-- Construct the concrete `KripkeModel.{0} S P` over `Fin (w.m + 1)` represented by `w`. -/
def FinKripkeWitness.toKripkeModel {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) : KripkeModel.{0} S P where
  World := Fin (w.m + 1)
  world_nonempty := ⟨0⟩
  rel := {p : Fin (w.m + 1) × Fin (w.m + 1) | (p.1.1, p.2.1) ∈ w.edges}
  val u p := lookupVal ⊥ w.valTable u.1 p

private theorem finInf_eq_foldr_min {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {α : Type*} (f : α → V) :
    ∀ l : List α, finInf ((fun x ↦ f x) '' {x | x ∈ l}) = (l.map f).foldr min ⊤
  | [] => by simp [finInf_empty]
  | a :: l => by
    have ih := finInf_eq_foldr_min f l
    rw [List.map_cons, List.foldr_cons, ← ih]
    refine le_antisymm ?_ ?_
    · refine le_min (finInf_le_of_mem ⟨a, List.mem_cons_self, rfl⟩) (finInf_anti ?_)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩
    · rw [le_finInf_iff]
      rintro _ ⟨x, hx, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (finInf_le_of_mem ⟨x, hx', rfl⟩)

private theorem finSup_eq_foldr_max {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {α : Type*} (f : α → V) :
    ∀ l : List α, finSup ((fun x ↦ f x) '' {x | x ∈ l}) = (l.map f).foldr max ⊥
  | [] => by simp [finSup_empty]
  | a :: l => by
    have ih := finSup_eq_foldr_max f l
    rw [List.map_cons, List.foldr_cons, ← ih]
    refine le_antisymm ?_ ?_
    · rw [finSup_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact (le_finSup_of_mem (⟨x, hx', rfl⟩ : f x ∈ (fun y ↦ f y) '' {y | y ∈ l})).trans
          (le_max_right _ _)
    · refine max_le (le_finSup_of_mem ⟨a, List.mem_cons_self, rfl⟩) (finSup_mono ?_)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩

/-- Stack-machine step evaluating prefix formula tokens over all worlds `0 .. w.m` of `w`. -/
def evalTokenStep {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (t : FormulaToken S P) :
    Option (List (List V)) → Option (List (List V))
  | none => none
  | some stk => match t with
    | .var p => some (((List.range (w.m + 1)).map fun u ↦ lookupVal ⊥ w.valTable u p) :: stk)
    | .box => match stk with
      | col :: rest =>
        let next := (List.range (w.m + 1)).map fun u ↦
          ((List.range (w.m + 1)).filter fun v ↦ decide ((u, v) ∈ w.edges)).foldr
            (fun v acc ↦ min (col.getD v ⊤) acc) ⊤
        some (next :: rest)
      | [] => none
    | .dia => match stk with
      | col :: rest =>
        let next := (List.range (w.m + 1)).map fun u ↦
          ((List.range (w.m + 1)).filter fun v ↦ decide ((u, v) ∈ w.edges)).foldr
            (fun v acc ↦ max (col.getD v ⊥) acc) ⊥
        some (next :: rest)
      | [] => none
    | .conn c =>
      if S.arity c ≤ stk.length then
        let args := stk.take (S.arity c)
        let next := (List.range (w.m + 1)).map fun u ↦
          (evalTableList S c (args.map fun col ↦ col.getD u ⊥)).getD ⊥
        some (next :: stk.drop (S.arity c))
      else none

/-- World-indexed truth-value list of `φ` across all worlds `0 .. w.m` of `w`. -/
def evalFormulaList {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (φ : Formula S P) : List V :=
  match φ.toTokens.foldr (evalTokenStep S w) (some []) with
  | some [col] => col
  | _ => []

private noncomputable def witnessEval {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (φ : Formula S P) (u : Fin (w.m + 1)) : V :=
  (w.toKripkeModel S).eval φ u

private noncomputable def evalCol {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (φ : Formula S P) : List V :=
  (List.range (w.m + 1)).map fun u ↦
    if hu : u < w.m + 1 then witnessEval S w φ ⟨u, hu⟩ else ⊥

private theorem getD_evalCol {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (φ : Formula S P) (d : V) (u : Fin (w.m + 1)) :
    (evalCol S w φ).getD u.1 d = witnessEval S w φ u := by
  dsimp only [evalCol]
  have hlen : u.1 < ((List.range (w.m + 1)).map fun u ↦
      if hu : u < w.m + 1 then witnessEval S w φ ⟨u, hu⟩ else ⊥).length := by
    simpa using u.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    List.getElem_map, List.getElem_range, dite_eq_left u.2, Option.getD_some]

private theorem foldr_evalTokenStep_toTokens {V : Type uV} [LinearOrder V] [Fintype V]
    [BoundedOrder V] (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) :
    ∀ (φ : Formula S P) (stk : List (List V)),
      φ.toTokens.foldr (evalTokenStep S w) (some stk) = some (evalCol S w φ :: stk)
  | .var p, stk => by
    simp only [Formula.toTokens_var, List.foldr_cons, List.foldr_nil, evalTokenStep,
      Option.some.injEq, List.cons.injEq, and_true]
    dsimp only [evalCol]
    apply List.ext_getElem
    · simp
    · intro u hu₁ _
      have hu' : u < w.m + 1 := by simpa using hu₁
      rw [List.getElem_map, List.getElem_map, List.getElem_range, dite_eq_left hu']
      rfl
  | .box φ, stk => by
    rw [Formula.toTokens_box, List.foldr_cons, foldr_evalTokenStep_toTokens S w φ stk]
    dsimp only [evalTokenStep]
    congr 2
    dsimp only [evalCol]
    apply List.ext_getElem
    · simp
    · intro u hu₁ _
      have hu' : u < w.m + 1 := by simpa using hu₁
      rw [List.getElem_map, List.getElem_map, List.getElem_range, dite_eq_left hu']
      let M := w.toKripkeModel S
      let toW : Fin (w.m + 1) → M.World := fun v ↦ v
      let u' : M.World := toW ⟨u, hu'⟩
      change _ = M.eval (.box φ) u'
      rw [KripkeModel.eval_box]
      let rawSucc := (List.range (w.m + 1)).filter fun v ↦ decide ((u, v) ∈ w.edges)
      let succList : List (Fin (w.m + 1)) :=
        rawSucc.attach.map fun v ↦ ⟨v.1, by have := List.mem_filter.mp v.2; simpa using this.1⟩
      have hsucc : M.succ u' = toW '' {v | v ∈ succList} := by
        ext v
        have hmem : v ∈ M.succ u' ↔ (u, (v : Fin (w.m + 1)).1) ∈ w.edges := by
          rw [KripkeModel.mem_succ_iff]; rfl
        rw [hmem]
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro huv
          refine ⟨⟨(v : Fin (w.m + 1)).1, (v : Fin (w.m + 1)).2⟩, ?_, Fin.ext rfl⟩
          dsimp only [succList, rawSucc]
          rw [List.mem_map]
          exact ⟨⟨(v : Fin (w.m + 1)).1, List.mem_filter.mpr
            ⟨List.mem_range.mpr (v : Fin (w.m + 1)).2, decide_eq_true huv⟩⟩,
            List.mem_attach _ _, Fin.ext rfl⟩
        · rintro ⟨x, hx, rfl⟩
          dsimp only [succList, rawSucc] at hx
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨a, ha⟩, _, hxa⟩
          have : x.1 = a := congrArg Fin.val hxa.symm
          change (u, x.1) ∈ w.edges
          rw [this]
          exact decide_eq_true_eq.mp (List.mem_filter.mp ha).2
      rw [hsucc, Set.image_image]
      change List.foldr _ ⊤ rawSucc =
        finInf ((fun v : Fin (w.m + 1) ↦ M.eval φ (toW v)) '' {v | v ∈ succList})
      rw [finInf_eq_foldr_min, ← List.foldr_map]
      congr 1
      apply List.ext_getElem
      · rw [List.length_map, List.length_map]
        dsimp only [succList]
        rw [List.length_map, List.length_attach]
      · intro i hi₁ _
        have hir : i < rawSucc.length := by
          simpa [succList] using hi₁
        have hv : rawSucc[i] < w.m + 1 := by
          have := List.mem_filter.mp (List.getElem_mem hir)
          simpa using this.1
        rw [List.getElem_map, List.getElem_map]
        dsimp only [succList]
        rw [List.getElem_map, List.getElem_attach]
        have hget := getD_evalCol S w φ ⊤ ⟨rawSucc[i], hv⟩
        dsimp only [evalCol] at hget
        exact hget
  | .dia φ, stk => by
    rw [Formula.toTokens_dia, List.foldr_cons, foldr_evalTokenStep_toTokens S w φ stk]
    dsimp only [evalTokenStep]
    congr 2
    dsimp only [evalCol]
    apply List.ext_getElem
    · simp
    · intro u hu₁ _
      have hu' : u < w.m + 1 := by simpa using hu₁
      rw [List.getElem_map, List.getElem_map, List.getElem_range, dite_eq_left hu']
      let M := w.toKripkeModel S
      let toW : Fin (w.m + 1) → M.World := fun v ↦ v
      let u' : M.World := toW ⟨u, hu'⟩
      change _ = M.eval (.dia φ) u'
      rw [KripkeModel.eval_dia]
      let rawSucc := (List.range (w.m + 1)).filter fun v ↦ decide ((u, v) ∈ w.edges)
      let succList : List (Fin (w.m + 1)) :=
        rawSucc.attach.map fun v ↦ ⟨v.1, by have := List.mem_filter.mp v.2; simpa using this.1⟩
      have hsucc : M.succ u' = toW '' {v | v ∈ succList} := by
        ext v
        have hmem : v ∈ M.succ u' ↔ (u, (v : Fin (w.m + 1)).1) ∈ w.edges := by
          rw [KripkeModel.mem_succ_iff]; rfl
        rw [hmem]
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro huv
          refine ⟨⟨(v : Fin (w.m + 1)).1, (v : Fin (w.m + 1)).2⟩, ?_, Fin.ext rfl⟩
          dsimp only [succList, rawSucc]
          rw [List.mem_map]
          exact ⟨⟨(v : Fin (w.m + 1)).1, List.mem_filter.mpr
            ⟨List.mem_range.mpr (v : Fin (w.m + 1)).2, decide_eq_true huv⟩⟩,
            List.mem_attach _ _, Fin.ext rfl⟩
        · rintro ⟨x, hx, rfl⟩
          dsimp only [succList, rawSucc] at hx
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨a, ha⟩, _, hxa⟩
          have : x.1 = a := congrArg Fin.val hxa.symm
          change (u, x.1) ∈ w.edges
          rw [this]
          exact decide_eq_true_eq.mp (List.mem_filter.mp ha).2
      rw [hsucc, Set.image_image]
      change List.foldr _ ⊥ rawSucc =
        finSup ((fun v : Fin (w.m + 1) ↦ M.eval φ (toW v)) '' {v | v ∈ succList})
      rw [finSup_eq_foldr_max, ← List.foldr_map]
      congr 1
      apply List.ext_getElem
      · rw [List.length_map, List.length_map]
        dsimp only [succList]
        rw [List.length_map, List.length_attach]
      · intro i hi₁ _
        have hir : i < rawSucc.length := by
          simpa [succList] using hi₁
        have hv : rawSucc[i] < w.m + 1 := by
          have := List.mem_filter.mp (List.getElem_mem hir)
          simpa using this.1
        rw [List.getElem_map, List.getElem_map]
        dsimp only [succList]
        rw [List.getElem_map, List.getElem_attach]
        have hget := getD_evalCol S w φ ⊥ ⟨rawSucc[i], hv⟩
        dsimp only [evalCol] at hget
        exact hget
  | .conn c args, stk => by
    have hflat : ∀ (n : ℕ) (f : Fin n → Formula S P),
        (∀ i s, (f i).toTokens.foldr (evalTokenStep S w) (some s) = some (evalCol S w (f i) :: s)) →
        ∀ s, (List.ofFn fun i ↦ (f i).toTokens).flatten.foldr (evalTokenStep S w) (some s) =
          some ((List.ofFn fun i ↦ evalCol S w (f i)) ++ s) := by
      intro n
      induction n with
      | zero => intro _ _ s; simp
      | succ n ih =>
        intro f hf s
        rw [List.ofFn_succ, List.flatten_cons, List.foldr_append,
          ih (fun j ↦ f j.succ) (fun j s' ↦ hf j.succ s') s,
          hf 0 (List.ofFn (fun j ↦ evalCol S w (f j.succ)) ++ s)]
        simp [List.ofFn_succ]
    have hsub := hflat (S.arity c) args
      (fun i s ↦ foldr_evalTokenStep_toTokens S w (args i) s) stk
    rw [Formula.toTokens_conn, List.foldr_cons, hsub]
    dsimp only [evalTokenStep]
    have hlen : S.arity c ≤ ((List.ofFn fun i ↦ evalCol S w (args i)) ++ stk).length := by simp
    split_ifs
    have htake : ((List.ofFn fun i ↦ evalCol S w (args i)) ++ stk).take (S.arity c) =
        List.ofFn fun i ↦ evalCol S w (args i) := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : ((List.ofFn fun i ↦ evalCol S w (args i)) ++ stk).drop (S.arity c) = stk := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
    rw [htake, hdrop]
    congr 2
    dsimp only [evalCol]
    apply List.ext_getElem
    · simp
    · intro u hu₁ _
      have hu : u < w.m + 1 := by simpa using hu₁
      rw [List.getElem_map, List.getElem_map, List.getElem_range, dite_eq_left hu]
      let M := w.toKripkeModel S
      let toW : Fin (w.m + 1) → M.World := fun v ↦ v
      let u' : M.World := toW ⟨u, hu⟩
      have hvals : (List.ofFn fun i ↦ evalCol S w (args i)).map (fun col ↦ col.getD u ⊥) =
          List.ofFn fun i ↦ M.eval (args i) u' := by
        rw [List.map_ofFn]
        apply List.ext_getElem
        · simp
        · intro i hi₁ _
          have hi : i < S.arity c := by simpa using hi₁
          have hget := getD_evalCol S w (args ⟨i, hi⟩) ⊥ ⟨u, hu⟩
          simpa [M, toW, u', witnessEval] using hget
      change (evalTableList S c ((List.ofFn fun i ↦ evalCol S w (args i)).map
          (fun col ↦ col.getD u ⊥))).getD ⊥ = M.eval (.conn c args) u'
      rw [hvals, evalTableList_ofFn, Option.getD_some, KripkeModel.eval_conn]

/-- Extracting index `u` from `evalFormulaList S w φ` recovers `KripkeModel.eval` in
`w.toKripkeModel S`. -/
theorem evalFormulaList_getD {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (φ : Formula S P) (u : Fin (w.m + 1)) :
    (evalFormulaList S w φ).getD u.1 ⊥ = (w.toKripkeModel S).eval φ u := by
  simp only [evalFormulaList, foldr_evalTokenStep_toTokens]
  exact getD_evalCol S w φ ⊥ u

/-- Check whether `w.toKripkeModel` satisfies the frame class condition of `L : LogicKind`. -/
def checkInClass (L : LogicKind) (m : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let r := List.range (m + 1)
  let checkSerial := r.all fun u ↦ r.any fun v ↦ decide ((u, v) ∈ edges)
  let checkRefl := r.all fun u ↦ decide ((u, u) ∈ edges)
  let checkTrans := r.all fun u ↦ r.all fun v ↦ r.all fun w ↦
    !decide ((u, v) ∈ edges) || !decide ((v, w) ∈ edges) || decide ((u, w) ∈ edges)
  let checkSymm := r.all fun u ↦ r.all fun v ↦ !decide ((u, v) ∈ edges) || decide ((v, u) ∈ edges)
  let checkEuclid := r.all fun u ↦ r.all fun v ↦ r.all fun w ↦
    !decide ((u, v) ∈ edges) || !decide ((u, w) ∈ edges) || decide ((v, w) ∈ edges)
  match L with
  | .mvk => true
  | .mvd => checkSerial
  | .mvt => checkRefl
  | .mvk4 => checkTrans
  | .mvs4 => checkRefl && checkTrans
  | .mvb => checkSymm
  | .mvs5 => checkRefl && checkEuclid

theorem checkInClass_iff {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (L : LogicKind) (w : FinKripkeWitness V P) :
    checkInClass L w.m w.edges = true ↔ (w.toKripkeModel S).InClass L := by
  have htrans_iff :
      ((List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        (List.range (w.m + 1)).all fun z ↦
          !decide ((u, v) ∈ w.edges) || !decide ((v, z) ∈ w.edges) ||
            decide ((u, z) ∈ w.edges)) = true ↔
        (w.toKripkeModel S).IsTransitive := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, KripkeModel.isTransitive_iff,
      FinKripkeWitness.toKripkeModel, Fin.forall_iff, Set.mem_ofPred_eq]
    constructor
    · intro h u hu v hv z hz huv hvw; have := h u hu v hv z hz; tauto
    · intro h u hu v hv z hz
      by_cases huv : (u, v) ∈ w.edges
      · by_cases hvw : (v, z) ∈ w.edges
        · exact Or.inr (h u hu v hv z hz huv hvw)
        · exact Or.inl (Or.inr hvw)
      · exact Or.inl (Or.inl huv)
  have heuclid_iff :
      ((List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        (List.range (w.m + 1)).all fun z ↦
          !decide ((u, v) ∈ w.edges) || !decide ((u, z) ∈ w.edges) ||
            decide ((v, z) ∈ w.edges)) = true ↔
        (w.toKripkeModel S).IsEuclidean := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, KripkeModel.isEuclidean_iff,
      FinKripkeWitness.toKripkeModel, Fin.forall_iff, Set.mem_ofPred_eq]
    constructor
    · intro h u hu v hv z hz huv huw; have := h u hu v hv z hz; tauto
    · intro h u hu v hv z hz
      by_cases huv : (u, v) ∈ w.edges
      · by_cases huw : (u, z) ∈ w.edges
        · exact Or.inr (h u hu v hv z hz huv huw)
        · exact Or.inl (Or.inr huw)
      · exact Or.inl (Or.inl huv)
  have hrefl_iff :
      ((List.range (w.m + 1)).all fun u ↦ decide ((u, u) ∈ w.edges)) = true ↔
        (w.toKripkeModel S).IsReflexive := by
    simp [KripkeModel.isReflexive_iff, FinKripkeWitness.toKripkeModel, Fin.forall_iff]
  cases L
  · simp [checkInClass, KripkeModel.inClass_mvk]
  · simp [checkInClass, KripkeModel.inClass_mvd_iff, KripkeModel.isSerial_iff,
      FinKripkeWitness.toKripkeModel, Fin.exists_iff, Fin.forall_iff]
  · exact hrefl_iff
  · exact htrans_iff
  · simp only [checkInClass, Bool.and_eq_true, KripkeModel.inClass_mvs4_iff,
      KripkeModel.isPreordered_iff]
    exact and_congr hrefl_iff htrans_iff
  · simp only [checkInClass, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, KripkeModel.inClass_mvb_iff,
      KripkeModel.isSymmetric_iff, FinKripkeWitness.toKripkeModel, Fin.forall_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro h u hu v hv huv; exact (h u hu v hv).resolve_left (not_not.mpr huv)
    · intro h u hu v hv
      by_cases huv : (u, v) ∈ w.edges
      · exact Or.inr (h u hu v hv huv)
      · exact Or.inl huv
  · simp only [checkInClass, Bool.and_eq_true, KripkeModel.inClass_mvs5_iff,
      KripkeModel.isEquivalence_iff]
    exact and_congr hrefl_iff heuclid_iff

/-- Boolean check whether `w.toKripkeModel` models the list-backed modal sequent `s`. -/
def checkModelsSequent {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (s : ListSequent S P) : Bool :=
  (List.range (w.m + 1)).all fun u ↦
    !(s.antecedent.all fun lf ↦ decide ((evalFormulaList S w lf.1).getD u ⊥ = lf.2)) ||
     s.succedent.any fun lf ↦ decide ((evalFormulaList S w lf.1).getD u ⊥ = lf.2)

theorem checkModelsSequent_iff {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (w : FinKripkeWitness V P) (s : ListSequent S P) :
    checkModelsSequent S w s = true ↔ (w.toKripkeModel S).ModelsSequent s.toSequent := by
  simp only [checkModelsSequent, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_false, List.any_eq_true, decide_eq_true_eq,
    KripkeModel.modelsSequent_iff, KripkeModel.satisfiesSequent_iff,
    ListSequent.antecedent_toSequent, ListSequent.succedent_toSequent, Set.mem_ofPred_eq,
    KripkeModel.satisfiesLabelled_iff]
  constructor
  · rintro h ⟨u, hu⟩ hante
    let u' : (w.toKripkeModel S).World := ⟨u, hu⟩
    rcases h u hu with ⟨lf, hmem, hne⟩ | ⟨lf, hmem, heq⟩
    · have hev : (evalFormulaList S w lf.1).getD u ⊥ = (w.toKripkeModel S).eval lf.1 u' :=
        evalFormulaList_getD S w lf.1 ⟨u, hu⟩
      exact absurd (hev.trans (hante lf hmem)) hne
    · have hev : (evalFormulaList S w lf.1).getD u ⊥ = (w.toKripkeModel S).eval lf.1 u' :=
        evalFormulaList_getD S w lf.1 ⟨u, hu⟩
      exact ⟨lf, hmem, hev.symm.trans heq⟩
  · intro h u hu
    let u' : (w.toKripkeModel S).World := ⟨u, hu⟩
    by_cases hante : ∀ lf ∈ s.antecedent, (evalFormulaList S w lf.1).getD u ⊥ = lf.2
    · right
      obtain ⟨lf, hmem, heq⟩ := h u' fun lf hlf ↦
        (evalFormulaList_getD S w lf.1 ⟨u, hu⟩).symm.trans (hante lf hlf)
      exact ⟨lf, hmem, (evalFormulaList_getD S w lf.1 ⟨u, hu⟩).trans heq⟩
    · left
      push Not at hante
      rcases hante with ⟨lf, hmem, hne⟩
      exact ⟨lf, hmem, hne⟩

/-- Boolean predicate testing whether `w` witnesses a countermodel in `InClass L` to
`toTheoryList Th ⊢_L s`. -/
def checkCountermodel {V : Type uV} [LinearOrder V] [BoundedOrder V]
    (S : PropSignature.{uC, uV} V) {P : Type uP} [DecidableEq P]
    (L : LogicKind) (Th : List (ListSequent S P)) (s : ListSequent S P)
    (w : FinKripkeWitness V P) : Bool :=
  checkInClass L w.m w.edges &&
    Th.all (checkModelsSequent S w) &&
    !(checkModelsSequent S w s)

theorem checkCountermodel_iff_not_logicDerivable
    {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP} [DecidableEq P]
    {L : LogicKind} {Th : List (ListSequent S P)} {s : ListSequent S P} :
    ¬ LogicDerivable L (toTheoryList Th) s.toSequent ↔
      ∃ w : FinKripkeWitness V P, checkCountermodel S L Th s w = true := by
  classical
  constructor
  · intro hnd
    obtain ⟨m, rel, val, hL, hTh, hns⟩ :=
      exists_fin_countermodel_of_not_logicDerivable (toTheoryList_finite Th) hnd
    let vars : List P := Th.flatMap ListSequent.varsList ++ s.varsList
    let tbl : List ((ℕ × P) × V) :=
      (List.range (m + 1)).flatMap fun u ↦
        vars.map fun p ↦ ((u, p), if hu : u < m + 1 then val ⟨u, hu⟩ p else ⊥)
    let edges : List (ℕ × ℕ) :=
      (List.range (m + 1)).flatMap fun u ↦
        (List.range (m + 1)).filterMap fun v ↦
          if hu : u < m + 1 then
            if hv : v < m + 1 then
              if (⟨u, hu⟩, ⟨v, hv⟩) ∈ rel then some (u, v) else none
            else none
          else none
    let w : FinKripkeWitness V P := ⟨m, edges, tbl⟩
    have hedge : ∀ u v : Fin (m + 1), (u.1, v.1) ∈ edges ↔ (u, v) ∈ rel := by
      intro u v
      simp only [edges, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      constructor
      · rintro ⟨u', hu', v', hv', hsome⟩
        rw [dite_eq_left hu', dite_eq_left hv'] at hsome
        by_cases hrel' : (⟨u', hu'⟩, ⟨v', hv'⟩) ∈ rel
        · rw [ite_eq_left hrel'] at hsome
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          exact hrel'
        · rw [ite_eq_right hrel'] at hsome
          cases hsome
      · intro huv
        refine ⟨u.1, u.2, v.1, v.2, ?_⟩
        rw [dite_eq_left u.2, dite_eq_left v.2, ite_eq_left huv]
    have hlookup : ∀ p ∈ vars, ∀ u : Fin (m + 1), lookupVal ⊥ tbl u.1 p = val u p := by
      intro p hp u
      dsimp only [lookupVal]
      have hex : ∃ entry ∈ tbl, decide (entry.1 = (u.1, p)) = true := by
        refine ⟨((u.1, p), val u p), ?_, by simp⟩
        simp only [tbl, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
        exact ⟨u.1, u.2, p, hp, ⟨rfl, rfl⟩, by simp [u.2]⟩
      cases hfind : tbl.find? (fun entry ↦ decide (entry.1 = (u.1, p))) with
      | none =>
        rcases hex with ⟨e, he, hdec⟩
        exact absurd (List.find?_eq_none.mp hfind e he) (by simp [hdec])
      | some entry =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hdec := List.find?_some hfind
        simp only [decide_eq_true_eq] at hdec
        simp only [tbl, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
        rcases hmem with ⟨u', _, p', _, hpair⟩
        have h1 : entry.1 = (u', p') := by rw [← hpair]
        have h2 : entry.2 = if hu' : u' < m + 1 then val ⟨u', hu'⟩ p' else ⊥ := by rw [← hpair]
        rw [hdec] at h1
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simpa [u.2] using h2
    let M₀ : KripkeModel.{0} S P := ⟨Fin (m + 1), ⟨0⟩, rel, val⟩
    have hrel : (w.toKripkeModel S).rel = rel := by ext ⟨u, v⟩; exact hedge u v
    have heq_model : ∀ (q : ListSequent S P) (hq : ∀ p ∈ q.varsList, p ∈ vars),
        (w.toKripkeModel S).ModelsSequent q.toSequent ↔ M₀.ModelsSequent q.toSequent := by
      intro q hq
      have heval_seq : ∀ lf ∈ q.antecedent ++ q.succedent, ∀ u : Fin (m + 1),
          (w.toKripkeModel S).eval lf.1 u = M₀.eval lf.1 u := by
        intro lf hlf u
        have hagree : ∀ p ∈ lf.1.varsList, ∀ x : Fin (m + 1),
            lookupVal ⊥ tbl x.1 p = val x p := by
          intro p hp x
          refine hlookup p (hq p ?_) x
          simp only [ListSequent.varsList, List.mem_append, List.mem_flatMap]
          rcases List.mem_append.mp hlf with h | h
          · exact Or.inl ⟨lf, h, hp⟩
          · exact Or.inr ⟨lf, h, hp⟩
        have hcongr : (w.toKripkeModel S).eval lf.1 u =
            ({ World := Fin (m + 1), world_nonempty := ⟨0⟩, rel := rel,
               val := fun x p ↦ lookupVal ⊥ tbl x.1 p } : KripkeModel S P).eval lf.1 u := by
          dsimp only [FinKripkeWitness.toKripkeModel]
          rw [show ({p : Fin (m + 1) × Fin (m + 1) | (p.1.1, p.2.1) ∈ w.edges} :
              SetRel (Fin (m + 1)) (Fin (m + 1))) = rel from hrel]
        rw [hcongr]
        exact kripkeModel_eval_eq_of_eq_on_varsList (⟨0⟩ : Nonempty (Fin (m + 1))) rel
          (fun x p ↦ lookupVal ⊥ tbl x.1 p) val lf.1 hagree u
      simp only [KripkeModel.modelsSequent_iff, KripkeModel.satisfiesSequent_iff,
        ListSequent.antecedent_toSequent, ListSequent.succedent_toSequent, Set.mem_ofPred_eq,
        KripkeModel.satisfiesLabelled_iff]
      refine forall_congr' fun u ↦ imp_congr ?_ ?_
      · refine forall₂_congr fun lf hlf ↦ ?_
        rw [heval_seq lf (List.mem_append_left _ hlf) u]
      · refine exists_congr fun lf ↦ and_congr_right fun hlf ↦ ?_
        rw [heval_seq lf (List.mem_append_right _ hlf) u]
    have hInClass : (w.toKripkeModel S).InClass L := by
      have hL' : M₀.InClass L := hL
      cases L
      · exact KripkeModel.inClass_mvk _
      · rw [KripkeModel.inClass_mvd_iff, KripkeModel.isSerial_iff, hrel]
        exact (KripkeModel.inClass_mvd_iff M₀).mp hL'
      · rw [KripkeModel.inClass_mvt_iff, KripkeModel.isReflexive_iff, hrel]
        exact (KripkeModel.isReflexive_iff.mp ((KripkeModel.inClass_mvt_iff M₀).mp hL'))
      · rw [KripkeModel.inClass_mvk4_iff, KripkeModel.isTransitive_iff, hrel]
        exact (KripkeModel.isTransitive_iff.mp ((KripkeModel.inClass_mvk4_iff M₀).mp hL'))
      · rw [KripkeModel.inClass_mvs4_iff, KripkeModel.isPreordered_iff,
          KripkeModel.isReflexive_iff, KripkeModel.isTransitive_iff, hrel]
        have hP := (KripkeModel.isPreordered_iff.mp ((KripkeModel.inClass_mvs4_iff M₀).mp hL'))
        exact ⟨KripkeModel.isReflexive_iff.mp hP.1, KripkeModel.isTransitive_iff.mp hP.2⟩
      · rw [KripkeModel.inClass_mvb_iff, KripkeModel.isSymmetric_iff, hrel]
        exact KripkeModel.isSymmetric_iff.mp ((KripkeModel.inClass_mvb_iff M₀).mp hL')
      · rw [KripkeModel.inClass_mvs5_iff, KripkeModel.isEquivalence_iff,
          KripkeModel.isReflexive_iff, KripkeModel.isEuclidean_iff, hrel]
        have hE := (KripkeModel.isEquivalence_iff.mp ((KripkeModel.inClass_mvs5_iff M₀).mp hL'))
        exact ⟨KripkeModel.isReflexive_iff.mp hE.1, KripkeModel.isEuclidean_iff.mp hE.2⟩
    have hTh' : ∀ q ∈ Th, (w.toKripkeModel S).ModelsSequent q.toSequent := by
      intro q hq
      rw [heq_model q (fun p hp ↦ List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hp⟩))]
      exact hTh q.toSequent ⟨q, hq, rfl⟩
    have hns' : ¬ (w.toKripkeModel S).ModelsSequent s.toSequent := by
      rw [heq_model s (fun p hp ↦ List.mem_append_right _ hp)]
      exact hns
    refine ⟨w, ?_⟩
    simp only [checkCountermodel, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨⟨(checkInClass_iff S L w).mpr hInClass,
        fun q hq ↦ (checkModelsSequent_iff S w q).mpr (hTh' q hq)⟩,
      Bool.eq_false_iff.mpr (mt (checkModelsSequent_iff S w s).mp hns')⟩
  · rintro ⟨w, hw⟩ hd
    simp only [checkCountermodel, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hw
    have hInClass := (checkInClass_iff S L w).mp hw.1.1
    have hTh : (w.toKripkeModel S).ModelsTheory (toTheoryList Th) := by
      rintro _ ⟨q, hq, rfl⟩
      exact (checkModelsSequent_iff S w q).mp (hw.1.2 q hq)
    have hmod := LogicDerivable.sound (w.toKripkeModel S) hInClass hTh hd
    exact absurd ((checkModelsSequent_iff S w s).mpr hmod) (by simp [hw.2])

private lemma primrec_finKripkeWitness_m {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec (FinKripkeWitness.m : FinKripkeWitness V P → ℕ) :=
  Primrec.fst.comp (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl) :
    Primrec (finKripkeWitnessEquiv V P))

private lemma primrec_finKripkeWitness_edges {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec (FinKripkeWitness.edges : FinKripkeWitness V P → List (ℕ × ℕ)) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl) :
    Primrec (finKripkeWitnessEquiv V P)))

private lemma primrec_finKripkeWitness_valTable {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec (FinKripkeWitness.valTable : FinKripkeWitness V P → List ((ℕ × P) × V)) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl) :
    Primrec (finKripkeWitnessEquiv V P)))

private lemma primrec_lookupVal {V P : Type} [Primcodable V] [Primcodable P] [DecidableEq P] :
    Primrec fun q : (V × List ((ℕ × P) × V)) × (ℕ × P) ↦ lookupVal q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hp : Primrec₂ fun (q : (V × List ((ℕ × P) × V)) × (ℕ × P)) (entry : (ℕ × P) × V) ↦
      decide (entry.1 = q.2) :=
    Primrec₂.mk <| (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst)).of_eq fun x ↦ by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  have hfind : Primrec fun q : (V × List ((ℕ × P) × V)) × (ℕ × P) ↦
      q.1.2.find? (fun entry ↦ decide (entry.1 = q.2)) :=
    primrec_list_find? (Primrec.snd.comp Primrec.fst) hp
  exact (Primrec.option_casesOn hfind (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd).to₂).of_eq fun ⟨⟨v₀, tbl⟩, ⟨u, p⟩⟩ ↦ by
    dsimp only [lookupVal]
    cases tbl.find? (fun entry ↦ decide (entry.1 = (u, p))) <;> rfl

private lemma primrec_evalTokenStep_su
    {V : Type} [Primcodable V] {P : Type} [Primcodable P] :
    Primrec fun p : (FinKripkeWitness V P × List V) × ℕ ↦
      (List.range (p.1.1.m + 1)).filter fun v ↦ decide ((p.2, v) ∈ p.1.1.edges) :=
  primrec_list_filter
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_finKripkeWitness_m.comp
      (Primrec.fst.comp Primrec.fst))))
    (primrec_list_mem_bool.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_finKripkeWitness_edges.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂

private lemma primrec_evalTokenStep_fold
    {V : Type} [Primcodable V] {P : Type} [Primcodable P]
    (v₀ : V) (op : V → V → V) (hop : Primrec₂ op) :
    Primrec fun p : (FinKripkeWitness V P × List V) × ℕ ↦
      ((List.range (p.1.1.m + 1)).filter fun v ↦ decide ((p.2, v) ∈ p.1.1.edges)).foldr
        (fun v acc' ↦ op (p.1.2.getD v v₀) acc') v₀ := by
  have hsu := primrec_evalTokenStep_su (V := V) (P := P)
  have hget : Primrec fun q : ((FinKripkeWitness V P × List V) × ℕ) × (ℕ × V) ↦
      q.1.1.2.getD q.2.1 v₀ :=
    (Primrec.list_getD v₀).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ fun (p : (FinKripkeWitness V P × List V) × ℕ) (va : ℕ × V) ↦
      op (p.1.2.getD va.1 v₀) va.2 :=
    Primrec₂.mk <| hop.comp hget (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hsu (Primrec.const v₀) hstep

private lemma primrec_evalTokenStep_boxDiaCol
    {V : Type} [Primcodable V] {S : PropSignature.{0, 0} V} [Primcodable S.Conn]
    {P : Type} [Primcodable P] (v₀ : V) (op : V → V → V) (hop : Primrec₂ op) :
    Primrec₂ fun (a : (FinKripkeWitness V P × FormulaToken S P) × List (List V))
        (cr : List V × List (List V)) ↦
      (List.range (a.1.1.m + 1)).map fun u ↦
        ((List.range (a.1.1.m + 1)).filter fun v ↦ decide ((u, v) ∈ a.1.1.edges)).foldr
          (fun v acc' ↦ op (cr.1.getD v v₀) acc') v₀ := by
  have hfold := primrec_evalTokenStep_fold (V := V) (P := P) v₀ op hop
  have hr : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) ×
      (List V × List (List V)) ↦ List.range (q.1.1.1.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (primrec_finKripkeWitness_m.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hp : Primrec fun
      r : (((FinKripkeWitness V P × FormulaToken S P) × List (List V)) ×
        (List V × List (List V))) × ℕ ↦
      ((r.1.1.1.1, r.1.2.1), r.2) :=
    Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact Primrec₂.mk <| Primrec.list_map hr (hfold.comp hp).to₂

private lemma primrec_evalTokenStep_boxDia
    {V : Type} [Primcodable V] {S : PropSignature.{0, 0} V} [Primcodable S.Conn]
    {P : Type} [Primcodable P] (v₀ : V) (op : V → V → V) (hop : Primrec₂ op) :
    Primrec fun a : (FinKripkeWitness V P × FormulaToken S P) × List (List V) ↦
      match a.2 with
      | col :: rest =>
        some ((List.range (a.1.1.m + 1)).map (fun u ↦
          ((List.range (a.1.1.m + 1)).filter fun v ↦ decide ((u, v) ∈ a.1.1.edges)).foldr
            (fun v acc' ↦ op (col.getD v v₀) acc') v₀) :: rest)
      | [] => none := by
  have hcol := primrec_evalTokenStep_boxDiaCol (V := V) (S := S) (P := P) v₀ op hop
  have hcons : Primrec₂ fun (a : (FinKripkeWitness V P × FormulaToken S P) × List (List V))
      (cr : List V × List (List V)) ↦
      some ((List.range (a.1.1.m + 1)).map (fun u ↦
        ((List.range (a.1.1.m + 1)).filter fun v ↦ decide ((u, v) ∈ a.1.1.edges)).foldr
          (fun v acc' ↦ op (cr.1.getD v v₀) acc') v₀) :: cr.2) :=
    Primrec₂.mk <| Primrec.option_some.comp (Primrec.list_cons.comp hcol
      (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_casesOn Primrec.snd (Primrec.const none) hcons).of_eq fun a ↦ ?_
  cases a.2 <;> rfl

private lemma primrec_evalTokenStep_var
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn]
    {P : Type} [Primcodable P] [DecidableEq P] :
    Primrec₂ fun (a : (FinKripkeWitness V P × FormulaToken S P) × List (List V)) (p : P) ↦
      some ((List.range (a.1.1.m + 1)).map (fun u ↦ lookupVal ⊥ a.1.1.valTable u p) :: a.2) := by
  have hr : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × P ↦
      List.range (q.1.1.1.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (primrec_finKripkeWitness_m.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have harg : Primrec fun
      r : (((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × P) × ℕ ↦
      (((⊥ : V), r.1.1.1.1.valTable), (r.2, r.1.2)) :=
    Primrec.pair
      (Primrec.pair (Primrec.const (⊥ : V)) (primrec_finKripkeWitness_valTable.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
  have hcol : Primrec₂ fun (a : (FinKripkeWitness V P × FormulaToken S P) × List (List V)) (p : P) ↦
      (List.range (a.1.1.m + 1)).map fun u ↦ lookupVal ⊥ a.1.1.valTable u p :=
    Primrec₂.mk <| Primrec.list_map hr (primrec_lookupVal.comp harg).to₂
  exact Primrec₂.mk <| Primrec.option_some.comp
    (Primrec.list_cons.comp hcol (Primrec.snd.comp Primrec.fst))

private lemma primrec_evalTokenStep_connCol
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] :
    Primrec₂ fun
      (q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × S.Conn) (u : ℕ) ↦
      (evalTableList S q.2 ((q.1.2.take (S.arity q.2)).map fun col ↦ col.getD u ⊥)).getD ⊥ := by
  have hArity := primrec_arity_of_finite S
  have htab := primrec₂_evalTableList_of_finite S
  have hargs : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) ×
      S.Conn ↦ q.1.2.take (S.arity q.2) :=
    Primrec.list_take.comp (hArity.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hrow : Primrec fun
      r : (((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × S.Conn) × ℕ ↦
      (r.1.1.2.take (S.arity r.1.2)).map fun col ↦ col.getD r.2 ⊥ :=
    Primrec.list_map (hargs.comp Primrec.fst)
      ((Primrec.list_getD (⊥ : V)).comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact Primrec₂.mk <| Primrec.option_getD.comp
    (htab.comp (Primrec.snd.comp Primrec.fst) hrow) (Primrec.const ⊥)

private lemma primrec_evalTokenStep_conn
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] :
    Primrec₂ fun (a : (FinKripkeWitness V P × FormulaToken S P) × List (List V)) (c : S.Conn) ↦
      if S.arity c ≤ a.2.length then
        some ((List.range (a.1.1.m + 1)).map (fun u ↦
          (evalTableList S c ((a.2.take (S.arity c)).map fun col ↦ col.getD u ⊥)).getD ⊥) ::
          a.2.drop (S.arity c))
      else none := by
  have hArity := primrec_arity_of_finite S
  have hc : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × S.Conn ↦
      q.2 := Primrec.snd
  have hstk : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × S.Conn ↦
      q.1.2 := Primrec.snd.comp Primrec.fst
  have hr : Primrec fun q : ((FinKripkeWitness V P × FormulaToken S P) × List (List V)) × S.Conn ↦
      List.range (q.1.1.1.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (primrec_finKripkeWitness_m.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  exact Primrec₂.mk <| Primrec.ite
    (Primrec.nat_le.comp (hArity.comp hc) (Primrec.list_length.comp hstk))
    (Primrec.option_some.comp (Primrec.list_cons.comp
      (Primrec.list_map hr (primrec_evalTokenStep_connCol (V := V) (S := S) (P := P)))
      (Primrec.list_drop.comp (hArity.comp hc) hstk)))
    (Primrec.const none)

private lemma primrec_evalTokenStep_some
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] [DecidableEq P] :
    Primrec fun a : (FinKripkeWitness V P × FormulaToken S P) × List (List V) ↦
      evalTokenStep S a.1.1 a.1.2 (some a.2) := by
  have hmin : Primrec₂ (min : V → V → V) := Primrec₂.mk (Primrec.dom_finite _)
  have hmax : Primrec₂ (max : V → V → V) := Primrec₂.mk (Primrec.dom_finite _)
  have hvar := primrec_evalTokenStep_var (V := V) (S := S) (P := P)
  have hconn := primrec_evalTokenStep_conn (V := V) (S := S) (P := P)
  have hbox := primrec_evalTokenStep_boxDia (V := V) (S := S) (P := P) (⊤ : V) min hmin
  have hdia := primrec_evalTokenStep_boxDia (V := V) (S := S) (P := P) (⊥ : V) max hmax
  refine (primrec_formulaToken_casesOn (Primrec.snd.comp Primrec.fst)
    hvar hconn hbox hdia).of_eq fun ⟨⟨w, t⟩, stk⟩ ↦ ?_
  cases t with
  | var _ => rfl
  | conn _ => rfl
  | box => cases stk <;> rfl
  | dia => cases stk <;> rfl

private lemma primrec_evalTokenStep
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] [DecidableEq P] :
    Primrec₂ fun (p : FinKripkeWitness V P × FormulaToken S P)
        (acc : Option (List (List V))) ↦
      evalTokenStep S p.1 p.2 acc := by
  have hsome := primrec_evalTokenStep_some (V := V) (S := S) (P := P)
  have hopt : Primrec₂ fun (q : (FinKripkeWitness V P × FormulaToken S P) × Option (List (List V)))
      (stk : List (List V)) ↦ evalTokenStep S q.1.1 q.1.2 (some stk) :=
    Primrec₂.mk <| hsome.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine Primrec₂.mk <| (Primrec.option_casesOn Primrec.snd (Primrec.const none) hopt).of_eq
    fun ⟨_, acc⟩ ↦ ?_
  cases acc <;> rfl

private lemma primrec_checkInClass_refl {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ decide ((u, u) ∈ w.edges) :=
  primrec_list_all (Primrec.list_range.comp (Primrec.succ.comp primrec_finKripkeWitness_m))
    (primrec_list_mem_bool.comp (Primrec.pair Primrec.snd Primrec.snd)
      (primrec_finKripkeWitness_edges.comp Primrec.fst)).to₂

private lemma primrec_checkInClass_serial {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).any fun v ↦
        decide ((u, v) ∈ w.edges) :=
  have hr : Primrec fun w : FinKripkeWitness V P ↦ List.range (w.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp primrec_finKripkeWitness_m)
  primrec_list_all hr (primrec_list_any (hr.comp Primrec.fst)
    (primrec_list_mem_bool.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_finKripkeWitness_edges.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂

private lemma primrec_checkInClass_symm {V P : Type} [Primcodable V] [Primcodable P] :
    Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        !decide ((u, v) ∈ w.edges) || decide ((v, u) ∈ w.edges) := by
  have hr : Primrec fun w : FinKripkeWitness V P ↦ List.range (w.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp primrec_finKripkeWitness_m)
  have hmem : Primrec fun q : (FinKripkeWitness V P × ℕ) × ℕ ↦
      decide ((q.1.2, q.2) ∈ q.1.1.edges) :=
    primrec_list_mem_bool.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_finKripkeWitness_edges.comp (Primrec.fst.comp Primrec.fst))
  have hmemRev : Primrec fun q : (FinKripkeWitness V P × ℕ) × ℕ ↦
      decide ((q.2, q.1.2) ∈ q.1.1.edges) :=
    primrec_list_mem_bool.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
      (primrec_finKripkeWitness_edges.comp (Primrec.fst.comp Primrec.fst))
  exact primrec_list_all hr (primrec_list_all (hr.comp Primrec.fst)
    (Primrec.or.comp (Primrec.not.comp hmem) hmemRev).to₂).to₂

private lemma primrec_checkInClass_triple {V P : Type} [Primcodable V] [Primcodable P]
    {g : ((FinKripkeWitness V P × ℕ) × ℕ) × ℕ → Bool} (hg : Primrec g) :
    Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        (List.range (w.m + 1)).all fun z ↦ g (((w, u), v), z) := by
  have hr : Primrec fun w : FinKripkeWitness V P ↦ List.range (w.m + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp primrec_finKripkeWitness_m)
  exact primrec_list_all hr (primrec_list_all (hr.comp Primrec.fst)
    (primrec_list_all (hr.comp (Primrec.fst.comp Primrec.fst)) hg.to₂).to₂).to₂

private lemma primrec_checkInClass {V P : Type} [Primcodable V] [Primcodable P] (L : LogicKind) :
    Primrec fun w : FinKripkeWitness V P ↦ checkInClass L w.m w.edges := by
  let Q := ((FinKripkeWitness V P × ℕ) × ℕ) × ℕ
  have hmem : ∀ {f g : Q → ℕ}, Primrec f → Primrec g →
      Primrec fun q : Q ↦ decide ((f q, g q) ∈ q.1.1.1.edges) :=
    fun hf hg ↦ primrec_list_mem_bool.comp (Primrec.pair hf hg)
      (primrec_finKripkeWitness_edges.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst : Primrec fun q : Q ↦ q.1))))
  have hu : Primrec fun q : Q ↦ q.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec fun q : Q ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  have hz : Primrec fun q : Q ↦ q.2 := Primrec.snd
  have htrans : Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        (List.range (w.m + 1)).all fun z ↦
          !decide ((u, v) ∈ w.edges) || !decide ((v, z) ∈ w.edges) ||
            decide ((u, z) ∈ w.edges) :=
    primrec_checkInClass_triple (Primrec.or.comp (Primrec.or.comp
      (Primrec.not.comp (hmem hu hv)) (Primrec.not.comp (hmem hv hz))) (hmem hu hz))
  have heuclid : Primrec fun w : FinKripkeWitness V P ↦
      (List.range (w.m + 1)).all fun u ↦ (List.range (w.m + 1)).all fun v ↦
        (List.range (w.m + 1)).all fun z ↦
          !decide ((u, v) ∈ w.edges) || !decide ((u, z) ∈ w.edges) ||
            decide ((v, z) ∈ w.edges) :=
    primrec_checkInClass_triple (Primrec.or.comp (Primrec.or.comp
      (Primrec.not.comp (hmem hu hv)) (Primrec.not.comp (hmem hu hz))) (hmem hv hz))
  cases L
  · exact Primrec.const true
  · exact primrec_checkInClass_serial
  · exact primrec_checkInClass_refl
  · exact htrans
  · exact Primrec.and.comp primrec_checkInClass_refl htrans
  · exact primrec_checkInClass_symm
  · exact Primrec.and.comp primrec_checkInClass_refl heuclid

private lemma primrec₂_evalFormulaList
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] [DecidableEq P] (hArity : Primrec S.arity) :
    let _ := primcodableFormula (P := P) hArity
    Primrec₂ (evalFormulaList (P := P) S) := by
  let _ := primcodableFormula (P := P) hArity
  have htok := primrec_toTokens (S := S) (P := P) hArity
  have hstep := primrec_evalTokenStep (V := V) (S := S) (P := P)
  have hfold : Primrec₂ fun (w : FinKripkeWitness V P) (φ : Formula S P) ↦
      φ.toTokens.foldr (evalTokenStep S w) (some []) :=
    Primrec₂.mk <| Primrec.list_foldr (htok.comp Primrec.snd) (Primrec.const (some []))
      (hstep.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine Primrec₂.mk <| (Primrec.option_casesOn hfold (Primrec.const [])
    (Primrec.list_casesOn Primrec.snd (Primrec.const [])
      (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd) (Primrec.const []).to₂).to₂).to₂).of_eq
    fun ⟨w, φ⟩ ↦ by
      dsimp only [evalFormulaList]
      rcases φ.toTokens.foldr (evalTokenStep S w) (some []) with _ | ⟨_ | ⟨a, _ | ⟨b, _⟩⟩⟩ <;> rfl

private lemma primrec_checkModelsSequent_lf
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V}
    {P : Type} [Primcodable P] [DecidableEq P] [Primcodable (Formula S P)]
    (hev : Primrec₂ (evalFormulaList (P := P) S)) :
    Primrec₂ fun (p : FinKripkeWitness V P × ℕ) (lf : LabelledFormula S P) ↦
      decide ((evalFormulaList S p.1 lf.1).getD p.2 ⊥ = lf.2) := by
  have hget : Primrec fun q : (FinKripkeWitness V P × ℕ) × LabelledFormula S P ↦
      (evalFormulaList S q.1.1 q.2.1).getD q.1.2 ⊥ :=
    (Primrec.list_getD (⊥ : V)).comp
      (hev.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hbeq : Primrec fun q : (FinKripkeWitness V P × ℕ) × LabelledFormula S P ↦
      ((evalFormulaList S q.1.1 q.2.1).getD q.1.2 ⊥ == q.2.2) :=
    Primrec.beq.comp hget (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| hbeq.of_eq fun q ↦ by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

private lemma primrec_checkModelsSequent_ante
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V}
    {P : Type} [Primcodable P] [DecidableEq P] [Primcodable (Formula S P)]
    (hant : Primrec (ListSequent.antecedent (S := S) (P := P)))
    (hev : Primrec₂ (evalFormulaList (P := P) S)) :
    Primrec fun q : (FinKripkeWitness V P × ListSequent S P) × ℕ ↦
      q.1.2.antecedent.all fun lf ↦ decide ((evalFormulaList S q.1.1 lf.1).getD q.2 ⊥ = lf.2) := by
  have hlf := primrec_checkModelsSequent_lf (V := V) (S := S) (P := P) hev
  have hf : Primrec fun q : ((FinKripkeWitness V P × ListSequent S P) × ℕ) ×
      LabelledFormula S P ↦ (q.1.1.1, q.1.2) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  have hpred : Primrec₂ fun (q : (FinKripkeWitness V P × ListSequent S P) × ℕ)
      (lf : LabelledFormula S P) ↦
      decide ((evalFormulaList S q.1.1 lf.1).getD q.2 ⊥ = lf.2) :=
    Primrec₂.mk <| (hlf.comp hf Primrec.snd).of_eq fun _ ↦ rfl
  have hl : Primrec fun q : (FinKripkeWitness V P × ListSequent S P) × ℕ ↦ q.1.2.antecedent :=
    hant.comp (Primrec.snd.comp Primrec.fst)
  exact primrec_list_all hl hpred

private lemma primrec_checkModelsSequent_succ
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V}
    {P : Type} [Primcodable P] [DecidableEq P] [Primcodable (Formula S P)]
    (hsuc : Primrec (ListSequent.succedent (S := S) (P := P)))
    (hev : Primrec₂ (evalFormulaList (P := P) S)) :
    Primrec fun q : (FinKripkeWitness V P × ListSequent S P) × ℕ ↦
      q.1.2.succedent.any fun lf ↦ decide ((evalFormulaList S q.1.1 lf.1).getD q.2 ⊥ = lf.2) := by
  have hlf := primrec_checkModelsSequent_lf (V := V) (S := S) (P := P) hev
  have hf : Primrec fun q : ((FinKripkeWitness V P × ListSequent S P) × ℕ) ×
      LabelledFormula S P ↦ (q.1.1.1, q.1.2) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  have hpred : Primrec₂ fun (q : (FinKripkeWitness V P × ListSequent S P) × ℕ)
      (lf : LabelledFormula S P) ↦
      decide ((evalFormulaList S q.1.1 lf.1).getD q.2 ⊥ = lf.2) :=
    Primrec₂.mk <| (hlf.comp hf Primrec.snd).of_eq fun _ ↦ rfl
  have hl : Primrec fun q : (FinKripkeWitness V P × ListSequent S P) × ℕ ↦ q.1.2.succedent :=
    hsuc.comp (Primrec.snd.comp Primrec.fst)
  exact primrec_list_any hl hpred

private lemma primrec₂_checkModelsSequent
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V}
    {P : Type} [Primcodable P] [DecidableEq P] [Primcodable (Formula S P)]
    (hant : Primrec (ListSequent.antecedent (S := S) (P := P)))
    (hsuc : Primrec (ListSequent.succedent (S := S) (P := P)))
    (hev : Primrec₂ (evalFormulaList (P := P) S)) :
    Primrec₂ (checkModelsSequent (P := P) S) := by
  have hante := primrec_checkModelsSequent_ante (V := V) (S := S) (P := P) hant hev
  have hsucp := primrec_checkModelsSequent_succ (V := V) (S := S) (P := P) hsuc hev
  have hrow : Primrec₂ fun (p : FinKripkeWitness V P × ListSequent S P) (u : ℕ) ↦
      !(p.2.antecedent.all fun lf ↦ decide ((evalFormulaList S p.1 lf.1).getD u ⊥ = lf.2)) ||
       p.2.succedent.any fun lf ↦ decide ((evalFormulaList S p.1 lf.1).getD u ⊥ = lf.2) :=
    Primrec₂.mk <| Primrec.or.comp (Primrec.not.comp hante) hsucp
  exact Primrec₂.mk <| primrec_list_all
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_finKripkeWitness_m.comp Primrec.fst)))
    hrow

private lemma primrec_checkCountermodel
    {V : Type} [LinearOrder V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V}
    {P : Type} [Primcodable P] [DecidableEq P] [Primcodable (Formula S P)]
    (hant : Primrec (ListSequent.antecedent (S := S) (P := P)))
    (hsuc : Primrec (ListSequent.succedent (S := S) (P := P)))
    (hev : Primrec₂ (evalFormulaList (P := P) S))
    (L : LogicKind) (Th : List (ListSequent S P)) :
    Primrec fun p : ListSequent S P × FinKripkeWitness V P ↦
      checkCountermodel S L Th p.1 p.2 := by
  have hmodSeq := primrec₂_checkModelsSequent (V := V) (S := S) (P := P) hant hsuc hev
  have hmodTh : Primrec fun w : FinKripkeWitness V P ↦ Th.all (checkModelsSequent S w) :=
    primrec_list_all (Primrec.const Th) hmodSeq
  exact Primrec.and.comp
    (Primrec.and.comp ((primrec_checkInClass L).comp Primrec.snd) (hmodTh.comp Primrec.snd))
    (Primrec.not.comp (hmodSeq.comp Primrec.snd Primrec.fst))

/-- Recursive enumerability of underivability in `LogicDerivable L` from a finite theory `Th`. -/
theorem rePred_not_logicDerivable_listSequent
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (L : LogicKind) (Th : List (ListSequent S P)) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    REPred fun s : ListSequent S P ↦ ¬ LogicDerivable L (toTheoryList Th) s.toSequent := by
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
  have hant := primrec_listSequent_antecedent (V := V) (S := S) (P := P) hArity
  have hsuc := primrec_listSequent_succedent (V := V) (S := S) (P := P) hArity
  have hev := primrec₂_evalFormulaList (V := V) (S := S) (P := P) hArity
  have hpred : ComputablePred fun p : ListSequent S P × FinKripkeWitness V P ↦
      checkCountermodel S L Th p.1 p.2 = true :=
    (Primrec.eq.comp (primrec_checkCountermodel hant hsuc hev L Th)
      (Primrec.const true)).computablePred
  refine (rePred_exists_primcodable
    (q := fun s w ↦ checkCountermodel S L Th s w = true) hpred).of_eq fun s ↦ ?_
  exact checkCountermodel_iff_not_logicDerivable.symm

end FiniteCountermodelSearch

section DecidabilityTheorems

/-- Strong decidability of many-valued modal logics: for any `L : LogicKind` and finite
list-backed theory `Th`, derivability `LogicDerivable L (toTheoryList Th) s.toSequent` is
computable. -/
theorem computablePred_logicDerivable_listSequent
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (L : LogicKind) (Th : List (ListSequent S P)) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    ComputablePred fun s : ListSequent S P ↦ LogicDerivable L (toTheoryList Th) s.toSequent := by
  let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
  exact ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨rePred_logicDerivable_listSequent L Th, rePred_not_logicDerivable_listSequent L Th⟩

/-- Semantic strong decidability of modal logics across arbitrary world universes `Type uW`. -/
theorem computablePred_semanticallyEntailsIn_listSequent
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (L : LogicKind) (Th : List (ListSequent S P)) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    ComputablePred fun s : ListSequent S P ↦
      SemanticallyEntailsIn.{uW, 0, 0, 0} L (toTheoryList Th) s.toSequent := by
  let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
  exact (computablePred_logicDerivable_listSequent L Th).of_eq fun s ↦
    logicDerivable_iff_semanticallyEntailsIn_ulift.{0, 0, 0, uW}

/-- Strong decidability of many-valued intuitionistic logic `mvIL`: for any finite
propositional theory `Th`, intuitionistic entailment from `toPropTheoryList Th` is computable. -/
theorem computablePred_intuitionisticEntails_listPropSequent
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (Th : List (ListPropSequent S P)) :
    let _ := primcodablePropFormula (P := P) (primrec_arity_of_finite S)
    ComputablePred fun s : ListPropSequent S P ↦
      IntuitionisticEntails.{uW, 0, 0, 0} (toPropTheoryList Th) s.toPropSequent := by
  classical
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ := primcodablePropFormula (P := P) hArity
  have hdec := computablePred_logicDerivable_listSequent .mvs4 (Th.map ListPropSequent.boxTranslate)
  have hpull : ComputablePred fun s : ListPropSequent S P ↦
      LogicDerivable .mvs4 (toTheoryList (Th.map ListPropSequent.boxTranslate))
        s.boxTranslate.toSequent :=
    Computable.computablePred <|
      hdec.decide.comp (primrec_listPropSequent_boxTranslate hArity).to_comp
  refine hpull.of_eq fun s ↦ ?_
  rw [logicDerivable_iff_semanticallyEntailsIn_ulift.{0, 0, 0, uW},
    toTheoryList_map_boxTranslate, ListPropSequent.toSequent_boxTranslate,
    ← intuitionisticEntails_iff_semanticallyEntailsIn_mvs4]

/-- Strong decidability of `mvIL` via the optimized translation omitting outer $\Box$ before
monotonic connectives in `M_conn`. -/
theorem computablePred_intuitionisticEntails_of_monotone
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    {M_conn : Set S.Conn} (hmono : ∀ c ∈ M_conn, S.IsMonotoneConn c)
    (Th : List (ListPropSequent S P)) :
    let _ := primcodablePropFormula (P := P) (primrec_arity_of_finite S)
    ComputablePred fun s : ListPropSequent S P ↦
      IntuitionisticEntails.{uW, 0, 0, 0} (toPropTheoryList Th) s.toPropSequent := by
  classical
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ := primcodablePropFormula (P := P) hArity
  have hM : ComputablePred fun c : S.Conn ↦ c ∈ M_conn :=
    (Primrec.dom_finite (fun c ↦ decide (c ∈ M_conn))).to_comp.computablePred.of_eq fun c ↦ by simp
  have hdec := computablePred_logicDerivable_listSequent .mvs4
    (Th.map (ListPropSequent.boxTranslateMod M_conn))
  have hpull : ComputablePred fun s : ListPropSequent S P ↦
      LogicDerivable .mvs4 (toTheoryList (Th.map (ListPropSequent.boxTranslateMod M_conn)))
        (s.boxTranslateMod M_conn).toSequent :=
    Computable.computablePred <|
      hdec.decide.comp (computable_listPropSequent_boxTranslateMod hArity hM)
  refine hpull.of_eq fun s ↦ ?_
  rw [logicDerivable_iff_semanticallyEntailsIn_ulift.{0, 0, 0, uW},
    toTheoryList_map_boxTranslateMod, ListPropSequent.toSequent_boxTranslateMod,
    ← intuitionisticEntails_iff_semanticallyEntailsIn_mvs4_mod hmono]

end DecidabilityTheorems

section CanonicalBenchmarks

/-- Equivalence between `ThreeValuedConn` and `Fin 3` for primitive-recursive coding. -/
def threeValuedConnEquivFin3 : ThreeValuedConn ≃ Fin 3 where
  toFun := fun c ↦ match c with | .and => 0 | .or => 1 | .imp => 2
  invFun := fun x ↦ if x = 0 then .and else if x = 1 then .or else .imp
  left_inv := fun c ↦ by cases c <;> rfl
  right_inv := fun x ↦ by
    rcases x with ⟨n, hn⟩
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · omega

@[instance_reducible]
instance instPrimcodableThreeValuedConn : Primcodable ThreeValuedConn :=
  Primcodable.ofEquiv (Fin 3) threeValuedConnEquivFin3

instance instFiniteThreeValuedConn : Finite ThreeValuedConn :=
  Finite.of_equiv (Fin 3) threeValuedConnEquivFin3.symm

/-- Non-vacuity benchmark for strong decidability of modal logics and `mvIL`: on the three-valued
Łukasiewicz signatures (`Fin 3`, `Bool`), both modal derivability across every `L : LogicKind` and
intuitionistic entailment are genuinely inhabited `ComputablePred`s, witnessed explicitly by a
valid `.mvd` proof trace for `(\Box p, 2) \rightarrow (\Diamond p, 2)` and a nontrivial
countermodel `FinKripkeWitness` refuting `\rightarrow (p, 2)`. -/
theorem decidability_lukasiewicz3_benchmark (L : LogicKind) :
    let _ : Primcodable lukasiewicz3Signature.Conn := (inferInstance : Primcodable Unit)
    let _ : Finite lukasiewicz3Signature.Conn := (inferInstance : Finite Unit)
    let _ : DecidableEq lukasiewicz3Signature.Conn := (inferInstance : DecidableEq Unit)
    let _ := primcodableFormula (S := lukasiewicz3Signature) (P := Bool)
      (primrec_arity_of_finite lukasiewicz3Signature)
    let _ : Primcodable lukasiewicz3FullSignature.Conn := instPrimcodableThreeValuedConn
    let _ : Finite lukasiewicz3FullSignature.Conn := instFiniteThreeValuedConn
    let _ := primcodablePropFormula (S := lukasiewicz3FullSignature) (P := Bool)
      (primrec_arity_of_finite lukasiewicz3FullSignature)
    (ComputablePred fun s : ListSequent lukasiewicz3Signature Bool ↦
        LogicDerivable L ∅ s.toSequent) ∧
      (ComputablePred fun s : ListPropSequent lukasiewicz3FullSignature Bool ↦
        IntuitionisticEntails.{0, 0, 0, 0} ∅ s.toPropSequent) ∧
      (∃ tr : List (ProofStep lukasiewicz3Signature Bool),
        evalTrace ([(0 : Fin 3), 1, 2]) .mvd [] tr =
          some ⟨[(.box (.var true), (2 : Fin 3))], [(.dia (.var true), (2 : Fin 3))]⟩) ∧
      (∃ w : FinKripkeWitness (Fin 3) Bool,
        checkCountermodel lukasiewicz3Signature L []
          ⟨[], [(.var true, (2 : Fin 3))]⟩ w = true) := by
  let _ : Primcodable lukasiewicz3Signature.Conn := (inferInstance : Primcodable Unit)
  let _ : Finite lukasiewicz3Signature.Conn := (inferInstance : Finite Unit)
  let _ : DecidableEq lukasiewicz3Signature.Conn := (inferInstance : DecidableEq Unit)
  let _ := primcodableFormula (S := lukasiewicz3Signature) (P := Bool)
    (primrec_arity_of_finite lukasiewicz3Signature)
  let _ : Primcodable lukasiewicz3FullSignature.Conn := instPrimcodableThreeValuedConn
  let _ : Finite lukasiewicz3FullSignature.Conn := instFiniteThreeValuedConn
  let _ := primcodablePropFormula (S := lukasiewicz3FullSignature) (P := Bool)
    (primrec_arity_of_finite lukasiewicz3FullSignature)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := computablePred_logicDerivable_listSequent
      (S := lukasiewicz3Signature) (P := Bool) L []
    have hth : toTheoryList ([] : List (ListSequent lukasiewicz3Signature Bool)) = ∅ := by
      rw [toTheoryList_def]; simp
    rwa [hth] at h
  · have h := computablePred_intuitionisticEntails_of_monotone
      (S := lukasiewicz3FullSignature) (P := Bool) (M_conn := {.and, .or})
      (by
        rintro c (rfl | rfl)
        · exact isMonotoneConn_and
        · exact isMonotoneConn_or) []
    have hth :
        toPropTheoryList ([] : List (ListPropSequent lukasiewicz3FullSignature Bool)) = ∅ := by
      rw [toPropTheoryList_def]; simp
    rwa [hth] at h
  · exact ⟨[.base (.memAx 0 (.var true) (2 : Fin 3))], by rfl⟩
  · have hnd :
        ¬ LogicDerivable L
          (toTheoryList ([] : List (ListSequent lukasiewicz3Signature Bool)))
          (⟨[], [(.var true, (2 : Fin 3))]⟩ :
            ListSequent lukasiewicz3Signature Bool).toSequent := by
      intro hd
      have h0 := (hasFiniteModelProperty_lukasiewicz3_benchmark L).1
      have hth : toTheoryList ([] : List (ListSequent lukasiewicz3Signature Bool)) = ∅ := by
        rw [toTheoryList_def]; simp
      rw [hth] at hd
      exact h0 (hd.cast rfl (by ext x; simp [Sequent.succedent_ofFinset]))
    exact checkCountermodel_iff_not_logicDerivable.mp hnd

end CanonicalBenchmarks

end Papers.arxiv_2501_00489
