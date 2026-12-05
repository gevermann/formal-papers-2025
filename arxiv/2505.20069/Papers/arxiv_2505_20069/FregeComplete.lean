module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Frege
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Propositional Formula Utilities and Kalmár Completeness for Frege

This module establishes formula variable sets, single-variable substitution, syntactic formula
size, substitution invariance of `Cslib.Logic.PL.Frege`, Kalmár completeness and implicational
completeness of `Cslib.Logic.PL.Frege`, and constant-overhead bounded-size schema instantiation
(`FregeBounded`) used throughout the formalization of Chew and Peitl (`arXiv:2505.20069`).

## Main definitions

- `Papers.arxiv_2505_20069.propVars`, `Papers.arxiv_2505_20069.propSubstVar`,
  `Papers.arxiv_2505_20069.boolToProp`, `Papers.arxiv_2505_20069.propIff`,
  `Papers.arxiv_2505_20069.propConj`, `Papers.arxiv_2505_20069.propDisj`,
  `Papers.arxiv_2505_20069.litToProp`, `Papers.arxiv_2505_20069.clauseToProp`,
  `Papers.arxiv_2505_20069.cnfToProp`, `Papers.arxiv_2505_20069.propSize`,
  `Papers.arxiv_2505_20069.proofSymbolSize`.
- `Papers.arxiv_2505_20069.IsTautology`, `Papers.arxiv_2505_20069.FregeDerives`,
  `Papers.arxiv_2505_20069.FregeBounded`.

## Main results

- `Papers.arxiv_2505_20069.frege_isProof_subst`: substitution invariance of Frege proofs.
- `Papers.arxiv_2505_20069.frege_kalmar_complete`: Kalmár completeness of `Cslib.Logic.PL.Frege`.
- `Papers.arxiv_2505_20069.frege_implicational_complete`: implicational completeness of
  `Cslib.Logic.PL.Frege`.
- `Papers.arxiv_2505_20069.FregeBounded.of_schema`: constant-line, linear-formula-size
  instantiation of propositional tautology schemas over `Fin k`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V W : Type*}

/-! ### Formula syntax, variables, size, and substitution -/

/-- The finite set of propositional variables occurring in a `Proposition`. -/
def propVars [DecidableEq V] : Proposition V → Finset V
  | .atom v => {v}
  | .falsum => ∅
  | .and A B => propVars A ∪ propVars B
  | .or A B => propVars A ∪ propVars B
  | .imp A B => propVars A ∪ propVars B

@[simp] theorem propVars_atom [DecidableEq V] (v : V) : propVars (.atom v) = {v} := by rfl
@[simp] theorem propVars_falsum [DecidableEq V] : propVars (.falsum : Proposition V) = ∅ := by rfl
@[simp] theorem propVars_bot [DecidableEq V] : propVars (⊥ : Proposition V) = ∅ := by rfl
@[simp] theorem propVars_and [DecidableEq V] (A B : Proposition V) :
    propVars (.and A B) = propVars A ∪ propVars B := by rfl
@[simp] theorem propVars_or [DecidableEq V] (A B : Proposition V) :
    propVars (.or A B) = propVars A ∪ propVars B := by rfl
@[simp] theorem propVars_imp [DecidableEq V] (A B : Proposition V) :
    propVars (.imp A B) = propVars A ∪ propVars B := by rfl
theorem propVars_neg [DecidableEq V] (A : Proposition V) :
    propVars (Proposition.neg A) = propVars A := by simp [propVars]
theorem propVars_verum [DecidableEq V] :
    propVars (Proposition.verum : Proposition V) = ∅ := by simp [propVars]

/-- Evaluation of a `Proposition` depends only on the values of its variables. -/
theorem prop_eval_congr [DecidableEq V] {A : Proposition V} {σ τ : V → Bool}
    (h : ∀ v ∈ propVars A, σ v = τ v) : A.eval σ = A.eval τ := by
  induction A with
  | atom v => exact h v (Finset.mem_singleton_self v)
  | falsum => rfl
  | and A B ihA ihB =>
    simp only [Proposition.eval_and_bool,
      ihA fun v hv => h v (Finset.mem_union_left _ hv),
      ihB fun v hv => h v (Finset.mem_union_right _ hv)]
  | or A B ihA ihB =>
    simp only [Proposition.eval_or_bool,
      ihA fun v hv => h v (Finset.mem_union_left _ hv),
      ihB fun v hv => h v (Finset.mem_union_right _ hv)]
  | imp A B ihA ihB =>
    simp only [Proposition.eval_imp_bool,
      ihA fun v hv => h v (Finset.mem_union_left _ hv),
      ihB fun v hv => h v (Finset.mem_union_right _ hv)]

/-- Evaluation of a substituted `Proposition` composes with the substitution. -/
theorem prop_eval_subst (f : V → Proposition W) (σ : W → Bool) (A : Proposition V) :
    (A.subst f).eval σ = A.eval (fun v => (f v).eval σ) := by
  induction A with
  | atom v => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change ((A.subst f).and (B.subst f)).eval σ = _
    simp only [Proposition.eval_and_bool, ihA, ihB]
  | or A B ihA ihB =>
    change ((A.subst f).or (B.subst f)).eval σ = _
    simp only [Proposition.eval_or_bool, ihA, ihB]
  | imp A B ihA ihB =>
    change ((A.subst f).imp (B.subst f)).eval σ = _
    simp only [Proposition.eval_imp_bool, ihA, ihB]

/-- Substitute a single variable `u` in `A` by the formula `R`. -/
def propSubstVar [DecidableEq V] (u : V) (R : Proposition V) (A : Proposition V) :
    Proposition V :=
  A.subst (fun v => if v = u then R else .atom v)

@[simp] theorem propSubstVar_atom [DecidableEq V] (u v : V) (R : Proposition V) :
    propSubstVar u R (.atom v) = if v = u then R else .atom v := by rfl
@[simp] theorem propSubstVar_falsum [DecidableEq V] (u : V) (R : Proposition V) :
    propSubstVar u R .falsum = .falsum := by rfl
@[simp] theorem propSubstVar_bot [DecidableEq V] (u : V) (R : Proposition V) :
    propSubstVar u R (⊥ : Proposition V) = ⊥ := by rfl
@[simp] theorem propSubstVar_and [DecidableEq V] (u : V) (R A B : Proposition V) :
    propSubstVar u R (.and A B) = .and (propSubstVar u R A) (propSubstVar u R B) := by rfl
@[simp] theorem propSubstVar_or [DecidableEq V] (u : V) (R A B : Proposition V) :
    propSubstVar u R (.or A B) = .or (propSubstVar u R A) (propSubstVar u R B) := by rfl
@[simp] theorem propSubstVar_imp [DecidableEq V] (u : V) (R A B : Proposition V) :
    propSubstVar u R (.imp A B) = .imp (propSubstVar u R A) (propSubstVar u R B) := by rfl
theorem propSubstVar_neg [DecidableEq V] (u : V) (R A : Proposition V) :
    propSubstVar u R (Proposition.neg A) = Proposition.neg (propSubstVar u R A) := by rfl

/-- Substituting a variable not occurring in `A` leaves `A` unchanged. -/
theorem propSubstVar_of_not_mem [DecidableEq V] {u : V} {R A : Proposition V}
    (hu : u ∉ propVars A) : propSubstVar u R A = A := by
  induction A with
  | atom v =>
    have hne : v ≠ u := fun h => hu (by simp [h])
    simp [propSubstVar_atom, hne]
  | falsum => rfl
  | and A B ihA ihB =>
    simp only [propVars_and, Finset.mem_union, not_or] at hu
    simp [propSubstVar_and, ihA hu.1, ihB hu.2]
  | or A B ihA ihB =>
    simp only [propVars_or, Finset.mem_union, not_or] at hu
    simp [propSubstVar_or, ihA hu.1, ihB hu.2]
  | imp A B ihA ihB =>
    simp only [propVars_imp, Finset.mem_union, not_or] at hu
    simp [propSubstVar_imp, ihA hu.1, ihB hu.2]

/-- Boolean constant as a `Proposition`: `⊤` for `true`, `⊥` for `false`. -/
def boolToProp (b : Bool) : Proposition V :=
  if b then Proposition.verum else .falsum

@[simp] theorem boolToProp_true : (boolToProp true : Proposition V) = Proposition.verum := by rfl
@[simp] theorem boolToProp_false : (boolToProp false : Proposition V) = .falsum := by rfl

@[simp] theorem eval_boolToProp (σ : V → Bool) (b : Bool) :
    (boolToProp b).eval σ = b := by
  cases b <;> simp [boolToProp, Proposition.verum]

@[simp] theorem propVars_boolToProp [DecidableEq V] (b : Bool) :
    propVars (boolToProp b : Proposition V) = ∅ := by
  cases b <;> simp [boolToProp]

/-- Substituting `u ↦ boolToProp b` evaluates `A` under `Function.update σ u b`. -/
theorem eval_propSubstVar_bool [DecidableEq V] (u : V) (b : Bool) (A : Proposition V)
    (σ : V → Bool) :
    (propSubstVar u (boolToProp b) A).eval σ = A.eval (Function.update σ u b) := by
  rw [propSubstVar, prop_eval_subst]
  refine prop_eval_congr fun v _ => ?_
  by_cases hv : v = u
  · subst hv; simp
  · simp [hv]

/-- Variables of `propSubstVar u (boolToProp b) A` equal `(propVars A).erase u`. -/
theorem propVars_propSubstVar_bool [DecidableEq V] (u : V) (b : Bool) (A : Proposition V) :
    propVars (propSubstVar u (boolToProp b) A) = (propVars A).erase u := by
  induction A with
  | atom v =>
    by_cases hv : v = u
    · subst hv; simp [propSubstVar_atom]
    · simp only [propSubstVar_atom, hv, ↓reduceIte, propVars_atom]
      exact (Finset.erase_eq_of_notMem (by simp [Ne.symm hv])).symm
  | falsum => simp
  | and A B ihA ihB => simp [ihA, ihB, Finset.erase_union_distrib]
  | or A B ihA ihB => simp [ihA, ihB, Finset.erase_union_distrib]
  | imp A B ihA ihB => simp [ihA, ihB, Finset.erase_union_distrib]

/-- Variables of `A.subst f` lie in the union of `propVars (f v)` over `v ∈ propVars A`. -/
theorem propVars_subst_subset [DecidableEq V] [DecidableEq W]
    (f : V → Proposition W) (A : Proposition V) :
    propVars (A.subst f) ⊆ (propVars A).biUnion (fun v => propVars (f v)) := by
  induction A with
  | atom v => simp [Proposition.subst]
  | falsum => simp [Proposition.subst]
  | and A B ihA ihB =>
    change propVars ((A.subst f).and (B.subst f)) ⊆ _
    rw [propVars_and, propVars_and, Finset.union_biUnion]
    exact Finset.union_subset_union ihA ihB
  | or A B ihA ihB =>
    change propVars ((A.subst f).or (B.subst f)) ⊆ _
    rw [propVars_or, propVars_or, Finset.union_biUnion]
    exact Finset.union_subset_union ihA ihB
  | imp A B ihA ihB =>
    change propVars ((A.subst f).imp (B.subst f)) ⊆ _
    rw [propVars_imp, propVars_imp, Finset.union_biUnion]
    exact Finset.union_subset_union ihA ihB

/-- Biconditional `(A → B) ∧ (B → A)`. -/
@[expose] def propIff (A B : Proposition V) : Proposition V :=
  .and (.imp A B) (.imp B A)

theorem propIff_eq_and_imp (A B : Proposition V) :
    propIff A B = .and (.imp A B) (.imp B A) := rfl

@[simp] theorem propSubstVar_propIff [DecidableEq V] (u : V) (R A B : Proposition V) :
    propSubstVar u R (propIff A B) = propIff (propSubstVar u R A) (propSubstVar u R B) := by
  simp only [propIff, propSubstVar_and, propSubstVar_imp]

@[simp] theorem eval_propIff (σ : V → Bool) (A B : Proposition V) :
    (propIff A B).eval σ = (A.eval σ == B.eval σ) := by
  simp only [propIff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases A.eval σ <;> cases B.eval σ <;> rfl

@[simp] theorem propVars_propIff [DecidableEq V] (A B : Proposition V) :
    propVars (propIff A B) = propVars A ∪ propVars B := by
  simp [propIff, Finset.union_comm]

/-- Conjunction of a list of propositions, with empty conjunction `⊤`. -/
def propConj : List (Proposition V) → Proposition V
  | [] => Proposition.verum
  | A :: As => .and A (propConj As)

/-- Disjunction of a list of propositions, with empty disjunction `⊥`. -/
def propDisj : List (Proposition V) → Proposition V
  | [] => .falsum
  | A :: As => .or A (propDisj As)

@[simp] theorem propConj_nil : propConj ([] : List (Proposition V)) = Proposition.verum := by rfl
@[simp] theorem propConj_cons (A : Proposition V) (As : List (Proposition V)) :
    propConj (A :: As) = .and A (propConj As) := by rfl
@[simp] theorem propDisj_nil : propDisj ([] : List (Proposition V)) = .falsum := by rfl
@[simp] theorem propDisj_cons (A : Proposition V) (As : List (Proposition V)) :
    propDisj (A :: As) = .or A (propDisj As) := by rfl

@[simp] theorem eval_propConj (σ : V → Bool) (As : List (Proposition V)) :
    (propConj As).eval σ = As.all (fun A => A.eval σ) := by
  induction As with
  | nil => simp [Proposition.verum]
  | cons A As ih => simp [ih]

@[simp] theorem eval_propDisj (σ : V → Bool) (As : List (Proposition V)) :
    (propDisj As).eval σ = As.any (fun A => A.eval σ) := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

/-- Variables of `propConj As`. -/
theorem propVars_propConj [DecidableEq V] (As : List (Proposition V)) :
    propVars (propConj As) = As.foldr (fun A s => propVars A ∪ s) ∅ := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

/-- Variables of `propDisj As`. -/
theorem propVars_propDisj [DecidableEq V] (As : List (Proposition V)) :
    propVars (propDisj As) = As.foldr (fun A s => propVars A ∪ s) ∅ := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

theorem propSubstVar_propDisj [DecidableEq V] (u : V) (R : Proposition V)
    (As : List (Proposition V)) :
    propSubstVar u R (propDisj As) = propDisj (As.map (propSubstVar u R)) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

theorem propSubstVar_propConj [DecidableEq V] (u : V) (R : Proposition V)
    (As : List (Proposition V)) :
    propSubstVar u R (propConj As) = propConj (As.map (propSubstVar u R)) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

/-- A literal as a `Proposition`: `atom v` for `(v, true)`, `neg (atom v)` for `(v, false)`. -/
def litToProp (l : Literal V) : Proposition V :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

@[simp] theorem litToProp_true (v : V) : litToProp (v, true) = .atom v := by rfl
@[simp] theorem litToProp_false (v : V) :
    litToProp (v, false) = Proposition.neg (.atom v) := by rfl

@[simp] theorem eval_litToProp (σ : V → Bool) (l : Literal V) :
    (litToProp l).eval σ = Literal.eval σ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [litToProp, Literal.eval, Proposition.neg]

@[simp] theorem propVars_litToProp [DecidableEq V] (l : Literal V) :
    propVars (litToProp l) = {l.1} := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [litToProp]

/-- A clause as a right-nested disjunction of its literals (`⊥` for the empty clause). -/
def clauseToProp (c : Clause V) : Proposition V :=
  propDisj (c.map litToProp)

@[simp] theorem eval_clauseToProp (σ : V → Bool) (c : Clause V) :
    (clauseToProp c).eval σ = c.eval σ := by
  simp only [clauseToProp, eval_propDisj, Clause.eval, List.any_map, Function.comp_def,
    eval_litToProp]

@[simp] theorem clauseToProp_nil : clauseToProp ([] : Clause V) = .falsum := by rfl
@[simp] theorem clauseToProp_cons (l : Literal V) (c : Clause V) :
    clauseToProp (l :: c) = .or (litToProp l) (clauseToProp c) := by rfl

/-- Variables of `clauseToProp c` are exactly the variables of literals in `c`. -/
theorem mem_propVars_clauseToProp [DecidableEq V] {c : Clause V} {v : V} :
    v ∈ propVars (clauseToProp c) ↔ ∃ b, (v, b) ∈ c := by
  induction c with
  | nil => simp
  | cons l c ih =>
    simp only [clauseToProp_cons, propVars_or, Finset.mem_union, propVars_litToProp,
      Finset.mem_singleton, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨b, hb⟩)
      · exact ⟨l.2, Or.inl rfl⟩
      · exact ⟨b, Or.inr hb⟩
    · rintro ⟨b, h | hb⟩
      · cases h; exact Or.inl rfl
      · exact Or.inr ⟨b, hb⟩

/-- A CNF formula as a conjunction of its clauses. -/
def cnfToProp (φ : CNF V) : Proposition V :=
  propConj (φ.map clauseToProp)

@[simp] theorem eval_cnfToProp (σ : V → Bool) (φ : CNF V) :
    (cnfToProp φ).eval σ = φ.eval σ := by
  simp only [cnfToProp, eval_propConj, CNF.eval, List.all_map, Function.comp_def,
    eval_clauseToProp]

/-- Symbol size of a `Proposition` (number of syntax nodes, always ≥ 1). -/
def propSize : Proposition V → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and A B => propSize A + propSize B + 1
  | .or A B => propSize A + propSize B + 1
  | .imp A B => propSize A + propSize B + 1

theorem one_le_propSize (A : Proposition V) : 1 ≤ propSize A := by
  cases A <;> simp [propSize]

@[simp] theorem propSize_atom (v : V) : propSize (.atom v) = 1 := by rfl
@[simp] theorem propSize_falsum : propSize (.falsum : Proposition V) = 1 := by rfl
@[simp] theorem propSize_bot : propSize (⊥ : Proposition V) = 1 := by rfl
@[simp] theorem propSize_and (A B : Proposition V) :
    propSize (.and A B) = propSize A + propSize B + 1 := by rfl
@[simp] theorem propSize_or (A B : Proposition V) :
    propSize (.or A B) = propSize A + propSize B + 1 := by rfl
@[simp] theorem propSize_imp (A B : Proposition V) :
    propSize (.imp A B) = propSize A + propSize B + 1 := by rfl
theorem propSize_neg (A : Proposition V) :
    propSize (Proposition.neg A) = propSize A + 2 := by
  simp [propSize]
theorem propSize_verum : propSize (Proposition.verum : Proposition V) = 3 := by rfl
@[simp] theorem propSize_propIff (A B : Proposition V) :
    propSize (propIff A B) = 2 * propSize A + 2 * propSize B + 3 := by
  simp [propIff]; omega

theorem propSize_boolToProp_le (b : Bool) : propSize (boolToProp b : Proposition V) ≤ 3 := by
  cases b <;> simp

theorem propSize_litToProp_le (l : Literal V) : propSize (litToProp l) ≤ 3 := by
  obtain ⟨_, b⟩ := l
  cases b <;> simp [litToProp]

/-- Substitution multiplies formula size by at most the maximum size of substituted atoms. -/
theorem propSize_subst_le (f : V → Proposition W) (M : ℕ) (hM : ∀ v, propSize (f v) ≤ M)
    (hM1 : 1 ≤ M) (A : Proposition V) :
    propSize (A.subst f) ≤ M * propSize A := by
  induction A with
  | atom v => simpa [Proposition.subst] using hM v
  | falsum => simpa [Proposition.subst] using hM1
  | and A B ihA ihB =>
    change propSize ((A.subst f).and (B.subst f)) ≤ M * (propSize A + propSize B + 1)
    simp only [propSize_and]; nlinarith
  | or A B ihA ihB =>
    change propSize ((A.subst f).or (B.subst f)) ≤ M * (propSize A + propSize B + 1)
    simp only [propSize_or]; nlinarith
  | imp A B ihA ihB =>
    change propSize ((A.subst f).imp (B.subst f)) ≤ M * (propSize A + propSize B + 1)
    simp only [propSize_imp]; nlinarith

theorem propSize_propSubstVar_bool_le [DecidableEq V] (u : V) (b : Bool) (A : Proposition V) :
    propSize (propSubstVar u (boolToProp b) A) ≤ 3 * propSize A := by
  refine propSize_subst_le _ 3 (fun v => ?_) (by omega) A
  by_cases hv : v = u
  · simp [hv, propSize_boolToProp_le]
  · simp [hv]

theorem propSize_propDisj_le (As : List (Proposition V)) (M : ℕ)
    (hM : ∀ A ∈ As, propSize A ≤ M) :
    propSize (propDisj As) ≤ (M + 1) * As.length + 1 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have hA := hM A List.mem_cons_self
    have hAs := ih fun X hX => hM X (List.mem_cons_of_mem _ hX)
    simp only [propDisj_cons, propSize_or, List.length_cons]
    nlinarith

theorem propSize_propConj_le (As : List (Proposition V)) (M : ℕ)
    (hM : ∀ A ∈ As, propSize A ≤ M) :
    propSize (propConj As) ≤ (M + 1) * As.length + 3 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have hA := hM A List.mem_cons_self
    have hAs := ih fun X hX => hM X (List.mem_cons_of_mem _ hX)
    simp only [propConj_cons, propSize_and, List.length_cons]
    nlinarith

theorem propSize_clauseToProp_le (c : Clause V) :
    propSize (clauseToProp c) ≤ 4 * c.length + 1 := by
  have h := propSize_propDisj_le (c.map litToProp) 3 fun A hA => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hA
    exact propSize_litToProp_le l
  simpa [clauseToProp] using h

/-- Total symbol size of a list of formulas (a Frege proof). -/
def proofSymbolSize (L : List (Proposition V)) : ℕ :=
  (L.map propSize).sum

@[simp] theorem proofSymbolSize_nil : proofSymbolSize ([] : List (Proposition V)) = 0 := by rfl
@[simp] theorem proofSymbolSize_cons (A : Proposition V) (L : List (Proposition V)) :
    proofSymbolSize (A :: L) = propSize A + proofSymbolSize L := by rfl
@[simp] theorem proofSymbolSize_append (L₁ L₂ : List (Proposition V)) :
    proofSymbolSize (L₁ ++ L₂) = proofSymbolSize L₁ + proofSymbolSize L₂ := by
  simp [proofSymbolSize]

theorem proofSymbolSize_le_mul (L : List (Proposition V)) (M : ℕ)
    (hM : ∀ A ∈ L, propSize A ≤ M) :
    proofSymbolSize L ≤ M * L.length := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have hA := hM A List.mem_cons_self
    have hL := ih fun B hB => hM B (List.mem_cons_of_mem _ hB)
    simp only [proofSymbolSize_cons, List.length_cons]
    nlinarith

/-! ### Substitution invariance of `Cslib.Logic.PL.Frege` -/

/-- Axiom instances are closed under arbitrary formula substitution. -/
theorem frege_isAxiom_subst (f : V → Proposition W) {A : Proposition V}
    (h : Frege.IsAxiom A) : Frege.IsAxiom (A.subst f) := by
  cases h with
  | k φ ψ => exact .k (φ.subst f) (ψ.subst f)
  | s φ ψ χ => exact .s (φ.subst f) (ψ.subst f) (χ.subst f)
  | dne φ => exact .dne (φ.subst f)
  | andElimL φ ψ => exact .andElimL (φ.subst f) (ψ.subst f)
  | andElimR φ ψ => exact .andElimR (φ.subst f) (ψ.subst f)
  | andIntro φ ψ => exact .andIntro (φ.subst f) (ψ.subst f)
  | orIntroL φ ψ => exact .orIntroL (φ.subst f) (ψ.subst f)
  | orIntroR φ ψ => exact .orIntroR (φ.subst f) (ψ.subst f)
  | orElim φ ψ χ => exact .orElim (φ.subst f) (ψ.subst f) (χ.subst f)

/-- Frege proofs are closed under arbitrary formula substitution with unchanged line count. -/
theorem frege_isProof_subst (f : V → Proposition W) {Γ L : List (Proposition V)}
    (h : Frege.IsProof Γ L) :
    Frege.IsProof (Γ.map (Proposition.subst f)) (L.map (Proposition.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hφ ih => exact ih.hyp (List.mem_map_of_mem hφ)
  | ax _ hax ih => exact ih.ax (frege_isAxiom_subst f hax)
  | mp _ h₁ h₂ ih =>
    exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)

/-! ### Kalmár completeness of `Cslib.Logic.PL.Frege` -/

/-- `A` is derivable from `Γ` in `Cslib.Logic.PL.Frege`. -/
def FregeDerives (Γ : List (Proposition V)) (A : Proposition V) : Prop :=
  ∃ L, Frege.IsProof Γ L ∧ A ∈ L

/-- A formula is a propositional tautology if it evaluates to `true` under every valuation. -/
@[expose] def IsTautology (A : Proposition V) : Prop :=
  ∀ σ : V → Bool, A.eval σ = true

section KalmarProof

variable {Γ : List (Proposition V)}

private theorem fd_of_size {A : Proposition V} {n : ℕ}
    (h : Frege.DerivableInSize Γ A n) : FregeDerives Γ A :=
  let ⟨L, hL, hA, _⟩ := h; ⟨L, hL, hA⟩

private theorem fd_ax {A : Proposition V} (h : Frege.IsAxiom A) : FregeDerives Γ A :=
  fd_of_size (Frege.DerivableInSize.ax h)

private theorem fd_hyp {A : Proposition V} (h : A ∈ Γ) : FregeDerives Γ A :=
  fd_of_size (Frege.DerivableInSize.hyp h)

private theorem fd_mp {A B : Proposition V} (h₁ : FregeDerives Γ (.imp A B))
    (h₂ : FregeDerives Γ A) : FregeDerives Γ B := by
  obtain ⟨L₁, hL₁, hAB⟩ := h₁
  obtain ⟨L₂, hL₂, hA⟩ := h₂
  exact ⟨B :: (L₂ ++ L₁), (hL₁.append hL₂).mp (List.mem_append_left _ hA)
    (List.mem_append_right _ hAB), List.mem_cons_self⟩

private theorem fd_mono {Δ : List (Proposition V)} {A : Proposition V}
    (h : FregeDerives Γ A) (hsub : Γ ⊆ Δ) : FregeDerives Δ A := by
  obtain ⟨L, hL, hA⟩ := h
  exact ⟨L, hL.mono hsub, hA⟩

private theorem fd_deduction {A B : Proposition V} (h : FregeDerives (Γ ++ [A]) B) :
    FregeDerives Γ (.imp A B) := by
  obtain ⟨M, hM, hB⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction (L := []) .nil
  exact ⟨L', g.proof, hmem B hB⟩

private theorem fd_deduction_cons {A B : Proposition V} (h : FregeDerives (A :: Γ) B) :
    FregeDerives Γ (.imp A B) :=
  fd_deduction (fd_mono h (by intro x hx; simp only [List.mem_cons] at hx; simp [hx, or_comm]))

private theorem fd_id (A : Proposition V) : FregeDerives Γ (.imp A A) :=
  fd_of_size (Frege.DerivableInSize.id A)

private theorem fd_exFalso (A : Proposition V) : FregeDerives Γ (.imp .falsum A) := by
  apply fd_deduction_cons
  apply fd_mp (fd_ax (.dne A))
  apply fd_deduction_cons
  exact fd_hyp (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem fd_byContra {A : Proposition V}
    (h : FregeDerives (Proposition.neg A :: Γ) .falsum) : FregeDerives Γ A :=
  fd_mp (fd_ax (.dne A)) (fd_deduction_cons h)

private theorem fd_caseSplit {A B : Proposition V}
    (h1 : FregeDerives (A :: Γ) B)
    (h2 : FregeDerives (Proposition.neg A :: Γ) B) : FregeDerives Γ B := by
  apply fd_byContra
  have hnb1 : FregeDerives (Proposition.neg B :: Γ) (Proposition.neg A) := by
    apply fd_deduction_cons
    have hB : FregeDerives (A :: Proposition.neg B :: Γ) B :=
      fd_mono h1 (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)
    exact fd_mp (fd_hyp (List.mem_cons_of_mem _ List.mem_cons_self)) hB
  have hB2 : FregeDerives (Proposition.neg B :: Γ) B :=
    fd_mp (fd_deduction_cons (fd_mono h2 (by intro x hx; simp only [List.mem_cons] at hx ⊢; tauto)))
      hnb1
  exact fd_mp (fd_hyp List.mem_cons_self) hB2

/-- Polarized formula: `A` if `b = true`, `¬A` if `b = false`. -/
private def signedProp (A : Proposition V) (b : Bool) : Proposition V :=
  if b then A else Proposition.neg A

/-- Kalmár's evaluation lemma: from the signed atoms matching `σ`, `Frege` derives the signed
value of `A`. -/
private theorem kalmar_eval [DecidableEq V] (σ : V → Bool) (vs : List V) (A : Proposition V)
    (hvars : ∀ v ∈ propVars A, v ∈ vs) :
    FregeDerives (vs.map fun v => signedProp (.atom v) (σ v)) (signedProp A (A.eval σ)) := by
  induction A with
  | atom v =>
    exact fd_hyp (List.mem_map.2 ⟨v, hvars v (Finset.mem_singleton_self v), rfl⟩)
  | falsum =>
    simp only [Proposition.eval_falsum_bool, signedProp, Bool.false_eq_true, ↓reduceIte]
    exact fd_id .falsum
  | and A B ihA ihB =>
    have hA := ihA fun v hv => hvars v (Finset.mem_union_left _ hv)
    have hB := ihB fun v hv => hvars v (Finset.mem_union_right _ hv)
    simp only [Proposition.eval_and_bool]
    cases hAv : A.eval σ <;> cases hBv : B.eval σ <;>
      simp only [hAv, hBv, Bool.and_true, Bool.and_false, signedProp,
        Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
    · apply fd_deduction_cons
      exact fd_mp (fd_mono hA (by intro x hx; simp [hx]))
        (fd_mp (fd_ax (.andElimL A B)) (fd_hyp List.mem_cons_self))
    · apply fd_deduction_cons
      exact fd_mp (fd_mono hA (by intro x hx; simp [hx]))
        (fd_mp (fd_ax (.andElimL A B)) (fd_hyp List.mem_cons_self))
    · apply fd_deduction_cons
      exact fd_mp (fd_mono hB (by intro x hx; simp [hx]))
        (fd_mp (fd_ax (.andElimR A B)) (fd_hyp List.mem_cons_self))
    · exact fd_mp (fd_mp (fd_ax (.andIntro A B)) hA) hB
  | or A B ihA ihB =>
    have hA := ihA fun v hv => hvars v (Finset.mem_union_left _ hv)
    have hB := ihB fun v hv => hvars v (Finset.mem_union_right _ hv)
    simp only [Proposition.eval_or_bool]
    cases hAv : A.eval σ <;> cases hBv : B.eval σ <;>
      simp only [hAv, hBv, Bool.or_true, Bool.or_false, signedProp,
        Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
    · exact fd_mp (fd_mp (fd_ax (.orElim A B .falsum)) hA) hB
    · exact fd_mp (fd_ax (.orIntroR A B)) hB
    · exact fd_mp (fd_ax (.orIntroL A B)) hA
    · exact fd_mp (fd_ax (.orIntroL A B)) hA
  | imp A B ihA ihB =>
    have hA := ihA fun v hv => hvars v (Finset.mem_union_left _ hv)
    have hB := ihB fun v hv => hvars v (Finset.mem_union_right _ hv)
    simp only [Proposition.eval_imp_bool]
    cases hAv : A.eval σ <;> cases hBv : B.eval σ <;>
      simp only [hAv, hBv, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
        signedProp, Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
    · apply fd_deduction_cons
      exact fd_mp (fd_exFalso B) (fd_mp (fd_mono hA (by intro x hx; simp [hx]))
        (fd_hyp List.mem_cons_self))
    · apply fd_deduction_cons
      exact fd_mono hB (by intro x hx; simp [hx])
    · apply fd_deduction_cons
      exact fd_mp (fd_mono hB (by intro x hx; simp [hx]))
        (fd_mp (fd_hyp List.mem_cons_self) (fd_mono hA (by intro x hx; simp [hx])))
    · apply fd_deduction_cons
      exact fd_mono hB (by intro x hx; simp [hx])

/-- Eliminating all variables in `vs` by repeated case splitting. -/
private theorem kalmar_elim_vars (vs : List V) (A : Proposition V)
    (Γ : List (Proposition V))
    (h : ∀ σ : V → Bool, FregeDerives ((vs.map fun v => signedProp (.atom v) (σ v)) ++ Γ) A) :
    FregeDerives Γ A := by
  classical
  induction vs generalizing Γ with
  | nil => exact h (fun _ => false)
  | cons v vs ih =>
    apply fd_caseSplit (A := .atom v)
    · refine ih (.atom v :: Γ) fun σ => ?_
      have h1 := h (Function.update σ v true)
      refine fd_mono h1 fun x hx => ?_
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hx ⊢
      rcases hx with rfl | ⟨w, hw, rfl⟩ | hΓ
      · right; left; simp [signedProp]
      · by_cases hwv : w = v
        · subst hwv; right; left; simp [signedProp]
        · left; exact ⟨w, hw, by simp [hwv]⟩
      · right; right; exact hΓ
    · refine ih (Proposition.neg (.atom v) :: Γ) fun σ => ?_
      have h2 := h (Function.update σ v false)
      refine fd_mono h2 fun x hx => ?_
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hx ⊢
      rcases hx with rfl | ⟨w, hw, rfl⟩ | hΓ
      · right; left; simp [signedProp]
      · by_cases hwv : w = v
        · subst hwv; right; left; simp [signedProp]
        · left; exact ⟨w, hw, by simp [hwv]⟩
      · right; right; exact hΓ

end KalmarProof

/-- **Kalmár completeness of `Cslib.Logic.PL.Frege`**: every propositional tautology has a
Frege proof from empty hypotheses. -/
theorem frege_kalmar_complete {A : Proposition V} (hA : IsTautology A) :
    ∃ L, Frege.IsProof [] L ∧ A ∈ L := by
  classical
  exact kalmar_elim_vars (propVars A).toList A [] fun σ => by
    have hk := kalmar_eval σ (propVars A).toList A (fun v hv => Finset.mem_toList.2 hv)
    simpa [hA σ, signedProp] using hk

/-- **Implicational completeness of `Cslib.Logic.PL.Frege`**: whenever every valuation satisfying
all hypotheses in `Γ` satisfies `A`, `A` has a Frege proof from `Γ`. -/
theorem frege_implicational_complete {Γ : List (Proposition V)} {A : Proposition V}
    (h : ∀ σ : V → Bool, (∀ γ ∈ Γ, γ.eval σ = true) → A.eval σ = true) :
    ∃ L, Frege.IsProof Γ L ∧ A ∈ L := by
  have himps : ∀ (Δ : List (Proposition V)) (σ : V → Bool),
      ((∀ δ ∈ Δ, δ.eval σ = true) → A.eval σ = true) →
      (Frege.Formula.imps Δ A).eval σ = true := by
    intro Δ σ
    induction Δ with
    | nil => intro h0; exact h0 (by simp)
    | cons δ Δ ih =>
      intro h0
      simp only [Frege.Formula.imps_cons, Frege.Formula.imp, Proposition.eval_imp_bool]
      cases hδ : δ.eval σ
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        exact ih fun hΔ => h0 fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hδ
          · exact hΔ x hx
  have htaut : IsTautology (Frege.Formula.imps Γ A) := fun σ => himps Γ σ (h σ)
  obtain ⟨L₀, hL₀, hmem₀⟩ := frege_kalmar_complete htaut
  have hL₁ : Frege.IsProof Γ L₀ := hL₀.mono (List.nil_subset _)
  obtain ⟨L₂, g₁, hΓ⟩ := Frege.Grows.collect hL₁ (Δ := Γ) (fun δ hδ => Or.inl hδ)
  obtain ⟨L₃, g₂, hA⟩ := Frege.Grows.imps_elim g₁.proof (g₁.subset hmem₀) hΓ
  exact ⟨L₃, g₂.proof, hA⟩

/-! ### Bounded-size Frege proof combinators -/

/-- A Frege derivation with explicit line-count and max-formula-size bounds. -/
@[expose] def FregeBounded (Γ : List (Proposition V)) (A : Proposition V)
    (lines maxSz : ℕ) : Prop :=
  ∃ L, Frege.IsProof Γ L ∧ A ∈ L ∧ L.length ≤ lines ∧ ∀ φ ∈ L, propSize φ ≤ maxSz

namespace FregeBounded

variable {Γ Δ : List (Proposition V)}

theorem mono {A : Proposition V} {l₁ l₂ m₁ m₂ : ℕ}
    (h : FregeBounded Γ A l₁ m₁) (hΓ : Γ ⊆ Δ) (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) :
    FregeBounded Δ A l₂ m₂ := by
  obtain ⟨L, hL, hA, hlen, hsz⟩ := h
  exact ⟨L, hL.mono hΓ, hA, hlen.trans hl, fun φ hφ => (hsz φ hφ).trans hm⟩

theorem hyp {A : Proposition V} (hA : A ∈ Γ) :
    FregeBounded Γ A 1 (propSize A) :=
  ⟨[A], Frege.IsProof.nil.hyp hA, List.mem_cons_self, le_rfl,
    fun φ hφ => by rw [List.mem_singleton.1 hφ]⟩

theorem mp {A B : Proposition V} {l₁ l₂ m₁ m₂ : ℕ}
    (h₁ : FregeBounded Γ (.imp A B) l₁ m₁) (h₂ : FregeBounded Γ A l₂ m₂) :
    FregeBounded Γ B (l₁ + l₂ + 1) (max (max m₁ m₂) (propSize B)) := by
  obtain ⟨L₁, hL₁, hAB, hlen₁, hsz₁⟩ := h₁
  obtain ⟨L₂, hL₂, hA, hlen₂, hsz₂⟩ := h₂
  refine ⟨B :: (L₂ ++ L₁),
    (hL₁.append hL₂).mp (List.mem_append_left _ hA) (List.mem_append_right _ hAB),
    List.mem_cons_self, by simp; omega, ?_⟩
  intro φ hφ
  rcases List.mem_cons.1 hφ with rfl | hφ
  · exact le_max_right _ _
  · rcases List.mem_append.1 hφ with hφ | hφ
    · exact (hsz₂ φ hφ).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hsz₁ φ hφ).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Cut a single derived formula `A` into a derivation from `A :: Γ` preserving max formula size. -/
theorem cut1 {A B : Proposition V} {l₁ l₂ m₁ m₂ : ℕ}
    (hA : FregeBounded Γ A l₁ m₁) (hB : FregeBounded (A :: Γ) B l₂ m₂) :
    FregeBounded Γ B (l₁ + l₂) (max m₁ m₂) := by
  obtain ⟨L₁, hL₁, hAm, hlen₁, hsz₁⟩ := hA
  obtain ⟨L₂, hL₂, hBm, hlen₂, hsz₂⟩ := hB
  obtain ⟨M', hM', hmem, hsub, -, -⟩ :=
    (Frege.isProof_iff_lineProof.1 hL₂).comp (Frege.isProof_iff_lineProof.1 hL₁) fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr hAm
      · exact Or.inl hx
  refine ⟨M' ++ L₁, Frege.isProof_iff_lineProof.2 hM', hmem B hBm,
    by rw [List.length_append]; have := hsub.length_le; omega, fun φ hφ => ?_⟩
  rcases List.mem_append.1 hφ with hφ | hφ
  · exact (hsz₂ φ (hsub.subset hφ)).trans (le_max_right _ _)
  · exact (hsz₁ φ hφ).trans (le_max_left _ _)

private theorem foldr_max_propSize (L : List (Proposition V)) :
    ∀ φ ∈ L, propSize φ ≤ L.foldr (fun ψ acc => max (propSize ψ) acc) 1 := by
  induction L with
  | nil => intro φ hφ; simp at hφ
  | cons ψ rest ih =>
    intro φ hφ
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact le_max_left _ _
    · exact (ih φ hφ).trans (le_max_right _ _)

/-- Schema instantiation producing a `FregeBounded` derivation with constant line count and linear
formula size in `M`. -/
theorem of_schema {k : ℕ} (S : Proposition (Fin k)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (f : Fin k → Proposition W) (M : ℕ),
      (∀ i, propSize (f i) ≤ M) → 1 ≤ M →
      FregeBounded Γ (S.subst f) n (M * B) := by
  obtain ⟨L₀, hL₀, hmem₀⟩ := frege_kalmar_complete hS
  let B := L₀.foldr (fun φ acc => max (propSize φ) acc) 1
  have hB : ∀ φ ∈ L₀, propSize φ ≤ B := foldr_max_propSize L₀
  refine ⟨L₀.length, B, fun Γ f M hM hM1 => ?_⟩
  have hproof : Frege.IsProof Γ (L₀.map (Proposition.subst f)) := by
    have h1 := frege_isProof_subst f hL₀
    simpa only [List.map_nil] using h1.mono (List.nil_subset _)
  refine ⟨L₀.map (Proposition.subst f), hproof, List.mem_map_of_mem hmem₀, by simp, ?_⟩
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
  exact (propSize_subst_le f M hM hM1 ψ).trans (Nat.mul_le_mul_left M (hB ψ hψ))

end FregeBounded

/-- Substitution tuple of length 1. -/
@[expose] def vec1 (A : Proposition W) : Fin 1 → Proposition W := fun _ => A

/-- Substitution tuple of length 2. -/
@[expose] def vec2 (A B : Proposition W) : Fin 2 → Proposition W
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Substitution tuple of length 3. -/
@[expose] def vec3 (A B C : Proposition W) : Fin 3 → Proposition W
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C

/-- Substitution tuple of length 4. -/
@[expose] def vec4 (A B C D : Proposition W) : Fin 4 → Proposition W
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C
  | ⟨3, _⟩ => D

/-- Substitution tuple of length 5. -/
@[expose] def vec5 (A B C D E : Proposition W) : Fin 5 → Proposition W
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C
  | ⟨3, _⟩ => D
  | ⟨4, _⟩ => E

/-- Schema helper: instantiate a 1-atom tautology `S` on formula `A`. -/
theorem frege_taut1 (S : Proposition (Fin 1)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A : Proposition W),
      FregeBounded Γ (S.subst (vec1 A)) n (propSize A * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A => h Γ (vec1 A) (propSize A) (fun _ => le_rfl) (one_le_propSize A)⟩

/-- Schema helper: instantiate a 2-atom tautology `S` on formulas `A, B`. -/
theorem frege_taut2 (S : Proposition (Fin 2)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A B' : Proposition W),
      FregeBounded Γ (S.subst (vec2 A B')) n (max (propSize A) (propSize B') * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' => h Γ (vec2 A B') (max (propSize A) (propSize B'))
    (fun i => match i with | ⟨0, _⟩ => le_max_left _ _ | ⟨1, _⟩ => le_max_right _ _)
    ((one_le_propSize A).trans (le_max_left _ _))⟩

/-- Schema helper: instantiate a 3-atom tautology `S` on formulas `A, B, C`. -/
theorem frege_taut3 (S : Proposition (Fin 3)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A B' C : Proposition W),
      FregeBounded Γ (S.subst (vec3 A B' C)) n
        (max (propSize A) (max (propSize B') (propSize C)) * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C => h Γ (vec3 A B' C)
    (max (propSize A) (max (propSize B') (propSize C)))
    (fun i => match i with
      | ⟨0, _⟩ => le_max_left _ _
      | ⟨1, _⟩ => (le_max_left _ _).trans (le_max_right _ _)
      | ⟨2, _⟩ => (le_max_right _ _).trans (le_max_right _ _))
    ((one_le_propSize A).trans (le_max_left _ _))⟩

/-- Schema helper: instantiate a 4-atom tautology `S` on formulas `A, B, C, D`. -/
theorem frege_taut4 (S : Proposition (Fin 4)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A B' C D : Proposition W),
      FregeBounded Γ (S.subst (vec4 A B' C D)) n
        (max (max (propSize A) (propSize B')) (max (propSize C) (propSize D)) * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D => h Γ (vec4 A B' C D)
    (max (max (propSize A) (propSize B')) (max (propSize C) (propSize D)))
    (fun i => match i with
      | ⟨0, _⟩ => (le_max_left _ _).trans (le_max_left _ _)
      | ⟨1, _⟩ => (le_max_right _ _).trans (le_max_left _ _)
      | ⟨2, _⟩ => (le_max_left _ _).trans (le_max_right _ _)
      | ⟨3, _⟩ => (le_max_right _ _).trans (le_max_right _ _))
    ((one_le_propSize A).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩

/-- Schema helper: instantiate a 5-atom tautology `S` on formulas `A, B, C, D, E`. -/
theorem frege_taut5 (S : Proposition (Fin 5)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (A B' C D E : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M → propSize D ≤ M → propSize E ≤ M →
      1 ≤ M → FregeBounded Γ (S.subst (vec5 A B' C D E)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E M hA hB hC hD hE hM1 => h Γ (vec5 A B' C D E) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD | ⟨4, _⟩ => hE)
    hM1⟩

end Papers.arxiv_2505_20069
