module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris-Jan Willemsen, Rob V. van
   Nieuwpoort, Ben van Werkhoven, "Efficient Construction of Large Search Spaces for
   Auto-Tuning", arXiv:2509.26253, https://arxiv.org/abs/2509.26253, DOI:
   https://doi.org/10.1145/3754598.3754601. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort

/-!
# Auto-Tuning Search Space Construction as a Constraint Satisfaction Problem

This module formalizes the foundational definitions of Floris-Jan Willemsen,
Rob V. van Nieuwpoort, and Ben van Werkhoven, *Efficient Construction of Large Search Spaces
for Auto-Tuning* (`arXiv:2509.26253`, ICPP '25), Sections 3 and 4.1–4.3.1 (`main.tex`:464–617):

- The CSP formalization `P = (X, D, C)` of an auto-tuning search space (`main.tex`:514–521),
  built directly on `Cslib.Logic.PL.Constraint` and `Cslib.Logic.PL.CSP` from `CslibFrontier`.
- The unconstrained Cartesian product (`main.tex`:464), the valid search space, the auto-tuning
  optimization objective `v⋆ = arg max_{v ∈ V} f(v)` (`main.tex`:523–529), and the exact
  reduction from per-variable-domain auto-tuning CSPs to uniform-domain `Cslib.Logic.PL.CSP`
  instances (connecting cardinality to `Cslib.Logic.PL.CSP.modelCountOn` and
  `Cslib.Logic.PL.CSP.modelCount`).
- Partial assignments, complete-scope constraint evaluation, the interface `IsSoundPartialChecker`
  for sound early-pruning constraint checkers, and constraint-count variable sorting
  `sortVariables` (`main.tex`:584, Algorithm 1 line 594).

All declarations live in `namespace Papers.arxiv_2509_26253` and are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2509_26253

open Cslib.Logic.PL

/-- An auto-tuning search space construction instance formalized as a Constraint Satisfaction
Problem `P = (X, D, C)` (`main.tex` §4.1, lines 514–521). The variable set `X` is modeled by a
type `V`, `dom x` is the finite domain `D_x` of legal values for parameter `x`, `constraints` is
a `Cslib.Logic.PL.CSP Rel V` list of constraints with explicit scopes, and `sem` interprets each
relation symbol on scoped value lists. -/
@[ext]
structure AutoTuningCSP (Rel V D : Type*) where
  /-- Finite domain of legal values for each tunable parameter. -/
  dom : V → Finset D
  /-- Finite list of constraints, each carrying its relation symbol and variable scope. -/
  constraints : CSP Rel V
  /-- Semantic interpretation of relation symbols on value tuples matching each scope. -/
  sem : Rel → List D → Bool

namespace AutoTuningCSP

variable {Rel V D : Type*}

/-- Replace the per-variable domains of an auto-tuning CSP while preserving its constraints
and semantics. -/
@[expose]
def withDomains (P : AutoTuningCSP Rel V D) (dom' : V → Finset D) : AutoTuningCSP Rel V D :=
  { P with dom := dom' }

/-- Replace the constraint list of an auto-tuning CSP while preserving its domains and
semantics. -/
@[expose]
def withConstraints (P : AutoTuningCSP Rel V D) (cs' : CSP Rel V) : AutoTuningCSP Rel V D :=
  { P with constraints := cs' }

@[simp]
theorem withDomains_dom (P : AutoTuningCSP Rel V D) (dom' : V → Finset D) :
    (P.withDomains dom').dom = dom' := rfl

@[simp]
theorem withDomains_constraints (P : AutoTuningCSP Rel V D) (dom' : V → Finset D) :
    (P.withDomains dom').constraints = P.constraints := rfl

@[simp]
theorem withDomains_sem (P : AutoTuningCSP Rel V D) (dom' : V → Finset D) :
    (P.withDomains dom').sem = P.sem := rfl

@[simp]
theorem withConstraints_dom (P : AutoTuningCSP Rel V D) (cs' : CSP Rel V) :
    (P.withConstraints cs').dom = P.dom := rfl

@[simp]
theorem withConstraints_constraints (P : AutoTuningCSP Rel V D) (cs' : CSP Rel V) :
    (P.withConstraints cs').constraints = cs' := rfl

@[simp]
theorem withConstraints_sem (P : AutoTuningCSP Rel V D) (cs' : CSP Rel V) :
    (P.withConstraints cs').sem = P.sem := rfl

/-- A total assignment `σ : V → D` is a valid configuration of `P` if `σ x ∈ P.dom x` for all
parameters `x` and all constraints in `P.constraints` evaluate to `true` (`main.tex`:521). -/
def IsValid (P : AutoTuningCSP Rel V D) (σ : V → D) : Prop :=
  (∀ x, σ x ∈ P.dom x) ∧ P.constraints.eval P.sem σ = true

/-- Characterization of valid configurations of an auto-tuning CSP. -/
theorem isValid_iff {P : AutoTuningCSP Rel V D} {σ : V → D} :
    P.IsValid σ ↔ (∀ x, σ x ∈ P.dom x) ∧ P.constraints.eval P.sem σ = true :=
  Iff.rfl

/-- Every valid configuration assigns each parameter a value in its finite domain. -/
theorem IsValid.mem_dom {P : AutoTuningCSP Rel V D} {σ : V → D} (h : P.IsValid σ) (x : V) :
    σ x ∈ P.dom x :=
  h.1 x

/-- Every valid configuration satisfies the CSP constraint list. -/
theorem IsValid.eval_eq_true {P : AutoTuningCSP Rel V D} {σ : V → D} (h : P.IsValid σ) :
    P.constraints.eval P.sem σ = true :=
  h.2

/-- Every valid configuration satisfies each individual constraint in `P.constraints`. -/
theorem IsValid.eval_constraint {P : AutoTuningCSP Rel V D} {σ : V → D} (h : P.IsValid σ)
    {c : Constraint Rel V} (hc : c ∈ P.constraints) :
    c.eval P.sem σ = true := by
  have hEval := h.2
  simp only [CSP.eval, List.all_eq_true] at hEval
  exact hEval c hc

/-- Relation symbol alphabet for reducing a per-variable-domain `AutoTuningCSP` to a
uniform-domain `Cslib.Logic.PL.CSP`: `Sum.inl x` encodes membership in `P.dom x`, and
`Sum.inr r` encodes original relation symbol `r`. -/
@[expose]
def uniformSem [DecidableEq D] (P : AutoTuningCSP Rel V D) : (V ⊕ Rel) → List D → Bool
  | Sum.inl x, [v] => decide (v ∈ P.dom x)
  | Sum.inl _, _ => false
  | Sum.inr r, vals => P.sem r vals

/-- Reduce an `AutoTuningCSP` with variable list `vars` to a uniform-domain `Cslib.Logic.PL.CSP`
by encoding per-variable domains as unary constraints (`main.tex` §4.1, lines 514–521). -/
@[expose]
def toUniformCSP (P : AutoTuningCSP Rel V D) (vars : List V) : CSP (V ⊕ Rel) V :=
  (vars.map fun x ↦ ⟨Sum.inl x, [x]⟩) ++ P.constraints.map fun c ↦ ⟨Sum.inr c.rel, c.scope⟩

/-- A uniform-domain CSP produced by `toUniformCSP` evaluates to `true` on `σ` iff `σ` is a
valid configuration of `P`, provided `vars` covers all parameters of `V`. -/
theorem eval_toUniformCSP_eq_true_iff [DecidableEq D] (P : AutoTuningCSP Rel V D) {vars : List V}
    (hcov : ∀ x : V, x ∈ vars) (σ : V → D) :
    (P.toUniformCSP vars).eval P.uniformSem σ = true ↔ P.IsValid σ := by
  simp only [toUniformCSP, CSP.eval, List.all_append, Bool.and_eq_true, List.all_map,
    List.all_eq_true, Function.comp_def, Constraint.eval, List.map_cons, List.map_nil,
    uniformSem, decide_eq_true_eq, isValid_iff]
  constructor
  · intro ⟨hdom, hcs⟩
    exact ⟨fun x ↦ hdom x (hcov x), hcs⟩
  · intro ⟨hdom, hcs⟩
    exact ⟨fun x _ ↦ hdom x, hcs⟩

section FiniteSpace

variable [Fintype V] [DecidableEq V]

/-- The unconstrained Cartesian product search space `∏ x, D_x` (`main.tex` §3, line 464). -/
def cartesianSpace (P : AutoTuningCSP Rel V D) : Finset (V → D) :=
  Fintype.piFinset P.dom

/-- Membership in the unconstrained Cartesian search space. -/
@[simp]
theorem mem_cartesianSpace {P : AutoTuningCSP Rel V D} {σ : V → D} :
    σ ∈ P.cartesianSpace ↔ ∀ x, σ x ∈ P.dom x :=
  Fintype.mem_piFinset

/-- The size of the unconstrained Cartesian search space is the product of domain sizes. -/
theorem card_cartesianSpace (P : AutoTuningCSP Rel V D) :
    P.cartesianSpace.card = ∏ x : V, (P.dom x).card :=
  Fintype.card_piFinset P.dom

/-- The unconstrained Cartesian space is nonempty iff every parameter domain is nonempty. -/
theorem cartesianSpace_nonempty_iff (P : AutoTuningCSP Rel V D) :
    P.cartesianSpace.Nonempty ↔ ∀ x, (P.dom x).Nonempty :=
  Fintype.piFinset_nonempty

/-- Shrinking parameter domains shrinks the unconstrained Cartesian search space. -/
theorem cartesianSpace_subset_of_dom_subset {P Q : AutoTuningCSP Rel V D}
    (h : ∀ x, P.dom x ⊆ Q.dom x) :
    P.cartesianSpace ⊆ Q.cartesianSpace :=
  Fintype.piFinset_subset P.dom Q.dom h

/-- The valid constrained search space `V(P)` obtained by filtering the Cartesian product by
all constraints (`main.tex` §3 line 465, §4.1 line 521). -/
def validSpace (P : AutoTuningCSP Rel V D) : Finset (V → D) :=
  P.cartesianSpace.filter (fun σ ↦ P.constraints.eval P.sem σ = true)

/-- Membership in `validSpace` is equivalent to `IsValid`. -/
@[simp]
theorem mem_validSpace_iff_isValid {P : AutoTuningCSP Rel V D} {σ : V → D} :
    σ ∈ P.validSpace ↔ P.IsValid σ := by
  simp only [validSpace, Finset.mem_filter, mem_cartesianSpace, isValid_iff]

/-- Explicit membership characterization for `validSpace`. -/
theorem mem_validSpace {P : AutoTuningCSP Rel V D} {σ : V → D} :
    σ ∈ P.validSpace ↔ (∀ x, σ x ∈ P.dom x) ∧ P.constraints.eval P.sem σ = true :=
  mem_validSpace_iff_isValid

/-- The valid search space is a subset of the unconstrained Cartesian product. -/
theorem validSpace_subset_cartesianSpace (P : AutoTuningCSP Rel V D) :
    P.validSpace ⊆ P.cartesianSpace :=
  Finset.filter_subset _ _

/-- The number of valid configurations never exceeds the Cartesian product size. -/
theorem card_validSpace_le_cartesianSpace (P : AutoTuningCSP Rel V D) :
    P.validSpace.card ≤ P.cartesianSpace.card :=
  Finset.card_le_card P.validSpace_subset_cartesianSpace

/-- In the absence of constraints, the valid search space equals the Cartesian product
(`main.tex` §3, line 464). -/
@[simp]
theorem validSpace_of_nil_constraints (P : AutoTuningCSP Rel V D) (h : P.constraints = []) :
    P.validSpace = P.cartesianSpace := by
  ext σ
  simp [validSpace, h, CSP.eval]

/-- Auto-tuning optimization objective (`main.tex` §4.1, lines 523–529): whenever the valid
search space is nonempty, any linearly ordered performance metric `perf` attains a maximum
configuration `vStar ∈ P.validSpace`. -/
theorem exists_optimal_config {α : Type*} [LinearOrder α] (P : AutoTuningCSP Rel V D)
    (perf : (V → D) → α) (hne : P.validSpace.Nonempty) :
    ∃ vStar ∈ P.validSpace, ∀ v ∈ P.validSpace, perf v ≤ perf vStar :=
  Finset.exists_max_image P.validSpace perf hne

/-- When all domains are `Finset.univ`, the size of `validSpace` equals the upstream
`Cslib.Logic.PL.CSP.modelCountOn` on `Finset.univ`. -/
theorem validSpace_card_eq_modelCountOn [Fintype D] [Inhabited D] (P : AutoTuningCSP Rel V D)
    (hdom : ∀ x, P.dom x = Finset.univ) :
    P.validSpace.card = P.constraints.modelCountOn P.sem Finset.univ := by
  classical
  let e : (V → D) ≃ (↥(Finset.univ : Finset V) → D) :=
    { toFun := fun σ x ↦ σ x.1
      invFun := fun τ x ↦ τ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [validSpace, CSP.modelCountOn]
  refine Finset.card_equiv e fun σ ↦ ?_
  simp only [Finset.mem_filter, mem_cartesianSpace, hdom, Finset.mem_univ, implies_true, true_and]
  refine Eq.congr_left ?_
  refine CSP.eval_congr fun v _ ↦ ?_
  simp [e]

/-- The occurring variables of `P.toUniformCSP vars` cover all of `V` whenever `vars` does. -/
theorem vars_toUniformCSP_toFinset (P : AutoTuningCSP Rel V D) {vars : List V}
    (hcov : ∀ x : V, x ∈ vars) :
    (P.toUniformCSP vars).vars.toFinset = Finset.univ := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true, CSP.vars, toUniformCSP,
    List.flatMap_append, List.mem_append, List.flatMap_map, List.mem_flatMap]
  exact Or.inl ⟨x, hcov x, List.mem_singleton_self x⟩

/-- Exact cardinality preservation under the reduction `toUniformCSP`: for any finite inhabited
ambient value type `D`, the valid search space cardinality of `P` equals the upstream
`Cslib.Logic.PL.CSP.modelCount` of `P.toUniformCSP vars`. -/
theorem validSpace_card_eq_modelCount_toUniformCSP [DecidableEq D] [Fintype D] [Inhabited D]
    (P : AutoTuningCSP Rel V D) {vars : List V} (hcov : ∀ x : V, x ∈ vars) :
    P.validSpace.card = (P.toUniformCSP vars).modelCount P.uniformSem := by
  classical
  rw [CSP.modelCount, P.vars_toUniformCSP_toFinset hcov, CSP.modelCountOn]
  let e : (V → D) ≃ (↥(Finset.univ : Finset V) → D) :=
    { toFun := fun σ x ↦ σ x.1
      invFun := fun τ x ↦ τ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Finset.card_equiv e fun σ ↦ ?_
  simp only [mem_validSpace_iff_isValid, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← P.eval_toUniformCSP_eq_true_iff hcov σ]
  refine Eq.congr_left ?_
  refine CSP.eval_congr fun v _ ↦ ?_
  simp [e]

/-- Exact satisfiability equivalence under `toUniformCSP`: `P.validSpace` is nonempty iff the
reduced `Cslib.Logic.PL.CSP` instance is satisfiable in `CslibFrontier`. -/
theorem validSpace_nonempty_iff_satisfiable_toUniformCSP [DecidableEq D]
    (P : AutoTuningCSP Rel V D) {vars : List V} (hcov : ∀ x : V, x ∈ vars) :
    P.validSpace.Nonempty ↔ (P.toUniformCSP vars).Satisfiable P.uniformSem := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (P.eval_toUniformCSP_eq_true_iff hcov σ).mpr (mem_validSpace_iff_isValid.mp hσ)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, mem_validSpace_iff_isValid.mpr ((P.eval_toUniformCSP_eq_true_iff hcov σ).mp hσ)⟩

end FiniteSpace

end AutoTuningCSP

/-! ### Partial Assignments and Sound Partial Constraint Checkers -/

/-- A partial variable assignment mapping each parameter to `some v` if assigned or `none` if
unassigned (`main.tex` Algorithm 1, line 593). -/
abbrev PartialAssign (V D : Type*) : Type _ := V → Option D

/-- The empty partial assignment leaving every parameter unassigned. -/
@[expose]
def emptyAssign {V D : Type*} : PartialAssign V D := fun _ ↦ none

/-- Embed a total assignment `σ : V → D` as a completely defined partial assignment. -/
@[expose]
def toPartial {V D : Type*} (σ : V → D) : PartialAssign V D := fun x ↦ some (σ x)

@[simp]
theorem emptyAssign_apply {V D : Type*} (x : V) :
    (emptyAssign : PartialAssign V D) x = none := rfl

@[simp]
theorem toPartial_apply {V D : Type*} (σ : V → D) (x : V) :
    toPartial σ x = some (σ x) := rfl

/-- Embedding total assignments into partial assignments is injective. -/
theorem toPartial_injective {V D : Type*} :
    Function.Injective (toPartial : (V → D) → PartialAssign V D) := by
  intro σ τ h
  funext x
  exact Option.some.inj (congrFun h x)

/-- Total assignment `σ` extends partial assignment `A` if `σ` agrees with `A` on every
assigned parameter. -/
def Extends {V D : Type*} (A : PartialAssign V D) (σ : V → D) : Prop :=
  ∀ x v, A x = some v → σ x = v

/-- Projection lemma for `Extends`. -/
theorem Extends.apply {V D : Type*} {A : PartialAssign V D} {σ : V → D}
    (h : Extends A σ) {x : V} {v : D} (hx : A x = some v) : σ x = v :=
  h x v hx

/-- Characterization of `Extends`. -/
theorem extends_iff {V D : Type*} {A : PartialAssign V D} {σ : V → D} :
    Extends A σ ↔ ∀ x v, A x = some v → σ x = v :=
  Iff.rfl

/-- Every total assignment extends the empty partial assignment. -/
@[simp]
theorem extends_emptyAssign {V D : Type*} (σ : V → D) :
    Extends (emptyAssign : PartialAssign V D) σ := by
  intro x v h
  cases h

/-- A total assignment extends `toPartial τ` iff it equals `τ`. -/
@[simp]
theorem extends_toPartial_iff {V D : Type*} {τ σ : V → D} :
    Extends (toPartial τ) σ ↔ σ = τ := by
  constructor
  · intro h
    funext x
    exact h x (τ x) rfl
  · rintro rfl x v hv
    exact Option.some.inj hv

/-- Updating an unassigned variable `x` with `some v` is extended by `σ` iff `σ` extends `A`
and maps `x` to `v`. -/
theorem extends_update_some_of_none {V D : Type*} [DecidableEq V] {A : PartialAssign V D}
    {x : V} (hx : A x = none) (v : D) {σ : V → D} :
    Extends (Function.update A x (some v)) σ ↔ Extends A σ ∧ σ x = v := by
  constructor
  · intro h
    refine ⟨fun y w hy ↦ ?_, h x v (by simp)⟩
    have hne : y ≠ x := by
      rintro rfl
      rw [hx] at hy
      cases hy
    exact h y w (by simp [hne, hy])
  · rintro ⟨hA, hσ⟩ y w hy
    by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self, Option.some.injEq] at hy
      exact hy ▸ hσ
    · simp only [Function.update_of_ne hyx] at hy
      exact hA y w hy

/-- A partial assignment `A` is domain-valid with respect to `dom` if every assigned value lies
in its parameter's finite domain. -/
def IsDomainValid {V D : Type*} (dom : V → Finset D) (A : PartialAssign V D) : Prop :=
  ∀ x v, A x = some v → v ∈ dom x

/-- Projection lemma for `IsDomainValid`. -/
theorem IsDomainValid.apply {V D : Type*} {dom : V → Finset D} {A : PartialAssign V D}
    (h : IsDomainValid dom A) {x : V} {v : D} (hx : A x = some v) : v ∈ dom x :=
  h x v hx

/-- The empty partial assignment is trivially domain-valid. -/
@[simp]
theorem isDomainValid_emptyAssign {V D : Type*} (dom : V → Finset D) :
    IsDomainValid dom (emptyAssign : PartialAssign V D) := by
  intro x v h
  cases h

/-- Domain validity of a total assignment embedded via `toPartial`. -/
theorem isDomainValid_toPartial_iff {V D : Type*} {dom : V → Finset D} {σ : V → D} :
    IsDomainValid dom (toPartial σ) ↔ ∀ x, σ x ∈ dom x := by
  constructor
  · intro h x
    exact h x (σ x) rfl
  · intro h x v hv
    exact Option.some.inj hv ▸ h x

/-- Assigning an in-domain value `v ∈ dom x` preserves domain validity. -/
theorem isDomainValid_update_some {V D : Type*} [DecidableEq V] {dom : V → Finset D}
    {A : PartialAssign V D} (hA : IsDomainValid dom A) {x : V} {v : D} (hv : v ∈ dom x) :
    IsDomainValid dom (Function.update A x (some v)) := by
  intro y w hy
  by_cases hyx : y = x
  · subst hyx
    simp only [Function.update_self, Option.some.injEq] at hy
    exact hy ▸ hv
  · simp only [Function.update_of_ne hyx] at hy
    exact hA y w hy

/-- Partial evaluation of a single constraint `c`: if every variable in `c.scope` is assigned in
`A`, evaluate `sem c.rel` on the assigned tuple; otherwise return `true` (cannot reject yet;
`main.tex` §4.2, line 565). -/
@[expose]
def evalPartialConstraint {Rel V D : Type*} (sem : Rel → List D → Bool) (A : PartialAssign V D)
    (c : Constraint Rel V) : Bool :=
  match c.scope.mapM A with
  | some vals => sem c.rel vals
  | none => true

/-- On a total assignment `toPartial σ`, `evalPartialConstraint` equals `Constraint.eval`. -/
@[simp]
theorem evalPartialConstraint_toPartial {Rel V D : Type*} (sem : Rel → List D → Bool)
    (σ : V → D) (c : Constraint Rel V) :
    evalPartialConstraint sem (toPartial σ) c = c.eval sem σ := by
  have hmap : ∀ xs : List V, xs.mapM (toPartial σ) = some (xs.map σ) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [List.mapM_cons, toPartial, ih]
  simp [evalPartialConstraint, hmap, Constraint.eval]

/-- If `c.scope.mapM A = some vals` and `σ` extends `A`, then `vals = c.scope.map σ`. -/
theorem list_mapM_eq_some_of_extends {V D : Type*} {A : PartialAssign V D} {σ : V → D}
    (hExt : Extends A σ) :
    ∀ {xs : List V} {vals : List D}, xs.mapM A = some vals → vals = xs.map σ
  | [], _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    exact h.symm
  | x :: xs, vals, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨v, hv, rest, hrest, hcons⟩
    simp only [pure, Option.some.injEq] at hcons
    rw [← hcons, List.map_cons, hExt x v hv, list_mapM_eq_some_of_extends hExt hrest]

/-- If `σ` extends `A` and satisfies `c`, then partial evaluation of `c` on `A` succeeds. -/
theorem evalPartialConstraint_of_extends {Rel V D : Type*} {sem : Rel → List D → Bool}
    {A : PartialAssign V D} {σ : V → D} (hExt : Extends A σ) {c : Constraint Rel V}
    (hc : c.eval sem σ = true) :
    evalPartialConstraint sem A c = true := by
  unfold evalPartialConstraint
  cases h : c.scope.mapM A with
  | none => rfl
  | some vals =>
    rw [list_mapM_eq_some_of_extends hExt h]
    exact hc

/-- If every variable in `c.scope` is assigned in `A` and `σ` extends `A`, then
`evalPartialConstraint sem A c = c.eval sem σ`. -/
theorem evalPartialConstraint_eq_of_assigned {Rel V D : Type*} {sem : Rel → List D → Bool}
    {A : PartialAssign V D} {σ : V → D} (hExt : Extends A σ) {c : Constraint Rel V}
    (hAss : ∀ x ∈ c.scope, (A x).isSome) :
    evalPartialConstraint sem A c = c.eval sem σ := by
  have hmap : ∀ xs : List V, (∀ x ∈ xs, (A x).isSome) → xs.mapM A = some (xs.map σ) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx : (A x).isSome := hxs x (List.mem_cons_self)
      rcases Option.isSome_iff_exists.mp hx with ⟨v, hv⟩
      have htail := ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
      simp only [List.mapM_cons, hv, htail, bind, Option.bind_some, pure,
        Option.some.injEq, List.map_cons, List.cons.injEq, and_true]
      exact (hExt x v hv).symm
  simp [evalPartialConstraint, hmap c.scope hAss, Constraint.eval]

/-- If some variable in `c.scope` is unassigned in `A`, partial evaluation returns `true`. -/
theorem evalPartialConstraint_eq_true_of_unassigned {Rel V D : Type*}
    {sem : Rel → List D → Bool} {A : PartialAssign V D} {c : Constraint Rel V} {x : V}
    (hx : x ∈ c.scope) (hAx : A x = none) :
    evalPartialConstraint sem A c = true := by
  have hmapNone : ∀ {xs : List V}, x ∈ xs → xs.mapM A = none := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons y ys ih =>
      rcases List.mem_cons.mp hxs with rfl | hys
      · simp [List.mapM_cons, hAx]
      · simp only [List.mapM_cons]
        cases hAy : A y with
        | none => simp
        | some _ => simp [ih hys]
  simp [evalPartialConstraint, hmapNone hx]

/-- Standard complete-scope partial constraint checker: evaluates every constraint in `F` whose
entire scope has been assigned under `A` (`main.tex` Algorithm 1 line 609, §4.2 line 565). -/
@[expose]
def checkCompleteScopes {Rel V D : Type*} (sem : Rel → List D → Bool) (F : CSP Rel V)
    (A : PartialAssign V D) : Bool :=
  F.all (evalPartialConstraint sem A)

/-- Characterization of when `checkCompleteScopes` accepts a partial assignment `A`. -/
theorem checkCompleteScopes_eq_true_iff {Rel V D : Type*} {sem : Rel → List D → Bool}
    {F : CSP Rel V} {A : PartialAssign V D} :
    checkCompleteScopes sem F A = true ↔ ∀ c ∈ F, evalPartialConstraint sem A c = true := by
  simp only [checkCompleteScopes, List.all_eq_true]

/-- On a total assignment, `checkCompleteScopes` agrees exactly with `CSP.eval`. -/
@[simp]
theorem checkCompleteScopes_toPartial {Rel V D : Type*} (sem : Rel → List D → Bool)
    (F : CSP Rel V) (σ : V → D) :
    checkCompleteScopes sem F (toPartial σ) = F.eval sem σ := by
  simp only [checkCompleteScopes, CSP.eval]
  congr 1
  funext c
  exact evalPartialConstraint_toPartial sem σ c

/-- If `σ` extends `A` and satisfies all constraints in `F`, then `checkCompleteScopes` accepts
`A`. -/
theorem checkCompleteScopes_of_extends {Rel V D : Type*} {sem : Rel → List D → Bool}
    {F : CSP Rel V} {A : PartialAssign V D} {σ : V → D} (hExt : Extends A σ)
    (hF : F.eval sem σ = true) :
    checkCompleteScopes sem F A = true := by
  simp only [CSP.eval, List.all_eq_true] at hF
  simp only [checkCompleteScopes, List.all_eq_true]
  intro c hc
  exact evalPartialConstraint_of_extends hExt (hF c hc)

/-- If every constraint has nonempty scope, `checkCompleteScopes` accepts `emptyAssign`. -/
theorem checkCompleteScopes_emptyAssign_of_nonempty_scope {Rel V D : Type*}
    (sem : Rel → List D → Bool) {F : CSP Rel V} (hne : ∀ c ∈ F, c.scope ≠ []) :
    checkCompleteScopes sem F emptyAssign = true := by
  simp only [checkCompleteScopes, List.all_eq_true]
  intro c hc
  cases hs : c.scope with
  | nil => exact absurd hs (hne c hc)
  | cons x xs =>
    simp [evalPartialConstraint, hs, List.mapM_cons, emptyAssign]

/-- A partial constraint checker `check` is sound for an auto-tuning CSP `P` if:
1. on every domain-valid total assignment `σ`, `check (toPartial σ)` agrees with `P.constraints`,
2. every partial assignment `A` extending to a valid solution `σ` is accepted by `check`
   (sound early pruning, covering generic complete-scope checking as well as specialized
   forward-pruning constraints such as `MinProd`, `MaxProd`, `MinSum`, `MaxSum`). -/
structure IsSoundPartialChecker {Rel V D : Type*}
    (P : AutoTuningCSP Rel V D) (check : PartialAssign V D → Bool) : Prop where
  /-- Exact agreement with constraint evaluation on all domain-valid total assignments. -/
  complete_agree : ∀ σ : V → D, (∀ x, σ x ∈ P.dom x) →
    check (toPartial σ) = P.constraints.eval P.sem σ
  /-- Never prunes a partial assignment that admits a valid total completion. -/
  sound_prune : ∀ (A : PartialAssign V D) (σ : V → D),
    Extends A σ → P.IsValid σ → check A = true

/-- Complete-scope checking is a sound partial checker for every auto-tuning CSP. -/
theorem checkCompleteScopes_isSound {Rel V D : Type*} (P : AutoTuningCSP Rel V D) :
    IsSoundPartialChecker P (checkCompleteScopes P.sem P.constraints) where
  complete_agree σ _ := checkCompleteScopes_toPartial P.sem P.constraints σ
  sound_prune _ _ hExt hVal := checkCompleteScopes_of_extends hExt hVal.eval_eq_true

/-- Conjoining a sound partial checker with any sound pruning predicate yields a sound partial
checker (models combining generic constraints with specialized forward-pruning checks). -/
theorem IsSoundPartialChecker.strengthen {Rel V D : Type*} {P : AutoTuningCSP Rel V D}
    {check : PartialAssign V D → Bool} (hCheck : IsSoundPartialChecker P check)
    {prune : PartialAssign V D → Bool}
    (hPrune : ∀ (A : PartialAssign V D) (σ : V → D), Extends A σ → P.IsValid σ → prune A = true) :
    IsSoundPartialChecker P (fun A ↦ check A && prune A) where
  complete_agree σ hdom := by
    by_cases hEval : P.constraints.eval P.sem σ = true
    · have hVal : P.IsValid σ := ⟨hdom, hEval⟩
      have h1 : check (toPartial σ) = true := (hCheck.complete_agree σ hdom).trans hEval
      have h2 : prune (toPartial σ) = true := hPrune (toPartial σ) σ (by simp) hVal
      simp [h1, h2, hEval]
    · have hFalse : P.constraints.eval P.sem σ = false := Bool.eq_false_iff.mpr hEval
      have h1 : check (toPartial σ) = false := (hCheck.complete_agree σ hdom).trans hFalse
      simp [h1, hFalse]
  sound_prune A σ hExt hVal := by
    simp [hCheck.sound_prune A σ hExt hVal, hPrune A σ hExt hVal]

/-- The conjunction of two sound partial checkers for `P` is again a sound partial checker. -/
theorem IsSoundPartialChecker.and {Rel V D : Type*} {P : AutoTuningCSP Rel V D}
    {check₁ check₂ : PartialAssign V D → Bool}
    (h₁ : IsSoundPartialChecker P check₁) (h₂ : IsSoundPartialChecker P check₂) :
    IsSoundPartialChecker P (fun A ↦ check₁ A && check₂ A) :=
  h₁.strengthen h₂.sound_prune

/-! ### Variable Ordering by Constraint Involvement -/

/-- The number of constraints in `F` whose scope contains parameter `x`
(`main.tex` §4.3.1 line 584, Algorithm 1 line 594). -/
@[expose]
def constraintCount {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) (x : V) : ℕ :=
  F.countP (fun c ↦ decide (x ∈ c.scope))

/-- Sort a list of parameters in descending order of the number of constraints involving each
parameter (`SortVariables(X)` in Algorithm 1, line 594). -/
@[expose]
def sortVariables {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) (vars : List V) : List V :=
  vars.mergeSort (fun x y ↦ decide (constraintCount F y ≤ constraintCount F x))

/-- `sortVariables` is a permutation of its input variable list. -/
theorem sortVariables_perm {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) (vars : List V) :
    (sortVariables F vars).Perm vars :=
  List.mergeSort_perm vars _

/-- `sortVariables` preserves duplicate-freeness of the variable list. -/
theorem sortVariables_nodup {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) {vars : List V}
    (h : vars.Nodup) :
    (sortVariables F vars).Nodup :=
  (sortVariables_perm F vars).nodup_iff.mpr h

/-- Membership is preserved by `sortVariables`. -/
@[simp]
theorem mem_sortVariables {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) {vars : List V} {x : V} :
    x ∈ sortVariables F vars ↔ x ∈ vars :=
  (sortVariables_perm F vars).mem_iff

/-- `sortVariables` orders variables in non-increasing order of `constraintCount`. -/
theorem sortVariables_pairwise {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) (vars : List V) :
    (sortVariables F vars).Pairwise (fun x y ↦ constraintCount F y ≤ constraintCount F x) := by
  have hPw := List.pairwise_mergeSort
    (le := fun x y : V ↦ decide (constraintCount F y ≤ constraintCount F x))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (by
      intro a b
      by_cases h : constraintCount F b ≤ constraintCount F a
      · simp [h]
      · simp [Nat.le_of_not_le h])
    vars
  exact hPw.imp (by intro a b h; exact of_decide_eq_true h)

end Papers.arxiv_2509_26253
