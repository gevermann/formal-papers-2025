module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Waldinger, "Automating the
   Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis",
   arXiv:2508.11136, https://arxiv.org/abs/2508.11136. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11136.SyntaxModels

/-!
# Deductive Program Synthesis and Deductive Tableaus

This module formalizes the deductive program synthesis calculus and tableau soundness rules from
Richard Waldinger, *"Automating the Derivation of Unification Algorithms: A Case Study in
Deductive Program Synthesis"* (`arXiv:2508.11136`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_11136.Spec`, `Papers.arxiv_2508_11136.ProgramSatisfies`,
  `Papers.arxiv_2508_11136.TableauRow`, `Papers.arxiv_2508_11136.AllowableOutput`,
  `Papers.arxiv_2508_11136.IsCorrectInModel`, `Papers.arxiv_2508_11136.IsCorrect`:
  declarative synthesis specifications, deductive tableaus, allowable outputs, and tableau
  correctness, together with duality, splitting, instance/permutation invariance, orphaned output
  elimination, valid-formula introduction, initial tableau correctness, and final program
  extraction.
* Resolution and replacement soundness theorems (`goalGoalResolution_allowableOutput`,
  `assertionAssertionResolution_allowableOutput`, `assertionGoalResolution_allowableOutput`,
  `equivReplacement_left_allowableOutput`, `equivReplacement_right_allowableOutput`,
  `eqReplacement_left_allowableOutput`, `eqReplacement_right_allowableOutput`) covering all
  present and missing output-entry combinations, plus well-founded inductive tableau assertions
  (`inductiveAssertion_preserves_isCorrectInModel`) and recursive program synthesis
  (`wellFounded_recursive_synthesis`).

## Source correspondence

* Specifications, Primitive Symbols, Programs, and Deductive Tableaus:
  `unify.tex`, lines 1461–1759 (`def:tab-allow-out`,
  `def:tab-correct`, `def:tab-corr-th`, `def:tr-pres-coff`, `prop:tab-dual`,
  `rul:tab-impl-spl`, `rul:tab-and-spl`, `rul:tab-or-spl`, `prop:tab-inst`, `prop:tab-orph`,
  `prop:tab-valid-into`, `def:tab-init-row`, `def:tab-fin-row`, `def:tab-fin-prog`).
* Case Analysis, Resolution, and Equivalence/Equality Replacement Rules:
  `unify.tex`, lines 1761–2235 (`rule:tab-res-GG`,
  missing-output resolution, `rule:tab-res-AA`, `rule:tab-res-AG`, `rule:tab-equiv-AG`,
  `rule:tab-eql-AG`).
* Mathematical Induction and Recursive Program Formation:
  `unify.tex`, lines 2236–2286 (`ass:ind-hyp`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe uC uF uR uV uM

/-! ### 3. Specifications, Programs, and Deductive Tableaus -/

/-- Declarative synthesis specification `f(a) ⟸ find Z such that Q[a, Z]`, where `outVar` (`Z`)
is the sole variable allowed to occur in `ioCond` (input parameters `a` are constants of `L`). -/
structure Spec (L : Signature.{uC, uF, uR}) (V : Type uV) where
  /-- Output variable `Z` representing the value to be computed. -/
  outVar : V
  /-- Input-output relation formula `Q[a, Z]`. -/
  ioCond : SynFormula L V
  /-- No variable other than `outVar` occurs in `ioCond`. -/
  freeVars_subset : ioCond.freeVars ⊆ {outVar}

/-- A term `t` satisfies `spec` in theory `T` with respect to primitive specification `prim` if
`t` is primitive and `Q[a, t]` holds in every model of `T` across all valuations. -/
def ProgramSatisfies {L : Signature.{uC, uF, uR}} {V : Type uV}
    (T : Theory L V) (prim : PrimitiveSpec L) (spec : Spec L V) (t : SynTerm L V) : Prop :=
  t.IsPrimitive prim ∧
    ∀ M : Interp.{uC, uF, uR, uM} L, ModelsTheory M T → ∀ ρ : V → M.Carrier,
      M.Holds ρ (spec.ioCond.apply (TermSubst.single spec.outVar t))

/-- Column polarity of a row in a deductive tableau. -/
inductive RowKind : Type
  /-- Assertion row (left column). -/
  | assertion
  /-- Goal row (middle column). -/
  | goal
  deriving DecidableEq

/-- A single row of a deductive tableau: an assertion or goal formula paired with an optional
output term entry. -/
structure TableauRow (L : Signature.{uC, uF, uR}) (V : Type uV) where
  /-- Whether the row is an assertion or a goal. -/
  kind : RowKind
  /-- Formula occupying the assertion or goal column. -/
  formula : SynFormula L V
  /-- Optional output term occupying the `f(a)` column. -/
  output : Option (SynTerm L V)

/-- Construct an assertion row with formula `A` and optional output `out`. -/
def assertionRow {L : Signature.{uC, uF, uR}} {V : Type uV}
    (A : SynFormula L V) (out : Option (SynTerm L V)) : TableauRow L V :=
  ⟨.assertion, A, out⟩

/-- Construct a goal row with formula `G` and optional output `out`. -/
def goalRow {L : Signature.{uC, uF, uR}} {V : Type uV}
    (G : SynFormula L V) (out : Option (SynTerm L V)) : TableauRow L V :=
  ⟨.goal, G, out⟩

/-- Apply a proper substitution `θ` to both the formula and optional output of a tableau row. -/
def TableauRow.apply {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) (θ : TermSubst L V) : TableauRow L V :=
  ⟨row.kind, row.formula.apply θ, row.output.map (·.apply θ)⟩

/-- Free variables occurring anywhere in a tableau row (formula and optional output). -/
def TableauRow.freeVars {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) : Set V :=
  match row.output with
  | some t => row.formula.freeVars ∪ t.freeVars
  | none => row.formula.freeVars

/-- Every tableau row contains only finitely many variables. -/
theorem TableauRow.finite_freeVars {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) : row.freeVars.Finite := by
  cases h : row.output with
  | none => simpa [TableauRow.freeVars, h] using row.formula.finite_freeVars
  | some t =>
      simpa [TableauRow.freeVars, h] using row.formula.finite_freeVars.union t.finite_freeVars

/-- Applying the empty substitution leaves a tableau row unchanged. -/
@[simp]
theorem TableauRow.apply_empty {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) : row.apply .empty = row := by
  rcases row with ⟨k, F, _ | t⟩ <;> simp [TableauRow.apply]

/-- Sequential application of substitutions to a tableau row composes via `TermSubst.comp`. -/
@[simp]
theorem TableauRow.apply_comp {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) (θ₁ θ₂ : TermSubst L V) :
    (row.apply θ₁).apply θ₂ = row.apply (θ₁.comp θ₂) := by
  rcases row with ⟨k, F, _ | t⟩ <;> simp [TableauRow.apply]

/-- Free variables of an instantiated tableau row. -/
theorem TableauRow.freeVars_apply {L : Signature.{uC, uF, uR}} {V : Type uV}
    (row : TableauRow L V) (θ : TermSubst L V) :
    (row.apply θ).freeVars = ⋃ x ∈ row.freeVars, (θ x).freeVars := by
  rcases row with ⟨k, F, _ | t⟩
  · simp [TableauRow.apply, TableauRow.freeVars, SynFormula.freeVars_apply]
  · ext y
    simp only [TableauRow.apply, Option.map_some, TableauRow.freeVars,
      SynFormula.freeVars_apply, SynTerm.freeVars_apply, Set.mem_union, Set.mem_iUnion,
      exists_prop]
    aesop

/-- Any two tableau rows can be standardized apart via a permutation substitution when `V` is
infinite. -/
theorem TableauRow.exists_standardizeApart {L : Signature.{uC, uF, uR}} {V : Type uV}
    [Infinite V] (r₁ r₂ : TableauRow L V) :
    ∃ π : TermSubst L V, π.IsPermutation ∧ Disjoint r₁.freeVars (r₂.apply π).freeVars := by
  rcases TermSubst.exists_permutation_disjoint_sets (L := L) r₁.finite_freeVars
    r₂.finite_freeVars with ⟨π, hπ, hdisj⟩
  exact ⟨π, hπ, by rwa [TableauRow.freeVars_apply]⟩

/-- A deductive tableau is a set of assertion and goal rows. -/
abbrev Tableau (L : Signature.{uC, uF, uR}) (V : Type uV) : Type (max uC uF uR uV) :=
  Set (TableauRow L V)

section TableauSemantics

variable {L : Signature.{uC, uF, uR}} {V : Type uV}

/-- Row-level witness condition for `AllowableOutput` in interpretation `M` under valuation `ρ`. -/
def RowAllows (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (row : TableauRow L V)
    (u : SynTerm L V) : Prop :=
  ∃ θ : TermSubst L V,
    ((row.kind = .goal ∧ M.Holds ρ (row.formula.apply θ)) ∨
      (row.kind = .assertion ∧ ¬ M.Holds ρ (row.formula.apply θ))) ∧
    match row.output with
    | some tᵢ => M.eval ρ u = M.eval ρ (tᵢ.apply θ)
    | none => True

/-- Characterization of `RowAllows` on a goal row. -/
@[simp]
theorem rowAllows_goalRow (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (G : SynFormula L V) (out : Option (SynTerm L V)) (u : SynTerm L V) :
    RowAllows M ρ (goalRow G out) u ↔
      ∃ θ : TermSubst L V, M.Holds ρ (G.apply θ) ∧
        match out with
        | some tᵢ => M.eval ρ u = M.eval ρ (tᵢ.apply θ)
        | none => True := by
  simp [RowAllows, goalRow]

/-- Characterization of `RowAllows` on an assertion row. -/
@[simp]
theorem rowAllows_assertionRow (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (A : SynFormula L V) (out : Option (SynTerm L V)) (u : SynTerm L V) :
    RowAllows M ρ (assertionRow A out) u ↔
      ∃ θ : TermSubst L V, ¬ M.Holds ρ (A.apply θ) ∧
        match out with
        | some tᵢ => M.eval ρ u = M.eval ρ (tᵢ.apply θ)
        | none => True := by
  simp [RowAllows, assertionRow]

/-- Term `u` is an allowable output of tableau `tab` in `(M, ρ)` (`def:tab-allow-out`) if `u` is
primitive and allowed by at least one row of `tab`. -/
def AllowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (u : SynTerm L V) : Prop :=
  u.IsPrimitive prim ∧ ∃ row ∈ tab, RowAllows M ρ row u

/-- Unfolding characterization of `AllowableOutput`. -/
@[grind =]
theorem allowableOutput_iff (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (u : SynTerm L V) :
    AllowableOutput prim M ρ tab u ↔ u.IsPrimitive prim ∧ ∃ row ∈ tab, RowAllows M ρ row u :=
  Iff.rfl

/-- Monotonicity of `AllowableOutput` with respect to tableau inclusion. -/
theorem AllowableOutput.mono {prim : PrimitiveSpec L} {M : Interp.{uC, uF, uR, uM} L}
    {ρ : V → M.Carrier} {tab₁ tab₂ : Tableau L V} {u : SynTerm L V} (hsub : tab₁ ⊆ tab₂)
    (h : AllowableOutput prim M ρ tab₁ u) : AllowableOutput prim M ρ tab₂ u :=
  ⟨h.1, let ⟨r, hr, hallow⟩ := h.2; ⟨r, hsub hr, hallow⟩⟩

/-- Tableau `tab` satisfies the correctness condition (`def:tab-correct`) in model `M` for `spec`
if every allowable output `u` satisfies `Q[a, u]`. -/
def IsCorrectInModel (prim : PrimitiveSpec L) (spec : Spec L V)
    (M : Interp.{uC, uF, uR, uM} L) (tab : Tableau L V) : Prop :=
  ∀ (ρ : V → M.Carrier) (u : SynTerm L V), AllowableOutput prim M ρ tab u →
    M.Holds ρ (spec.ioCond.apply (TermSubst.single spec.outVar u))

/-- Tableau `tab` is correct (`def:tab-corr-th`) for theory `T` and specification `spec` if it
satisfies `IsCorrectInModel` in every model of `T`. -/
def IsCorrect (T : Theory L V) (prim : PrimitiveSpec L) (spec : Spec L V)
    (tab : Tableau L V) : Prop :=
  ∀ M : Interp.{uC, uF, uR, uM} L, ModelsTheory M T → IsCorrectInModel prim spec M tab

/-- Any transformation shrinking or preserving `AllowableOutput` preserves `IsCorrectInModel`. -/
theorem isCorrectInModel_of_allowableOutput_imp {prim : PrimitiveSpec L} {spec : Spec L V}
    {M : Interp.{uC, uF, uR, uM} L} {tab₁ tab₂ : Tableau L V}
    (himp : ∀ ρ u, AllowableOutput prim M ρ tab₂ u → AllowableOutput prim M ρ tab₁ u)
    (hcorr : IsCorrectInModel prim spec M tab₁) : IsCorrectInModel prim spec M tab₂ :=
  fun ρ u hu ↦ hcorr ρ u (himp ρ u hu)

/-- Any transformation preserving `AllowableOutput` preserves `IsCorrectInModel` (`⇔`). -/
theorem isCorrectInModel_iff_of_allowableOutput_iff {prim : PrimitiveSpec L} {spec : Spec L V}
    {M : Interp.{uC, uF, uR, uM} L} {tab₁ tab₂ : Tableau L V}
    (hiff : ∀ ρ u, AllowableOutput prim M ρ tab₁ u ↔ AllowableOutput prim M ρ tab₂ u) :
    IsCorrectInModel prim spec M tab₁ ↔ IsCorrectInModel prim spec M tab₂ :=
  ⟨isCorrectInModel_of_allowableOutput_imp fun ρ u ↦ (hiff ρ u).mpr,
    isCorrectInModel_of_allowableOutput_imp fun ρ u ↦ (hiff ρ u).mp⟩

/-- Any transformation shrinking or preserving `AllowableOutput` in all models of `T` preserves
`IsCorrect`. -/
theorem isCorrect_of_allowableOutput_imp {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab₁ tab₂ : Tableau L V}
    (himp : ∀ (M : Interp.{uC, uF, uR, uM} L), ModelsTheory M T → ∀ ρ u,
      AllowableOutput prim M ρ tab₂ u → AllowableOutput prim M ρ tab₁ u)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab₁) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab₂ :=
  fun M hM ↦ isCorrectInModel_of_allowableOutput_imp (himp M hM) (hcorr M hM)

/-- Any transformation preserving `AllowableOutput` in all models of `T` preserves `IsCorrect`
(`def:tr-pres-coff`). -/
theorem isCorrect_iff_of_allowableOutput_iff {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab₁ tab₂ : Tableau L V}
    (hiff : ∀ (M : Interp.{uC, uF, uR, uM} L), ModelsTheory M T → ∀ ρ u,
      AllowableOutput prim M ρ tab₁ u ↔ AllowableOutput prim M ρ tab₂ u) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab₁ ↔
      IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab₂ :=
  ⟨isCorrect_of_allowableOutput_imp fun M hM ρ u ↦ (hiff M hM ρ u).mpr,
    isCorrect_of_allowableOutput_imp fun M hM ρ u ↦ (hiff M hM ρ u).mp⟩

/-- Helper: replacing a row by an equivalent row preserves `AllowableOutput`. -/
private theorem allowableOutput_insert_congr {prim : PrimitiveSpec L}
    {M : Interp.{uC, uF, uR, uM} L} {ρ : V → M.Carrier} {tab : Tableau L V}
    {r₁ r₂ : TableauRow L V} {u : SynTerm L V} (hr : RowAllows M ρ r₁ u ↔ RowAllows M ρ r₂ u) :
    AllowableOutput prim M ρ (insert r₁ tab) u ↔ AllowableOutput prim M ρ (insert r₂ tab) u := by
  simp only [AllowableOutput, Set.mem_insert_iff, exists_eq_or_imp, hr]

/-- Helper: replacing one row by two jointly equivalent rows preserves `AllowableOutput`. -/
private theorem allowableOutput_split_congr {prim : PrimitiveSpec L}
    {M : Interp.{uC, uF, uR, uM} L} {ρ : V → M.Carrier} {tab : Tableau L V}
    {r r₁ r₂ : TableauRow L V} {u : SynTerm L V}
    (hr : RowAllows M ρ r u ↔ RowAllows M ρ r₁ u ∨ RowAllows M ρ r₂ u) :
    AllowableOutput prim M ρ (insert r tab) u ↔
      AllowableOutput prim M ρ (insert r₁ (insert r₂ tab)) u := by
  simp only [AllowableOutput, Set.mem_insert_iff, exists_eq_or_imp, hr, or_assoc]

/-- Helper: adding a row implied by existing rows of `tab` preserves `AllowableOutput`. -/
private theorem allowableOutput_insert_of_imp {prim : PrimitiveSpec L}
    {M : Interp.{uC, uF, uR, uM} L} {ρ : V → M.Carrier} {tab : Tableau L V}
    {r : TableauRow L V} {u : SynTerm L V}
    (himp : RowAllows M ρ r u → ∃ r₀ ∈ tab, RowAllows M ρ r₀ u) :
    AllowableOutput prim M ρ (insert r tab) u ↔ AllowableOutput prim M ρ tab u := by
  simp only [AllowableOutput, Set.mem_insert_iff, exists_eq_or_imp]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim himp id, Or.inr⟩

/-! #### Duality, Splitting, Instance/Permutation, Orphaned Outputs, and Valid Assertions -/

/-- Duality at the row level (`prop:tab-dual`): `assertionRow A out` and `goalRow (.notF A) out`
allow identical outputs. -/
theorem rowAllows_duality (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (A : SynFormula L V) (out : Option (SynTerm L V)) (u : SynTerm L V) :
    RowAllows M ρ (assertionRow A out) u ↔ RowAllows M ρ (goalRow (.notF A) out) u := by
  simp [rowAllows_assertionRow, rowAllows_goalRow]

/-- Duality preserves `AllowableOutput` (`prop:tab-dual`). -/
theorem duality_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (A : SynFormula L V)
    (out : Option (SynTerm L V)) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (assertionRow A out) tab) u ↔
      AllowableOutput prim M ρ (insert (goalRow (.notF A) out) tab) u :=
  allowableOutput_insert_congr (rowAllows_duality M ρ A out u)

/-- Dual goal-to-assertion form: `goalRow G out` and `assertionRow (.notF G) out` allow identical
outputs. -/
theorem duality_goal_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (G : SynFormula L V)
    (out : Option (SynTerm L V)) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (goalRow G out) tab) u ↔
      AllowableOutput prim M ρ (insert (assertionRow (.notF G) out) tab) u := by
  classical
  refine allowableOutput_insert_congr ?_
  simp [rowAllows_goalRow, rowAllows_assertionRow]

/-- Implication splitting (`rul:tab-impl-spl`): replacing `goalRow (.impF A G) out` by
`assertionRow A out` and `goalRow G out` preserves `AllowableOutput`. -/
theorem impSplit_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (A G : SynFormula L V)
    (out : Option (SynTerm L V)) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (goalRow (.impF A G) out) tab) u ↔
      AllowableOutput prim M ρ (insert (assertionRow A out) (insert (goalRow G out) tab)) u := by
  classical
  refine allowableOutput_split_congr ?_
  simp only [rowAllows_goalRow, rowAllows_assertionRow, SynFormula.apply_impF, Interp.holds_impF,
    imp_iff_not_or, or_and_right, exists_or]

/-- And-splitting (`rul:tab-and-spl`): replacing `assertionRow (.andF A₁ A₂) out` by
`assertionRow A₁ out` and `assertionRow A₂ out` preserves `AllowableOutput`. -/
theorem andSplit_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (A₁ A₂ : SynFormula L V)
    (out : Option (SynTerm L V)) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (assertionRow (.andF A₁ A₂) out) tab) u ↔
      AllowableOutput prim M ρ
        (insert (assertionRow A₁ out) (insert (assertionRow A₂ out) tab)) u := by
  classical
  refine allowableOutput_split_congr ?_
  simp only [rowAllows_assertionRow, SynFormula.apply_andF, Interp.holds_andF, not_and_or,
    or_and_right, exists_or]

/-- Or-splitting (`rul:tab-or-spl`): replacing `goalRow (.orF G₁ G₂) out` by `goalRow G₁ out`
and `goalRow G₂ out` preserves `AllowableOutput`. -/
theorem orSplit_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (G₁ G₂ : SynFormula L V)
    (out : Option (SynTerm L V)) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (goalRow (.orF G₁ G₂) out) tab) u ↔
      AllowableOutput prim M ρ (insert (goalRow G₁ out) (insert (goalRow G₂ out) tab)) u := by
  refine allowableOutput_split_congr ?_
  simp only [rowAllows_goalRow, SynFormula.apply_orF, Interp.holds_orF, or_and_right, exists_or]

/-- Any output allowed by a substitution instance `row.apply θ` is allowed by `row`. -/
theorem rowAllows_apply_imp (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (row : TableauRow L V) (θ : TermSubst L V) (u : SynTerm L V) :
    RowAllows M ρ (row.apply θ) u → RowAllows M ρ row u := by
  rintro ⟨θ', hpol, hout⟩
  refine ⟨θ.comp θ', ?_, ?_⟩
  · simpa [TableauRow.apply, TermSubst.apply_comp_formula] using hpol
  · cases h : row.output with
    | none => trivial
    | some tᵢ => simpa [TableauRow.apply, h, TermSubst.apply_comp_term] using hout

/-- Instance property (`prop:tab-inst`): adjoining `row.apply θ` when `row ∈ tab` preserves
`AllowableOutput` identically. -/
theorem instance_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) {tab : Tableau L V} {row : TableauRow L V} (hrow : row ∈ tab)
    (θ : TermSubst L V) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (row.apply θ) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  allowableOutput_insert_of_imp fun h ↦ ⟨row, hrow, rowAllows_apply_imp M ρ row θ u h⟩

/-- Permutation property at the row level (`prop:tab-inst`): applying a permutation substitution
`π` to a row preserves `RowAllows` identically. -/
theorem rowAllows_apply_perm_iff (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    (row : TableauRow L V) {π : TermSubst L V} (hπ : π.IsPermutation) (u : SynTerm L V) :
    RowAllows M ρ (row.apply π) u ↔ RowAllows M ρ row u := by
  refine ⟨rowAllows_apply_imp M ρ row π u, fun h ↦ ?_⟩
  have hinv := rowAllows_apply_imp M ρ (row.apply π) π.permInv u
  rw [TableauRow.apply_comp, hπ.comp_permInv, TableauRow.apply_empty] at hinv
  exact hinv h

/-- Permutation property on tableaus (`prop:tab-inst`): replacing `row` by `row.apply π` when
`π.IsPermutation` preserves `AllowableOutput`. -/
theorem perm_replace_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) (row : TableauRow L V) {π : TermSubst L V}
    (hπ : π.IsPermutation) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (row.apply π) tab) u ↔
      AllowableOutput prim M ρ (insert row tab) u :=
  allowableOutput_insert_congr (rowAllows_apply_perm_iff M ρ row hπ u)

/-- Orphaned output-entry property for goals (`prop:tab-orph`): if `V₀ ∉ G.freeVars`, then
`goalRow G (some (.var V₀))` and `goalRow G none` allow identical outputs. -/
theorem rowAllows_orphaned_goal (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    {G : SynFormula L V} {V₀ : V} (hV₀ : V₀ ∉ G.freeVars) (u : SynTerm L V) :
    RowAllows M ρ (goalRow G (some (.var V₀))) u ↔ RowAllows M ρ (goalRow G none) u := by
  simp only [rowAllows_goalRow, and_true]
  refine ⟨fun ⟨θ, hG, _⟩ ↦ ⟨θ, hG⟩, fun ⟨θ, hG⟩ ↦ ?_⟩
  let θ₀ := θ.restrict G.freeVars
  let σ := TermSubst.single V₀ u + θ₀
  refine ⟨σ, ?_, ?_⟩
  · have hEq : G.apply σ = G.apply θ := by
      refine SynFormula.apply_congr_freeVars fun x hx ↦ ?_
      have hxne : x ≠ V₀ := fun h ↦ hV₀ (h ▸ hx)
      have hxdom : x ∉ (TermSubst.single V₀ u).dom := by
        rw [TermSubst.notMem_dom, TermSubst.single_apply_of_ne u hxne]
      rw [TermSubst.add_apply_of_notMem hxdom, TermSubst.restrict_apply_of_mem θ hx]
    rwa [hEq]
  · simp only [SynTerm.apply_var]
    by_cases hdom : V₀ ∈ (TermSubst.single V₀ u).dom
    · rw [TermSubst.add_apply_of_mem hdom, TermSubst.single_apply_self]
    · have hu : u = .var V₀ := by
        have hfix := (TermSubst.notMem_dom _ V₀).mp hdom
        rwa [TermSubst.single_apply_self] at hfix
      rw [TermSubst.add_apply_of_notMem hdom, TermSubst.restrict_apply_of_notMem θ hV₀, hu]

/-- Tableau-level orphaned output-entry property for goals (`prop:tab-orph`). -/
theorem orphanedGoal_allowableOutput (prim : PrimitiveSpec L) (M : Interp.{uC, uF, uR, uM} L)
    (ρ : V → M.Carrier) (tab : Tableau L V) {G : SynFormula L V} {V₀ : V}
    (hV₀ : V₀ ∉ G.freeVars) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (goalRow G (some (.var V₀))) tab) u ↔
      AllowableOutput prim M ρ (insert (goalRow G none) tab) u :=
  allowableOutput_insert_congr (rowAllows_orphaned_goal M ρ hV₀ u)

/-- Dual orphaned output-entry property for assertions (`prop:tab-orph`): if `V₀ ∉ A.freeVars`,
then `assertionRow A (some (.var V₀))` and `assertionRow A none` allow identical outputs. -/
theorem orphanedAssertion_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) (tab : Tableau L V)
    {A : SynFormula L V} {V₀ : V} (hV₀ : V₀ ∉ A.freeVars) (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (assertionRow A (some (.var V₀))) tab) u ↔
      AllowableOutput prim M ρ (insert (assertionRow A none) tab) u := by
  have hnot : V₀ ∉ (SynFormula.notF A).freeVars := hV₀
  rw [duality_allowableOutput, orphanedGoal_allowableOutput prim M ρ tab hnot,
    ← duality_allowableOutput]

/-- An assertion row whose formula holds universally in `M` never allows any output in `M`. -/
theorem not_rowAllows_of_modelsFormula {M : Interp.{uC, uF, uR, uM} L} {A : SynFormula L V}
    (hA : ModelsFormula M A) (ρ : V → M.Carrier) (out : Option (SynTerm L V))
    (u : SynTerm L V) : ¬ RowAllows M ρ (assertionRow A out) u := by
  rw [rowAllows_assertionRow]
  rintro ⟨θ, hnot, _⟩
  exact hnot (hA.apply θ ρ)

/-- Adding an assertion row that holds universally in `M` leaves `AllowableOutput` in `M`
unchanged. -/
theorem modelsFormulaAssertion_allowableOutput (prim : PrimitiveSpec L)
    {M : Interp.{uC, uF, uR, uM} L} (ρ : V → M.Carrier) (tab : Tableau L V)
    {A : SynFormula L V} (hA : ModelsFormula M A) (out : Option (SynTerm L V))
    (u : SynTerm L V) :
    AllowableOutput prim M ρ (insert (assertionRow A out) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  allowableOutput_insert_of_imp fun h ↦ absurd h (not_rowAllows_of_modelsFormula hA ρ out u)

/-- Valid-formula introduction (`prop:tab-valid-into`): if `ValidInTheory T A`, adjoining
`assertionRow A out` preserves `IsCorrect T prim spec`. -/
theorem validAssertion_preserves_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V} {A : SynFormula L V}
    (hvalid : ValidInTheory.{uC, uF, uR, uV, uM} T A) (out : Option (SynTerm L V))
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec (insert (assertionRow A out) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun _ hM ρ u ↦
    (modelsFormulaAssertion_allowableOutput prim ρ tab (hvalid _ hM) out u).symm).mp hcorr

/-! #### Initial Tableau and Final Tableau Program Extraction -/

/-- Initial tableau (`def:tab-init-row`) for specification `spec`: a single goal row `Q[a, Z]`
with output variable `Z`. -/
def initTableau (spec : Spec L V) : Tableau L V :=
  {goalRow spec.ioCond (some (.var spec.outVar))}

/-- The initial tableau satisfies `IsCorrectInModel` in every interpretation `M`. -/
theorem initTableau_isCorrectInModel (prim : PrimitiveSpec L) (spec : Spec L V)
    (M : Interp.{uC, uF, uR, uM} L) : IsCorrectInModel prim spec M (initTableau spec) := by
  intro ρ u ⟨_, row, hmem, hallow⟩
  change row ∈ ({goalRow spec.ioCond (some (.var spec.outVar))} : Tableau L V) at hmem
  rw [Set.mem_singleton_iff] at hmem
  subst hmem
  rcases (rowAllows_goalRow M ρ spec.ioCond (some (.var spec.outVar)) u).mp hallow with
    ⟨θ, hQ, heval⟩
  simp only [SynTerm.apply_var] at heval
  rw [M.holds_apply] at hQ ⊢
  refine (M.holds_congr_freeVars ?_).mp hQ
  intro x hx
  have hxZ : x = spec.outVar := Set.mem_singleton_iff.mp (spec.freeVars_subset hx)
  subst hxZ
  simp [heval]

/-- Initial tableau correctness (`def:tab-init-row`): `initTableau spec` is correct with respect
to any theory `T` and primitive specification `prim`. -/
theorem initTableau_isCorrect (T : Theory L V) (prim : PrimitiveSpec L) (spec : Spec L V) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec (initTableau spec) :=
  fun M _ ↦ initTableau_isCorrectInModel prim spec M

/-- A row is a final row (`def:tab-fin-row`) with output `t` if it is either `goalRow .trueF
(some t)` or `assertionRow .falseF (some t)`. -/
def IsFinalRow (row : TableauRow L V) (t : SynTerm L V) : Prop :=
  row = goalRow .trueF (some t) ∨ row = assertionRow .falseF (some t)

/-- Any final row with output `t` allows every primitive instance `t.apply σ`. -/
theorem rowAllows_of_isFinalRow (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier)
    {row : TableauRow L V} {t : SynTerm L V} (hfin : IsFinalRow row t)
    (σ : TermSubst L V) : RowAllows M ρ row (t.apply σ) := by
  rcases hfin with rfl | rfl
  · rw [rowAllows_goalRow]
    exact ⟨σ, by simp, rfl⟩
  · rw [rowAllows_assertionRow]
    exact ⟨σ, by simp, rfl⟩

/-- Final tableau instance extraction (`def:tab-fin-prog`): if a correct tableau contains a final
row with output `t`, then every primitive instance `t.apply σ` satisfies `spec` in `T`. -/
theorem finalTableau_programSatisfies_apply {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab)
    {row : TableauRow L V} {t : SynTerm L V} (hmem : row ∈ tab) (hfin : IsFinalRow row t)
    (σ : TermSubst L V) (hprim : (t.apply σ).IsPrimitive prim) :
    ProgramSatisfies.{uC, uF, uR, uV, uM} T prim spec (t.apply σ) :=
  ⟨hprim, fun M hM ρ ↦ hcorr M hM ρ (t.apply σ)
    ⟨hprim, row, hmem, rowAllows_of_isFinalRow M ρ hfin σ⟩⟩

/-- Final tableau program extraction (`def:tab-fin-prog`) for a final row (`goalRow .trueF
(some t)` or `assertionRow .falseF (some t)`) with primitive output `t`. -/
theorem finalTableau_programSatisfies {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab)
    {row : TableauRow L V} {t : SynTerm L V} (hmem : row ∈ tab) (hfin : IsFinalRow row t)
    (hprim : t.IsPrimitive prim) :
    ProgramSatisfies.{uC, uF, uR, uV, uM} T prim spec t := by
  simpa using finalTableau_programSatisfies_apply hcorr hmem hfin .empty (by simpa using hprim)

/-- Specialization of final program extraction to `goalRow .trueF (some t) ∈ tab`. -/
theorem finalGoal_programSatisfies {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) {t : SynTerm L V}
    (hmem : goalRow .trueF (some t) ∈ tab) (hprim : t.IsPrimitive prim) :
    ProgramSatisfies.{uC, uF, uR, uV, uM} T prim spec t :=
  finalTableau_programSatisfies hcorr hmem (Or.inl rfl) hprim

/-- Specialization of final program extraction to `assertionRow .falseF (some t) ∈ tab`. -/
theorem finalAssertion_programSatisfies {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) {t : SynTerm L V}
    (hmem : assertionRow .falseF (some t) ∈ tab) (hprim : t.IsPrimitive prim) :
    ProgramSatisfies.{uC, uF, uR, uV, uM} T prim spec t :=
  finalTableau_programSatisfies hcorr hmem (Or.inr rfl) hprim

/-! ### 4. Case Analysis: Resolution and Equivalence/Equality Replacement Rules -/

/-- Output-entry combinator for case-analysis rules (`unify.tex`, lines 1796–2085): builds a
conditional `cond test (tThen.apply θ) (tElse.apply θ)` when both outputs are present, avoids
introducing a conditional when either output is missing, and returns `none` when both are
missing. -/
def resolveOut (test : SynFormula L V) (outThen outElse : Option (SynTerm L V))
    (θ : TermSubst L V) : Option (SynTerm L V) :=
  match outThen, outElse with
  | some t₁, some t₂ => some (.cond test (t₁.apply θ) (t₂.apply θ))
  | some t₁, none => some (t₁.apply θ)
  | none, some t₂ => some (t₂.apply θ)
  | none, none => none

/-- `resolveOut` when both branches carry output terms. -/
@[simp]
theorem resolveOut_some_some (test : SynFormula L V) (t₁ t₂ : SynTerm L V)
    (θ : TermSubst L V) :
    resolveOut test (some t₁) (some t₂) θ = some (.cond test (t₁.apply θ) (t₂.apply θ)) := rfl

/-- `resolveOut` when the else-branch has no output entry. -/
@[simp]
theorem resolveOut_some_none (test : SynFormula L V) (t₁ : SynTerm L V) (θ : TermSubst L V) :
    resolveOut test (some t₁) none θ = some (t₁.apply θ) := rfl

/-- `resolveOut` when the then-branch has no output entry. -/
@[simp]
theorem resolveOut_none_some (test : SynFormula L V) (t₂ : SynTerm L V) (θ : TermSubst L V) :
    resolveOut test none (some t₂) θ = some (t₂.apply θ) := rfl

/-- `resolveOut` when neither branch has an output entry. -/
@[simp]
theorem resolveOut_none_none (test : SynFormula L V) (θ : TermSubst L V) :
    resolveOut test none none θ = none := rfl

/-- Master case-analysis lemma covering all four present/missing output combinations for
resolution and replacement rules. -/
private theorem rowAllows_of_caseSplit {M : Interp.{uC, uF, uR, uM} L} {ρ : V → M.Carrier}
    {k : RowKind} {F : SynFormula L V} {test : SynFormula L V}
    {rThen rElse : TableauRow L V} {θ : TermSubst L V} {u : SynTerm L V}
    (hThen : ∀ θ' : TermSubst L V,
      ((k = .goal ∧ M.Holds ρ (F.apply θ')) ∨ (k = .assertion ∧ ¬ M.Holds ρ (F.apply θ'))) →
      M.Holds ρ (test.apply θ') →
      ((rThen.kind = .goal ∧ M.Holds ρ (rThen.formula.apply (θ.comp θ'))) ∨
        (rThen.kind = .assertion ∧ ¬ M.Holds ρ (rThen.formula.apply (θ.comp θ')))))
    (hElse : ∀ θ' : TermSubst L V,
      ((k = .goal ∧ M.Holds ρ (F.apply θ')) ∨ (k = .assertion ∧ ¬ M.Holds ρ (F.apply θ'))) →
      ¬ M.Holds ρ (test.apply θ') →
      ((rElse.kind = .goal ∧ M.Holds ρ (rElse.formula.apply (θ.comp θ'))) ∨
        (rElse.kind = .assertion ∧ ¬ M.Holds ρ (rElse.formula.apply (θ.comp θ'))))) :
    RowAllows M ρ ⟨k, F, resolveOut test rThen.output rElse.output θ⟩ u →
      RowAllows M ρ rThen u ∨ RowAllows M ρ rElse u := by
  classical
  rintro ⟨θ', hpol, hout⟩
  by_cases htest : M.Holds ρ (test.apply θ')
  · left
    refine ⟨θ.comp θ', hThen θ' hpol htest, ?_⟩
    cases h₁ : rThen.output with
    | none => trivial
    | some t₁ =>
        cases h₂ : rElse.output with
        | none =>
            simp only [h₁, h₂, resolveOut_some_none, TermSubst.apply_comp_term] at hout
            exact hout
        | some t₂ =>
            simp only [h₁, h₂, resolveOut_some_some, SynTerm.apply_cond,
              TermSubst.apply_comp_term, Interp.eval_cond, htest, ↓reduceIte] at hout
            exact hout
  · right
    refine ⟨θ.comp θ', hElse θ' hpol htest, ?_⟩
    cases h₂ : rElse.output with
    | none => trivial
    | some t₂ =>
        cases h₁ : rThen.output with
        | none =>
            simp only [h₁, h₂, resolveOut_none_some, TermSubst.apply_comp_term] at hout
            exact hout
        | some t₁ =>
            simp only [h₁, h₂, resolveOut_some_some, SynTerm.apply_cond,
              TermSubst.apply_comp_term, Interp.eval_cond, htest, ↓reduceIte] at hout
            exact hout

/-- Goal-Goal Resolution (`rule:tab-res-GG` and missing-output variants, `unify.tex:1775-1977`):
from `goalRow (.andF P₁ R₁) out₁` and `goalRow (.andF (.notF P₂) R₂) out₂` with
`P₁.apply θ = P₂.apply θ`, adjoining the resolvent goal row preserves `AllowableOutput`. -/
theorem goalGoalResolution_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₁ out₂ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF P₁ R₁) out₁) (rElse := goalRow (.andF (.notF P₂) R₂) out₂)
    (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₁, hr⟩) (fun hr ↦ ⟨_, h₂, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hR⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, TermSubst.apply_comp_formula, Interp.holds_andF] at hR
      rw [TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [goalRow, htest, hR.1]⟩
    · cases hkind
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hR⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, TermSubst.apply_comp_formula, Interp.holds_andF] at hR
      rw [hθ, TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [goalRow, htest, hR.2]⟩
    · cases hkind

/-- Goal-Goal Resolution preserves `IsCorrect`. -/
theorem goalGoalResolution_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₁ out₂ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (goalGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u).symm).mp hcorr

/-- Explicit specialization of Goal-Goal Resolution when both rows carry output terms `some t₁`
and `some t₂` (`rule:tab-res-GG`). -/
theorem goalGoalResolution_some_some_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {t₁ t₂ : SynTerm L V} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) (some t₁) ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) (some t₂) ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ))
        (some (.cond (P₁.apply θ) (t₁.apply θ) (t₂.apply θ)))) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  goalGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u

/-- Right-missing Goal-Goal Resolution (`unify.tex:1903-1975`): output is `some (t₁.apply θ)`. -/
theorem goalGoalResolution_some_none_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {t₁ : SynTerm L V} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) (some t₁) ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) none ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ)) (some (t₁.apply θ))) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  goalGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u

/-- Left-missing Goal-Goal Resolution (`unify.tex:1903-1975`): output is `some (t₂.apply θ)`. -/
theorem goalGoalResolution_none_some_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {t₂ : SynTerm L V} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) none ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) (some t₂) ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ)) (some (t₂.apply θ))) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  goalGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u

/-- Both-missing Goal-Goal Resolution (`unify.tex:1976`): output is `none`. -/
theorem goalGoalResolution_none_none_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {θ : TermSubst L V}
    (h₁ : goalRow (.andF P₁ R₁) none ∈ tab)
    (h₂ : goalRow (.andF (.notF P₂) R₂) none ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (R₁.apply θ) (R₂.apply θ)) none) tab) u ↔
      AllowableOutput prim M ρ tab u :=
  goalGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u

/-- Assertion-Assertion Resolution (`rule:tab-res-AA`, `unify.tex:1980-2026`): from
`assertionRow (.orF (.notF P₁) R₁) out₁` and `assertionRow (.orF P₂ R₂) out₂` with
`P₁.apply θ = P₂.apply θ`, adjoining the resolvent assertion row preserves `AllowableOutput`
across all present/missing output combinations. -/
theorem assertionAssertionResolution_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.notF P₁) R₁) out₁ ∈ tab)
    (h₂ : assertionRow (.orF P₂ R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (assertionRow (.orF (R₁.apply θ) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₁ out₂ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := assertionRow (.orF (.notF P₁) R₁) out₁)
    (rElse := assertionRow (.orF P₂ R₂) out₂) (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₁, hr⟩) (fun hr ↦ ⟨_, h₂, hr⟩)
  · intro θ' hpol htest
    right
    rcases hpol with ⟨hkind, _⟩ | ⟨_, hR⟩
    · cases hkind
    · simp only [SynFormula.apply_orF, TermSubst.apply_comp_formula, Interp.holds_orF,
        not_or] at hR
      rw [TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hR.1]⟩
  · intro θ' hpol htest
    right
    rcases hpol with ⟨hkind, _⟩ | ⟨_, hR⟩
    · cases hkind
    · simp only [SynFormula.apply_orF, TermSubst.apply_comp_formula, Interp.holds_orF,
        not_or] at hR
      rw [hθ, TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hR.2]⟩

/-- Assertion-Assertion Resolution preserves `IsCorrect`. -/
theorem assertionAssertionResolution_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.notF P₁) R₁) out₁ ∈ tab)
    (h₂ : assertionRow (.orF P₂ R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (assertionRow (.orF (R₁.apply θ) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₁ out₂ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (assertionAssertionResolution_allowableOutput prim M ρ h₁ h₂ hθ u).symm).mp hcorr

/-- Assertion-Goal Resolution (`rule:tab-res-AG`, `unify.tex:2051-2085`): from
`assertionRow (.orF P₁ R₁) out₁` and `goalRow (.andF P₂ R₂) out₂` with `P₁.apply θ = P₂.apply θ`,
adjoining `goalRow (.andF (.notF (R₁.apply θ)) (R₂.apply θ)) (resolveOut (P₁.apply θ) out₂ out₁ θ)`
(where `out₂` is the then-branch and `out₁` is the else-branch) preserves `AllowableOutput`. -/
theorem assertionGoalResolution_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF P₁ R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF P₂ R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₂ out₁ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF P₂ R₂) out₂) (rElse := assertionRow (.orF P₁ R₁) out₁)
    (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₂, hr⟩) (fun hr ↦ ⟨_, h₁, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hR⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hR
      rw [hθ, TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [goalRow, htest, hR.2]⟩
    · cases hkind
  · intro θ' hpol htest
    right
    rcases hpol with ⟨_, hR⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hR
      rw [TermSubst.apply_comp_formula] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hR.1]⟩
    · cases hkind

/-- Assertion-Goal Resolution preserves `IsCorrect`. -/
theorem assertionGoalResolution_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {P₁ R₁ P₂ R₂ : SynFormula L V} {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF P₁ R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF P₂ R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (R₂.apply θ))
        (resolveOut (P₁.apply θ) out₂ out₁ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (assertionGoalResolution_allowableOutput prim M ρ h₁ h₂ hθ u).symm).mp hcorr

/-- Left-to-right Equivalence Replacement (`rule:tab-equiv-AG`, `unify.tex:2098-2145`): from
`assertionRow (.orF (.iffF P₁ Q) R₁) out₁` and `goalRow (.andF (S.fill P₂) R₂) out₂` with
`P₁.apply θ = P₂.apply θ`, adjoining the replaced goal row preserves `AllowableOutput`. -/
theorem equivReplacement_left_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {P₁ Q R₁ P₂ R₂ : SynFormula L V} (S : FormulaHoleCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.iffF P₁ Q) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (S.fill P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((S.fill Q).apply θ) (R₂.apply θ)))
        (resolveOut (.iffF (P₁.apply θ) (Q.apply θ)) out₂ out₁ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF (S.fill P₂) R₂) out₂)
    (rElse := assertionRow (.orF (.iffF P₁ Q) R₁) out₁) (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₂, hr⟩) (fun hr ↦ ⟨_, h₁, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, Interp.holds_andF,
        Interp.holds_notF] at hG
      rcases hG with ⟨_, hSQ, hR₂⟩
      rw [hθ, SynFormula.apply_iffF, TermSubst.apply_comp_formula,
        TermSubst.apply_comp_formula, Interp.holds_iffF] at htest
      rw [TermSubst.apply_comp_formula, FormulaHoleCtx.apply_fill] at hSQ
      have hSP₂ := (FormulaHoleCtx.holds_fill_congr M ρ htest.symm
        (S.apply (θ.comp θ'))).mp hSQ
      rw [TermSubst.apply_comp_formula] at hR₂
      exact ⟨rfl, by simp [goalRow, hSP₂, hR₂]⟩
    · cases hkind
  · intro θ' hpol htest
    right
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hG
      simp only [SynFormula.apply_iffF, TermSubst.apply_comp_formula, Interp.holds_iffF] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hG.1]⟩
    · cases hkind

/-- Left-to-right Equivalence Replacement preserves `IsCorrect`. -/
theorem equivReplacement_left_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {P₁ Q R₁ P₂ R₂ : SynFormula L V} (S : FormulaHoleCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.iffF P₁ Q) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (S.fill P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((S.fill Q).apply θ) (R₂.apply θ)))
        (resolveOut (.iffF (P₁.apply θ) (Q.apply θ)) out₂ out₁ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (equivReplacement_left_allowableOutput prim M ρ S h₁ h₂ hθ u).symm).mp hcorr

/-- Right-to-left Equivalence Replacement (`unify.tex:2145`): from
`assertionRow (.orF (.iffF Q P₁) R₁) out₁` and `goalRow (.andF (S.fill P₂) R₂) out₂` with
`P₁.apply θ = P₂.apply θ`, adjoining the replaced goal row preserves `AllowableOutput`. -/
theorem equivReplacement_right_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {Q P₁ R₁ P₂ R₂ : SynFormula L V} (S : FormulaHoleCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.iffF Q P₁) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (S.fill P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((S.fill Q).apply θ) (R₂.apply θ)))
        (resolveOut (.iffF (Q.apply θ) (P₁.apply θ)) out₂ out₁ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF (S.fill P₂) R₂) out₂)
    (rElse := assertionRow (.orF (.iffF Q P₁) R₁) out₁) (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₂, hr⟩) (fun hr ↦ ⟨_, h₁, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, Interp.holds_andF,
        Interp.holds_notF] at hG
      rcases hG with ⟨_, hSQ, hR₂⟩
      rw [hθ, SynFormula.apply_iffF, TermSubst.apply_comp_formula,
        TermSubst.apply_comp_formula, Interp.holds_iffF] at htest
      rw [TermSubst.apply_comp_formula, FormulaHoleCtx.apply_fill] at hSQ
      have hSP₂ := (FormulaHoleCtx.holds_fill_congr M ρ htest
        (S.apply (θ.comp θ'))).mp hSQ
      rw [TermSubst.apply_comp_formula] at hR₂
      exact ⟨rfl, by simp [goalRow, hSP₂, hR₂]⟩
    · cases hkind
  · intro θ' hpol htest
    right
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hG
      simp only [SynFormula.apply_iffF, TermSubst.apply_comp_formula, Interp.holds_iffF] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hG.1]⟩
    · cases hkind

/-- Right-to-left Equivalence Replacement preserves `IsCorrect`. -/
theorem equivReplacement_right_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {Q P₁ R₁ P₂ R₂ : SynFormula L V} (S : FormulaHoleCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.iffF Q P₁) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (S.fill P₂) R₂) out₂ ∈ tab)
    (hθ : P₁.apply θ = P₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((S.fill Q).apply θ) (R₂.apply θ)))
        (resolveOut (.iffF (Q.apply θ) (P₁.apply θ)) out₂ out₁ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (equivReplacement_right_allowableOutput prim M ρ S h₁ h₂ hθ u).symm).mp hcorr

/-- Left-to-right Equality Replacement / Paramodulation (`rule:tab-eql-AG`,
`unify.tex:2149-2226`): from `assertionRow (.orF (.eqF s₁ t) R₁) out₁` and
`goalRow (.andF (P.fill s₂) R₂) out₂` with `s₁.apply θ = s₂.apply θ`, adjoining the paramodulated
goal row preserves `AllowableOutput`. -/
theorem eqReplacement_left_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {s₁ t s₂ : SynTerm L V} {R₁ R₂ : SynFormula L V} (P : TermHoleFormulaCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.eqF s₁ t) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (P.fill s₂) R₂) out₂ ∈ tab)
    (hθ : s₁.apply θ = s₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((P.fill t).apply θ) (R₂.apply θ)))
        (resolveOut (.eqF (s₁.apply θ) (t.apply θ)) out₂ out₁ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF (P.fill s₂) R₂) out₂)
    (rElse := assertionRow (.orF (.eqF s₁ t) R₁) out₁) (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₂, hr⟩) (fun hr ↦ ⟨_, h₁, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, Interp.holds_andF,
        Interp.holds_notF] at hG
      rcases hG with ⟨_, hPt, hR₂⟩
      rw [hθ, SynFormula.apply_eqF, TermSubst.apply_comp_term, TermSubst.apply_comp_term,
        Interp.holds_eqF] at htest
      rw [TermSubst.apply_comp_formula, TermHoleFormulaCtx.apply_fill] at hPt
      have hPs₂ := ((P.apply (θ.comp θ')).holds_fill_congr M ρ htest.symm).mp hPt
      rw [TermSubst.apply_comp_formula] at hR₂
      exact ⟨rfl, by simp [goalRow, hPs₂, hR₂]⟩
    · cases hkind
  · intro θ' hpol htest
    right
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hG
      simp only [SynFormula.apply_eqF, TermSubst.apply_comp_term, Interp.holds_eqF] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hG.1]⟩
    · cases hkind

/-- Left-to-right Equality Replacement preserves `IsCorrect`. -/
theorem eqReplacement_left_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {s₁ t s₂ : SynTerm L V} {R₁ R₂ : SynFormula L V} (P : TermHoleFormulaCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.eqF s₁ t) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (P.fill s₂) R₂) out₂ ∈ tab)
    (hθ : s₁.apply θ = s₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((P.fill t).apply θ) (R₂.apply θ)))
        (resolveOut (.eqF (s₁.apply θ) (t.apply θ)) out₂ out₁ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (eqReplacement_left_allowableOutput prim M ρ P h₁ h₂ hθ u).symm).mp hcorr

/-- Right-to-left Equality Replacement / Paramodulation (`unify.tex:2226`): from
`assertionRow (.orF (.eqF t s₁) R₁) out₁` and `goalRow (.andF (P.fill s₂) R₂) out₂` with
`s₁.apply θ = s₂.apply θ`, adjoining the paramodulated goal row preserves `AllowableOutput`. -/
theorem eqReplacement_right_allowableOutput (prim : PrimitiveSpec L)
    (M : Interp.{uC, uF, uR, uM} L) (ρ : V → M.Carrier) {tab : Tableau L V}
    {t s₁ s₂ : SynTerm L V} {R₁ R₂ : SynFormula L V} (P : TermHoleFormulaCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.eqF t s₁) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (P.fill s₂) R₂) out₂ ∈ tab)
    (hθ : s₁.apply θ = s₂.apply θ) (u : SynTerm L V) :
    AllowableOutput prim M ρ
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((P.fill t).apply θ) (R₂.apply θ)))
        (resolveOut (.eqF (t.apply θ) (s₁.apply θ)) out₂ out₁ θ)) tab) u ↔
      AllowableOutput prim M ρ tab u := by
  refine allowableOutput_insert_of_imp fun h ↦ ?_
  have hcs := rowAllows_of_caseSplit
    (rThen := goalRow (.andF (P.fill s₂) R₂) out₂)
    (rElse := assertionRow (.orF (.eqF t s₁) R₁) out₁) (θ := θ) ?_ ?_ h
  · exact hcs.elim (fun hr ↦ ⟨_, h₂, hr⟩) (fun hr ↦ ⟨_, h₁, hr⟩)
  · intro θ' hpol htest
    left
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, Interp.holds_andF,
        Interp.holds_notF] at hG
      rcases hG with ⟨_, hPt, hR₂⟩
      rw [hθ, SynFormula.apply_eqF, TermSubst.apply_comp_term, TermSubst.apply_comp_term,
        Interp.holds_eqF] at htest
      rw [TermSubst.apply_comp_formula, TermHoleFormulaCtx.apply_fill] at hPt
      have hPs₂ := ((P.apply (θ.comp θ')).holds_fill_congr M ρ htest).mp hPt
      rw [TermSubst.apply_comp_formula] at hR₂
      exact ⟨rfl, by simp [goalRow, hPs₂, hR₂]⟩
    · cases hkind
  · intro θ' hpol htest
    right
    rcases hpol with ⟨_, hG⟩ | ⟨hkind, _⟩
    · simp only [SynFormula.apply_andF, SynFormula.apply_notF, TermSubst.apply_comp_formula,
        Interp.holds_andF, Interp.holds_notF] at hG
      simp only [SynFormula.apply_eqF, TermSubst.apply_comp_term, Interp.holds_eqF] at htest
      exact ⟨rfl, by simp [assertionRow, htest, hG.1]⟩
    · cases hkind

/-- Right-to-left Equality Replacement preserves `IsCorrect`. -/
theorem eqReplacement_right_isCorrect {T : Theory L V} {prim : PrimitiveSpec L}
    {spec : Spec L V} {tab : Tableau L V}
    {t s₁ s₂ : SynTerm L V} {R₁ R₂ : SynFormula L V} (P : TermHoleFormulaCtx L V)
    {out₁ out₂ : Option (SynTerm L V)} {θ : TermSubst L V}
    (h₁ : assertionRow (.orF (.eqF t s₁) R₁) out₁ ∈ tab)
    (h₂ : goalRow (.andF (P.fill s₂) R₂) out₂ ∈ tab)
    (hθ : s₁.apply θ = s₂.apply θ)
    (hcorr : IsCorrect.{uC, uF, uR, uV, uM} T prim spec tab) :
    IsCorrect.{uC, uF, uR, uV, uM} T prim spec
      (insert (goalRow (.andF (.notF (R₁.apply θ)) (.andF ((P.fill t).apply θ) (R₂.apply θ)))
        (resolveOut (.eqF (t.apply θ) (s₁.apply θ)) out₂ out₁ θ)) tab) :=
  (isCorrect_iff_of_allowableOutput_iff fun M _ ρ u ↦
    (eqReplacement_right_allowableOutput prim M ρ P h₁ h₂ hθ u).symm).mp hcorr

/-! ### 5. Mathematical Induction and Recursive Program Formation -/

/-- Inductive assertion soundness (`ass:ind-hyp`, `unify.tex:2252-2268`): for any model `M` in
which the induction hypothesis assertion `indHyp` (such as `X ≺_w a ⇒ Q[X, f(X)]`) holds across
all valuations, adjoining `assertionRow indHyp none` to `initTableau spec` yields a tableau
satisfying `IsCorrectInModel prim spec M`. -/
theorem inductiveAssertion_preserves_isCorrectInModel (prim : PrimitiveSpec L) (spec : Spec L V)
    (M : Interp.{uC, uF, uR, uM} L) {indHyp : SynFormula L V} (hind : ModelsFormula M indHyp) :
    IsCorrectInModel prim spec M (insert (assertionRow indHyp none) (initTableau spec)) :=
  (isCorrectInModel_iff_of_allowableOutput_iff fun ρ u ↦
    (modelsFormulaAssertion_allowableOutput prim ρ (initTableau spec) hind none u).symm).mp
    (initTableau_isCorrectInModel prim spec M)

/-- Inductive step extraction from a final tableau (`unify.tex:2252-2270`): if a tableau `tab`
is correct in model `M` (obtained from `initTableau spec` with the induction hypothesis assertion
by correctness-preserving rules) and contains a final row with primitive output `t`, then `t`
satisfies the input-output condition `Q[a, t]` in `M`. -/
theorem inductiveStep_of_finalRow {prim : PrimitiveSpec L} {spec : Spec L V}
    {M : Interp.{uC, uF, uR, uM} L} {tab : Tableau L V} (hcorr : IsCorrectInModel prim spec M tab)
    {row : TableauRow L V} {t : SynTerm L V} (hmem : row ∈ tab) (hfin : IsFinalRow row t)
    (hprim : t.IsPrimitive prim) (ρ : V → M.Carrier) :
    M.Holds ρ (spec.ioCond.apply (TermSubst.single spec.outVar t)) := by
  refine hcorr ρ t ⟨hprim, row, hmem, ?_⟩
  simpa using rowAllows_of_isFinalRow M ρ hfin .empty

end TableauSemantics

section RecursiveProgramSynthesis

universe uD uO

/-- Recursive program synthesized via well-founded recursion from a guarded inductive step
functional `step`. -/
noncomputable def recursiveProgram {D : Type uD} {Out : Type uO} {r : D → D → Prop}
    (hr : WellFounded r) (step : ∀ a : D, (∀ x : D, r x a → Out) → Out) : D → Out :=
  WellFounded.fix hr step

/-- Well-founded recursive program synthesis (`unify.tex:2236-2285`): given a well-founded
relation `r` on input domain `D`, output carrier `Out`, input-output specification
`Q : D → Out → Prop`, and guarded step functional `step` establishing `Q a (step a ...)` whenever
every recursive call `f x` with `r x a` satisfies `Q x (f x)`, the synthesized recursive program
`prog := WellFounded.fix hr step` satisfies both its recursive fixed-point equation and
`∀ a, Q a (prog a)`. -/
theorem wellFounded_recursive_synthesis {D : Type uD} {Out : Type uO} {r : D → D → Prop}
    (hr : WellFounded r) (Q : D → Out → Prop)
    (step : ∀ a : D, (∀ x : D, r x a → Out) → Out)
    (hstep : ∀ (a : D) (f : D → Out),
      (∀ x : D, r x a → Q x (f x)) → Q a (step a fun x _ ↦ f x)) :
    let prog := WellFounded.fix hr step
    (∀ a : D, prog a = step a fun x _ ↦ prog x) ∧ (∀ a : D, Q a (prog a)) := by
  refine ⟨fun a ↦ WellFounded.fix_eq hr step a, fun a ↦ hr.induction (C := fun x ↦ Q x _) a
    fun x ih ↦ ?_⟩
  rw [WellFounded.fix_eq hr step x]
  exact hstep x (WellFounded.fix hr step) ih

end RecursiveProgramSynthesis

end Papers.arxiv_2508_11136
