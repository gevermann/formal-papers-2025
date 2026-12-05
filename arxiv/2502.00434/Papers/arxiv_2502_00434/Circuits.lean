module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.Foundations

/-!
# Circuits, Complete OBDDs, and Slim Function Classes

Formalization of NNF, DNNF, SDNNF, complete SDNNF, and d-SDNNF circuits, complete OBDDs with
Boolean combinators, and slimness predicates corresponding to Sections 2 and 3.1 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

1. **NNF, DNNF, SDNNF, complete SDNNF, and d-SDNNF circuits**: `NNFGate`, `NNFCircuit`, `evalGate`,
   `eval`, `subcircuitVars`, `evalGate_congr_on_subcircuitVars`, `IsDecomposable`,
   `IsDeterministic`, `IsDNNF`, `IsDDNNF`, `IsStructuredBy`, `IsCompleteStructuredBy`,
   `sdnnfWidth`, `IsDSDNNF`, `IsCompleteStructuredBy.subcircuitVars_subset`,
   `IsCompleteStructuredBy.isStructuredBy`, and `IsStructuredBy.isDecomposable`.
2. **Complete OBDDs and slimness**: `OBDDNode`, `CompleteOBDD`, `width`, `evalFrom`, `eval`,
   `reachNode`, `eval_eq_evalFrom_reachNode`, `not`, `and`, `or`, `HasCompleteOBDDWidthLe`,
   `HasCompleteSDNNFWidthLe`, `IsSlimForCompleteOBDD`, and `IsSlimForCompleteSDNNF`.
3. **Concrete nontrivial witnesses**: a 2-variable XOR d-SDNNF circuit, a non-deterministic circuit,
   OBDD combinator checks, and a width-2 complete OBDD proof for arbitrary `n`-variable parity
   functions.

## Source correspondence

Corresponds to `main.tex` §2 (`\label{section:A preliminaries $x$}`)
and §3.1 (`\label{section:slim_constraint}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. NNF, DNNF, SDNNF, Complete SDNNF, and d-SDNNF Circuits -/

section NNFCircuits

/-- A gate in a negation normal form (NNF) circuit with child references in `G`. -/
inductive NNFGate (V G : Type*) where
  /-- Constant Boolean gate (`true` or `false`). -/
  | const (b : Bool)
  /-- Literal gate on variable `v` with polarity `pos`. -/
  | lit (v : V) (pos : Bool)
  /-- Binary conjunction gate. -/
  | and (g₁ g₂ : G)
  /-- Binary disjunction gate. -/
  | or (g₁ g₂ : G)
deriving DecidableEq

/-- A Boolean NNF circuit over variables `V` represented as a topologically ordered DAG of
`numGates` gates with designated `output` gate. -/
structure NNFCircuit (V : Type*) where
  /-- Total number of gates in the circuit. -/
  numGates : ℕ
  /-- Gate specification at each index `i`, referencing only strictly smaller gate indices. -/
  gates : (i : Fin numGates) → NNFGate V (Fin i.val)
  /-- Designated output gate index. -/
  output : Fin numGates

namespace NNFCircuit

variable {V : Type*}

/-- Evaluate the subcircuit rooted at gate `g` under assignment `α`. -/
@[expose] def evalGate (D : NNFCircuit V) (α : V → Bool) (g : Fin D.numGates) : Bool :=
  match D.gates g with
  | .const b => b
  | .lit v pos => if pos then α v else !(α v)
  | .and g₁ g₂ =>
    D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ && D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
  | .or g₁ g₂ =>
    D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ || D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
termination_by g.val

@[simp]
lemma evalGate_const {D : NNFCircuit V} {α : V → Bool} {g : Fin D.numGates} {b : Bool}
    (hg : D.gates g = .const b) : D.evalGate α g = b := by
  rw [evalGate, hg]

lemma evalGate_lit {D : NNFCircuit V} {α : V → Bool} {g : Fin D.numGates} {v : V} {pos : Bool}
    (hg : D.gates g = .lit v pos) :
    D.evalGate α g = if pos then α v else !(α v) := by
  rw [evalGate, hg]

lemma evalGate_and {D : NNFCircuit V} {α : V → Bool} {g : Fin D.numGates} {g₁ g₂ : Fin g.1}
    (hg : D.gates g = .and g₁ g₂) :
    D.evalGate α g =
      (D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ &&
        D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  conv_lhs => rw [evalGate, hg]

lemma evalGate_or {D : NNFCircuit V} {α : V → Bool} {g : Fin D.numGates} {g₁ g₂ : Fin g.1}
    (hg : D.gates g = .or g₁ g₂) :
    D.evalGate α g =
      (D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ||
        D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  conv_lhs => rw [evalGate, hg]

/-- Evaluate the NNF circuit `D` at its output gate under assignment `α`. -/
@[expose] def eval (D : NNFCircuit V) (α : V → Bool) : Bool :=
  D.evalGate α D.output

/-- Definitional expansion of `NNFCircuit.eval`. -/
lemma eval_def (D : NNFCircuit V) (α : V → Bool) :
    D.eval α = D.evalGate α D.output := by rfl

/-- The set of variables appearing in the subcircuit of `D` rooted at `g`. -/
@[expose] def subcircuitVars (D : NNFCircuit V) (g : Fin D.numGates) : Set V :=
  match D.gates g with
  | .const _ => ∅
  | .lit v _ => {v}
  | .and g₁ g₂ =>
    D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∪
      D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
  | .or g₁ g₂ =>
    D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∪
      D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
termination_by g.val

@[simp]
lemma subcircuitVars_const {D : NNFCircuit V} {g : Fin D.numGates} {b : Bool}
    (hg : D.gates g = .const b) : D.subcircuitVars g = ∅ := by
  rw [subcircuitVars, hg]

lemma subcircuitVars_lit {D : NNFCircuit V} {g : Fin D.numGates} {v : V} {pos : Bool}
    (hg : D.gates g = .lit v pos) : D.subcircuitVars g = {v} := by
  rw [subcircuitVars, hg]

lemma subcircuitVars_and {D : NNFCircuit V} {g : Fin D.numGates} {g₁ g₂ : Fin g.1}
    (hg : D.gates g = .and g₁ g₂) :
    D.subcircuitVars g =
      D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∪
        D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ := by
  conv_lhs => rw [subcircuitVars, hg]

lemma subcircuitVars_or {D : NNFCircuit V} {g : Fin D.numGates} {g₁ g₂ : Fin g.1}
    (hg : D.gates g = .or g₁ g₂) :
    D.subcircuitVars g =
      D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∪
        D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ := by
  conv_lhs => rw [subcircuitVars, hg]

/-- The set of variables appearing anywhere in the circuit `D`. -/
@[expose] def vars (D : NNFCircuit V) : Set V :=
  D.subcircuitVars D.output

/-- Definitional expansion of `NNFCircuit.vars`. -/
lemma vars_def (D : NNFCircuit V) : D.vars = D.subcircuitVars D.output := by rfl

/-- Evaluation of subcircuit `g` depends only on variables in `D.subcircuitVars g`. -/
theorem evalGate_congr_on_subcircuitVars (D : NNFCircuit V) {α β : V → Bool}
    (g : Fin D.numGates) (h : ∀ v ∈ D.subcircuitVars g, α v = β v) :
    D.evalGate α g = D.evalGate β g := by
  match hg : D.gates g with
  | .const b => rw [evalGate_const hg, evalGate_const hg]
  | .lit v pos =>
    have hv : α v = β v := h v (by rw [subcircuitVars_lit hg]; exact rfl)
    rw [evalGate_lit hg, evalGate_lit hg, hv]
  | .and g₁ g₂ =>
    have hs := subcircuitVars_and hg
    have h₁ := evalGate_congr_on_subcircuitVars D ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      fun v hv ↦ h v (hs ▸ Or.inl hv)
    have h₂ := evalGate_congr_on_subcircuitVars D ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      fun v hv ↦ h v (hs ▸ Or.inr hv)
    rw [evalGate_and hg, evalGate_and hg, h₁, h₂]
  | .or g₁ g₂ =>
    have hs := subcircuitVars_or hg
    have h₁ := evalGate_congr_on_subcircuitVars D ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      fun v hv ↦ h v (hs ▸ Or.inl hv)
    have h₂ := evalGate_congr_on_subcircuitVars D ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      fun v hv ↦ h v (hs ▸ Or.inr hv)
    rw [evalGate_or hg, evalGate_or hg, h₁, h₂]
termination_by g.val

/-- An NNF circuit is decomposable (DNNF) if the children of every `and`-gate have disjoint
variable sets. -/
@[expose] def IsDecomposable (D : NNFCircuit V) : Prop :=
  ∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .and g₁ g₂ →
    Disjoint (D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩)
      (D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩)

/-- Definitional expansion of `NNFCircuit.IsDecomposable`. -/
lemma isDecomposable_def (D : NNFCircuit V) :
    D.IsDecomposable = (∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .and g₁ g₂ →
      Disjoint (D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩)
        (D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩)) := by rfl

@[simp, grind =]
lemma isDecomposable_iff {D : NNFCircuit V} :
    D.IsDecomposable ↔ ∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .and g₁ g₂ →
      Disjoint (D.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩)
        (D.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by rfl

/-- An NNF circuit is deterministic if at every `or`-gate no assignment satisfies both
children simultaneously. -/
@[expose] def IsDeterministic (D : NNFCircuit V) : Prop :=
  ∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .or g₁ g₂ →
    ∀ α : V → Bool, ¬ (D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true ∧
      D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true)

/-- Definitional expansion of `NNFCircuit.IsDeterministic`. -/
lemma isDeterministic_def (D : NNFCircuit V) :
    D.IsDeterministic = (∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .or g₁ g₂ →
      ∀ α : V → Bool, ¬ (D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true ∧
        D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true)) := by rfl

@[simp, grind =]
lemma isDeterministic_iff {D : NNFCircuit V} :
    D.IsDeterministic ↔ ∀ (g : Fin D.numGates) (g₁ g₂ : Fin g.1), D.gates g = .or g₁ g₂ →
      ∀ α : V → Bool, ¬ (D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true ∧
        D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true) := by rfl

/-- An NNF circuit is in DNNF if it is decomposable. -/
@[expose] def IsDNNF (D : NNFCircuit V) : Prop :=
  D.IsDecomposable

/-- Definitional expansion of `NNFCircuit.IsDNNF`. -/
lemma isDNNF_def (D : NNFCircuit V) : D.IsDNNF = D.IsDecomposable := by rfl

@[simp, grind =]
lemma isDNNF_iff {D : NNFCircuit V} : D.IsDNNF ↔ D.IsDecomposable := by rfl

/-- An NNF circuit is in d-DNNF if it is both decomposable and deterministic. -/
@[expose] def IsDDNNF (D : NNFCircuit V) : Prop :=
  D.IsDecomposable ∧ D.IsDeterministic

/-- Definitional expansion of `NNFCircuit.IsDDNNF`. -/
lemma isDDNNF_def (D : NNFCircuit V) :
    D.IsDDNNF = (D.IsDecomposable ∧ D.IsDeterministic) := by rfl

@[simp, grind =]
lemma isDDNNF_iff {D : NNFCircuit V} :
    D.IsDDNNF ↔ D.IsDecomposable ∧ D.IsDeterministic := by rfl

/-- `D` is structured by vtree `τ` via gate-to-position map `lam` (SDNNF condition):
each gate's variables lie under its assigned vtree node, `or`-gates preserve positions, and
`and`-gates split their children strictly into the left and right child subtrees. -/
@[expose] def IsStructuredBy (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) : Prop :=
  (∀ g, D.subcircuitVars g ⊆ τ.posVars (lam g).1) ∧
  (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
    lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
    lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
  (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
    τ.isInternalPos (lam g).1 ∧
    (((lam g).1 ++ [false] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
      (lam g).1 ++ [true] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1) ∨
     ((lam g).1 ++ [true] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
      (lam g).1 ++ [false] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1)))

/-- Definitional expansion of `NNFCircuit.IsStructuredBy`. -/
lemma isStructuredBy_def (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    D.IsStructuredBy τ lam =
      ((∀ g, D.subcircuitVars g ⊆ τ.posVars (lam g).1) ∧
      (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
        lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
        lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
      (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
        τ.isInternalPos (lam g).1 ∧
        (((lam g).1 ++ [false] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
          (lam g).1 ++ [true] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1) ∨
         ((lam g).1 ++ [true] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
          (lam g).1 ++ [false] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1)))) := by rfl

@[simp, grind =]
lemma isStructuredBy_iff {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} :
    D.IsStructuredBy τ lam ↔
      (∀ g, D.subcircuitVars g ⊆ τ.posVars (lam g).1) ∧
      (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
        lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
        lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
      (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
        τ.isInternalPos (lam g).1 ∧
        (((lam g).1 ++ [false] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
          (lam g).1 ++ [true] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1) ∨
         ((lam g).1 ++ [true] <+: (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ∧
          (lam g).1 ++ [false] <+: (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1))) := by rfl

/-- `D` is completely structured by `(τ, lam)` if literal gates sit at their variable leaves,
`or`-gates preserve positions, and `and`-gates map their children to the immediate left and right
children of their assigned internal vtree node. -/
@[expose] def IsCompleteStructuredBy (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) : Prop :=
  (∀ g v b, D.gates g = .lit v b → τ.subtreeAt (lam g).1 = some (.leaf v)) ∧
  (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
    lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
    lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
  (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
    τ.isInternalPos (lam g).1 ∧
    (((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [false] ∧
      (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [true]) ∨
     ((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [true] ∧
      (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [false])))

/-- Definitional expansion of `NNFCircuit.IsCompleteStructuredBy`. -/
lemma isCompleteStructuredBy_def (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    D.IsCompleteStructuredBy τ lam =
      ((∀ g v b, D.gates g = .lit v b → τ.subtreeAt (lam g).1 = some (.leaf v)) ∧
      (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
        lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
        lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
      (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
        τ.isInternalPos (lam g).1 ∧
        (((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [false] ∧
          (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [true]) ∨
         ((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [true] ∧
          (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [false])))) := by rfl

@[simp, grind =]
lemma isCompleteStructuredBy_iff {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} :
    D.IsCompleteStructuredBy τ lam ↔
      (∀ g v b, D.gates g = .lit v b → τ.subtreeAt (lam g).1 = some (.leaf v)) ∧
      (∀ g g₁ g₂, D.gates g = .or g₁ g₂ →
        lam g = lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∧
        lam g = lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) ∧
      (∀ g g₁ g₂, D.gates g = .and g₁ g₂ →
        τ.isInternalPos (lam g).1 ∧
        (((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [false] ∧
          (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [true]) ∨
         ((lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 = (lam g).1 ++ [true] ∧
          (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 = (lam g).1 ++ [false]))) := by rfl

/-- Every gate in a completely structured NNF circuit has its subcircuit variables contained in
the variable set below its assigned vtree position. -/
theorem IsCompleteStructuredBy.subcircuitVars_subset {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (h : D.IsCompleteStructuredBy τ lam) (g : Fin D.numGates) :
    D.subcircuitVars g ⊆ τ.posVars (lam g).1 := by
  match hg : D.gates g with
  | .const b =>
    rw [subcircuitVars_const hg]
    exact Set.empty_subset _
  | .lit v b =>
    rw [subcircuitVars_lit hg, Vtree.posVars_of_subtreeAt (h.1 g v b hg)]
    simp
  | .and g₁ g₂ =>
    let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
    let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    have ih₁ := h.subcircuitVars_subset g₁'
    have ih₂ := h.subcircuitVars_subset g₂'
    obtain ⟨_, hdir⟩ := h.2.2 g g₁ g₂ hg
    have hpre₁ : (lam g).1 <+: (lam g₁').1 := by
      rcases hdir with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> [exact ⟨[false], h₁.symm⟩; exact ⟨[true], h₁.symm⟩]
    have hpre₂ : (lam g).1 <+: (lam g₂').1 := by
      rcases hdir with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;> [exact ⟨[true], h₂.symm⟩; exact ⟨[false], h₂.symm⟩]
    rw [subcircuitVars_and hg]
    exact Set.union_subset (ih₁.trans (Vtree.posVars_subset_of_prefix hpre₁))
      (ih₂.trans (Vtree.posVars_subset_of_prefix hpre₂))
  | .or g₁ g₂ =>
    let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
    let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    have ih₁ := h.subcircuitVars_subset g₁'
    have ih₂ := h.subcircuitVars_subset g₂'
    obtain ⟨heq₁, heq₂⟩ := h.2.1 g g₁ g₂ hg
    rw [subcircuitVars_or hg]
    exact Set.union_subset (heq₁ ▸ ih₁) (heq₂ ▸ ih₂)
termination_by g.val

/-- Complete structuredness implies structuredness. -/
theorem IsCompleteStructuredBy.isStructuredBy {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (h : D.IsCompleteStructuredBy τ lam) : D.IsStructuredBy τ lam := by
  refine ⟨h.subcircuitVars_subset, h.2.1, fun g g₁ g₂ hg ↦ ?_⟩
  obtain ⟨hint, hdir⟩ := h.2.2 g g₁ g₂ hg
  refine ⟨hint, ?_⟩
  rcases hdir with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨h₁ ▸ List.prefix_rfl, h₂ ▸ List.prefix_rfl⟩
  · exact .inr ⟨h₁ ▸ List.prefix_rfl, h₂ ▸ List.prefix_rfl⟩

/-- Any NNF circuit structured by a valid vtree is decomposable (a DNNF). -/
theorem IsStructuredBy.isDecomposable {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (h : D.IsStructuredBy τ lam) (hτ : τ.IsValid) : D.IsDecomposable := by
  intro g g₁ g₂ hg
  let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
  let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
  obtain ⟨hint, hdir⟩ := h.2.2 g g₁ g₂ hg
  have hdisj : Disjoint (τ.posVars (lam g₁').1) (τ.posVars (lam g₂').1) := by
    rcases hdir with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Vtree.disjoint_posVars_of_fork hτ hint h₁ h₂
    · exact (Vtree.disjoint_posVars_of_fork hτ hint h₂ h₁).symm
  exact hdisj.mono (h.1 g₁') (h.1 g₂')

/-- Any NNF circuit structured by a valid vtree is in DNNF. -/
theorem IsStructuredBy.isDNNF {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (h : D.IsStructuredBy τ lam) (hτ : τ.IsValid) : D.IsDNNF :=
  h.isDecomposable hτ

/-- The width of an SDNNF circuit `D` structured by `(τ, lam)`, defined as the maximum fiber
cardinality `|lam⁻¹(p)|` over all valid vtree positions `p`. -/
@[expose] def sdnnfWidth (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) : ℕ :=
  (Finset.univ : Finset {p : List Bool // p ∈ τ.ValidPos}).sup fun p ↦
    (Finset.univ.filter fun g ↦ lam g = p).card

/-- Definitional expansion of `NNFCircuit.sdnnfWidth`. -/
lemma sdnnfWidth_def (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    D.sdnnfWidth τ lam =
      (Finset.univ : Finset {p : List Bool // p ∈ τ.ValidPos}).sup fun p ↦
        (Finset.univ.filter fun g ↦ lam g = p).card := by rfl

/-- Fiber cardinality at every position is bounded by `D.sdnnfWidth τ lam`. -/
theorem card_fiber_le_sdnnfWidth (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (p : {p : List Bool // p ∈ τ.ValidPos}) :
    (Finset.univ.filter fun g ↦ lam g = p).card ≤ D.sdnnfWidth τ lam :=
  Finset.le_sup (f := fun q ↦ (Finset.univ.filter fun g ↦ lam g = q).card) (Finset.mem_univ p)

/-- `D` is a d-SDNNF structured by `(τ, lam)` if it is structured by `(τ, lam)` and
deterministic. -/
@[expose] def IsDSDNNF (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) : Prop :=
  D.IsStructuredBy τ lam ∧ D.IsDeterministic

/-- Definitional expansion of `NNFCircuit.IsDSDNNF`. -/
lemma isDSDNNF_def (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    D.IsDSDNNF τ lam = (D.IsStructuredBy τ lam ∧ D.IsDeterministic) := by rfl

@[simp, grind =]
lemma isDSDNNF_iff {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} :
    D.IsDSDNNF τ lam ↔ D.IsStructuredBy τ lam ∧ D.IsDeterministic := by rfl

/-- Every d-SDNNF structured by a valid vtree is a d-DNNF. -/
theorem IsDSDNNF.isDDNNF {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (h : D.IsDSDNNF τ lam) (hτ : τ.IsValid) : D.IsDDNNF :=
  ⟨h.1.isDecomposable hτ, h.2⟩

end NNFCircuit

end NNFCircuits

/-! ### 2. Complete OBDDs and Slimness -/

section CompleteOBDDs

/-- Node type at level `i : Fin (n + 1)` of a complete OBDD with level widths `w : Fin n → ℕ`:
an index in `Fin (w i)` for decision levels `i.val < n`, and a Boolean sink `Bool` at level `n`. -/
@[expose] def OBDDNode {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) : Type :=
  if h : i.val < n then Fin (w ⟨i.val, h⟩) else Bool

namespace OBDDNode

/-- Embed a decision node index `Fin (w ⟨i.val, h⟩)` into `OBDDNode w i` when `i.val < n`. -/
def ofFin {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : i.val < n)
    (x : Fin (w ⟨i.val, h⟩)) : OBDDNode w i :=
  cast (by simp only [OBDDNode, h, ↓reduceDIte]) x

/-- Extract the decision node index from `OBDDNode w i` when `i.val < n`. -/
def toFin {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : i.val < n)
    (u : OBDDNode w i) : Fin (w ⟨i.val, h⟩) :=
  cast (by simp only [OBDDNode, h, ↓reduceDIte]) u

/-- Embed a Boolean sink value into `OBDDNode w i` when `¬ i.val < n` (at level `n`). -/
def ofBool {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : ¬ i.val < n)
    (b : Bool) : OBDDNode w i :=
  cast (by simp only [OBDDNode, h, ↓reduceDIte]) b

/-- Extract the Boolean sink value from `OBDDNode w i` when `¬ i.val < n` (at level `n`). -/
def toBool {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : ¬ i.val < n)
    (u : OBDDNode w i) : Bool :=
  cast (by simp only [OBDDNode, h, ↓reduceDIte]) u

@[simp]
lemma toFin_ofFin {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : i.val < n)
    (x : Fin (w ⟨i.val, h⟩)) : (ofFin h x).toFin h = x := by
  simp [ofFin, toFin]

@[simp]
lemma ofFin_toFin {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : i.val < n)
    (u : OBDDNode w i) : ofFin h (u.toFin h) = u := by
  simp [ofFin, toFin]

@[simp]
lemma toBool_ofBool {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : ¬ i.val < n)
    (b : Bool) : (ofBool (w := w) h b).toBool h = b := by
  simp [ofBool, toBool]

@[simp]
lemma ofBool_toBool {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : ¬ i.val < n)
    (u : OBDDNode w i) : ofBool h (u.toBool h) = u := by
  simp [ofBool, toBool]

/-- Map a Boolean function over the sink level `¬ i.val < n`, leaving decision levels unchanged. -/
def mapBool {n : ℕ} {w : Fin n → ℕ} (f : Bool → Bool) {i : Fin (n + 1)}
    (u : OBDDNode w i) : OBDDNode w i :=
  if h : i.val < n then u else ofBool h (f (u.toBool h))

@[simp]
lemma toFin_mapBool {n : ℕ} {w : Fin n → ℕ} (f : Bool → Bool) {i : Fin (n + 1)}
    (h : i.val < n) (u : OBDDNode w i) : (u.mapBool f).toFin h = u.toFin h := by
  simp [mapBool, h]

@[simp]
lemma toBool_mapBool {n : ℕ} {w : Fin n → ℕ} (f : Bool → Bool) {i : Fin (n + 1)}
    (h : ¬ i.val < n) (u : OBDDNode w i) : (u.mapBool f).toBool h = f (u.toBool h) := by
  simp [mapBool, h]

/-- Pair two level-`i` OBDD nodes into the product OBDD node space. -/
def pair {n : ℕ} {w₁ w₂ : Fin n → ℕ} (op : Bool → Bool → Bool) {i : Fin (n + 1)}
    (u₁ : OBDDNode w₁ i) (u₂ : OBDDNode w₂ i) : OBDDNode (fun j ↦ w₁ j * w₂ j) i :=
  if h : i.val < n then
    ofFin h (finProdFinEquiv (u₁.toFin h, u₂.toFin h))
  else
    ofBool h (op (u₁.toBool h) (u₂.toBool h))

@[simp]
lemma toFin_pair {n : ℕ} {w₁ w₂ : Fin n → ℕ} (op : Bool → Bool → Bool) {i : Fin (n + 1)}
    (h : i.val < n) (u₁ : OBDDNode w₁ i) (u₂ : OBDDNode w₂ i) :
    (pair op u₁ u₂).toFin h = finProdFinEquiv (u₁.toFin h, u₂.toFin h) := by
  simp [pair, h]

@[simp]
lemma toBool_pair {n : ℕ} {w₁ w₂ : Fin n → ℕ} (op : Bool → Bool → Bool) {i : Fin (n + 1)}
    (h : ¬ i.val < n) (u₁ : OBDDNode w₁ i) (u₂ : OBDDNode w₂ i) :
    (pair op u₁ u₂).toBool h = op (u₁.toBool h) (u₂.toBool h) := by
  simp [pair, h]

end OBDDNode

/-- A complete ordered binary decision diagram (complete `π`-OBDD) over variables `V` ordered by
`π : Fin n ≃ V`. -/
@[nolint unusedArguments]
structure CompleteOBDD (V : Type*) {n : ℕ} (π : Fin n ≃ V) where
  /-- Number of decision nodes at each variable level `i : Fin n`. -/
  levelWidth : Fin n → ℕ
  /-- Root node at level `0`. -/
  root : OBDDNode levelWidth 0
  /-- `0`-transition from a node at level `i` to level `i + 1`. -/
  low : (i : Fin n) → Fin (levelWidth i) → OBDDNode levelWidth i.succ
  /-- `1`-transition from a node at level `i` to level `i + 1`. -/
  high : (i : Fin n) → Fin (levelWidth i) → OBDDNode levelWidth i.succ

namespace CompleteOBDD

section Eval

variable {V : Type*} {n : ℕ} {π : Fin n ≃ V}

/-- Width of a complete OBDD, defined as the maximum number of decision nodes at any level. -/
@[expose] def width (B : CompleteOBDD V π) : ℕ :=
  Finset.univ.sup B.levelWidth

/-- Definitional expansion of `CompleteOBDD.width`. -/
lemma width_def (B : CompleteOBDD V π) : B.width = Finset.univ.sup B.levelWidth := by rfl

lemma levelWidth_le_width (B : CompleteOBDD V π) (i : Fin n) : B.levelWidth i ≤ B.width :=
  Finset.le_sup (Finset.mem_univ i)

/-- Evaluate `B` starting from node `u` at level `i` under assignment `α`. -/
@[expose] def evalFrom (B : CompleteOBDD V π) (α : V → Bool) (i : Fin (n + 1))
    (u : OBDDNode B.levelWidth i) : Bool :=
  if h : i.val < n then
    let idx : Fin n := ⟨i.val, h⟩
    let next : OBDDNode B.levelWidth idx.succ :=
      if α (π idx) then B.high idx (u.toFin h) else B.low idx (u.toFin h)
    evalFrom B α idx.succ next
  else
    u.toBool h
termination_by n - i.val
decreasing_by simp; omega

@[simp]
lemma evalFrom_last (B : CompleteOBDD V π) (α : V → Bool)
    (u : OBDDNode B.levelWidth (Fin.last n)) :
    B.evalFrom α (Fin.last n) u = u.toBool (Nat.lt_irrefl n) := by
  rw [evalFrom]
  simp

lemma evalFrom_castSucc (B : CompleteOBDD V π) (α : V → Bool) (i : Fin n)
    (x : Fin (B.levelWidth i)) :
    B.evalFrom α i.castSucc (OBDDNode.ofFin i.isLt x) =
      B.evalFrom α i.succ (if α (π i) then B.high i x else B.low i x) := by
  conv_lhs => rw [evalFrom]
  simp [i.isLt]

/-- Evaluate the complete OBDD `B` from its root under assignment `α`. -/
@[expose] def eval (B : CompleteOBDD V π) (α : V → Bool) : Bool :=
  B.evalFrom α 0 B.root

/-- Definitional expansion of `CompleteOBDD.eval`. -/
lemma eval_def (B : CompleteOBDD V π) (α : V → Bool) : B.eval α = B.evalFrom α 0 B.root := by rfl

/-- The unique node at level `i : Fin (n + 1)` reached from `B.root` along assignment `α`. -/
@[expose] def reachNode (B : CompleteOBDD V π) (α : V → Bool) :
    (i : Fin (n + 1)) → OBDDNode B.levelWidth i :=
  Fin.induction B.root fun j u ↦
    if α (π j) then B.high j (u.toFin j.isLt) else B.low j (u.toFin j.isLt)

@[simp]
lemma reachNode_zero (B : CompleteOBDD V π) (α : V → Bool) : B.reachNode α 0 = B.root := by
  simp [reachNode]

@[simp]
lemma reachNode_succ (B : CompleteOBDD V π) (α : V → Bool) (j : Fin n) :
    B.reachNode α j.succ =
      if α (π j) then B.high j ((B.reachNode α j.castSucc).toFin j.isLt)
      else B.low j ((B.reachNode α j.castSucc).toFin j.isLt) := by
  simp [reachNode]

/-- Evaluating `B` from `B.root` equals evaluating `B` from the node reached at any level `i`. -/
theorem eval_eq_evalFrom_reachNode (B : CompleteOBDD V π) (α : V → Bool) (i : Fin (n + 1)) :
    B.eval α = B.evalFrom α i (B.reachNode α i) := by
  induction i using Fin.induction with
  | zero => rw [eval_def, reachNode_zero]
  | succ j ih =>
    rw [ih, reachNode_succ]
    conv_lhs =>
      rw [← OBDDNode.ofFin_toFin j.isLt (B.reachNode α j.castSucc), evalFrom_castSucc]

/-- Evaluating `B` equals reading the Boolean sink reached at level `Fin.last n`. -/
theorem eval_eq_toBool_reachNode_last (B : CompleteOBDD V π) (α : V → Bool) :
    B.eval α = (B.reachNode α (Fin.last n)).toBool (Nat.lt_irrefl n) := by
  rw [B.eval_eq_evalFrom_reachNode α (Fin.last n), evalFrom_last]

end Eval

section Combinators

variable {V : Type*} {n : ℕ} {π : Fin n ≃ V}

/-- Negation of a complete OBDD by complementing its sink labels. -/
def not (B : CompleteOBDD V π) : CompleteOBDD V π where
  levelWidth := B.levelWidth
  root := B.root.mapBool (! ·)
  low i x := (B.low i x).mapBool (! ·)
  high i x := (B.high i x).mapBool (! ·)

@[simp]
lemma levelWidth_not (B : CompleteOBDD V π) : B.not.levelWidth = B.levelWidth := by rfl

@[simp]
theorem width_not (B : CompleteOBDD V π) : B.not.width = B.width := by rfl

private lemma reachNode_not_spec (B : CompleteOBDD V π) (α : V → Bool) (i : Fin (n + 1)) :
    (∀ h : i.val < n, ((B.not.reachNode α i).toFin h).val = ((B.reachNode α i).toFin h).val) ∧
    (∀ h : ¬ i.val < n, (B.not.reachNode α i).toBool h = !(B.reachNode α i).toBool h) := by
  induction i using Fin.induction with
  | zero =>
    constructor
    · intro h
      change ((B.not.root).toFin h).val = _
      simp [not]
    · intro h
      change (B.not.root).toBool h = _
      simp [not]
  | succ j ih =>
    have hidx : (B.not.reachNode α j.castSucc).toFin j.isLt =
        (B.reachNode α j.castSucc).toFin j.isLt :=
      Fin.ext (ih.1 j.isLt)
    constructor
    · intro h
      rw [reachNode_succ, reachNode_succ, hidx]
      split_ifs
      · change (((B.high j _).mapBool (! ·)).toFin h).val = _
        simp
      · change (((B.low j _).mapBool (! ·)).toFin h).val = _
        simp
    · intro h
      rw [reachNode_succ, reachNode_succ, hidx]
      split_ifs
      · change (((B.high j _).mapBool (! ·)).toBool h) = _
        simp
      · change (((B.low j _).mapBool (! ·)).toBool h) = _
        simp

@[simp, grind =]
theorem eval_not (B : CompleteOBDD V π) (α : V → Bool) :
    B.not.eval α = !(B.eval α) := by
  rw [eval_eq_toBool_reachNode_last, eval_eq_toBool_reachNode_last]
  exact (reachNode_not_spec B α (Fin.last n)).2 (Nat.lt_irrefl n)

/-- Pointwise binary Boolean combination of two complete `π`-OBDDs via the product
construction. -/
def prod (op : Bool → Bool → Bool) (B₁ B₂ : CompleteOBDD V π) : CompleteOBDD V π where
  levelWidth i := B₁.levelWidth i * B₂.levelWidth i
  root := OBDDNode.pair op B₁.root B₂.root
  low i x :=
    let p := finProdFinEquiv.symm x
    OBDDNode.pair op (B₁.low i p.1) (B₂.low i p.2)
  high i x :=
    let p := finProdFinEquiv.symm x
    OBDDNode.pair op (B₁.high i p.1) (B₂.high i p.2)

@[simp]
lemma levelWidth_prod (op : Bool → Bool → Bool) (B₁ B₂ : CompleteOBDD V π) (i : Fin n) :
    (B₁.prod op B₂).levelWidth i = B₁.levelWidth i * B₂.levelWidth i := by rfl

private lemma reachNode_prod_spec (op : Bool → Bool → Bool) (B₁ B₂ : CompleteOBDD V π)
    (α : V → Bool) (i : Fin (n + 1)) :
    (∀ h : i.val < n,
      (((B₁.prod op B₂).reachNode α i).toFin h).val =
        (finProdFinEquiv ((B₁.reachNode α i).toFin h, (B₂.reachNode α i).toFin h)).val) ∧
    (∀ h : ¬ i.val < n,
      ((B₁.prod op B₂).reachNode α i).toBool h =
        op ((B₁.reachNode α i).toBool h) ((B₂.reachNode α i).toBool h)) := by
  induction i using Fin.induction with
  | zero =>
    constructor
    · intro h
      change ((OBDDNode.pair op B₁.root B₂.root).toFin h).val = _
      simp
    · intro h
      change (OBDDNode.pair op B₁.root B₂.root).toBool h = _
      simp
  | succ j ih =>
    have hidx : ((B₁.prod op B₂).reachNode α j.castSucc).toFin j.isLt =
        finProdFinEquiv ((B₁.reachNode α j.castSucc).toFin j.isLt,
          (B₂.reachNode α j.castSucc).toFin j.isLt) :=
      Fin.ext (ih.1 j.isLt)
    constructor
    · intro h
      rw [reachNode_succ, reachNode_succ, reachNode_succ, hidx]
      split_ifs
      · change ((OBDDNode.pair op (B₁.high j _) (B₂.high j _)).toFin h).val = _
        simp
      · change ((OBDDNode.pair op (B₁.low j _) (B₂.low j _)).toFin h).val = _
        simp
    · intro h
      rw [reachNode_succ, reachNode_succ, reachNode_succ, hidx]
      split_ifs
      · change (OBDDNode.pair op (B₁.high j _) (B₂.high j _)).toBool h = _
        simp
      · change (OBDDNode.pair op (B₁.low j _) (B₂.low j _)).toBool h = _
        simp

@[simp, grind =]
theorem eval_prod (op : Bool → Bool → Bool) (B₁ B₂ : CompleteOBDD V π) (α : V → Bool) :
    (B₁.prod op B₂).eval α = op (B₁.eval α) (B₂.eval α) := by
  rw [eval_eq_toBool_reachNode_last, eval_eq_toBool_reachNode_last,
    eval_eq_toBool_reachNode_last]
  exact (reachNode_prod_spec op B₁ B₂ α (Fin.last n)).2 (Nat.lt_irrefl n)

theorem width_prod_le (op : Bool → Bool → Bool) (B₁ B₂ : CompleteOBDD V π) :
    (B₁.prod op B₂).width ≤ B₁.width * B₂.width := by
  rw [width_def]
  exact Finset.sup_le fun i _ ↦
    Nat.mul_le_mul (B₁.levelWidth_le_width i) (B₂.levelWidth_le_width i)

/-- Conjunction of two complete `π`-OBDDs via the product construction. -/
def and (B₁ B₂ : CompleteOBDD V π) : CompleteOBDD V π :=
  B₁.prod (· && ·) B₂

/-- Disjunction of two complete `π`-OBDDs via the product construction. -/
def or (B₁ B₂ : CompleteOBDD V π) : CompleteOBDD V π :=
  B₁.prod (· || ·) B₂

@[simp, grind =]
theorem eval_and (B₁ B₂ : CompleteOBDD V π) (α : V → Bool) :
    (B₁.and B₂).eval α = (B₁.eval α && B₂.eval α) :=
  eval_prod (· && ·) B₁ B₂ α

@[simp, grind =]
theorem eval_or (B₁ B₂ : CompleteOBDD V π) (α : V → Bool) :
    (B₁.or B₂).eval α = (B₁.eval α || B₂.eval α) :=
  eval_prod (· || ·) B₁ B₂ α

theorem width_and_le (B₁ B₂ : CompleteOBDD V π) :
    (B₁.and B₂).width ≤ B₁.width * B₂.width :=
  width_prod_le (· && ·) B₁ B₂

theorem width_or_le (B₁ B₂ : CompleteOBDD V π) :
    (B₁.or B₂).width ≤ B₁.width * B₂.width :=
  width_prod_le (· || ·) B₁ B₂

end Combinators

end CompleteOBDD

section Slimness

/-- A Boolean function `f : (V → Bool) → Bool` has complete `π`-OBDD width at most `w` if it is
computed by some complete `π`-OBDD of width at most `w`. -/
@[expose] def HasCompleteOBDDWidthLe {V : Type*} {n : ℕ} (f : (V → Bool) → Bool) (π : Fin n ≃ V)
    (w : ℕ) : Prop :=
  ∃ B : CompleteOBDD V π, B.width ≤ w ∧ ∀ α, B.eval α = f α

/-- Definitional expansion of `HasCompleteOBDDWidthLe`. -/
lemma hasCompleteOBDDWidthLe_def {V : Type*} {n : ℕ} (f : (V → Bool) → Bool) (π : Fin n ≃ V)
    (w : ℕ) :
    HasCompleteOBDDWidthLe f π w =
      (∃ B : CompleteOBDD V π, B.width ≤ w ∧ ∀ α, B.eval α = f α) := by rfl

@[simp, grind =]
lemma hasCompleteOBDDWidthLe_iff {V : Type*} {n : ℕ} {f : (V → Bool) → Bool}
    {π : Fin n ≃ V} {w : ℕ} :
    HasCompleteOBDDWidthLe f π w ↔
      ∃ B : CompleteOBDD V π, B.width ≤ w ∧ ∀ α, B.eval α = f α := by rfl

theorem HasCompleteOBDDWidthLe.mono {V : Type*} {n : ℕ} {f : (V → Bool) → Bool}
    {π : Fin n ≃ V} {w₁ w₂ : ℕ} (h : HasCompleteOBDDWidthLe f π w₁) (hle : w₁ ≤ w₂) :
    HasCompleteOBDDWidthLe f π w₂ :=
  let ⟨B, hBw, hev⟩ := h
  ⟨B, hBw.trans hle, hev⟩

theorem HasCompleteOBDDWidthLe.not {V : Type*} {n : ℕ} {f : (V → Bool) → Bool}
    {π : Fin n ≃ V} {w : ℕ} (h : HasCompleteOBDDWidthLe f π w) :
    HasCompleteOBDDWidthLe (fun α ↦ !(f α)) π w :=
  let ⟨B, hBw, hev⟩ := h
  ⟨B.not, B.width_not ▸ hBw, fun α ↦ by simp [hev α]⟩

theorem HasCompleteOBDDWidthLe.and {V : Type*} {n : ℕ} {f₁ f₂ : (V → Bool) → Bool}
    {π : Fin n ≃ V} {w₁ w₂ : ℕ} (h₁ : HasCompleteOBDDWidthLe f₁ π w₁)
    (h₂ : HasCompleteOBDDWidthLe f₂ π w₂) :
    HasCompleteOBDDWidthLe (fun α ↦ f₁ α && f₂ α) π (w₁ * w₂) :=
  let ⟨B₁, hB₁, hev₁⟩ := h₁
  let ⟨B₂, hB₂, hev₂⟩ := h₂
  ⟨B₁.and B₂, (B₁.width_and_le B₂).trans (Nat.mul_le_mul hB₁ hB₂),
    fun α ↦ by simp [hev₁ α, hev₂ α]⟩

theorem HasCompleteOBDDWidthLe.or {V : Type*} {n : ℕ} {f₁ f₂ : (V → Bool) → Bool}
    {π : Fin n ≃ V} {w₁ w₂ : ℕ} (h₁ : HasCompleteOBDDWidthLe f₁ π w₁)
    (h₂ : HasCompleteOBDDWidthLe f₂ π w₂) :
    HasCompleteOBDDWidthLe (fun α ↦ f₁ α || f₂ α) π (w₁ * w₂) :=
  let ⟨B₁, hB₁, hev₁⟩ := h₁
  let ⟨B₂, hB₂, hev₂⟩ := h₂
  ⟨B₁.or B₂, (B₁.width_or_le B₂).trans (Nat.mul_le_mul hB₁ hB₂),
    fun α ↦ by simp [hev₁ α, hev₂ α]⟩

/-- A Boolean function `f : (V → Bool) → Bool` has complete SDNNF width at most `w` over vtree `τ`
if there exists an NNF circuit completely structured by `τ` of width at most `w` computing `f`. -/
@[expose] def HasCompleteSDNNFWidthLe {V : Type*} (f : (V → Bool) → Bool) (τ : Vtree V)
    (w : ℕ) : Prop :=
  ∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
    D.IsCompleteStructuredBy τ lam ∧ D.sdnnfWidth τ lam ≤ w ∧ ∀ α, D.eval α = f α

/-- Definitional expansion of `HasCompleteSDNNFWidthLe`. -/
lemma hasCompleteSDNNFWidthLe_def {V : Type*} (f : (V → Bool) → Bool) (τ : Vtree V)
    (w : ℕ) :
    HasCompleteSDNNFWidthLe f τ w =
      (∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
        D.IsCompleteStructuredBy τ lam ∧ D.sdnnfWidth τ lam ≤ w ∧ ∀ α, D.eval α = f α) := by rfl

@[simp, grind =]
lemma hasCompleteSDNNFWidthLe_iff {V : Type*} {f : (V → Bool) → Bool} {τ : Vtree V}
    {w : ℕ} :
    HasCompleteSDNNFWidthLe f τ w ↔
      ∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
        D.IsCompleteStructuredBy τ lam ∧ D.sdnnfWidth τ lam ≤ w ∧ ∀ α, D.eval α = f α := by rfl

theorem HasCompleteSDNNFWidthLe.mono {V : Type*} {f : (V → Bool) → Bool} {τ : Vtree V}
    {w₁ w₂ : ℕ} (h : HasCompleteSDNNFWidthLe f τ w₁) (hle : w₁ ≤ w₂) :
    HasCompleteSDNNFWidthLe f τ w₂ :=
  let ⟨D, lam, hstr, hw, hev⟩ := h
  ⟨D, lam, hstr, hw.trans hle, hev⟩

/-- A class `ℱ` of `n`-ary Boolean functions is `h`-slim for complete OBDDs if every `f ∈ ℱ n`
admits a complete `π`-OBDD of width at most `h n` for every variable ordering
`π : Fin n ≃ Fin n`. -/
@[expose] def IsSlimForCompleteOBDD (ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) (h : ℕ → ℕ) :
    Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
    ∀ (π : Fin n ≃ Fin n), HasCompleteOBDDWidthLe f π (h n)

/-- Definitional expansion of `IsSlimForCompleteOBDD`. -/
lemma isSlimForCompleteOBDD_def (ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) (h : ℕ → ℕ) :
    IsSlimForCompleteOBDD ℱ h =
      (∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
        ∀ (π : Fin n ≃ Fin n), HasCompleteOBDDWidthLe f π (h n)) := by rfl

@[simp, grind =]
lemma isSlimForCompleteOBDD_iff {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h : ℕ → ℕ} :
    IsSlimForCompleteOBDD ℱ h ↔
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
        ∀ (π : Fin n ≃ Fin n), HasCompleteOBDDWidthLe f π (h n) := by rfl

theorem IsSlimForCompleteOBDD.mono {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h₁ h₂ : ℕ → ℕ}
    (h : IsSlimForCompleteOBDD ℱ h₁) (hle : ∀ n, h₁ n ≤ h₂ n) :
    IsSlimForCompleteOBDD ℱ h₂ :=
  fun n f hf π ↦ (h n f hf π).mono (hle n)

/-- A class `ℱ` of `n`-ary Boolean functions is `h`-slim for complete SDNNFs if every `f ∈ ℱ n`
admits a complete SDNNF structured by `τ` of width at most `h n` for every full vtree `τ` over
`Fin n`. -/
@[expose] def IsSlimForCompleteSDNNF (ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) (h : ℕ → ℕ) :
    Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
    ∀ (τ : Vtree (Fin n)), τ.IsFullOver → HasCompleteSDNNFWidthLe f τ (h n)

/-- Definitional expansion of `IsSlimForCompleteSDNNF`. -/
lemma isSlimForCompleteSDNNF_def (ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) (h : ℕ → ℕ) :
    IsSlimForCompleteSDNNF ℱ h =
      (∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
        ∀ (τ : Vtree (Fin n)), τ.IsFullOver → HasCompleteSDNNFWidthLe f τ (h n)) := by rfl

@[simp, grind =]
lemma isSlimForCompleteSDNNF_iff {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h : ℕ → ℕ} :
    IsSlimForCompleteSDNNF ℱ h ↔
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), f ∈ ℱ n →
        ∀ (τ : Vtree (Fin n)), τ.IsFullOver → HasCompleteSDNNFWidthLe f τ (h n) := by rfl

theorem IsSlimForCompleteSDNNF.mono {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h₁ h₂ : ℕ → ℕ}
    (h : IsSlimForCompleteSDNNF ℱ h₁) (hle : ∀ n, h₁ n ≤ h₂ n) :
    IsSlimForCompleteSDNNF ℱ h₂ :=
  fun n f hf τ hτ ↦ (h n f hf τ hτ).mono (hle n)

end Slimness

end CompleteOBDDs

/-! ### 3. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Two-variable vtree `.node (.leaf 0) (.leaf 1)` over `Fin 2`. -/
@[expose] def xorVtree2 : Vtree (Fin 2) :=
  .node (.leaf 0) (.leaf 1)

lemma xorVtree2_subtreeAt_false : xorVtree2.subtreeAt [false] = some (.leaf 0) := by rfl

lemma xorVtree2_subtreeAt_true : xorVtree2.subtreeAt [true] = some (.leaf 1) := by rfl

lemma xorVtree2_mem_validPos_false : [false] ∈ xorVtree2.ValidPos := by
  rw [Vtree.mem_validPos_iff, xorVtree2_subtreeAt_false]; rfl

lemma xorVtree2_mem_validPos_true : [true] ∈ xorVtree2.ValidPos := by
  rw [Vtree.mem_validPos_iff, xorVtree2_subtreeAt_true]; rfl

lemma xorVtree2_not_mem_validPos_false_cons (b : Bool) (r : List Bool) :
    (false :: b :: r) ∉ xorVtree2.ValidPos := by
  rw [Vtree.mem_validPos_iff]; simp [xorVtree2]

lemma xorVtree2_not_mem_validPos_true_cons (b : Bool) (r : List Bool) :
    (true :: b :: r) ∉ xorVtree2.ValidPos := by
  rw [Vtree.mem_validPos_iff]; simp [xorVtree2]

lemma xorVtree2_mem_varSet (v : Fin 2) : v ∈ xorVtree2.varSet := by
  rw [Vtree.mem_varSet_iff]; fin_cases v <;> simp [xorVtree2]

/-- Gate specification for the 7-gate XOR d-SDNNF witness `xorSDNNF2`. -/
def xorSDNNF2Gates (i : Fin 7) : NNFGate (Fin 2) (Fin i.val) :=
  if h0 : i.val = 0 then .lit 0 true
  else if h1 : i.val = 1 then .lit 1 false
  else if h2 : i.val = 2 then .and ⟨0, by omega⟩ ⟨1, by omega⟩
  else if h3 : i.val = 3 then .lit 0 false
  else if h4 : i.val = 4 then .lit 1 true
  else if h5 : i.val = 5 then .and ⟨3, by omega⟩ ⟨4, by omega⟩
  else .or ⟨2, by have := i.isLt; omega⟩ ⟨5, by have := i.isLt; omega⟩

/-- Concrete 7-gate d-SDNNF circuit computing `x₀ ⊕ x₁` over `Fin 2`. -/
def xorSDNNF2 : NNFCircuit (Fin 2) :=
  { numGates := 7, gates := xorSDNNF2Gates, output := ⟨6, by decide⟩ }

/-- Gate-to-vtree-position assignment structuring `xorSDNNF2` over `xorVtree2`. -/
def xorLam2 : Fin xorSDNNF2.numGates → {p : List Bool // p ∈ xorVtree2.ValidPos}
  | ⟨0, _⟩ => ⟨[false], by simp [xorVtree2]⟩
  | ⟨1, _⟩ => ⟨[true], by simp [xorVtree2]⟩
  | ⟨2, _⟩ => ⟨[], by simp⟩
  | ⟨3, _⟩ => ⟨[false], by simp [xorVtree2]⟩
  | ⟨4, _⟩ => ⟨[true], by simp [xorVtree2]⟩
  | ⟨5, _⟩ => ⟨[], by simp⟩
  | ⟨6, _⟩ => ⟨[], by simp⟩

/-- Complete d-SDNNF witness for `xor (α 0) (α 1)` over `xorVtree2` with width `3`. -/
theorem xorSDNNF2_witness :
    xorSDNNF2.IsCompleteStructuredBy xorVtree2 xorLam2 ∧
    xorSDNNF2.IsDSDNNF xorVtree2 xorLam2 ∧
    xorSDNNF2.IsDDNNF ∧
    xorSDNNF2.sdnnfWidth xorVtree2 xorLam2 = 3 ∧
    (∀ α : Fin 2 → Bool, xorSDNNF2.eval α = xor (α 0) (α 1)) := by
  have hg2 : xorSDNNF2.gates ⟨2, by decide⟩ = .and ⟨0, by decide⟩ ⟨1, by decide⟩ := by rfl
  have hg5 : xorSDNNF2.gates ⟨5, by decide⟩ = .and ⟨3, by decide⟩ ⟨4, by decide⟩ := by rfl
  have hg6 : xorSDNNF2.gates ⟨6, by decide⟩ = .or ⟨2, by decide⟩ ⟨5, by decide⟩ := by rfl
  have hcomp : xorSDNNF2.IsCompleteStructuredBy xorVtree2 xorLam2 := by
    refine ⟨fun g v b hg ↦ ?_, fun g g₁ g₂ hg ↦ ?_, fun g g₁ g₂ hg ↦ ?_⟩
    · fin_cases g <;> simp_all [xorSDNNF2, xorSDNNF2Gates, xorLam2, xorVtree2]
    · fin_cases g <;> simp only [xorSDNNF2, xorSDNNF2Gates] at hg <;> cases hg
      exact ⟨rfl, rfl⟩
    · fin_cases g <;> simp only [xorSDNNF2, xorSDNNF2Gates] at hg <;> cases hg
      · exact ⟨⟨.leaf 0, .leaf 1, rfl⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨.leaf 0, .leaf 1, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  have hstr := hcomp.isStructuredBy
  have hdet : xorSDNNF2.IsDeterministic := by
    intro g g₁ g₂ hg α ⟨h1, h2⟩
    fin_cases g <;> simp only [xorSDNNF2, xorSDNNF2Gates] at hg <;> cases hg
    have e1 : xorSDNNF2.evalGate α ⟨2, by decide⟩ = true := h1
    have e2 : xorSDNNF2.evalGate α ⟨5, by decide⟩ = true := h2
    have hg2' : xorSDNNF2.gates ⟨2, by decide⟩ = .and ⟨0, by decide⟩ ⟨1, by decide⟩ := by rfl
    have hg5' : xorSDNNF2.gates ⟨5, by decide⟩ = .and ⟨3, by decide⟩ ⟨4, by decide⟩ := by rfl
    rw [NNFCircuit.evalGate_and (D := xorSDNNF2) (g := ⟨2, by decide⟩) hg2',
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨0, by decide⟩) rfl,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨1, by decide⟩) rfl] at e1
    rw [NNFCircuit.evalGate_and (D := xorSDNNF2) (g := ⟨5, by decide⟩) hg5',
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨3, by decide⟩) rfl,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨4, by decide⟩) rfl] at e2
    cases h0 : α 0 <;> cases h1' : α 1 <;> simp_all
  have hds : xorSDNNF2.IsDSDNNF xorVtree2 xorLam2 := ⟨hstr, hdet⟩
  have hv : xorVtree2.IsValid := by rw [Vtree.isValid_iff]; decide
  have hw : xorSDNNF2.sdnnfWidth xorVtree2 xorLam2 = 3 := by decide
  have hev : ∀ α : Fin 2 → Bool, xorSDNNF2.eval α = xor (α 0) (α 1) := by
    intro α
    rw [NNFCircuit.eval_def]
    change xorSDNNF2.evalGate α ⟨6, by decide⟩ = _
    rw [NNFCircuit.evalGate_or (D := xorSDNNF2) (g := ⟨6, by decide⟩) hg6,
      NNFCircuit.evalGate_and (D := xorSDNNF2) (g := ⟨2, by decide⟩) hg2,
      NNFCircuit.evalGate_and (D := xorSDNNF2) (g := ⟨5, by decide⟩) hg5,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨0, by decide⟩) rfl,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨1, by decide⟩) rfl,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨3, by decide⟩) rfl,
      NNFCircuit.evalGate_lit (D := xorSDNNF2) (g := ⟨4, by decide⟩) rfl]
    cases α 0 <;> cases α 1 <;> rfl
  exact ⟨hcomp, hds, hds.isDDNNF hv, hw, hev⟩

/-- Gate specification for the 3-gate non-deterministic disjunction `nonDetOr2`. -/
def nonDetOr2Gates (i : Fin 3) : NNFGate (Fin 2) (Fin i.val) :=
  if h0 : i.val = 0 then .lit 0 true
  else if h1 : i.val = 1 then .lit 1 true
  else .or ⟨0, by have := i.isLt; omega⟩ ⟨1, by have := i.isLt; omega⟩

/-- Non-deterministic 3-gate disjunction circuit `x₀ ∨ x₁` over `Fin 2`. -/
def nonDetOr2 : NNFCircuit (Fin 2) :=
  { numGates := 3, gates := nonDetOr2Gates, output := ⟨2, by decide⟩ }

/-- Negative witness: `x₀ ∨ x₁` is not deterministic. -/
theorem not_isDeterministic_nonDetOr2 : ¬ nonDetOr2.IsDeterministic := by
  intro h
  refine h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl (fun _ ↦ true) ⟨?_, ?_⟩
  · rw [NNFCircuit.evalGate_lit (D := nonDetOr2) (g := ⟨0, by decide⟩) rfl]; rfl
  · rw [NNFCircuit.evalGate_lit (D := nonDetOr2) (g := ⟨1, by decide⟩) rfl]; rfl

/-- Canonical width-`2` complete `π`-OBDD computing the parity of `n` Boolean variables. -/
@[expose] def parityOBDD {V : Type*} {n : ℕ} (π : Fin n ≃ V) : CompleteOBDD V π where
  levelWidth _ := 2
  root :=
    if h : (0 : Fin (n + 1)).val < n then OBDDNode.ofFin h 0
    else OBDDNode.ofBool h false
  low _ s :=
    if h : _ < n then OBDDNode.ofFin h ⟨s.val, by exact s.isLt⟩
    else OBDDNode.ofBool h (s.val == 1)
  high _ s :=
    if h : _ < n then OBDDNode.ofFin h ⟨1 - s.val, by have := s.isLt; omega⟩
    else OBDDNode.ofBool h (s.val == 0)

private def prefixParity {V : Type*} {n : ℕ} (π : Fin n ≃ V) (α : V → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n then xor (prefixParity π α k) (α (π ⟨k, h⟩))
    else prefixParity π α k

private lemma prefixParity_eq_filter_card {V : Type*} {n : ℕ} (π : Fin n ≃ V) (α : V → Bool)
    (k : ℕ) (hk : k ≤ n) :
    prefixParity π α k =
      ((Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ α (π i) = true).card % 2 == 1) := by
  induction k with
  | zero => simp [prefixParity]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have ih' := ih (Nat.le_of_lt hkn)
    simp only [prefixParity, hkn, ↓reduceDIte, ih']
    let i₀ : Fin n := ⟨k, hkn⟩
    let S := Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ α (π i) = true
    let S' := Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ α (π i) = true
    have hi₀ : i₀ ∉ S := by simp [S, i₀]
    by_cases hα : α (π i₀) = true
    · have hS' : S' = insert i₀ S := by
        ext i
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact .inr ⟨hlt', ha⟩
          · exact .inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, ha⟩)
          · exact ⟨Nat.lt_succ_self _, hα⟩
          · exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), ha⟩
      change xor (S.card % 2 == 1) (α (π i₀)) = (S'.card % 2 == 1)
      rw [hS', Finset.card_insert_of_notMem hi₀, hα]
      rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [Nat.add_mod, h]
    · have hf : α (π i₀) = false := Bool.eq_false_iff.mpr hα
      have hS' : S' = S := by
        ext i
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact ⟨hlt', ha⟩
          · have : i = i₀ := Fin.ext heq
            rw [this, hf] at ha
            cases ha
        · rintro ⟨hlt, ha⟩
          exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), ha⟩
      change xor (S.card % 2 == 1) (α (π i₀)) = (S'.card % 2 == 1)
      rw [hS', hf]
      simp

private lemma parityOBDD_reachNode_eq {V : Type*} {n : ℕ} (π : Fin n ≃ V) (α : V → Bool)
    (i : Fin (n + 1)) :
    (parityOBDD π).reachNode α i =
      if h : i.val < n then
        OBDDNode.ofFin h ⟨if prefixParity π α i.val then 1 else 0, by
          dsimp [parityOBDD]; split_ifs <;> omega⟩
      else
        OBDDNode.ofBool h (prefixParity π α i.val) := by
  induction i using Fin.induction with
  | zero =>
    rw [CompleteOBDD.reachNode_zero]
    dsimp only [parityOBDD]
    simp only [Fin.val_zero]
    by_cases h0 : 0 < n <;> simp only [h0, ↓reduceDIte, prefixParity]
    rfl
  | succ j ih =>
    rw [CompleteOBDD.reachNode_succ, ih]
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, OBDDNode.toFin_ofFin]
    have hsucc : prefixParity π α (j.val + 1) = xor (prefixParity π α j.val) (α (π j)) := by
      simp [prefixParity, j.isLt]
    by_cases hs : j.succ.val < n
    · simp only [hs, ↓reduceDIte]
      by_cases hα : α (π j) = true
      · simp only [hα, ↓reduceIte, parityOBDD, hs, ↓reduceDIte]
        refine congrArg (OBDDNode.ofFin hs) (Fin.ext ?_)
        dsimp only
        simp only [Fin.val_succ, hsucc, hα]
        by_cases hp : prefixParity π α j.val = true
        · simp [hp]
        · simp [Bool.eq_false_iff.mpr hp]
      · have hf : α (π j) = false := Bool.eq_false_iff.mpr hα
        simp only [hf, Bool.false_eq_true, ↓reduceIte, parityOBDD, hs, ↓reduceDIte]
        refine congrArg (OBDDNode.ofFin hs) (Fin.ext ?_)
        dsimp only
        simp only [Fin.val_succ, hsucc, hf]
        by_cases hp : prefixParity π α j.val = true
        · simp [hp]
        · simp [Bool.eq_false_iff.mpr hp]
    · simp only [hs, ↓reduceDIte]
      by_cases hα : α (π j) = true
      · simp only [hα, ↓reduceIte, parityOBDD, hs, ↓reduceDIte]
        refine congrArg (OBDDNode.ofBool hs) ?_
        simp only [Fin.val_succ, hsucc, hα]
        by_cases hp : prefixParity π α j.val = true
        · simp [hp]
        · simp [Bool.eq_false_iff.mpr hp]
      · have hf : α (π j) = false := Bool.eq_false_iff.mpr hα
        simp only [hf, Bool.false_eq_true, ↓reduceIte, parityOBDD, hs, ↓reduceDIte]
        refine congrArg (OBDDNode.ofBool hs) ?_
        simp only [Fin.val_succ, hsucc, hf]
        by_cases hp : prefixParity π α j.val = true
        · simp [hp]
        · simp [Bool.eq_false_iff.mpr hp]

/-- Witness that the class of all `n`-variable parity functions is `2`-slim for complete OBDDs,
together with OBDD combinator evaluation and width checks on `parityOBDD`. -/
theorem isSlimForCompleteOBDD_parity :
    let parityClass : ∀ n : ℕ, Set ((Fin n → Bool) → Bool) :=
      fun n ↦ {f | f = fun α ↦ (Finset.univ.filter fun i : Fin n ↦ α i = true).card % 2 == 1}
    IsSlimForCompleteOBDD parityClass (fun _ ↦ 2) ∧
    ((parityOBDD (Equiv.refl (Fin 2))).and (parityOBDD (Equiv.refl (Fin 2))).not).width ≤ 4 ∧
    (∀ α : Fin 2 → Bool,
      ((parityOBDD (Equiv.refl (Fin 2))).and (parityOBDD (Equiv.refl (Fin 2))).not).eval α =
        false) := by
  intro parityClass
  have hslim : IsSlimForCompleteOBDD parityClass (fun _ ↦ 2) := by
    intro n f hf π
    subst hf
    have hle : (parityOBDD π).width ≤ 2 := by
      rw [CompleteOBDD.width_def]
      exact Finset.sup_le fun _ _ ↦ le_rfl
    refine ⟨parityOBDD π, hle, fun α ↦ ?_⟩
    rw [(parityOBDD π).eval_eq_toBool_reachNode_last α, parityOBDD_reachNode_eq]
    simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, OBDDNode.toBool_ofBool,
      prefixParity_eq_filter_card π α n le_rfl]
    have hcard :
        (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ α (π i) = true).card =
          (Finset.univ.filter fun j : Fin n ↦ α j = true).card := by
      refine Finset.card_bij (fun i _ ↦ π i) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.symm j).isLt, by simpa⟩,
          π.apply_symm_apply j⟩
    rw [hcard]
  refine ⟨hslim, ?_, ?_⟩
  · have hw := (parityOBDD (Equiv.refl (Fin 2))).width_and_le
      (parityOBDD (Equiv.refl (Fin 2))).not
    have h1 : (parityOBDD (Equiv.refl (Fin 2))).width ≤ 2 := by
      rw [CompleteOBDD.width_def]
      exact Finset.sup_le fun _ _ ↦ le_rfl
    rw [CompleteOBDD.width_not] at hw
    exact hw.trans (Nat.mul_le_mul h1 h1)
  · intro α
    simp

end Witnesses

end Papers.arxiv_2502_00434
