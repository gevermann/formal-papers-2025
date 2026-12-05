module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2506_01626.Preliminaries
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The `pwhile` Language, Small-Step Operational Semantics, and Single-Step Masking

Formalization of the `pwhile` syntax and small-step probabilistic operational semantics
(Section 3 / `section:language`, Figure 2 / `fig:op-sem`), modified variables `MV(C)`
(Figure 4 / `figure:MV`), Lemma 1 (`lemma:MV-deterministic`), and single-step masking
preservation (Section 6) of Jereb & Simpson, *Safety, Relative Tightness and the
Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `ExprSignature`: open expression signature for integer, boolean, and distribution expressions
  with finite variable sets and semantic interpretations.
* `Cmd`, `Cmd.modVars`: syntax of `pwhile` commands and modified variables `MV(C)` (Figure 4).
* `Config`, `StepLabel`, `Step`, `StepAny`, `FaultFree`: small-step probabilistic transition
  system (Figure 2) and fault-freeness.
* `stepDist`: one-step transition probability distribution of a nonterminal configuration.

## Main results

* `Step.label_det`: label-determinism of the single-step transition relation.
* `Step.mask_running`, `Step.mask_terminal`: single-step masking preservation.
* `mv_deterministic`: Lemma 1 (`lemma:MV-deterministic`).
* `stepDist_apply`, `step_iff_mem_support_stepDist`, `tsum_stepOut_eq_tsum_stepDist`:
  one-step probability law relating `Step` to `stepDist`.
-/

public section

namespace Papers.arxiv_2506_01626

open scoped ENNReal

universe u

/-! ### Open expression signature and state evaluation -/

/-- An open expression signature specifying integer, boolean, and distribution expressions with
their finite variable sets and semantic interpretations (Section 3). -/
structure ExprSignature (Var : Type u) : Type (u + 1) where
  /-- Type of integer expressions `E`. -/
  IntExpr : Type u
  /-- Type of boolean expressions `B`. -/
  BoolExpr : Type u
  /-- Type of distribution expressions `D`. -/
  DistExpr : Type u
  /-- Variables `Var(E)` occurring in an integer expression. -/
  intVars : IntExpr → Set Var
  /-- `Var(E)` is finite. -/
  intVars_finite : ∀ e : IntExpr, (intVars e).Finite
  /-- Variables `Var(B)` occurring in a boolean expression. -/
  boolVars : BoolExpr → Set Var
  /-- `Var(B)` is finite. -/
  boolVars_finite : ∀ b : BoolExpr, (boolVars b).Finite
  /-- Variables `Var(D)` occurring in a distribution expression. -/
  distVars : DistExpr → Set Var
  /-- `Var(D)` is finite. -/
  distVars_finite : ∀ d : DistExpr, (distVars d).Finite
  /-- Total interpretation of `E` on assignments to `Var(E)`. -/
  evalInt : (e : IntExpr) → (intVars e → ℤ) → ℤ
  /-- Total interpretation of `B` on assignments to `Var(B)`. -/
  evalBool : (b : BoolExpr) → (boolVars b → ℤ) → Bool
  /-- Total interpretation of `D` on assignments to `Var(D)`. -/
  evalDist : (d : DistExpr) → (distVars d → ℤ) → PMF ℤ

namespace ExprSignature

variable {Var : Type u}

/-- Partial semantic interpretation `⟦E⟧_σ` of an integer expression in state `σ`. -/
noncomputable def evalIntState (L : ExprSignature Var) (e : L.IntExpr) (σ : State Var) :
    Option ℤ := by
  classical
  exact if h : σ.IsTotalOn (L.intVars e) then
    some (L.evalInt e fun x ↦ (σ x.1).get (h.isSome x.2))
  else none

/-- Partial semantic interpretation `⟦B⟧_σ` of a boolean expression in state `σ`. -/
noncomputable def evalBoolState (L : ExprSignature Var) (b : L.BoolExpr) (σ : State Var) :
    Option Bool := by
  classical
  exact if h : σ.IsTotalOn (L.boolVars b) then
    some (L.evalBool b fun x ↦ (σ x.1).get (h.isSome x.2))
  else none

/-- Partial semantic interpretation `⟦D⟧_σ` of a distribution expression in state `σ`. -/
noncomputable def evalDistState (L : ExprSignature Var) (d : L.DistExpr) (σ : State Var) :
    Option (PMF ℤ) := by
  classical
  exact if h : σ.IsTotalOn (L.distVars d) then
    some (L.evalDist d fun x ↦ (σ x.1).get (h.isSome x.2))
  else none

/-- Value of `⟦E⟧_σ` when `σ` is `Var(E)`-total. -/
theorem evalIntState_of_isTotalOn (L : ExprSignature Var) (e : L.IntExpr) {σ : State Var}
    (h : σ.IsTotalOn (L.intVars e)) :
    L.evalIntState e σ = some (L.evalInt e fun x ↦ (σ x.1).get (h.isSome x.2)) := by
  classical
  simp only [evalIntState, h, ↓reduceDIte]

/-- `⟦E⟧_σ` is defined iff `Var(E) ⊆ Dom(σ)`. -/
theorem evalIntState_isSome_iff (L : ExprSignature Var) (e : L.IntExpr) (σ : State Var) :
    (L.evalIntState e σ).isSome ↔ σ.IsTotalOn (L.intVars e) := by
  classical
  unfold evalIntState
  split_ifs with h <;> simp [h]

/-- `⟦E⟧_σ = none` iff `¬ Var(E) ⊆ Dom(σ)`. -/
theorem evalIntState_eq_none_iff (L : ExprSignature Var) (e : L.IntExpr) (σ : State Var) :
    L.evalIntState e σ = none ↔ ¬ σ.IsTotalOn (L.intVars e) := by
  rw [← Option.not_isSome_iff_eq_none, evalIntState_isSome_iff]

/-- `⟦E⟧_σ` depends only on the values of `σ` at `Var(E)`. -/
theorem evalIntState_congr (L : ExprSignature Var) (e : L.IntExpr) {σ₁ σ₂ : State Var}
    (h : ∀ x ∈ L.intVars e, σ₁ x = σ₂ x) :
    L.evalIntState e σ₁ = L.evalIntState e σ₂ := by
  classical
  have htot : σ₁.IsTotalOn (L.intVars e) ↔ σ₂.IsTotalOn (L.intVars e) := by
    simp only [State.isTotalOn_iff]
    constructor <;> intro ht x hx
    · rw [← h x hx]
      exact ht x hx
    · rw [h x hx]
      exact ht x hx
  unfold evalIntState
  by_cases h₁ : σ₁.IsTotalOn (L.intVars e)
  · have h₂ : σ₂.IsTotalOn (L.intVars e) := htot.mp h₁
    simp only [h₁, h₂, dite_true, Option.some.injEq]
    congr 1
    funext ⟨x, hx⟩
    exact Option.get_inj.mpr (h x hx)
  · have h₂ : ¬ σ₂.IsTotalOn (L.intVars e) := fun ht ↦ h₁ (htot.mpr ht)
    simp only [h₁, h₂, dite_false]

/-- Monotonicity of `⟦E⟧_σ` under the state extension order `σ₁ ⊑ σ₂`. -/
theorem evalIntState_mono (L : ExprSignature Var) (e : L.IntExpr) {σ₁ σ₂ : State Var} {n : ℤ}
    (hle : σ₁ ≤ σ₂) (heval : L.evalIntState e σ₁ = some n) :
    L.evalIntState e σ₂ = some n := by
  have htot : σ₁.IsTotalOn (L.intVars e) :=
    (L.evalIntState_isSome_iff e σ₁).mp (by simp [heval])
  rw [← L.evalIntState_congr e (fun x hx ↦ (hle x (htot.mem_dom hx)).symm)]
  exact heval

/-- Value of `⟦B⟧_σ` when `σ` is `Var(B)`-total. -/
theorem evalBoolState_of_isTotalOn (L : ExprSignature Var) (b : L.BoolExpr) {σ : State Var}
    (h : σ.IsTotalOn (L.boolVars b)) :
    L.evalBoolState b σ = some (L.evalBool b fun x ↦ (σ x.1).get (h.isSome x.2)) := by
  classical
  simp only [evalBoolState, h, ↓reduceDIte]

/-- `⟦B⟧_σ` is defined iff `Var(B) ⊆ Dom(σ)`. -/
theorem evalBoolState_isSome_iff (L : ExprSignature Var) (b : L.BoolExpr) (σ : State Var) :
    (L.evalBoolState b σ).isSome ↔ σ.IsTotalOn (L.boolVars b) := by
  classical
  unfold evalBoolState
  split_ifs with h <;> simp [h]

/-- `⟦B⟧_σ = none` iff `¬ Var(B) ⊆ Dom(σ)`. -/
theorem evalBoolState_eq_none_iff (L : ExprSignature Var) (b : L.BoolExpr) (σ : State Var) :
    L.evalBoolState b σ = none ↔ ¬ σ.IsTotalOn (L.boolVars b) := by
  rw [← Option.not_isSome_iff_eq_none, evalBoolState_isSome_iff]

/-- `⟦B⟧_σ` depends only on the values of `σ` at `Var(B)`. -/
theorem evalBoolState_congr (L : ExprSignature Var) (b : L.BoolExpr) {σ₁ σ₂ : State Var}
    (h : ∀ x ∈ L.boolVars b, σ₁ x = σ₂ x) :
    L.evalBoolState b σ₁ = L.evalBoolState b σ₂ := by
  classical
  have htot : σ₁.IsTotalOn (L.boolVars b) ↔ σ₂.IsTotalOn (L.boolVars b) := by
    simp only [State.isTotalOn_iff]
    constructor <;> intro ht x hx
    · rw [← h x hx]
      exact ht x hx
    · rw [h x hx]
      exact ht x hx
  unfold evalBoolState
  by_cases h₁ : σ₁.IsTotalOn (L.boolVars b)
  · have h₂ : σ₂.IsTotalOn (L.boolVars b) := htot.mp h₁
    simp only [h₁, h₂, dite_true, Option.some.injEq]
    congr 1
    funext ⟨x, hx⟩
    exact Option.get_inj.mpr (h x hx)
  · have h₂ : ¬ σ₂.IsTotalOn (L.boolVars b) := fun ht ↦ h₁ (htot.mpr ht)
    simp only [h₁, h₂, dite_false]

/-- Monotonicity of `⟦B⟧_σ` under the state extension order `σ₁ ⊑ σ₂`. -/
theorem evalBoolState_mono (L : ExprSignature Var) (b : L.BoolExpr) {σ₁ σ₂ : State Var} {v : Bool}
    (hle : σ₁ ≤ σ₂) (heval : L.evalBoolState b σ₁ = some v) :
    L.evalBoolState b σ₂ = some v := by
  have htot : σ₁.IsTotalOn (L.boolVars b) :=
    (L.evalBoolState_isSome_iff b σ₁).mp (by simp [heval])
  rw [← L.evalBoolState_congr b (fun x hx ↦ (hle x (htot.mem_dom hx)).symm)]
  exact heval

/-- Value of `⟦D⟧_σ` when `σ` is `Var(D)`-total. -/
theorem evalDistState_of_isTotalOn (L : ExprSignature Var) (d : L.DistExpr) {σ : State Var}
    (h : σ.IsTotalOn (L.distVars d)) :
    L.evalDistState d σ = some (L.evalDist d fun x ↦ (σ x.1).get (h.isSome x.2)) := by
  classical
  simp only [evalDistState, h, ↓reduceDIte]

/-- `⟦D⟧_σ` is defined iff `Var(D) ⊆ Dom(σ)`. -/
theorem evalDistState_isSome_iff (L : ExprSignature Var) (d : L.DistExpr) (σ : State Var) :
    (L.evalDistState d σ).isSome ↔ σ.IsTotalOn (L.distVars d) := by
  classical
  unfold evalDistState
  split_ifs with h <;> simp [h]

/-- `⟦D⟧_σ = none` iff `¬ Var(D) ⊆ Dom(σ)`. -/
theorem evalDistState_eq_none_iff (L : ExprSignature Var) (d : L.DistExpr) (σ : State Var) :
    L.evalDistState d σ = none ↔ ¬ σ.IsTotalOn (L.distVars d) := by
  rw [← Option.not_isSome_iff_eq_none, evalDistState_isSome_iff]

/-- `⟦D⟧_σ` depends only on the values of `σ` at `Var(D)`. -/
theorem evalDistState_congr (L : ExprSignature Var) (d : L.DistExpr) {σ₁ σ₂ : State Var}
    (h : ∀ x ∈ L.distVars d, σ₁ x = σ₂ x) :
    L.evalDistState d σ₁ = L.evalDistState d σ₂ := by
  classical
  have htot : σ₁.IsTotalOn (L.distVars d) ↔ σ₂.IsTotalOn (L.distVars d) := by
    simp only [State.isTotalOn_iff]
    constructor <;> intro ht x hx
    · rw [← h x hx]
      exact ht x hx
    · rw [h x hx]
      exact ht x hx
  unfold evalDistState
  by_cases h₁ : σ₁.IsTotalOn (L.distVars d)
  · have h₂ : σ₂.IsTotalOn (L.distVars d) := htot.mp h₁
    simp only [h₁, h₂, dite_true, Option.some.injEq]
    congr 1
    funext ⟨x, hx⟩
    exact Option.get_inj.mpr (h x hx)
  · have h₂ : ¬ σ₂.IsTotalOn (L.distVars d) := fun ht ↦ h₁ (htot.mpr ht)
    simp only [h₁, h₂, dite_false]

/-- Monotonicity of `⟦D⟧_σ` under the state extension order `σ₁ ⊑ σ₂`. -/
theorem evalDistState_mono (L : ExprSignature Var) (d : L.DistExpr) {σ₁ σ₂ : State Var}
    {μ : PMF ℤ} (hle : σ₁ ≤ σ₂) (heval : L.evalDistState d σ₁ = some μ) :
    L.evalDistState d σ₂ = some μ := by
  have htot : σ₁.IsTotalOn (L.distVars d) :=
    (L.evalDistState_isSome_iff d σ₁).mp (by simp [heval])
  rw [← L.evalDistState_congr d (fun x hx ↦ (hle x (htot.mem_dom hx)).symm)]
  exact heval

end ExprSignature

/-! ### Commands and modified variables -/

/-- Commands of the `pwhile` probabilistic imperative language (Section 3). -/
inductive Cmd {Var : Type u} (L : ExprSignature Var) : Type u where
  /-- Deterministic assignment `X := E`. -/
  | assign (x : Var) (e : L.IntExpr)
  /-- Probabilistic sampling assignment `X ←$ D`. -/
  | sample (x : Var) (d : L.DistExpr)
  /-- No-op command `skip`. -/
  | skip
  /-- Sequential composition `C₁ ; C₂`. -/
  | seq (c₁ c₂ : Cmd L)
  /-- Conditional branch `if B then C₁ else C₂`. -/
  | ite (b : L.BoolExpr) (c₁ c₂ : Cmd L)
  /-- Unbounded loop `while B do C`. -/
  | whileDo (b : L.BoolExpr) (c : Cmd L)

namespace Cmd

variable {Var : Type u} {L : ExprSignature Var}

/-- Modified variables `MV(C)` of a command `C` (Figure 4 / `figure:MV`). -/
def modVars : Cmd L → Set Var
  | .assign x _ => {x}
  | .sample x _ => {x}
  | .skip => ∅
  | .seq c₁ c₂ => c₁.modVars ∪ c₂.modVars
  | .ite _ c₁ c₂ => c₁.modVars ∪ c₂.modVars
  | .whileDo _ c => c.modVars

@[simp]
theorem modVars_assign (x : Var) (e : L.IntExpr) : (Cmd.assign x e).modVars = {x} := by
  rfl

@[simp]
theorem modVars_sample (x : Var) (d : L.DistExpr) : (Cmd.sample x d).modVars = {x} := by
  rfl

@[simp]
theorem modVars_skip : (Cmd.skip (L := L)).modVars = ∅ := by
  rfl

@[simp]
theorem modVars_seq (c₁ c₂ : Cmd L) : (Cmd.seq c₁ c₂).modVars = c₁.modVars ∪ c₂.modVars := by
  rfl

@[simp]
theorem modVars_ite (b : L.BoolExpr) (c₁ c₂ : Cmd L) :
    (Cmd.ite b c₁ c₂).modVars = c₁.modVars ∪ c₂.modVars := by
  rfl

@[simp]
theorem modVars_whileDo (b : L.BoolExpr) (c : Cmd L) :
    (Cmd.whileDo b c).modVars = c.modVars := by
  rfl

/-- `MV(C)` is finite for every command `C`. -/
theorem modVars_finite : ∀ c : Cmd L, c.modVars.Finite
  | .assign _ _ => Set.finite_singleton _
  | .sample _ _ => Set.finite_singleton _
  | .skip => Set.finite_empty
  | .seq c₁ c₂ => (modVars_finite c₁).union (modVars_finite c₂)
  | .ite _ c₁ c₂ => (modVars_finite c₁).union (modVars_finite c₂)
  | .whileDo _ c => modVars_finite c

/-- Structural command size used to separate `C₁ ; C₂` from `C₂`. -/
private def size : Cmd L → ℕ
  | .assign _ _ => 1
  | .sample _ _ => 1
  | .skip => 1
  | .seq c₁ c₂ => c₁.size + c₂.size + 1
  | .ite _ c₁ c₂ => c₁.size + c₂.size + 1
  | .whileDo _ c => c.size + 1

private theorem seq_ne_right (c₁ c₂ : Cmd L) : Cmd.seq c₁ c₂ ≠ c₂ := by
  intro h
  have hs := congr_arg Cmd.size h
  dsimp only [Cmd.size] at hs
  omega

end Cmd

/-! ### Small-step operational semantics (Figure 2) -/

/-- Nodes of the operational transition system (Section 3). -/
inductive Config {Var : Type u} (L : ExprSignature Var) : Type u where
  /-- Nonterminal configuration `C, σ`. -/
  | running (cmd : Cmd L) (state : State Var)
  /-- Terminal configuration `σ`. -/
  | terminal (state : State Var)
  /-- Memory-fault error node `fault`. -/
  | fault

/-- Transition labels: unlabelled deterministic steps or probabilistic draws `n ←$ d`. -/
inductive StepLabel : Type where
  /-- Unlabelled deterministic transition. -/
  | det
  /-- Probabilistic transition drawing `val` from distribution `dist`. -/
  | prob (val : ℤ) (dist : PMF ℤ)

namespace StepLabel

/-- Single-step probability weight of a transition label. -/
def weight : StepLabel → ℝ≥0∞
  | .det => 1
  | .prob n d => d n

@[simp]
theorem weight_det : StepLabel.det.weight = 1 := by
  rfl

@[simp]
theorem weight_prob (n : ℤ) (d : PMF ℤ) : (StepLabel.prob n d).weight = d n := by
  rfl

/-- Every transition weight is at most `1`. -/
theorem weight_le_one : ∀ l : StepLabel, l.weight ≤ 1
  | .det => le_rfl
  | .prob n d => d.coe_le_one n

/-- Every transition weight is finite. -/
theorem weight_ne_top (l : StepLabel) : l.weight ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top l.weight_le_one

end StepLabel

/-- Inductive single-step operational transition relation `u →_L v` (Figure 2 / `fig:op-sem`). -/
inductive Step {Var : Type u} {L : ExprSignature Var} :
    Config L → StepLabel → Config L → Prop where
  /-- `X := E, σ → σ[X ↦ n]` when `⟦E⟧_σ = n`. -/
  | assign_ok {x : Var} {e : L.IntExpr} {σ : State Var} {n : ℤ}
      (he : L.evalIntState e σ = some n) :
      Step (.running (.assign x e) σ) .det (.terminal (σ.update x n))
  /-- `X := E, σ → fault` when `Var(E) ⊈ Dom(σ)`. -/
  | assign_fault {x : Var} {e : L.IntExpr} {σ : State Var}
      (he : ¬ σ.IsTotalOn (L.intVars e)) :
      Step (.running (.assign x e) σ) .det .fault
  /-- `X ←$ D, σ →_{n ←$ d} σ[X ↦ n]` when `⟦D⟧_σ = d` and `n ∈ Supp(d)`. -/
  | sample_ok {x : Var} {d : L.DistExpr} {σ : State Var} {μ : PMF ℤ} {n : ℤ}
      (hd : L.evalDistState d σ = some μ) (hn : n ∈ μ.support) :
      Step (.running (.sample x d) σ) (.prob n μ) (.terminal (σ.update x n))
  /-- `X ←$ D, σ → fault` when `Var(D) ⊈ Dom(σ)`. -/
  | sample_fault {x : Var} {d : L.DistExpr} {σ : State Var}
      (hd : ¬ σ.IsTotalOn (L.distVars d)) :
      Step (.running (.sample x d) σ) .det .fault
  /-- `skip, σ → σ`. -/
  | skip {σ : State Var} :
      Step (.running .skip σ) .det (.terminal σ)
  /-- Congruence for nonterminal steps in `C₁ ; C₂`. -/
  | seq_step {c₁ c₁' c₂ : Cmd L} {σ σ' : State Var} {l : StepLabel}
      (h : Step (.running c₁ σ) l (.running c₁' σ')) :
      Step (.running (.seq c₁ c₂) σ) l (.running (.seq c₁' c₂) σ')
  /-- Congruence for terminating steps in `C₁ ; C₂`. -/
  | seq_term {c₁ c₂ : Cmd L} {σ σ' : State Var} {l : StepLabel}
      (h : Step (.running c₁ σ) l (.terminal σ')) :
      Step (.running (.seq c₁ c₂) σ) l (.running c₂ σ')
  /-- Fault propagation in `C₁ ; C₂`. -/
  | seq_fault {c₁ c₂ : Cmd L} {σ : State Var}
      (h : Step (.running c₁ σ) .det .fault) :
      Step (.running (.seq c₁ c₂) σ) .det .fault
  /-- `if B then C₁ else C₂, σ → C₁, σ` when `⟦B⟧_σ = tt`. -/
  | ite_true {b : L.BoolExpr} {c₁ c₂ : Cmd L} {σ : State Var}
      (hb : L.evalBoolState b σ = some true) :
      Step (.running (.ite b c₁ c₂) σ) .det (.running c₁ σ)
  /-- `if B then C₁ else C₂, σ → C₂, σ` when `⟦B⟧_σ = ff`. -/
  | ite_false {b : L.BoolExpr} {c₁ c₂ : Cmd L} {σ : State Var}
      (hb : L.evalBoolState b σ = some false) :
      Step (.running (.ite b c₁ c₂) σ) .det (.running c₂ σ)
  /-- `if B then C₁ else C₂, σ → fault` when `Var(B) ⊈ Dom(σ)`. -/
  | ite_fault {b : L.BoolExpr} {c₁ c₂ : Cmd L} {σ : State Var}
      (hb : ¬ σ.IsTotalOn (L.boolVars b)) :
      Step (.running (.ite b c₁ c₂) σ) .det .fault
  /-- `while B do C, σ → σ` when `⟦B⟧_σ = ff`. -/
  | while_false {b : L.BoolExpr} {c : Cmd L} {σ : State Var}
      (hb : L.evalBoolState b σ = some false) :
      Step (.running (.whileDo b c) σ) .det (.terminal σ)
  /-- `while B do C, σ → C ; while B do C, σ` when `⟦B⟧_σ = tt`. -/
  | while_true {b : L.BoolExpr} {c : Cmd L} {σ : State Var}
      (hb : L.evalBoolState b σ = some true) :
      Step (.running (.whileDo b c) σ) .det (.running (.seq c (.whileDo b c)) σ)
  /-- `while B do C, σ → fault` when `Var(B) ⊈ Dom(σ)`. -/
  | while_fault {b : L.BoolExpr} {c : Cmd L} {σ : State Var}
      (hb : ¬ σ.IsTotalOn (L.boolVars b)) :
      Step (.running (.whileDo b c) σ) .det .fault

/-- Unlabelled single-step relation combining deterministic and probabilistic transitions. -/
def StepAny {Var : Type u} {L : ExprSignature Var} (u v : Config L) : Prop :=
  ∃ l : StepLabel, Step u l v

/-- Characterization of `StepAny`. -/
theorem stepAny_iff {Var : Type u} {L : ExprSignature Var} {u v : Config L} :
    StepAny u v ↔ ∃ l : StepLabel, Step u l v :=
  Iff.rfl

/-- A deterministic configuration `C, σ` is fault-free if `fault` is not reachable from it
(Section 3). -/
def FaultFree {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var) : Prop :=
  ¬ Relation.ReflTransGen StepAny (.running c σ) .fault

/-- Characterization of `FaultFree`. -/
theorem faultFree_iff {Var : Type u} {L : ExprSignature Var} {c : Cmd L} {σ : State Var} :
    FaultFree c σ ↔ ¬ Relation.ReflTransGen StepAny (.running c σ) .fault :=
  Iff.rfl

namespace Step

variable {Var : Type u} {L : ExprSignature Var}

/-- Terminal configurations have no outgoing transitions. -/
theorem not_from_terminal {σ : State Var} {l : StepLabel} {cfg : Config L} :
    ¬ Step (.terminal σ) l cfg := by
  intro h
  cases h

/-- The fault node has no outgoing transitions. -/
theorem not_from_fault {l : StepLabel} {cfg : Config L} :
    ¬ Step (L := L) .fault l cfg := by
  intro h
  cases h

/-- Every transition into `fault` is deterministic. -/
theorem label_eq_det_of_fault {u : Config L} {l : StepLabel} (h : Step u l .fault) :
    l = .det := by
  cases h <;> rfl

/-- Every transition label occurring in `Step` has strictly positive weight. -/
theorem weight_ne_zero {u v : Config L} {l : StepLabel} (h : Step u l v) :
    l.weight ≠ 0 := by
  induction h with
  | sample_ok _ hn => exact (PMF.mem_support_iff _ _).mp hn
  | seq_step _ ih => exact ih
  | seq_term _ ih => exact ih
  | _ => simp

/-- Label-determinism of single-step operational semantics: from a given configuration, a
transition label uniquely determines the target configuration. -/
theorem label_det {u v₁ v₂ : Config L} {l : StepLabel}
    (h₁ : Step u l v₁) (h₂ : Step u l v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | assign_ok he =>
    cases h₂ with
    | assign_ok he' =>
      rw [he] at he'
      cases he'
      rfl
    | assign_fault hf =>
      exfalso
      exact hf ((L.evalIntState_isSome_iff _ _).mp (by simp [he]))
  | assign_fault hf =>
    cases h₂ with
    | assign_ok he' =>
      exfalso
      exact hf ((L.evalIntState_isSome_iff _ _).mp (by simp [he']))
    | assign_fault _ => rfl
  | sample_ok hd _ =>
    cases h₂ with
    | sample_ok _ _ => rfl
  | sample_fault hf =>
    cases h₂ with
    | sample_fault _ => rfl
  | skip =>
    cases h₂
    rfl
  | seq_step h ih =>
    cases h₂ with
    | seq_step h' =>
      have heq := ih h'
      cases heq
      rfl
    | seq_term h' => cases ih h'
    | seq_fault h' => cases ih h'
  | seq_term h ih =>
    cases h₂ with
    | seq_step h' => cases ih h'
    | seq_term h' =>
      have heq := ih h'
      cases heq
      rfl
    | seq_fault h' => cases ih h'
  | seq_fault h ih =>
    cases h₂ with
    | seq_step h' => cases ih h'
    | seq_term h' => cases ih h'
    | seq_fault _ => rfl
  | ite_true hb =>
    cases h₂ with
    | ite_true _ => rfl
    | ite_false hb' => rw [hb] at hb'; cases hb'
    | ite_fault hf => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb]))
  | ite_false hb =>
    cases h₂ with
    | ite_true hb' => rw [hb] at hb'; cases hb'
    | ite_false _ => rfl
    | ite_fault hf => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb]))
  | ite_fault hf =>
    cases h₂ with
    | ite_true hb' => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb']))
    | ite_false hb' => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb']))
    | ite_fault _ => rfl
  | while_false hb =>
    cases h₂ with
    | while_false _ => rfl
    | while_true hb' => rw [hb] at hb'; cases hb'
    | while_fault hf => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb]))
  | while_true hb =>
    cases h₂ with
    | while_false hb' => rw [hb] at hb'; cases hb'
    | while_true _ => rfl
    | while_fault hf => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb]))
  | while_fault hf =>
    cases h₂ with
    | while_false hb' => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb']))
    | while_true hb' => exfalso; exact hf ((L.evalBoolState_isSome_iff _ _).mp (by simp [hb']))
    | while_fault _ => rfl

/-- Single-step preservation of non-modified variables for terminating steps. -/
private theorem modVars_terminal {c : Cmd L} {σ τ : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.terminal τ)) :
    ∀ x : Var, x ∉ c.modVars → τ x = σ x := by
  generalize hu : Config.running c σ = u at h
  generalize hv : Config.terminal τ = v at h
  cases h with
  | assign_ok _ =>
    cases hu; cases hv
    intro x hx
    exact State.update_apply_of_ne _ _ (fun heq ↦ hx (by simpa [Cmd.modVars] using heq))
  | sample_ok _ _ =>
    cases hu; cases hv
    intro x hx
    exact State.update_apply_of_ne _ _ (fun heq ↦ hx (by simpa [Cmd.modVars] using heq))
  | skip =>
    cases hu; cases hv
    intro _ _; rfl
  | while_false _ =>
    cases hu; cases hv
    intro _ _; rfl
  | _ => cases hv

/-- Single-step preservation of non-modified variables and shrinking of `MV` for running steps. -/
private theorem modVars_running {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.running c' σ')) :
    c'.modVars ⊆ c.modVars ∧ ∀ x : Var, x ∉ c.modVars → σ' x = σ x := by
  generalize hu : Config.running c σ = u at h
  generalize hv : Config.running c' σ' = v at h
  induction h generalizing c c' σ σ' with
  | seq_step hstep ih =>
    cases hu; cases hv
    obtain ⟨hsub, hval⟩ := ih rfl rfl
    refine ⟨?_, fun x hx ↦ hval x (fun hmem ↦ hx (Or.inl hmem))⟩
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hsub hx)
    · exact Or.inr hx
  | seq_term hstep _ =>
    cases hu; cases hv
    refine ⟨Set.subset_union_right, fun x hx ↦ ?_⟩
    exact modVars_terminal hstep x (fun hmem ↦ hx (Or.inl hmem))
  | ite_true _ =>
    cases hu; cases hv
    exact ⟨Set.subset_union_left, fun _ _ ↦ rfl⟩
  | ite_false _ =>
    cases hu; cases hv
    exact ⟨Set.subset_union_right, fun _ _ ↦ rfl⟩
  | while_true _ =>
    cases hu; cases hv
    exact ⟨by simp [Cmd.modVars], fun _ _ ↦ rfl⟩
  | _ => cases hv

/-- Single-step masking preservation for terminating transitions (Section 6). -/
theorem mask_terminal (σ : State Var) {c : Cmd L} {σ₀ τ : State Var} {l : StepLabel}
    (h : Step (.running c σ₀) l (.terminal τ)) :
    Step (.running c (σ.mask σ₀)) l (.terminal (σ.mask τ)) := by
  generalize hu : Config.running c σ₀ = u at h
  generalize hv : Config.terminal τ = v at h
  cases h with
  | assign_ok he =>
    cases hu; cases hv
    rw [State.mask_update]
    exact .assign_ok (L.evalIntState_mono _ (State.le_mask σ _) he)
  | sample_ok hd hn =>
    cases hu; cases hv
    rw [State.mask_update]
    exact .sample_ok (L.evalDistState_mono _ (State.le_mask σ _) hd) hn
  | skip =>
    cases hu; cases hv
    exact .skip
  | while_false hb =>
    cases hu; cases hv
    exact .while_false (L.evalBoolState_mono _ (State.le_mask σ _) hb)
  | _ => cases hv

/-- Single-step masking preservation for nonterminal transitions (Section 6). -/
theorem mask_running (σ : State Var) {c c' : Cmd L} {σ₀ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ₀) l (.running c' σ')) :
    Step (.running c (σ.mask σ₀)) l (.running c' (σ.mask σ')) := by
  generalize hu : Config.running c σ₀ = u at h
  generalize hv : Config.running c' σ' = v at h
  induction h generalizing c c' σ₀ σ' with
  | seq_step hstep ih =>
    cases hu; cases hv
    exact .seq_step (ih rfl rfl)
  | seq_term hstep _ =>
    cases hu; cases hv
    exact .seq_term (mask_terminal σ hstep)
  | ite_true hb =>
    cases hu; cases hv
    exact .ite_true (L.evalBoolState_mono _ (State.le_mask σ _) hb)
  | ite_false hb =>
    cases hu; cases hv
    exact .ite_false (L.evalBoolState_mono _ (State.le_mask σ _) hb)
  | while_true hb =>
    cases hu; cases hv
    exact .while_true (L.evalBoolState_mono _ (State.le_mask σ _) hb)
  | _ => cases hv

end Step

/-! ### Lemma 1: Deterministic preservation of non-modified variables -/

private theorem mv_deterministic_aux {Var : Type u} {L : ExprSignature Var} {V : Set Var}
    {u v : Config L} (hsteps : Relation.ReflTransGen StepAny u v) :
    ∀ {c : Cmd L} {σ τ : State Var},
      u = .running c σ → v = .terminal τ → Disjoint V c.modVars →
      τ.restrict V = σ.restrict V := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro c σ τ hu hv _
    rw [hu] at hv
    cases hv
  | @head a mid hstep hrest ih =>
    intro c σ τ hu hv hdisj
    subst hu
    obtain ⟨l, hl⟩ := hstep
    cases mid with
    | running c' σ' =>
      obtain ⟨hsub, hval⟩ := Step.modVars_running hl
      have hdisj' : Disjoint V c'.modVars := hdisj.mono_right hsub
      have hrestEq := ih rfl hv hdisj'
      rw [hrestEq]
      refine State.ext fun x ↦ ?_
      by_cases hx : x ∈ V
      · rw [State.restrict_apply_of_mem _ hx, State.restrict_apply_of_mem _ hx]
        exact hval x (Set.disjoint_left.mp hdisj hx)
      · rw [State.restrict_apply_of_notMem _ hx, State.restrict_apply_of_notMem _ hx]
    | terminal τ' =>
      have hτ : τ' = τ := by
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | refl => exact Config.terminal.inj hv
        | head hs _ =>
          obtain ⟨_, hstep'⟩ := hs
          exact absurd hstep' Step.not_from_terminal
      subst hτ
      have hval := Step.modVars_terminal hl
      refine State.ext fun x ↦ ?_
      by_cases hx : x ∈ V
      · rw [State.restrict_apply_of_mem _ hx, State.restrict_apply_of_mem _ hx]
        exact hval x (Set.disjoint_left.mp hdisj hx)
      · rw [State.restrict_apply_of_notMem _ hx, State.restrict_apply_of_notMem _ hx]
    | fault =>
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | refl => cases hv
      | head hs _ =>
        obtain ⟨_, hstep'⟩ := hs
        exact absurd hstep' Step.not_from_fault

/-- Lemma 1 (`lemma:MV-deterministic`): if `V ∩ MV(C) = ∅` and `C, σ →* τ`, then
`τ|_V = σ|_V`. -/
theorem mv_deterministic {Var : Type u} {L : ExprSignature Var} {V : Set Var}
    {c : Cmd L} {σ τ : State Var}
    (hdisj : Disjoint V c.modVars)
    (hsteps : Relation.ReflTransGen StepAny (.running c σ) (.terminal τ)) :
    τ.restrict V = σ.restrict V :=
  mv_deterministic_aux hsteps rfl rfl hdisj

/-! ### One-step transition distribution -/

/-- The one-step transition distribution of a nonterminal configuration `(C, σ)`. -/
noncomputable def stepDist {Var : Type u} {L : ExprSignature Var} :
    Cmd L → State Var → PMF (StepLabel × Config L)
  | .assign x e, σ =>
    match L.evalIntState e σ with
    | some n => PMF.pure (.det, .terminal (σ.update x n))
    | none => PMF.pure (.det, .fault)
  | .sample x d, σ =>
    match L.evalDistState d σ with
    | some μ => μ.map fun n ↦ (.prob n μ, .terminal (σ.update x n))
    | none => PMF.pure (.det, .fault)
  | .skip, σ => PMF.pure (.det, .terminal σ)
  | .seq c₁ c₂, σ =>
    (stepDist c₁ σ).map fun p ↦
      match p.2 with
      | .running c₁' σ' => (p.1, .running (.seq c₁' c₂) σ')
      | .terminal σ' => (p.1, .running c₂ σ')
      | .fault => (.det, .fault)
  | .ite b c₁ c₂, σ =>
    match L.evalBoolState b σ with
    | some true => PMF.pure (.det, .running c₁ σ)
    | some false => PMF.pure (.det, .running c₂ σ)
    | none => PMF.pure (.det, .fault)
  | .whileDo b c, σ =>
    match L.evalBoolState b σ with
    | some true => PMF.pure (.det, .running (.seq c (.whileDo b c)) σ)
    | some false => PMF.pure (.det, .terminal σ)
    | none => PMF.pure (.det, .fault)

/-- Exact characterization of `stepDist` in terms of `Step` and `StepLabel.weight`. -/
theorem stepDist_apply {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var)
    (l : StepLabel) (cfg : Config L) :
    stepDist c σ (l, cfg) = by
      classical exact if Step (.running c σ) l cfg then l.weight else 0 := by
  classical
  induction c generalizing l cfg with
  | assign x e =>
    cases he : L.evalIntState e σ with
    | some n =>
      have htot : σ.IsTotalOn (L.intVars e) := (L.evalIntState_isSome_iff e σ).mp (by simp [he])
      simp only [stepDist, he, PMF.pure_apply]
      by_cases hs : Step (.running (.assign x e) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | assign_ok he' => rw [he] at he'; cases he'; simp
        | assign_fault hf => exact absurd htot hf
      · simp only [hs, ite_false]
        split_ifs with heq
        · exfalso; cases heq; exact hs (.assign_ok he)
        · rfl
    | none =>
      have hntot : ¬ σ.IsTotalOn (L.intVars e) := (L.evalIntState_eq_none_iff e σ).mp he
      simp only [stepDist, he, PMF.pure_apply]
      by_cases hs : Step (.running (.assign x e) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | assign_ok he' => rw [he] at he'; cases he'
        | assign_fault _ => simp
      · simp only [hs, ite_false]
        split_ifs with heq
        · exfalso; cases heq; exact hs (.assign_fault hntot)
        · rfl
  | sample x d =>
    cases hd : L.evalDistState d σ with
    | some μ =>
      have htot : σ.IsTotalOn (L.distVars d) := (L.evalDistState_isSome_iff d σ).mp (by simp [hd])
      simp only [stepDist, hd, PMF.map_apply]
      by_cases hs : Step (.running (.sample x d) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | @sample_ok _ _ _ _ n hd' hn =>
          rw [hd] at hd'; cases hd'
          simp only [StepLabel.weight_prob]
          have hsingle : ∀ m : ℤ,
              (if (StepLabel.prob n μ, (Config.terminal (σ.update x n) : Config L)) =
                  (StepLabel.prob m μ, Config.terminal (σ.update x m)) then μ m else 0) =
              if m = n then μ m else 0 := by
            intro m
            by_cases hm : m = n
            · subst hm; simp
            · simp [hm, Ne.symm hm]
          trans (∑' m : ℤ, if m = n then μ m else 0)
          · congr 1
            ext m
            convert hsingle m
          · exact tsum_ite_eq n (fun m ↦ μ m)
        | sample_fault hf => exact absurd htot hf
      · simp only [hs, ite_false]
        apply tsum_eq_zero_iff.mpr
        intro m
        split_ifs with heq
        · cases heq
          by_cases hm : m ∈ μ.support
          · exact absurd (.sample_ok hd hm) hs
          · exact (PMF.apply_eq_zero_iff μ m).mpr hm
        · rfl
    | none =>
      have hntot : ¬ σ.IsTotalOn (L.distVars d) := (L.evalDistState_eq_none_iff d σ).mp hd
      simp only [stepDist, hd, PMF.pure_apply]
      by_cases hs : Step (.running (.sample x d) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | sample_ok hd' _ => rw [hd] at hd'; cases hd'
        | sample_fault _ => simp
      · simp only [hs, ite_false]
        split_ifs with heq
        · exfalso; cases heq; exact hs (.sample_fault hntot)
        · rfl
  | skip =>
    simp only [stepDist, PMF.pure_apply]
    by_cases hs : Step (.running (.skip : Cmd L) σ) l cfg
    · simp only [hs, ite_true]
      cases hs; simp
    · simp only [hs, ite_false]
      split_ifs with heq
      · exfalso; cases heq; exact hs .skip
      · rfl
  | seq c₁ c₂ ih₁ _ =>
    simp only [stepDist, PMF.map_apply]
    let g : StepLabel × Config L → StepLabel × Config L := fun p ↦
      match p.2 with
      | .running c₁' σ' => (p.1, .running (.seq c₁' c₂) σ')
      | .terminal σ' => (p.1, .running c₂ σ')
      | .fault => (.det, .fault)
    have hstep_iff : ∀ p : StepLabel × Config L,
        Step (.running c₁ σ) p.1 p.2 → g p = (l, cfg) → Step (.running (.seq c₁ c₂) σ) l cfg := by
      rintro ⟨l₁, cfg₁⟩ h₁ hg
      cases cfg₁ with
      | running c₁' σ' => simp only [g] at hg; cases hg; exact .seq_step h₁
      | terminal σ' => simp only [g] at hg; cases hg; exact .seq_term h₁
      | fault =>
        simp only [g] at hg; cases hg
        have hl₁ := Step.label_eq_det_of_fault h₁
        subst hl₁
        exact .seq_fault h₁
    by_cases hs : Step (.running (.seq c₁ c₂) σ) l cfg
    · simp only [hs, ite_true]
      cases hs with
      | @seq_step _ c₁' _ _ σ' _ h₁ =>
        have huniq : ∀ p : StepLabel × Config L,
            (if (l, Config.running (.seq c₁' c₂) σ') = g p then stepDist c₁ σ p else 0) =
            if p = (l, .running c₁' σ') then l.weight else 0 := by
          rintro ⟨l₁, cfg₁⟩
          rw [ih₁ l₁ cfg₁]
          cases cfg₁ with
          | running c₁'' σ'' =>
            simp only [g, Prod.mk.injEq, Config.running.injEq, Cmd.seq.injEq, and_true]
            by_cases heq : l = l₁ ∧ c₁'' = c₁' ∧ σ'' = σ'
            · rcases heq with ⟨rfl, rfl, rfl⟩
              simp [h₁]
            · have hne1 : ¬ (l = l₁ ∧ c₁' = c₁'' ∧ σ' = σ'') := by
                rintro ⟨rfl, rfl, rfl⟩; exact heq ⟨rfl, rfl, rfl⟩
              have hne2 : ¬ (l₁ = l ∧ c₁'' = c₁' ∧ σ'' = σ') := by
                rintro ⟨rfl, rfl, rfl⟩; exact heq ⟨rfl, rfl, rfl⟩
              simp [hne1, hne2]
          | terminal σ'' =>
            have hne : Cmd.seq c₁' c₂ ≠ c₂ := Cmd.seq_ne_right c₁' c₂
            simp [g, hne]
          | fault => simp [g]
        trans (∑' p : StepLabel × Config L, if p = (l, Config.running c₁' σ') then l.weight else 0)
        · congr 1
          ext p
          convert huniq p
        · exact tsum_ite_eq (l, Config.running c₁' σ') (fun _ ↦ l.weight)
      | @seq_term _ _ _ σ' _ h₁ =>
        have huniq : ∀ p : StepLabel × Config L,
            (if (l, Config.running c₂ σ') = g p then stepDist c₁ σ p else 0) =
            if p = (l, .terminal σ') then l.weight else 0 := by
          rintro ⟨l₁, cfg₁⟩
          rw [ih₁ l₁ cfg₁]
          cases cfg₁ with
          | running c₁'' σ'' =>
            have hne : c₂ ≠ Cmd.seq c₁'' c₂ := (Cmd.seq_ne_right c₁'' c₂).symm
            simp [g, hne]
          | terminal σ'' =>
            simp only [g, Prod.mk.injEq, Config.running.injEq, true_and, Config.terminal.injEq]
            by_cases heq : l = l₁ ∧ σ'' = σ'
            · rcases heq with ⟨rfl, rfl⟩
              simp [h₁]
            · have hne1 : ¬ (l = l₁ ∧ σ' = σ'') := by
                rintro ⟨rfl, rfl⟩; exact heq ⟨rfl, rfl⟩
              have hne2 : ¬ (l₁ = l ∧ σ'' = σ') := by
                rintro ⟨rfl, rfl⟩; exact heq ⟨rfl, rfl⟩
              simp [hne1, hne2]
          | fault => simp [g]
        trans (∑' p : StepLabel × Config L, if p = (l, Config.terminal σ') then l.weight else 0)
        · congr 1
          ext p
          convert huniq p
        · exact tsum_ite_eq (l, Config.terminal σ') (fun _ ↦ l.weight)
      | seq_fault h₁ =>
        have huniq : ∀ p : StepLabel × Config L,
            (if (StepLabel.det, Config.fault) = g p then stepDist c₁ σ p else 0) =
            if p = (.det, .fault) then (1 : ℝ≥0∞) else 0 := by
          rintro ⟨l₁, cfg₁⟩
          rw [ih₁ l₁ cfg₁]
          cases cfg₁ with
          | running _ _ => simp [g]
          | terminal _ => simp [g]
          | fault =>
            simp only [g, ite_true, Prod.mk.injEq, and_true]
            by_cases hl : l₁ = .det
            · subst hl; simp [h₁]
            · have hns : ¬ Step (.running c₁ σ) l₁ .fault :=
                fun hs' ↦ hl (Step.label_eq_det_of_fault hs')
              simp only [hl, hns, ite_false]
        rw [StepLabel.weight_det]
        trans (∑' p : StepLabel × Config L, if p = (.det, .fault) then (1 : ℝ≥0∞) else 0)
        · congr 1
          ext p
          convert huniq p
        · exact tsum_ite_eq (StepLabel.det, Config.fault) (fun _ ↦ (1 : ℝ≥0∞))
    · simp only [hs, ite_false]
      apply tsum_eq_zero_iff.mpr
      rintro ⟨l₁, cfg₁⟩
      rw [ih₁ l₁ cfg₁]
      split_ifs with heq h₁
      · exact absurd (hstep_iff (l₁, cfg₁) h₁ heq.symm) hs
      · rfl
      · rfl
  | ite b c₁ c₂ _ _ =>
    cases hb : L.evalBoolState b σ with
    | some v =>
      have htot : σ.IsTotalOn (L.boolVars b) := (L.evalBoolState_isSome_iff b σ).mp (by simp [hb])
      cases v with
      | true =>
        simp only [stepDist, hb, PMF.pure_apply]
        by_cases hs : Step (.running (.ite b c₁ c₂) σ) l cfg
        · simp only [hs, ite_true]
          cases hs with
          | ite_true _ => simp
          | ite_false hb' => rw [hb] at hb'; cases hb'
          | ite_fault hf => exact absurd htot hf
        · simp only [hs, ite_false]
          split_ifs with heq
          · exfalso; cases heq; exact hs (.ite_true hb)
          · rfl
      | false =>
        simp only [stepDist, hb, PMF.pure_apply]
        by_cases hs : Step (.running (.ite b c₁ c₂) σ) l cfg
        · simp only [hs, ite_true]
          cases hs with
          | ite_true hb' => rw [hb] at hb'; cases hb'
          | ite_false _ => simp
          | ite_fault hf => exact absurd htot hf
        · simp only [hs, ite_false]
          split_ifs with heq
          · exfalso; cases heq; exact hs (.ite_false hb)
          · rfl
    | none =>
      have hntot : ¬ σ.IsTotalOn (L.boolVars b) := (L.evalBoolState_eq_none_iff b σ).mp hb
      simp only [stepDist, hb, PMF.pure_apply]
      by_cases hs : Step (.running (.ite b c₁ c₂) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | ite_true hb' => rw [hb] at hb'; cases hb'
        | ite_false hb' => rw [hb] at hb'; cases hb'
        | ite_fault _ => simp
      · simp only [hs, ite_false]
        split_ifs with heq
        · exfalso; cases heq; exact hs (.ite_fault hntot)
        · rfl
  | whileDo b c _ =>
    cases hb : L.evalBoolState b σ with
    | some v =>
      have htot : σ.IsTotalOn (L.boolVars b) := (L.evalBoolState_isSome_iff b σ).mp (by simp [hb])
      cases v with
      | true =>
        simp only [stepDist, hb, PMF.pure_apply]
        by_cases hs : Step (.running (.whileDo b c) σ) l cfg
        · simp only [hs, ite_true]
          cases hs with
          | while_true _ => simp
          | while_false hb' => rw [hb] at hb'; cases hb'
          | while_fault hf => exact absurd htot hf
        · simp only [hs, ite_false]
          split_ifs with heq
          · exfalso; cases heq; exact hs (.while_true hb)
          · rfl
      | false =>
        simp only [stepDist, hb, PMF.pure_apply]
        by_cases hs : Step (.running (.whileDo b c) σ) l cfg
        · simp only [hs, ite_true]
          cases hs with
          | while_true hb' => rw [hb] at hb'; cases hb'
          | while_false _ => simp
          | while_fault hf => exact absurd htot hf
        · simp only [hs, ite_false]
          split_ifs with heq
          · exfalso; cases heq; exact hs (.while_false hb)
          · rfl
    | none =>
      have hntot : ¬ σ.IsTotalOn (L.boolVars b) := (L.evalBoolState_eq_none_iff b σ).mp hb
      simp only [stepDist, hb, PMF.pure_apply]
      by_cases hs : Step (.running (.whileDo b c) σ) l cfg
      · simp only [hs, ite_true]
        cases hs with
        | while_true hb' => rw [hb] at hb'; cases hb'
        | while_false hb' => rw [hb] at hb'; cases hb'
        | while_fault _ => simp
      · simp only [hs, ite_false]
        split_ifs with heq
        · exfalso; cases heq; exact hs (.while_fault hntot)
        · rfl

/-- `Step (.running c σ) l cfg` holds iff `(l, cfg)` lies in the support of `stepDist c σ`. -/
theorem step_iff_mem_support_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (l : StepLabel) (cfg : Config L) :
    Step (.running c σ) l cfg ↔ (l, cfg) ∈ (stepDist c σ).support := by
  classical
  rw [PMF.mem_support_iff, stepDist_apply]
  constructor
  · intro h
    simpa [h] using Step.weight_ne_zero h
  · intro h
    by_contra hns
    simp [hns] at h

/-- Weighted sum over outgoing transitions equals weighted sum against `stepDist`. -/
theorem tsum_stepOut_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (F : StepLabel × Config L → ℝ≥0∞) :
    (∑' p : {p : StepLabel × Config L // Step (.running c σ) p.1 p.2}, p.1.1.weight * F p.1) =
      ∑' p : StepLabel × Config L, stepDist c σ p * F p := by
  classical
  have hsub : (∑' p : {p : StepLabel × Config L // Step (.running c σ) p.1 p.2},
      p.1.1.weight * F p.1) =
      ∑' p : StepLabel × Config L,
        ({p : StepLabel × Config L | Step (.running c σ) p.1 p.2}).indicator
          (fun p ↦ p.1.weight * F p) p :=
    tsum_subtype {p : StepLabel × Config L | Step (.running c σ) p.1 p.2}
      (fun p ↦ p.1.weight * F p)
  rw [hsub]
  congr 1
  ext ⟨l, cfg⟩
  rw [stepDist_apply]
  by_cases h : Step (.running c σ) l cfg <;> simp [Set.indicator, h]

end Papers.arxiv_2506_01626
