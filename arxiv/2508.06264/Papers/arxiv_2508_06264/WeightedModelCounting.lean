module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.Khrapchenko
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.BigOperators

/-!
# Negation Normal Form, d-DNNF, Decision-DNNF, and Weighted Model Counting

Boolean formula classes, weighted model counting semantics, and exact arithmetic evaluation
reductions from `arXiv:2508.06264v1` under standard Lean axioms on `BooleanCircuit.NNFFormula` and
`BooleanCircuit.Literal`.

## Main declarations

- `Papers.arxiv_2508_06264.litToNNF`, `Papers.arxiv_2508_06264.conjLiterals`,
  `Papers.arxiv_2508_06264.nnfVars`, `Papers.arxiv_2508_06264.subformulas`,
  `Papers.arxiv_2508_06264.dagSize`, `Papers.arxiv_2508_06264.isBinaryNode`,
  `Papers.arxiv_2508_06264.arithOpCount`, `Papers.arxiv_2508_06264.arithOpCount_lt_dagSize`,
  `Papers.arxiv_2508_06264.arithOpCount_le_dagSize`, `Papers.arxiv_2508_06264.IsConstFree`.
- `Papers.arxiv_2508_06264.modelSet`, `Papers.arxiv_2508_06264.WeightAssignment`,
  `Papers.arxiv_2508_06264.wmc`, `Papers.arxiv_2508_06264.IsDecomposable`,
  `Papers.arxiv_2508_06264.IsDeterministic`, `Papers.arxiv_2508_06264.IsDDNNF`,
  `Papers.arxiv_2508_06264.IsSmooth`, `Papers.arxiv_2508_06264.IsStrictDecisionDNNF`,
  `Papers.arxiv_2508_06264.IsDecisionDNNF` (supporting both full two-branch and
  one-literal-branch Shannon decision nodes).
- `Papers.arxiv_2508_06264.arithEval`, `Papers.arxiv_2508_06264.flArithEvalFrom`,
  `Papers.arxiv_2508_06264.flArithEvalFrom_smoothTerm`, `Papers.arxiv_2508_06264.flArithEval`,
  `Papers.arxiv_2508_06264.smoothTerm`, `Papers.arxiv_2508_06264.smoothTerm_def`,
  `Papers.arxiv_2508_06264.padVarsList`, `Papers.arxiv_2508_06264.padVarsList_nil`,
  `Papers.arxiv_2508_06264.padVarsList_cons`, `Papers.arxiv_2508_06264.padVars`,
  `Papers.arxiv_2508_06264.toSmooth`, `Papers.arxiv_2508_06264.toSmoothFull`,
  `Papers.arxiv_2508_06264.dagSize_padVars_le`, `Papers.arxiv_2508_06264.dagSize_toSmooth_le`,
  `Papers.arxiv_2508_06264.dagSize_toSmoothFull_le`,
  `Papers.arxiv_2508_06264.WeightAssignment.rescaled`,
  `Papers.arxiv_2508_06264.partialRescaled`,
  `Papers.arxiv_2508_06264.wmc_eq_arithEval_partialRescaled_mul_prod`,
  `Papers.arxiv_2508_06264.exists_partialRescaled_wmc_witness`.

## Source correspondence

Exposition in `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- Lines 184--205: unit-weight model counting (`WeightAssignment.unit`, `wmc_unit`).
- `\label{sect:background:boolean}` (lines 385--475): literals, $\mathcal{V}(\varphi)$ (`nnfVars`),
  DAG size (`dagSize`), $\mathcal{M}(\varphi)$ (`modelSet`), `\label{eqn:wmc}` (`wmc`), d-DNNF and
  decision-DNNF (`IsDDNNF`, `IsDecisionDNNF`), arithmetic evaluation (`arithEval`), linear
  arithmetic operation count (line 439: `arithOpCount`, `arithOpCount_lt_dagSize`,
  `arithOpCount_le_dagSize`), unit-sum and smooth evaluation
  (`wmc_eq_arithEval_of_varSum_eq_one`, `wmc_eq_arithEval_of_smooth`), rescaling
  `\label{eqn:rescale}` (`wmc_eq_arithEval_rescaled_mul_prod`), smoothing (`toSmooth`,
  `toSmoothFull`) and its DAG-size expansion bounds (line 462: `dagSize_padVars_le`,
  `dagSize_toSmooth_le`, `dagSize_toSmoothFull_le`), and combined smoothing/rescaling
  (`wmc_eq_arithEval_partialRescaled_mul_prod`, witnessed by `exists_partialRescaled_wmc_witness`).
- Lines 537--545: `wmc_const_true_of_const_weight`, `wmc_all_posVar_conj`.

## Formalization notes

In `\label{sect:background:boolean}` (method 2, lines 445--447 of `arXiv:2508.06264v1`),
smoothness requires $\mathcal{V}(\varphi_1) = \mathcal{V}(\varphi_2)$ at every disjunction and
identifies $W(\varphi)$ with $w(\varphi)$ for smooth d-DNNF $\varphi$. When
$\mathcal{V}(\varphi) \subsetneq X$, variables outside $\mathcal{V}(\varphi)$ contribute the
product factor $\prod_{x \notin \mathcal{V}(\varphi)} (w(x) + w(\overline{x}))$
(`wmc_eq_arithEval_mul_prod_sdiff_of_smooth`, witnessed on $X = \mathrm{Fin}\,2$ by
`exists_smooth_ddnnf_wmc_ne_arithEval`); exact equality $W(\varphi) = w(\varphi)$ holds when
$\mathcal{V}(\varphi) = X$ (`wmc_eq_arithEval_of_smooth`, achieved via `toSmoothFull`).
-/

public section
namespace Papers.arxiv_2508_06264
open BooleanCircuit

section BasicNNF
variable {X : Type*}
/-- Canonical embedding of a Boolean literal $\ell$ (`BooleanCircuit.Literal X`) as an atomic
`NNFFormula X` leaf. -/
def litToNNF : Literal X → NNFFormula X
  | .pos x => .posVar x
  | .neg x => .negVar x
lemma litToNNF_def (ℓ : Literal X) :
    litToNNF ℓ = match ℓ with | .pos x => .posVar x | .neg x => .negVar x := by rfl
@[simp, grind =] lemma litToNNF_pos (x : X) : litToNNF (.pos x) = .posVar x := by rfl
@[simp, grind =] lemma litToNNF_neg (x : X) : litToNNF (.neg x) = .negVar x := by rfl
@[simp, grind =] lemma eval_litToNNF (ℓ : Literal X) (α : X → Bool) :
    (litToNNF ℓ).eval α = ℓ.eval α := by
  cases ℓ with | pos x | neg x => cases α x <;> rfl

/-- Right-associated NNF conjunction of a non-empty list of literals over $X$. -/
def conjLiterals : (ℓs : List (Literal X)) → ℓs ≠ [] → NNFFormula X
  | [ℓ], _ => litToNNF ℓ
  | ℓ :: ℓ' :: rest, _ => .inf (litToNNF ℓ) (conjLiterals (ℓ' :: rest) (List.cons_ne_nil ℓ' rest))
@[simp, grind =] lemma conjLiterals_singleton (ℓ : Literal X) (h) :
    conjLiterals [ℓ] h = litToNNF ℓ := by rfl
@[simp, grind =] lemma conjLiterals_cons_cons (ℓ ℓ' : Literal X) (rest) (h) :
    conjLiterals (ℓ :: ℓ' :: rest) h =
      .inf (litToNNF ℓ) (conjLiterals (ℓ' :: rest) (List.cons_ne_nil ℓ' rest)) := by rfl
@[simp, grind =] lemma eval_conjLiterals (ℓs : List (Literal X)) (h : ℓs ≠ []) (α : X → Bool) :
    (conjLiterals ℓs h).eval α = ℓs.all (fun ℓ ↦ ℓ.eval α) := by
  induction ℓs with | nil => contradiction | cons ℓ rest ih =>
    cases rest with | nil => simp | cons ℓ' rest' =>
      simp only [conjLiterals_cons_cons, NNFFormula.eval_inf, eval_litToNNF,
        ih (List.cons_ne_nil ℓ' rest'), List.all_cons]; rfl

/-- Predicate characterizing constant-free NNF formulas built solely from literals, `inf`, `sup`. -/
def IsConstFree : NNFFormula X → Prop
  | .const _ => False | .posVar _ | .negVar _ => True
  | .inf φ₁ φ₂ | .sup φ₁ φ₂ => IsConstFree φ₁ ∧ IsConstFree φ₂
@[simp] lemma isConstFree_const (b : Bool) : ¬ IsConstFree (.const b : NNFFormula X) := by exact id
@[simp] lemma isConstFree_posVar (x : X) : IsConstFree (.posVar x) := by trivial
@[simp] lemma isConstFree_negVar (x : X) : IsConstFree (.negVar x) := by trivial
@[simp, grind =] lemma isConstFree_inf (φ₁ φ₂ : NNFFormula X) :
    IsConstFree (.inf φ₁ φ₂) ↔ IsConstFree φ₁ ∧ IsConstFree φ₂ := by rfl
@[simp, grind =] lemma isConstFree_sup (φ₁ φ₂ : NNFFormula X) :
    IsConstFree (.sup φ₁ φ₂) ↔ IsConstFree φ₁ ∧ IsConstFree φ₂ := by rfl
@[simp] lemma isConstFree_litToNNF (ℓ : Literal X) : IsConstFree (litToNNF ℓ) := by
  cases ℓ <;> simp

@[simp] lemma isConstFree_conjLiterals (ℓs : List (Literal X)) (h : ℓs ≠ []) :
    IsConstFree (conjLiterals ℓs h) := by
  induction ℓs with | nil => contradiction | cons ℓ rest ih =>
    cases rest with | nil => simp | cons ℓ' rest' => simp [ih (List.cons_ne_nil ℓ' rest')]

/-- Determinism predicate: every disjunction has mutually exclusive disjuncts under evaluation. -/
def IsDeterministic : NNFFormula X → Prop
  | .const _ | .posVar _ | .negVar _ => True | .inf φ₁ φ₂ => IsDeterministic φ₁ ∧ IsDeterministic φ₂
  | .sup φ₁ φ₂ => (∀ α : X → Bool, ¬(φ₁.eval α = true ∧ φ₂.eval α = true)) ∧
      IsDeterministic φ₁ ∧ IsDeterministic φ₂
@[simp] lemma isDeterministic_const (b) : IsDeterministic (.const b : NNFFormula X) := by trivial
@[simp] lemma isDeterministic_posVar (x : X) : IsDeterministic (.posVar x) := by trivial
@[simp] lemma isDeterministic_negVar (x : X) : IsDeterministic (.negVar x) := by trivial
@[simp, grind =] lemma isDeterministic_inf (φ₁ φ₂ : NNFFormula X) :
    IsDeterministic (.inf φ₁ φ₂) ↔ IsDeterministic φ₁ ∧ IsDeterministic φ₂ := by rfl
@[simp, grind =] lemma isDeterministic_sup (φ₁ φ₂ : NNFFormula X) : IsDeterministic (.sup φ₁ φ₂) ↔
    (∀ α, ¬(φ₁.eval α = true ∧ φ₂.eval α = true)) ∧ IsDeterministic φ₁ ∧ IsDeterministic φ₂ := by
  rfl
@[simp] lemma isDeterministic_litToNNF (ℓ : Literal X) : IsDeterministic (litToNNF ℓ) := by
  cases ℓ <;> simp

/-- Tautological smoothing term $x \vee \overline{x}$ on variable $x$. -/
def smoothTerm (x : X) : NNFFormula X := .sup (.posVar x) (.negVar x)
lemma smoothTerm_def (x : X) : smoothTerm x = .sup (.posVar x) (.negVar x) := by rfl
@[simp, grind =] lemma eval_smoothTerm (x : X) (α : X → Bool) : (smoothTerm x).eval α = true := by
  rw [smoothTerm_def, NNFFormula.eval_sup, NNFFormula.eval_posVar, NNFFormula.eval_negVar]
  cases α x <;> decide
@[simp] lemma isDeterministic_smoothTerm (x : X) : IsDeterministic (smoothTerm x) := by
  rw [smoothTerm_def, isDeterministic_sup]
  refine ⟨fun α ⟨h1, h2⟩ ↦ ?_, isDeterministic_posVar x, isDeterministic_negVar x⟩
  rw [NNFFormula.eval_posVar] at h1; rw [NNFFormula.eval_negVar, h1] at h2; cases h2

/-- Boolean predicate identifying binary conjunction (`inf`) and disjunction (`sup`) nodes. -/
def isBinaryNode : NNFFormula X → Bool
  | .inf _ _ | .sup _ _ => true
  | _ => false
lemma isBinaryNode_def (φ : NNFFormula X) : isBinaryNode φ = match φ with
    | .inf _ _ | .sup _ _ => true
    | _ => false := by cases φ <;> rfl
@[simp, grind =] lemma isBinaryNode_const (b : Bool) :
    isBinaryNode (.const b : NNFFormula X) = false := by rfl
@[simp, grind =] lemma isBinaryNode_posVar (x : X) : isBinaryNode (.posVar x) = false := by rfl
@[simp, grind =] lemma isBinaryNode_negVar (x : X) : isBinaryNode (.negVar x) = false := by rfl
@[simp, grind =] lemma isBinaryNode_inf (φ₁ φ₂ : NNFFormula X) :
    isBinaryNode (.inf φ₁ φ₂) = true := by rfl
@[simp, grind =] lemma isBinaryNode_sup (φ₁ φ₂ : NNFFormula X) :
    isBinaryNode (.sup φ₁ φ₂) = true := by rfl
end BasicNNF

section DecidableVars
variable {X : Type*} [DecidableEq X]
/-- Dependency set $\mathcal{V}(\varphi)$ of variables occurring in an NNF formula $\varphi$. -/
def nnfVars : NNFFormula X → Finset X
  | .const _ => ∅ | .posVar x | .negVar x => {x}
  | .inf φ₁ φ₂ | .sup φ₁ φ₂ => nnfVars φ₁ ∪ nnfVars φ₂
lemma nnfVars_def (φ : NNFFormula X) : nnfVars φ = match φ with
    | .const _ => ∅ | .posVar x | .negVar x => {x}
    | .inf φ₁ φ₂ | .sup φ₁ φ₂ => nnfVars φ₁ ∪ nnfVars φ₂ := by cases φ <;> rfl
@[simp, grind =] lemma nnfVars_const (b : Bool) : nnfVars (.const b : NNFFormula X) = ∅ := by rfl
@[simp, grind =] lemma nnfVars_posVar (x : X) : nnfVars (.posVar x) = {x} := by rfl
@[simp, grind =] lemma nnfVars_negVar (x : X) : nnfVars (.negVar x) = {x} := by rfl
@[simp, grind =] lemma nnfVars_inf (φ₁ φ₂ : NNFFormula X) :
    nnfVars (.inf φ₁ φ₂) = nnfVars φ₁ ∪ nnfVars φ₂ := by rfl
@[simp, grind =] lemma nnfVars_sup (φ₁ φ₂ : NNFFormula X) :
    nnfVars (.sup φ₁ φ₂) = nnfVars φ₁ ∪ nnfVars φ₂ := by rfl
@[simp, grind =] lemma nnfVars_litToNNF (ℓ : Literal X) : nnfVars (litToNNF ℓ) = {ℓ.var} := by
  cases ℓ <;> rfl
@[simp, grind =] lemma nnfVars_conjLiterals (ℓs : List (Literal X)) (h : ℓs ≠ []) :
    nnfVars (conjLiterals ℓs h) = (ℓs.map Literal.var).toFinset := by
  induction ℓs with | nil => contradiction | cons ℓ rest ih =>
    cases rest with | nil => simp | cons ℓ' rest' =>
      simp [ih (List.cons_ne_nil ℓ' rest'), Finset.insert_comm]
/-- Evaluation of $\varphi$ depends only on the restriction of an assignment to `nnfVars φ`. -/
theorem eval_eq_of_eq_on_nnfVars {B : Type*} [BooleanAlgebra B] {φ : NNFFormula X} {α β : X → B}
    (h : ∀ x ∈ nnfVars φ, α x = β x) : φ.eval α = φ.eval β := by
  induction φ with | const b => cases b <;> rfl | _ => simp_all

/-- Finite set of distinct syntactic subformulas of $\varphi$, modeling node sharing in a DAG. -/
def subformulas (φ : NNFFormula X) : Finset (NNFFormula X) := match φ with
  | .const _ | .posVar _ | .negVar _ => {φ}
  | .inf φ₁ φ₂ | .sup φ₁ φ₂ => insert φ (subformulas φ₁ ∪ subformulas φ₂)
@[simp, grind =] lemma subformulas_const (b) : subformulas (.const b : NNFFormula X) = {.const b} :=
  by rfl
@[simp, grind =] lemma subformulas_posVar (x : X) : subformulas (.posVar x) = {.posVar x} := by rfl
@[simp, grind =] lemma subformulas_negVar (x : X) : subformulas (.negVar x) = {.negVar x} := by rfl
@[simp, grind =] lemma subformulas_inf (φ₁ φ₂ : NNFFormula X) :
    subformulas (.inf φ₁ φ₂) = insert (.inf φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂) := by rfl
@[simp, grind =] lemma subformulas_sup (φ₁ φ₂ : NNFFormula X) :
    subformulas (.sup φ₁ φ₂) = insert (.sup φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂) := by rfl
@[simp] lemma mem_subformulas_self (φ : NNFFormula X) : φ ∈ subformulas φ := by cases φ <;> simp
/-- DAG size of an NNF formula $\varphi$, defined as the number of unique subformulas. -/
def dagSize (φ : NNFFormula X) : ℕ := (subformulas φ).card
lemma dagSize_def (φ : NNFFormula X) : dagSize φ = (subformulas φ).card := by rfl
/-- Every NNF formula has DAG size at least $1$. -/
theorem one_le_dagSize (φ : NNFFormula X) : 1 ≤ dagSize φ :=
  Finset.one_le_card.mpr ⟨φ, mem_subformulas_self φ⟩
/-- Unique-subformula DAG size is at most $2\,\mathrm{binSize}(\varphi) + 1$ (tree node count). -/
theorem dagSize_le_two_mul_binSize_add_one (φ : NNFFormula X) : dagSize φ ≤ 2 * φ.binSize + 1 := by
  induction φ with
  | const _ | posVar _ | negVar _ => simp [dagSize_def]
  | inf φ₁ φ₂ ih₁ ih₂ =>
    have := (Finset.card_insert_le (.inf φ₁ φ₂) _).trans
      (Nat.add_le_add_right (Finset.card_union_le (subformulas φ₁) (subformulas φ₂)) 1)
    simp only [dagSize_def, subformulas_inf, NNFFormula.binSize_inf] at *; omega
  | sup φ₁ φ₂ ih₁ ih₂ =>
    have := (Finset.card_insert_le (.sup φ₁ φ₂) _).trans
      (Nat.add_le_add_right (Finset.card_union_le (subformulas φ₁) (subformulas φ₂)) 1)
    simp only [dagSize_def, subformulas_sup, NNFFormula.binSize_sup] at *; omega
/-- Subformula sharing strictly reduces `dagSize` below the unfolded binary tree node count. -/
theorem dagSize_inf_posVar_self_lt (x : X) : dagSize (.inf (.posVar x) (.posVar x)) <
    2 * (NNFFormula.inf (.posVar x) (.posVar x)).binSize + 1 := by
  simp [dagSize_def, show NNFFormula.inf (.posVar x) (.posVar x) ≠ .posVar x from fun h ↦ nomatch h]
/-- Number of binary arithmetic operations (`*` for `inf`, `+` for `sup`) performed during
bottom-up DAG arithmetic evaluation of $\varphi$. -/
def arithOpCount (φ : NNFFormula X) : ℕ :=
  ((subformulas φ).filter (fun ψ ↦ isBinaryNode ψ = true)).card
lemma arithOpCount_def (φ : NNFFormula X) :
    arithOpCount φ = ((subformulas φ).filter (fun ψ ↦ isBinaryNode ψ = true)).card := by rfl
private lemma exists_nonBinary_mem_subformulas (φ : NNFFormula X) :
    ∃ ψ ∈ subformulas φ, isBinaryNode ψ = false := by
  induction φ with
  | const b => exact ⟨.const b, mem_subformulas_self _, rfl⟩
  | posVar x => exact ⟨.posVar x, mem_subformulas_self _, rfl⟩
  | negVar x => exact ⟨.negVar x, mem_subformulas_self _, rfl⟩
  | inf _ _ ih₁ _ | sup _ _ ih₁ _ =>
    obtain ⟨ψ, hψ, hnb⟩ := ih₁
    exact ⟨ψ, Finset.mem_insert_of_mem (Finset.mem_union_left _ hψ), hnb⟩
/-- Bottom-up arithmetic evaluation performs strictly fewer binary operations than `dagSize φ`. -/
theorem arithOpCount_lt_dagSize (φ : NNFFormula X) : arithOpCount φ < dagSize φ := by
  obtain ⟨ψ, hψ, hnb⟩ := exists_nonBinary_mem_subformulas φ
  rw [arithOpCount_def, dagSize_def]
  exact Finset.card_lt_card (lt_iff_le_not_ge.mpr ⟨Finset.filter_subset _ _, fun hsub ↦ by
    have hmem := (Finset.mem_filter.mp (hsub hψ)).2
    rw [hnb] at hmem
    cases hmem⟩)
/-- Bottom-up arithmetic evaluation performs at most `dagSize φ` binary operations. -/
theorem arithOpCount_le_dagSize (φ : NNFFormula X) : arithOpCount φ ≤ dagSize φ :=
  (arithOpCount_lt_dagSize φ).le
/-- Every constant-free NNF formula mentions at least one variable. -/
theorem nnfVars_nonempty_of_isConstFree {φ : NNFFormula X} (h : IsConstFree φ) :
    (nnfVars φ).Nonempty := by
  induction φ with
  | const _ => exact h.elim | posVar x | negVar x => exact ⟨x, by simp⟩
  | inf _ _ ih₁ _ | sup _ _ ih₁ _ => exact (ih₁ h.1).mono Finset.subset_union_left
/-- Every constant-free NNF formula has dependency set of cardinality at least $1$. -/
theorem one_le_card_nnfVars_of_isConstFree {φ : NNFFormula X} (h : IsConstFree φ) :
    1 ≤ (nnfVars φ).card := Finset.one_le_card.mpr (nnfVars_nonempty_of_isConstFree h)

/-- Decomposability predicate: every conjunction has disjoint child dependency sets. -/
def IsDecomposable : NNFFormula X → Prop
  | .const _ | .posVar _ | .negVar _ => True | .sup φ₁ φ₂ => IsDecomposable φ₁ ∧ IsDecomposable φ₂
  | .inf φ₁ φ₂ => Disjoint (nnfVars φ₁) (nnfVars φ₂) ∧ IsDecomposable φ₁ ∧ IsDecomposable φ₂
@[simp] lemma isDecomposable_const (b) : IsDecomposable (.const b : NNFFormula X) := by trivial
@[simp] lemma isDecomposable_posVar (x : X) : IsDecomposable (.posVar x) := by trivial
@[simp] lemma isDecomposable_negVar (x : X) : IsDecomposable (.negVar x) := by trivial
@[simp, grind =] lemma isDecomposable_inf (φ₁ φ₂ : NNFFormula X) : IsDecomposable (.inf φ₁ φ₂) ↔
    Disjoint (nnfVars φ₁) (nnfVars φ₂) ∧ IsDecomposable φ₁ ∧ IsDecomposable φ₂ := by rfl
@[simp, grind =] lemma isDecomposable_sup (φ₁ φ₂ : NNFFormula X) :
    IsDecomposable (.sup φ₁ φ₂) ↔ IsDecomposable φ₁ ∧ IsDecomposable φ₂ := by rfl
@[simp] lemma isDecomposable_litToNNF (ℓ : Literal X) : IsDecomposable (litToNNF ℓ) := by
  cases ℓ <;> simp
/-- Deterministic decomposable negation normal form (d-DNNF) over constant-free NNF formulas. -/
def IsDDNNF (φ : NNFFormula X) : Prop := IsConstFree φ ∧ IsDecomposable φ ∧ IsDeterministic φ
@[simp, grind =] lemma isDDNNF_iff {φ : NNFFormula X} :
    IsDDNNF φ ↔ IsConstFree φ ∧ IsDecomposable φ ∧ IsDeterministic φ := by rfl
/-- Smoothness: every disjunction satisfies $\mathcal{V}(\varphi_1) = \mathcal{V}(\varphi_2)$. -/
def IsSmooth : NNFFormula X → Prop
  | .const _ | .posVar _ | .negVar _ => True | .inf φ₁ φ₂ => IsSmooth φ₁ ∧ IsSmooth φ₂
  | .sup φ₁ φ₂ => nnfVars φ₁ = nnfVars φ₂ ∧ IsSmooth φ₁ ∧ IsSmooth φ₂
@[simp] lemma isSmooth_const (b : Bool) : IsSmooth (.const b : NNFFormula X) := by trivial
@[simp] lemma isSmooth_posVar (x : X) : IsSmooth (.posVar x) := by trivial
@[simp] lemma isSmooth_negVar (x : X) : IsSmooth (.negVar x) := by trivial
@[simp, grind =] lemma isSmooth_inf (φ₁ φ₂ : NNFFormula X) :
    IsSmooth (.inf φ₁ φ₂) ↔ IsSmooth φ₁ ∧ IsSmooth φ₂ := by rfl
@[simp, grind =] lemma isSmooth_sup (φ₁ φ₂ : NNFFormula X) :
    IsSmooth (.sup φ₁ φ₂) ↔ nnfVars φ₁ = nnfVars φ₂ ∧ IsSmooth φ₁ ∧ IsSmooth φ₂ := by rfl
@[simp] lemma isSmooth_litToNNF (ℓ : Literal X) : IsSmooth (litToNNF ℓ) := by cases ℓ <;> simp
@[simp, grind =] lemma nnfVars_smoothTerm (x : X) : nnfVars (smoothTerm x) = {x} := by
  rw [smoothTerm_def, nnfVars_sup, nnfVars_posVar, nnfVars_negVar, Finset.union_idempotent]
@[simp] lemma isSmooth_smoothTerm (x : X) : IsSmooth (smoothTerm x) := by
  rw [smoothTerm_def, isSmooth_sup]; exact ⟨rfl, trivial, trivial⟩
@[simp] lemma isDecomposable_smoothTerm (x : X) : IsDecomposable (smoothTerm x) := by
  rw [smoothTerm_def, isDecomposable_sup]; exact ⟨trivial, trivial⟩

/-- Strict decision-DNNF generated by literals, decomposable conjunctions, and decision nodes. -/
inductive IsStrictDecisionDNNF : NNFFormula X → Prop where
  /-- Positive literal leaf $x$. -/
  | posVar (x : X) : IsStrictDecisionDNNF (.posVar x)
  /-- Negated literal leaf $\overline{x}$. -/
  | negVar (x : X) : IsStrictDecisionDNNF (.negVar x)
  /-- Decomposable conjunction $\varphi_1 \wedge \varphi_2$ with disjoint variable sets. -/
  | inf {φ₁ φ₂ : NNFFormula X} (hdisj : Disjoint (nnfVars φ₁) (nnfVars φ₂))
      (h₁ : IsStrictDecisionDNNF φ₁) (h₂ : IsStrictDecisionDNNF φ₂) :
      IsStrictDecisionDNNF (.inf φ₁ φ₂)
  /-- Decision disjunction $(x \wedge \varphi_1) \vee (\overline{x} \wedge \varphi_2)$ on $x$. -/
  | decision (x : X) {φ₁ φ₂ : NNFFormula X} (hx₁ : x ∉ nnfVars φ₁) (hx₂ : x ∉ nnfVars φ₂)
      (h₁ : IsStrictDecisionDNNF φ₁) (h₂ : IsStrictDecisionDNNF φ₂) :
      IsStrictDecisionDNNF (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂))

/-- Decision-DNNF predicate allowing either polarity ordering and one-literal-branch nodes. -/
inductive IsDecisionDNNF : NNFFormula X → Prop where
  /-- Positive literal leaf $x$. -/
  | posVar (x : X) : IsDecisionDNNF (.posVar x)
  /-- Negated literal leaf $\overline{x}$. -/
  | negVar (x : X) : IsDecisionDNNF (.negVar x)
  /-- Decomposable conjunction $\varphi_1 \wedge \varphi_2$ with disjoint variable sets. -/
  | inf {φ₁ φ₂ : NNFFormula X} (hdisj : Disjoint (nnfVars φ₁) (nnfVars φ₂))
      (h₁ : IsDecisionDNNF φ₁) (h₂ : IsDecisionDNNF φ₂) : IsDecisionDNNF (.inf φ₁ φ₂)
  /-- Decision disjunction $(x \wedge \varphi_1) \vee (\overline{x} \wedge \varphi_2)$ on $x$. -/
  | decision (x : X) {φ₁ φ₂ : NNFFormula X} (hx₁ : x ∉ nnfVars φ₁) (hx₂ : x ∉ nnfVars φ₂)
      (h₁ : IsDecisionDNNF φ₁) (h₂ : IsDecisionDNNF φ₂) :
      IsDecisionDNNF (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂))
  /-- Symmetric decision disjunction $(\overline{x} \wedge \varphi_1) \vee (x \wedge \varphi_2)$. -/
  | decision_symm (x : X) {φ₁ φ₂ : NNFFormula X} (hx₁ : x ∉ nnfVars φ₁) (hx₂ : x ∉ nnfVars φ₂)
      (h₁ : IsDecisionDNNF φ₁) (h₂ : IsDecisionDNNF φ₂) :
      IsDecisionDNNF (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂))
  /-- Decision disjunction $(x \wedge \varphi_1) \vee \overline{x}$ on $x$. -/
  | decision_pos_left (x : X) {φ₁ : NNFFormula X} (hx₁ : x ∉ nnfVars φ₁)
      (h₁ : IsDecisionDNNF φ₁) : IsDecisionDNNF (.sup (.inf (.posVar x) φ₁) (.negVar x))
  /-- Decision disjunction $x \vee (\overline{x} \wedge \varphi_2)$ on $x$. -/
  | decision_pos_right (x : X) {φ₂ : NNFFormula X} (hx₂ : x ∉ nnfVars φ₂)
      (h₂ : IsDecisionDNNF φ₂) : IsDecisionDNNF (.sup (.posVar x) (.inf (.negVar x) φ₂))
  /-- Decision disjunction $(\overline{x} \wedge \varphi_1) \vee x$ on $x$. -/
  | decision_neg_left (x : X) {φ₁ : NNFFormula X} (hx₁ : x ∉ nnfVars φ₁)
      (h₁ : IsDecisionDNNF φ₁) : IsDecisionDNNF (.sup (.inf (.negVar x) φ₁) (.posVar x))
  /-- Decision disjunction $\overline{x} \vee (x \wedge \varphi_2)$ on $x$. -/
  | decision_neg_right (x : X) {φ₂ : NNFFormula X} (hx₂ : x ∉ nnfVars φ₂)
      (h₂ : IsDecisionDNNF φ₂) : IsDecisionDNNF (.sup (.negVar x) (.inf (.posVar x) φ₂))

/-- Every strict decision-DNNF formula is a decision-DNNF formula. -/
theorem IsStrictDecisionDNNF.isDecisionDNNF {φ : NNFFormula X} (h : IsStrictDecisionDNNF φ) :
    IsDecisionDNNF φ := by
  induction h with
  | posVar x => exact .posVar x | negVar x => exact .negVar x
  | inf hdisj _ _ ih₁ ih₂ => exact .inf hdisj ih₁ ih₂
  | decision x hx₁ hx₂ _ _ ih₁ ih₂ => exact .decision x hx₁ hx₂ ih₁ ih₂
/-- Every decision-DNNF formula is constant-free. -/
theorem IsDecisionDNNF.isConstFree {φ : NNFFormula X} (h : IsDecisionDNNF φ) : IsConstFree φ := by
  induction h <;> simp_all
/-- Every decision-DNNF formula is decomposable. -/
theorem IsDecisionDNNF.isDecomposable {φ : NNFFormula X} (h : IsDecisionDNNF φ) :
    IsDecomposable φ := by induction h <;> simp_all
/-- Every decision-DNNF formula is deterministic. -/
theorem IsDecisionDNNF.isDeterministic {φ : NNFFormula X} (h : IsDecisionDNNF φ) :
    IsDeterministic φ := by
  induction h with
  | posVar _ | negVar _ => trivial | inf _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | decision x _ _ _ _ ih₁ ih₂ | decision_symm x _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun α ⟨h1, h2⟩ ↦ by cases hα : α x <;> simp [hα] at h1 h2,
      ⟨trivial, ih₁⟩, trivial, ih₂⟩
  | decision_pos_left x _ _ ih | decision_neg_left x _ _ ih =>
    exact ⟨fun α ⟨h1, h2⟩ ↦ by cases hα : α x <;> simp [hα] at h1 h2, ⟨trivial, ih⟩, trivial⟩
  | decision_pos_right x _ _ ih | decision_neg_right x _ _ ih =>
    exact ⟨fun α ⟨h1, h2⟩ ↦ by cases hα : α x <;> simp [hα] at h1 h2, trivial, trivial, ih⟩
/-- Every decision-DNNF formula belongs to the class d-DNNF. -/
theorem IsDecisionDNNF.isDDNNF {φ : NNFFormula X} (h : IsDecisionDNNF φ) : IsDDNNF φ :=
  ⟨h.isConstFree, h.isDecomposable, h.isDeterministic⟩
/-- Every decision-DNNF formula mentions at least one variable. -/
theorem IsDecisionDNNF.one_le_card_nnfVars {φ : NNFFormula X} (h : IsDecisionDNNF φ) :
    1 ≤ (nnfVars φ).card := one_le_card_nnfVars_of_isConstFree h.isConstFree
/-- A non-empty conjunction of literals on pairwise distinct variables is strict decision-DNNF. -/
theorem isStrictDecisionDNNF_conjLiterals {ℓs : List (Literal X)} (h : ℓs ≠ [])
    (hnd : (ℓs.map Literal.var).Nodup) : IsStrictDecisionDNNF (conjLiterals ℓs h) := by
  induction ℓs with | nil => contradiction | cons ℓ rest ih =>
    have hℓ : IsStrictDecisionDNNF (litToNNF ℓ) := by
      cases ℓ <;> simp [IsStrictDecisionDNNF.posVar, IsStrictDecisionDNNF.negVar]
    cases rest with | nil => simpa using hℓ | cons ℓ' rest' =>
      rw [List.map_cons, List.nodup_cons] at hnd
      exact .inf (by simpa [nnfVars_litToNNF, nnfVars_conjLiterals] using hnd.1) hℓ
        (ih (List.cons_ne_nil ℓ' rest') hnd.2)
/-- A non-empty conjunction of literals on pairwise distinct variables is decision-DNNF. -/
theorem isDecisionDNNF_conjLiterals {ℓs : List (Literal X)} (h : ℓs ≠ [])
    (hnd : (ℓs.map Literal.var).Nodup) : IsDecisionDNNF (conjLiterals ℓs h) :=
  (isStrictDecisionDNNF_conjLiterals h hnd).isDecisionDNNF
end DecidableVars

/-- Assignment of weights $w(x), w(\overline{x}) \in R$ to each variable $x \in X$ and negation. -/
@[ext]
structure WeightAssignment (X : Type*) (R : Type*) where
  /-- Weight $w(x)$ assigned to positive literal $x$. -/
  posWeight : X → R
  /-- Weight $w(\overline{x})$ assigned to negated literal $\overline{x}$. -/
  negWeight : X → R

namespace WeightAssignment
variable {X R : Type*}
/-- Default weight assignment over an inhabited weight carrier. -/
instance instInhabited [Inhabited R] : Inhabited (WeightAssignment X R) :=
  ⟨⟨fun _ ↦ default, fun _ ↦ default⟩⟩
/-- Weight $w(\ell)$ assigned to an arbitrary literal $\ell$. -/
def litWeight (w : WeightAssignment X R) : Literal X → R
  | .pos x => w.posWeight x | .neg x => w.negWeight x
@[simp, grind =] lemma litWeight_pos (w : WeightAssignment X R) (x) :
    w.litWeight (.pos x) = w.posWeight x := by rfl
@[simp, grind =] lemma litWeight_neg (w : WeightAssignment X R) (x) :
    w.litWeight (.neg x) = w.negWeight x := by rfl
/-- Sum $s(x) = w(x) + w(\overline{x})$ of positive and negative weights of variable $x$. -/
def varSum [Add R] (w : WeightAssignment X R) (x : X) : R := w.posWeight x + w.negWeight x
lemma varSum_def [Add R] (w : WeightAssignment X R) (x) : w.varSum x = w.posWeight x + w.negWeight x
  := by rfl
/-- Factor contributed by variable $x$ under assignment $\alpha$. -/
def assignLitWeight (w : WeightAssignment X R) (α : X → Bool) (x : X) : R :=
  if α x then w.posWeight x else w.negWeight x
lemma assignLitWeight_def (w : WeightAssignment X R) (α : X → Bool) (x : X) :
    w.assignLitWeight α x = if α x then w.posWeight x else w.negWeight x := by rfl
/-- Product weight $\prod_{\ell \in \alpha} w(\ell)$ of a total assignment $\alpha$. -/
def assignWeight [Fintype X] [CommSemiring R] (w : WeightAssignment X R) (α : X → Bool) : R :=
  ∏ x : X, w.assignLitWeight α x
lemma assignWeight_def [Fintype X] [CommSemiring R] (w : WeightAssignment X R) (α : X → Bool) :
    w.assignWeight α = ∏ x : X, w.assignLitWeight α x := by rfl
/-- Unit weight assignment $w(x) = w(\overline{x}) = 1$ recovering unweighted model counting. -/
def unit (X R : Type*) [One R] : WeightAssignment X R := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
@[simp, grind =] lemma posWeight_unit [One R] (x : X) : (unit X R).posWeight x = 1 := by rfl
@[simp, grind =] lemma negWeight_unit [One R] (x : X) : (unit X R).negWeight x = 1 := by rfl
@[simp, grind =] lemma litWeight_unit [One R] (ℓ : Literal X) : (unit X R).litWeight ℓ = 1 := by
  cases ℓ <;> rfl
@[simp, grind =] lemma assignLitWeight_unit [One R] (α : X → Bool) (x : X) :
    (unit X R).assignLitWeight α x = 1 := by simp [assignLitWeight_def]
@[simp, grind =] lemma assignWeight_unit [Fintype X] [CommSemiring R] (α : X → Bool) :
    (unit X R).assignWeight α = 1 := by simp [assignWeight_def]
/-- Rescaled weight assignment $W(x) = w(x)/s(x)$ and $W(\overline{x}) = w(\overline{x})/s(x)$. -/
def rescaled {K : Type*} [Field K] (w : WeightAssignment X K) : WeightAssignment X K :=
  ⟨fun x ↦ w.posWeight x / w.varSum x, fun x ↦ w.negWeight x / w.varSum x⟩
@[simp, grind =] lemma posWeight_rescaled {K : Type*} [Field K] (w : WeightAssignment X K) (x : X) :
    w.rescaled.posWeight x = w.posWeight x / w.varSum x := by rfl
@[simp, grind =] lemma negWeight_rescaled {K : Type*} [Field K] (w : WeightAssignment X K) (x : X) :
    w.rescaled.negWeight x = w.negWeight x / w.varSum x := by rfl
end WeightAssignment

section ArithEval
variable {X R : Type*} [Semiring R]
/-- Bottom-up arithmetic evaluation $W(\varphi)$ interpreting `inf` as `*` and `sup` as `+`. -/
def arithEval (W : Literal X → R) : NNFFormula X → R
  | .const false => 0 | .const true => 1 | .posVar x => W (.pos x) | .negVar x => W (.neg x)
  | .inf φ₁ φ₂ => arithEval W φ₁ * arithEval W φ₂ | .sup φ₁ φ₂ => arithEval W φ₁ + arithEval W φ₂
lemma arithEval_def (W : Literal X → R) (φ : NNFFormula X) : arithEval W φ = match φ with
    | .const false => 0 | .const true => 1 | .posVar x => W (.pos x) | .negVar x => W (.neg x)
    | .inf φ₁ φ₂ => arithEval W φ₁ * arithEval W φ₂
    | .sup φ₁ φ₂ => arithEval W φ₁ + arithEval W φ₂ := by
  cases φ with | const b => cases b <;> rfl | _ => rfl
@[simp, grind =] lemma arithEval_const_false (W : Literal X → R) : arithEval W (.const false) = 0 :=
  by rfl
@[simp, grind =] lemma arithEval_const_true (W : Literal X → R) : arithEval W (.const true) = 1 :=
  by rfl
@[simp, grind =] lemma arithEval_posVar (W : Literal X → R) (x) :
    arithEval W (.posVar x) = W (.pos x) := by rfl
@[simp, grind =] lemma arithEval_negVar (W : Literal X → R) (x) :
    arithEval W (.negVar x) = W (.neg x) := by rfl
@[simp, grind =] lemma arithEval_inf (W : Literal X → R) (φ₁ φ₂) :
    arithEval W (.inf φ₁ φ₂) = arithEval W φ₁ * arithEval W φ₂ := by rfl
@[simp, grind =] lemma arithEval_sup (W : Literal X → R) (φ₁ φ₂) :
    arithEval W (.sup φ₁ φ₂) = arithEval W φ₁ + arithEval W φ₂ := by rfl
@[simp, grind =] lemma arithEval_litToNNF (W : Literal X → R) (ℓ) :
    arithEval W (litToNNF ℓ) = W ℓ := by cases ℓ <;> rfl
@[simp, grind =] lemma arithEval_conjLiterals (W : Literal X → R) (ℓs : List (Literal X))
    (h : ℓs ≠ []) : arithEval W (conjLiterals ℓs h) = (ℓs.map W).prod := by
  induction ℓs with | nil => contradiction | cons ℓ rest ih =>
    cases rest with | nil => simp | cons ℓ' rest' => simp [ih (List.cons_ne_nil ℓ' rest')]
@[simp, grind =] lemma arithEval_smoothTerm (W : Literal X → R) (x) :
    arithEval W (smoothTerm x) = W (.pos x) + W (.neg x) := by
  rw [smoothTerm_def, arithEval_sup, arithEval_posVar, arithEval_negVar]
/-- Arithmetic evaluation is nonnegative whenever all literal weights are nonnegative. -/
theorem arithEval_nonneg [PartialOrder R] [IsOrderedRing R] {W : Literal X → R}
    (hW : ∀ ℓ, 0 ≤ W ℓ) (φ : NNFFormula X) : 0 ≤ arithEval W φ := by
  induction φ with
  | const b => cases b <;> simp | posVar x => exact hW (.pos x) | negVar x => exact hW (.neg x)
  | inf _ _ ih₁ ih₂ => exact mul_nonneg ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
private lemma arithEval_congr_nnfVars [DecidableEq X] {W₁ W₂ : Literal X → R} {φ : NNFFormula X}
    (h : ∀ x ∈ nnfVars φ, W₁ (.pos x) = W₂ (.pos x) ∧ W₁ (.neg x) = W₂ (.neg x)) :
    arithEval W₁ φ = arithEval W₂ φ := by
  induction φ with | const b => cases b <;> rfl | _ => simp_all
end ArithEval

section FlArithEval
variable {X R : Type*} [Zero R] [One R] [Add R] [Mul R]
/-- Rounded bottom-up arithmetic evaluation $\widehat{W}(\varphi)$ applying `rnd` at each binary
conjunction and disjunction node from pre-rounded literal values `WHat`. -/
def flArithEvalFrom (rnd : R → R) (WHat : Literal X → R) : NNFFormula X → R
  | .const false => 0 | .const true => 1
  | .posVar x => WHat (.pos x) | .negVar x => WHat (.neg x)
  | .inf φ₁ φ₂ => rnd (flArithEvalFrom rnd WHat φ₁ * flArithEvalFrom rnd WHat φ₂)
  | .sup φ₁ φ₂ => rnd (flArithEvalFrom rnd WHat φ₁ + flArithEvalFrom rnd WHat φ₂)
lemma flArithEvalFrom_def (rnd : R → R) (WHat : Literal X → R) (φ : NNFFormula X) :
    flArithEvalFrom rnd WHat φ = match φ with
      | .const false => 0 | .const true => 1
      | .posVar x => WHat (.pos x) | .negVar x => WHat (.neg x)
      | .inf φ₁ φ₂ => rnd (flArithEvalFrom rnd WHat φ₁ * flArithEvalFrom rnd WHat φ₂)
      | .sup φ₁ φ₂ => rnd (flArithEvalFrom rnd WHat φ₁ + flArithEvalFrom rnd WHat φ₂) := by
  cases φ with | const b => cases b <;> rfl | _ => rfl
@[simp, grind =] lemma flArithEvalFrom_const_false (rnd : R → R) (WHat : Literal X → R) :
    flArithEvalFrom rnd WHat (.const false) = 0 := by rfl
@[simp, grind =] lemma flArithEvalFrom_const_true (rnd : R → R) (WHat : Literal X → R) :
    flArithEvalFrom rnd WHat (.const true) = 1 := by rfl
@[simp, grind =] lemma flArithEvalFrom_posVar (rnd : R → R) (WHat : Literal X → R) (x : X) :
    flArithEvalFrom rnd WHat (.posVar x) = WHat (.pos x) := by rfl
@[simp, grind =] lemma flArithEvalFrom_negVar (rnd : R → R) (WHat : Literal X → R) (x : X) :
    flArithEvalFrom rnd WHat (.negVar x) = WHat (.neg x) := by rfl
@[simp, grind =] lemma flArithEvalFrom_inf (rnd : R → R) (WHat : Literal X → R) (φ₁ φ₂) :
    flArithEvalFrom rnd WHat (.inf φ₁ φ₂) =
      rnd (flArithEvalFrom rnd WHat φ₁ * flArithEvalFrom rnd WHat φ₂) := by rfl
@[simp, grind =] lemma flArithEvalFrom_sup (rnd : R → R) (WHat : Literal X → R) (φ₁ φ₂) :
    flArithEvalFrom rnd WHat (.sup φ₁ φ₂) =
      rnd (flArithEvalFrom rnd WHat φ₁ + flArithEvalFrom rnd WHat φ₂) := by rfl
@[simp, grind =] lemma flArithEvalFrom_litToNNF (rnd : R → R) (WHat : Literal X → R)
    (ℓ : Literal X) : flArithEvalFrom rnd WHat (litToNNF ℓ) = WHat ℓ := by cases ℓ <;> rfl
@[simp, grind =] lemma flArithEvalFrom_smoothTerm (rnd : R → R) (WHat : Literal X → R) (x : X) :
    flArithEvalFrom rnd WHat (smoothTerm x) = rnd (WHat (.pos x) + WHat (.neg x)) := by rfl

/-- Rounded arithmetic evaluation $\widehat{W}(\varphi)$ rounding each literal weight `W ℓ` once via
`rnd` and rounding each binary product and sum via `rnd`. -/
def flArithEval (rnd : R → R) (W : Literal X → R) (φ : NNFFormula X) : R :=
  flArithEvalFrom rnd (fun ℓ ↦ rnd (W ℓ)) φ
lemma flArithEval_def (rnd : R → R) (W : Literal X → R) (φ : NNFFormula X) :
    flArithEval rnd W φ = flArithEvalFrom rnd (fun ℓ ↦ rnd (W ℓ)) φ := by rfl
@[simp, grind =] lemma flArithEval_const_false (rnd : R → R) (W : Literal X → R) :
    flArithEval rnd W (.const false) = 0 := by rfl
@[simp, grind =] lemma flArithEval_const_true (rnd : R → R) (W : Literal X → R) :
    flArithEval rnd W (.const true) = 1 := by rfl
@[simp, grind =] lemma flArithEval_posVar (rnd : R → R) (W : Literal X → R) (x : X) :
    flArithEval rnd W (.posVar x) = rnd (W (.pos x)) := by rfl
@[simp, grind =] lemma flArithEval_negVar (rnd : R → R) (W : Literal X → R) (x : X) :
    flArithEval rnd W (.negVar x) = rnd (W (.neg x)) := by rfl
@[simp, grind =] lemma flArithEval_inf (rnd : R → R) (W : Literal X → R) (φ₁ φ₂) :
    flArithEval rnd W (.inf φ₁ φ₂) = rnd (flArithEval rnd W φ₁ * flArithEval rnd W φ₂) := by rfl
@[simp, grind =] lemma flArithEval_sup (rnd : R → R) (W : Literal X → R) (φ₁ φ₂) :
    flArithEval rnd W (.sup φ₁ φ₂) = rnd (flArithEval rnd W φ₁ + flArithEval rnd W φ₂) := by rfl
@[simp, grind =] lemma flArithEval_litToNNF (rnd : R → R) (W : Literal X → R) (ℓ : Literal X) :
    flArithEval rnd W (litToNNF ℓ) = rnd (W ℓ) := by cases ℓ <;> rfl
end FlArithEval

section Smoothing
variable {X : Type*}
/-- Auxiliary list-based padding helper conjoining smoothing terms `x ∨ ¬x` for `x ∈ xs`. -/
@[expose] def padVarsList : List X → NNFFormula X → NNFFormula X
  | [], φ => φ | x :: xs, φ => .inf (smoothTerm x) (padVarsList xs φ)
@[simp, grind =] lemma padVarsList_nil (φ : NNFFormula X) : padVarsList [] φ = φ := by rfl
@[simp, grind =] lemma padVarsList_cons (x : X) (xs : List X) (φ : NNFFormula X) :
    padVarsList (x :: xs) φ = .inf (smoothTerm x) (padVarsList xs φ) := by rfl
variable [DecidableEq X]
private lemma nnfVars_padVarsList (xs : List X) (φ : NNFFormula X) :
    nnfVars (padVarsList xs φ) = xs.toFinset ∪ nnfVars φ := by
  induction xs with
  | nil => rw [padVarsList_nil]; simp
  | cons _ _ ih => rw [padVarsList_cons]; simp [ih]
/-- Conjoins smoothing terms $x \vee \overline{x}$ for $x \in S \setminus \mathcal{V}(\varphi)$. -/
@[expose] noncomputable def padVars (S : Finset X) (φ : NNFFormula X) : NNFFormula X :=
  padVarsList (S \ nnfVars φ).toList φ
/-- Definitional unfolding lemma for `padVars`. -/
lemma padVars_def (S : Finset X) (φ : NNFFormula X) :
    padVars S φ = padVarsList (S \ nnfVars φ).toList φ := by rfl
@[simp, grind =] lemma eval_padVars (S : Finset X) (φ : NNFFormula X) (α : X → Bool) :
    (padVars S φ).eval α = φ.eval α := by
  rw [padVars_def]; induction (S \ nnfVars φ).toList with
  | nil => rw [padVarsList_nil]
  | cons _ _ ih => rw [padVarsList_cons]; simp [ih]
@[simp, grind =] lemma nnfVars_padVars (S : Finset X) (φ) : nnfVars (padVars S φ) = S ∪ nnfVars φ :=
  by rw [padVars_def, nnfVars_padVarsList]; simp
lemma isSmooth_padVars (S : Finset X) {φ : NNFFormula X} (hφ : IsSmooth φ) :
    IsSmooth (padVars S φ) := by
  rw [padVars_def]; induction (S \ nnfVars φ).toList with
  | nil => rw [padVarsList_nil]; exact hφ
  | cons x _ ih => rw [padVarsList_cons, isSmooth_inf]; exact ⟨isSmooth_smoothTerm x, ih⟩
lemma isDeterministic_padVars (S : Finset X) {φ : NNFFormula X} (hφ : IsDeterministic φ) :
    IsDeterministic (padVars S φ) := by
  rw [padVars_def]; induction (S \ nnfVars φ).toList with
  | nil => rw [padVarsList_nil]; exact hφ
  | cons x _ ih =>
    rw [padVarsList_cons, isDeterministic_inf]; exact ⟨isDeterministic_smoothTerm x, ih⟩
lemma isDecomposable_padVars (S : Finset X) {φ : NNFFormula X} (hφ : IsDecomposable φ) :
    IsDecomposable (padVars S φ) := by
  rw [padVars_def]
  suffices ∀ {xs : List X}, xs.Nodup → (∀ x ∈ xs, x ∉ nnfVars φ) →
      IsDecomposable (padVarsList xs φ) from
    this (Finset.nodup_toList _) (fun _ hx ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2)
  intro xs hnd hdisj; induction xs with
  | nil => rw [padVarsList_nil]; exact hφ
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; rw [padVarsList_cons, isDecomposable_inf]
    exact ⟨by simp [nnfVars_padVarsList, hnd.1, hdisj x List.mem_cons_self],
      isDecomposable_smoothTerm x, ih hnd.2 fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy)⟩
lemma arithEval_padVars {R : Type*} [CommSemiring R] (W : Literal X → R) (S : Finset X)
    (φ : NNFFormula X) : arithEval W (padVars S φ) =
      (∏ x ∈ S \ nnfVars φ, (W (.pos x) + W (.neg x))) * arithEval W φ := by
  rw [padVars_def]
  suffices ∀ {xs : List X}, xs.Nodup → arithEval W (padVarsList xs φ) =
      (∏ x ∈ xs.toFinset, (W (.pos x) + W (.neg x))) * arithEval W φ by
    simpa using this (Finset.nodup_toList (S \ nnfVars φ))
  intro xs hnd; induction xs with
  | nil => rw [padVarsList_nil]; simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; have hx : x ∉ xs.toFinset := by simpa using hnd.1
    rw [padVarsList_cons]; simp [ih hnd.2, Finset.prod_insert hx, mul_assoc]

/-- Recursively smooths every disjunction in $\varphi$ so both disjuncts share the same vars. -/
@[expose] noncomputable def toSmooth : NNFFormula X → NNFFormula X
  | .const b => .const b | .posVar x => .posVar x | .negVar x => .negVar x
  | .inf φ₁ φ₂ => .inf (toSmooth φ₁) (toSmooth φ₂)
  | .sup φ₁ φ₂ =>
      let ψ₁ := toSmooth φ₁; let ψ₂ := toSmooth φ₂; let V := nnfVars ψ₁ ∪ nnfVars ψ₂
      .sup (padVars V ψ₁) (padVars V ψ₂)
/-- Definitional unfolding lemma for `toSmooth`. -/
lemma toSmooth_def (φ : NNFFormula X) : toSmooth φ = match φ with
    | .const b => .const b | .posVar x => .posVar x | .negVar x => .negVar x
    | .inf φ₁ φ₂ => .inf (toSmooth φ₁) (toSmooth φ₂)
    | .sup φ₁ φ₂ =>
        let ψ₁ := toSmooth φ₁; let ψ₂ := toSmooth φ₂; let V := nnfVars ψ₁ ∪ nnfVars ψ₂
        .sup (padVars V ψ₁) (padVars V ψ₂) := by cases φ <;> rfl
@[simp, grind =] lemma toSmooth_const (b : Bool) :
    toSmooth (.const b : NNFFormula X) = .const b := by rfl
@[simp, grind =] lemma toSmooth_posVar (x : X) :
    toSmooth (.posVar x : NNFFormula X) = .posVar x := by rfl
@[simp, grind =] lemma toSmooth_negVar (x : X) :
    toSmooth (.negVar x : NNFFormula X) = .negVar x := by rfl
@[simp, grind =] lemma toSmooth_inf (φ₁ φ₂ : NNFFormula X) :
    toSmooth (.inf φ₁ φ₂) = .inf (toSmooth φ₁) (toSmooth φ₂) := by rfl
@[simp, grind =] lemma toSmooth_sup (φ₁ φ₂ : NNFFormula X) :
    toSmooth (.sup φ₁ φ₂) =
      let ψ₁ := toSmooth φ₁; let ψ₂ := toSmooth φ₂; let V := nnfVars ψ₁ ∪ nnfVars ψ₂
      .sup (padVars V ψ₁) (padVars V ψ₂) := by rfl
@[simp, grind =] lemma eval_toSmooth (φ : NNFFormula X) (α : X → Bool) :
    (toSmooth φ).eval α = φ.eval α := by
  induction φ with
  | const _ | posVar _ | negVar _ => rfl | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    simp [toSmooth, ih₁, ih₂]
@[simp, grind =] lemma nnfVars_toSmooth (φ : NNFFormula X) : nnfVars (toSmooth φ) = nnfVars φ := by
  induction φ with
  | const _ | posVar _ | negVar _ => rfl | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    simp [toSmooth, ih₁, ih₂]
/-- The smoothed formula `toSmooth φ` satisfies `IsSmooth` unconditionally. -/
theorem isSmooth_toSmooth (φ : NNFFormula X) : IsSmooth (toSmooth φ) := by
  induction φ with
  | const _ | posVar _ | negVar _ => trivial | inf _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | sup _ _ ih₁ ih₂ => exact ⟨by simp, isSmooth_padVars _ ih₁, isSmooth_padVars _ ih₂⟩
/-- Smoothing preserves decomposability. -/
theorem isDecomposable_toSmooth {φ : NNFFormula X} (h : IsDecomposable φ) :
    IsDecomposable (toSmooth φ) := by
  induction φ with
  | const _ | posVar _ | negVar _ => trivial
  | inf _ _ ih₁ ih₂ => exact ⟨by simpa using h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | sup _ _ ih₁ ih₂ =>
    exact ⟨isDecomposable_padVars _ (ih₁ h.1), isDecomposable_padVars _ (ih₂ h.2)⟩
/-- Smoothing preserves determinism. -/
theorem isDeterministic_toSmooth {φ : NNFFormula X} (h : IsDeterministic φ) :
    IsDeterministic (toSmooth φ) := by
  induction φ with
  | const _ | posVar _ | negVar _ => trivial | inf _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    exact ⟨fun α ↦ by simpa using h.1 α, isDeterministic_padVars _ (ih₁ h.2.1),
      isDeterministic_padVars _ (ih₂ h.2.2)⟩
/-- Under unit variable sums $w(x) + w(\overline{x}) = 1$, smoothing preserves `arithEval`. -/
theorem arithEval_toSmooth_of_varSum_eq_one {R : Type*} [CommSemiring R] (w : WeightAssignment X R)
    (hsum : ∀ x, w.varSum x = 1) (φ : NNFFormula X) :
    arithEval w.litWeight (toSmooth φ) = arithEval w.litWeight φ := by
  have hpad (S : Finset X) (ψ : NNFFormula X) :
      arithEval w.litWeight (padVars S ψ) = arithEval w.litWeight ψ := by
    rw [arithEval_padVars, Finset.prod_eq_one fun x _ ↦ ?_, one_mul]
    simpa [WeightAssignment.varSum_def] using hsum x
  induction φ with
  | const _ | posVar _ | negVar _ => rfl
  | inf _ _ ih₁ ih₂ => simp [toSmooth, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [toSmooth, hpad, ih₁, ih₂]

private def smoothGadgets (S : Finset X) : Finset (NNFFormula X) :=
  S.biUnion fun x ↦ subformulas (smoothTerm x)

private lemma card_subformulas_smoothTerm_le (x : X) :
    (subformulas (smoothTerm x)).card ≤ 3 := by
  rw [smoothTerm_def]
  have h1 := Finset.card_insert_le (.sup (.posVar x) (.negVar x))
    (subformulas (.posVar x) ∪ subformulas (.negVar x))
  have h2 := Finset.card_union_le (subformulas (.posVar x)) (subformulas (.negVar x))
  simp only [subformulas_sup, subformulas_posVar, subformulas_negVar,
    Finset.card_singleton] at h1 h2 ⊢
  omega

private lemma card_smoothGadgets_le (S : Finset X) :
    (smoothGadgets S).card ≤ 3 * S.card := by
  calc
    (smoothGadgets S).card ≤ ∑ x ∈ S, (subformulas (smoothTerm x)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 3 := Finset.sum_le_sum fun x _ ↦ card_subformulas_smoothTerm_le x
    _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private def padChain : List X → NNFFormula X → Finset (NNFFormula X)
  | [], _ => ∅
  | x :: xs, φ => insert (padVarsList (x :: xs) φ) (padChain xs φ)

private lemma card_padChain_le (xs : List X) (φ : NNFFormula X) :
    (padChain xs φ).card ≤ xs.length := by
  induction xs with
  | nil => simp [padChain]
  | cons x xs ih =>
    have h := Finset.card_insert_le (padVarsList (x :: xs) φ) (padChain xs φ)
    simp only [padChain, List.length_cons] at h ⊢
    omega

private lemma subformulas_padVarsList_subset (xs : List X) (φ : NNFFormula X) :
    subformulas (padVarsList xs φ) ⊆
      padChain xs φ ∪ smoothGadgets xs.toFinset ∪ subformulas φ := by
  induction xs with
  | nil =>
    intro ψ hψ
    rw [padVarsList_nil] at hψ
    exact Finset.mem_union_right _ hψ
  | cons x xs ih =>
    intro ψ hψ
    simp only [padVarsList_cons, subformulas_inf, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | hst | hrest
    · rw [← padVarsList_cons]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [padChain]))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [smoothGadgets]
      exact Finset.mem_biUnion.mpr ⟨x, by simp, hst⟩
    · have hmem := ih hrest
      simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with (hch | hgad) | hφ
      · exact Or.inl (Or.inl (Finset.mem_insert_of_mem hch))
      · refine Or.inl (Or.inr ?_)
        rw [smoothGadgets] at hgad ⊢
        obtain ⟨y, hy, hψy⟩ := Finset.mem_biUnion.mp hgad
        exact Finset.mem_biUnion.mpr ⟨y, by simp [hy], hψy⟩
      · exact Or.inr hφ

private noncomputable def padNodes (S : Finset X) (φ : NNFFormula X) : Finset (NNFFormula X) :=
  padChain (S \ nnfVars φ).toList φ

private lemma card_padNodes_le (S : Finset X) (φ : NNFFormula X) :
    (padNodes S φ).card ≤ (S \ nnfVars φ).card := by
  simpa [padNodes] using card_padChain_le (S \ nnfVars φ).toList φ

private lemma subformulas_padVars_subset (S : Finset X) (φ : NNFFormula X) :
    subformulas (padVars S φ) ⊆
      padNodes S φ ∪ smoothGadgets (S \ nnfVars φ) ∪ subformulas φ := by
  rw [padVars_def, padNodes]
  simpa using subformulas_padVarsList_subset (S \ nnfVars φ).toList φ

/-- Padding missing variables from $S$ adds at most $4\,|S \setminus \mathcal{V}(\varphi)|$ unique
subformulas to $\varphi$. -/
theorem dagSize_padVars_le_sdiff (S : Finset X) (φ : NNFFormula X) :
    dagSize (padVars S φ) ≤ dagSize φ + 4 * (S \ nnfVars φ).card := by
  have hsub := Finset.card_le_card (subformulas_padVars_subset S φ)
  have hu1 := Finset.card_union_le (padNodes S φ ∪ smoothGadgets (S \ nnfVars φ)) (subformulas φ)
  have hu2 := Finset.card_union_le (padNodes S φ) (smoothGadgets (S \ nnfVars φ))
  have hpn := card_padNodes_le S φ
  have hsg := card_smoothGadgets_le (S \ nnfVars φ)
  rw [dagSize_def, dagSize_def]
  omega

/-- Padding variables from $S$ increases `dagSize` by at most $4\,|S|$. -/
theorem dagSize_padVars_le (S : Finset X) (φ : NNFFormula X) :
    dagSize (padVars S φ) ≤ dagSize φ + 4 * S.card := by
  have hs : (S \ nnfVars φ).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
  exact (dagSize_padVars_le_sdiff S φ).trans (by omega)

private lemma nnfVars_subset_of_mem_subformulas {φ ψ : NNFFormula X} (hψ : ψ ∈ subformulas φ) :
    nnfVars ψ ⊆ nnfVars φ := by
  induction φ with
  | const _ =>
    simp only [subformulas_const, Finset.mem_singleton] at hψ
    subst hψ
    exact Finset.Subset.rfl
  | posVar _ =>
    simp only [subformulas_posVar, Finset.mem_singleton] at hψ
    subst hψ
    exact Finset.Subset.rfl
  | negVar _ =>
    simp only [subformulas_negVar, Finset.mem_singleton] at hψ
    subst hψ
    exact Finset.Subset.rfl
  | inf _ _ ih₁ ih₂ =>
    simp only [subformulas_inf, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | sup _ _ ih₁ ih₂ =>
    simp only [subformulas_sup, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right

private noncomputable def smoothNodeImage : NNFFormula X → Finset (NNFFormula X)
  | .const b => {.const b}
  | .posVar x => {.posVar x}
  | .negVar x => {.negVar x}
  | .inf φ₁ φ₂ => {toSmooth (.inf φ₁ φ₂)}
  | .sup φ₁ φ₂ =>
      let ψ₁ := toSmooth φ₁
      let ψ₂ := toSmooth φ₂
      let V := nnfVars ψ₁ ∪ nnfVars ψ₂
      insert (toSmooth (.sup φ₁ φ₂)) (padNodes V ψ₁ ∪ padNodes V ψ₂)

private lemma card_smoothNodeImage_le (ψ : NNFFormula X) :
    (smoothNodeImage ψ).card ≤ (nnfVars ψ).card + 1 := by
  cases ψ with
  | const _ | posVar _ | negVar _ | inf _ _ =>
    simp [smoothNodeImage]
  | sup φ₁ φ₂ =>
    dsimp only [smoothNodeImage]
    set ψ₁ := toSmooth φ₁
    set ψ₂ := toSmooth φ₂
    set V := nnfVars ψ₁ ∪ nnfVars ψ₂
    have hdisj : Disjoint (V \ nnfVars ψ₁) (V \ nnfVars ψ₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_sdiff] at hx₁ hx₂
      rcases Finset.mem_union.mp hx₁.1 with h | h
      · exact hx₁.2 h
      · exact hx₂.2 h
    have hunion : (V \ nnfVars ψ₁) ∪ (V \ nnfVars ψ₂) ⊆ V :=
      Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset
    have hcardV : (V \ nnfVars ψ₁).card + (V \ nnfVars ψ₂).card ≤ V.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    have hVeq : V = nnfVars (.sup φ₁ φ₂) := by
      simp [V, ψ₁, ψ₂]
    have hVcard : V.card = (nnfVars (.sup φ₁ φ₂)).card := congrArg Finset.card hVeq
    have h1 := Finset.card_insert_le (toSmooth (.sup φ₁ φ₂)) (padNodes V ψ₁ ∪ padNodes V ψ₂)
    have h2 := Finset.card_union_le (padNodes V ψ₁) (padNodes V ψ₂)
    have hp1 := card_padNodes_le V ψ₁
    have hp2 := card_padNodes_le V ψ₂
    omega

private lemma subformulas_toSmooth_subset (φ : NNFFormula X) :
    subformulas (toSmooth φ) ⊆
      (subformulas φ).biUnion smoothNodeImage ∪ smoothGadgets (nnfVars φ) := by
  induction φ with
  | const b =>
    intro ψ hψ
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.const b, mem_subformulas_self _, hψ⟩)
  | posVar x =>
    intro ψ hψ
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.posVar x, mem_subformulas_self _, hψ⟩)
  | negVar x =>
    intro ψ hψ
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨.negVar x, mem_subformulas_self _, hψ⟩)
  | inf φ₁ φ₂ ih₁ ih₂ =>
    intro ψ hψ
    simp only [toSmooth, subformulas_inf, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | h₁ | h₂
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.inf φ₁ φ₂, mem_subformulas_self _, by simp [smoothNodeImage, toSmooth]⟩)
    · rcases Finset.mem_union.mp (ih₁ h₁) with hbi | hgad
      · obtain ⟨χ, hχ, hψχ⟩ := Finset.mem_biUnion.mp hbi
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨χ, Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ), hψχ⟩)
      · rw [smoothGadgets] at hgad
        obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
        refine Finset.mem_union_right _ ?_
        rw [smoothGadgets]
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hx, hψx⟩
    · rcases Finset.mem_union.mp (ih₂ h₂) with hbi | hgad
      · obtain ⟨χ, hχ, hψχ⟩ := Finset.mem_biUnion.mp hbi
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨χ, Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ), hψχ⟩)
      · rw [smoothGadgets] at hgad
        obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
        refine Finset.mem_union_right _ ?_
        rw [smoothGadgets]
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx, hψx⟩
  | sup φ₁ φ₂ ih₁ ih₂ =>
    intro ψ hψ
    set ψ₁ := toSmooth φ₁
    set ψ₂ := toSmooth φ₂
    set V := nnfVars ψ₁ ∪ nnfVars ψ₂
    have hV : V = nnfVars (.sup φ₁ φ₂) := by simp [V, ψ₁, ψ₂]
    have htoSmooth : toSmooth (.sup φ₁ φ₂) = .sup (padVars V ψ₁) (padVars V ψ₂) := rfl
    rw [htoSmooth, subformulas_sup, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | h₁ | h₂
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨.sup φ₁ φ₂, mem_subformulas_self _, by simp [smoothNodeImage, htoSmooth]⟩)
    · have hp₁ := subformulas_padVars_subset V ψ₁ h₁
      simp only [Finset.mem_union] at hp₁
      rcases hp₁ with (hpn | hgad) | hsub₁
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨.sup φ₁ φ₂, mem_subformulas_self _,
            Finset.mem_insert_of_mem (Finset.mem_union_left _ hpn)⟩)
      · rw [smoothGadgets] at hgad
        obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
        refine Finset.mem_union_right _ ?_
        rw [smoothGadgets]
        exact Finset.mem_biUnion.mpr ⟨x, hV ▸ (Finset.mem_sdiff.mp hx).1, hψx⟩
      · rcases Finset.mem_union.mp (ih₁ hsub₁) with hbi | hgad
        · obtain ⟨χ, hχ, hψχ⟩ := Finset.mem_biUnion.mp hbi
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨χ, Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ), hψχ⟩)
        · rw [smoothGadgets] at hgad
          obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
          refine Finset.mem_union_right _ ?_
          rw [smoothGadgets]
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hx, hψx⟩
    · have hp₂ := subformulas_padVars_subset V ψ₂ h₂
      simp only [Finset.mem_union] at hp₂
      rcases hp₂ with (hpn | hgad) | hsub₂
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨.sup φ₁ φ₂, mem_subformulas_self _,
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hpn)⟩)
      · rw [smoothGadgets] at hgad
        obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
        refine Finset.mem_union_right _ ?_
        rw [smoothGadgets]
        exact Finset.mem_biUnion.mpr ⟨x, hV ▸ (Finset.mem_sdiff.mp hx).1, hψx⟩
      · rcases Finset.mem_union.mp (ih₂ hsub₂) with hbi | hgad
        · obtain ⟨χ, hχ, hψχ⟩ := Finset.mem_biUnion.mp hbi
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨χ, Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ), hψχ⟩)
        · rw [smoothGadgets] at hgad
          obtain ⟨x, hx, hψx⟩ := Finset.mem_biUnion.mp hgad
          refine Finset.mem_union_right _ ?_
          rw [smoothGadgets]
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx, hψx⟩

/-- Smoothing $\varphi$ yields at most $(|\mathcal{V}(\varphi)| + 1)\,\mathrm{dagSize}(\varphi) +
3\,|\mathcal{V}(\varphi)|$ unique subformulas. -/
theorem dagSize_toSmooth_le_nnfVars (φ : NNFFormula X) :
    dagSize (toSmooth φ) ≤ ((nnfVars φ).card + 1) * dagSize φ + 3 * (nnfVars φ).card := by
  have hsub := Finset.card_le_card (subformulas_toSmooth_subset φ)
  have hu := Finset.card_union_le
    ((subformulas φ).biUnion smoothNodeImage) (smoothGadgets (nnfVars φ))
  have hbi : ((subformulas φ).biUnion smoothNodeImage).card ≤
      ((nnfVars φ).card + 1) * (subformulas φ).card := by
    calc
      ((subformulas φ).biUnion smoothNodeImage).card
          ≤ ∑ ψ ∈ subformulas φ, (smoothNodeImage ψ).card := Finset.card_biUnion_le
      _ ≤ ∑ _ψ ∈ subformulas φ, ((nnfVars φ).card + 1) :=
          Finset.sum_le_sum fun ψ hψ ↦
            (card_smoothNodeImage_le ψ).trans
              (Nat.add_le_add_right (Finset.card_le_card (nnfVars_subset_of_mem_subformulas hψ)) 1)
      _ = ((nnfVars φ).card + 1) * (subformulas φ).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsg := card_smoothGadgets_le (nnfVars φ)
  rw [dagSize_def, dagSize_def]
  omega

/-- Smoothing $\varphi$ over finite variable set $X$ yields at most
$(|X| + 1)\,\mathrm{dagSize}(\varphi) + 3\,|X|$ unique subformulas. -/
theorem dagSize_toSmooth_le [Fintype X] (φ : NNFFormula X) :
    dagSize (toSmooth φ) ≤ (Fintype.card X + 1) * dagSize φ + 3 * Fintype.card X := by
  have hcard : (nnfVars φ).card ≤ Fintype.card X := Finset.card_le_univ _
  have hmul : ((nnfVars φ).card + 1) * dagSize φ ≤ (Fintype.card X + 1) * dagSize φ :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1)
  exact (dagSize_toSmooth_le_nnfVars φ).trans (by omega)
end Smoothing

section WMCAndReductions
variable {X R K : Type*} [Fintype X] [DecidableEq X]
/-- Full ambient smoothing over $X$, ensuring `IsSmooth` and $\mathcal{V}(\varphi') = X$. -/
@[expose] noncomputable def toSmoothFull (φ : NNFFormula X) : NNFFormula X :=
  padVars Finset.univ (toSmooth φ)
/-- Definitional unfolding lemma for `toSmoothFull`. -/
lemma toSmoothFull_def (φ : NNFFormula X) :
    toSmoothFull φ = padVars Finset.univ (toSmooth φ) := by rfl
@[simp, grind =] lemma eval_toSmoothFull (φ : NNFFormula X) (α : X → Bool) :
    (toSmoothFull φ).eval α = φ.eval α := (eval_padVars _ _ _).trans (eval_toSmooth φ α)
@[simp, grind =] lemma nnfVars_toSmoothFull (φ : NNFFormula X) :
    nnfVars (toSmoothFull φ) = Finset.univ := by simp [toSmoothFull]
/-- Full ambient smoothing produces a smooth formula. -/
theorem isSmooth_toSmoothFull (φ : NNFFormula X) : IsSmooth (toSmoothFull φ) :=
  isSmooth_padVars Finset.univ (isSmooth_toSmooth φ)
/-- Full ambient smoothing preserves decomposability. -/
theorem isDecomposable_toSmoothFull {φ : NNFFormula X} (h : IsDecomposable φ) :
    IsDecomposable (toSmoothFull φ) :=
  isDecomposable_padVars Finset.univ (isDecomposable_toSmooth h)
/-- Full ambient smoothing preserves determinism. -/
theorem isDeterministic_toSmoothFull {φ : NNFFormula X} (h : IsDeterministic φ) :
    IsDeterministic (toSmoothFull φ) :=
  isDeterministic_padVars Finset.univ (isDeterministic_toSmooth h)
/-- Full ambient smoothing over $X$ yields at most $(|X| + 1)\,\mathrm{dagSize}(\varphi) + 4\,|X|$
unique subformulas. -/
theorem dagSize_toSmoothFull_le (φ : NNFFormula X) :
    dagSize (toSmoothFull φ) ≤ (Fintype.card X + 1) * dagSize φ + 4 * Fintype.card X := by
  have hsub : subformulas (toSmoothFull φ) ⊆
      ((subformulas φ).biUnion smoothNodeImage ∪ padNodes Finset.univ (toSmooth φ)) ∪
        smoothGadgets Finset.univ := by
    intro ψ hψ
    have hp := subformulas_padVars_subset (Finset.univ : Finset X) (toSmooth φ) hψ
    simp only [Finset.mem_union] at hp
    rcases hp with (hpn | hgad) | hsm
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpn)
    · rw [smoothGadgets] at hgad
      obtain ⟨x, _, hψx⟩ := Finset.mem_biUnion.mp hgad
      refine Finset.mem_union_right _ ?_
      rw [smoothGadgets]
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hψx⟩
    · rcases Finset.mem_union.mp (subformulas_toSmooth_subset φ hsm) with hbi | hgad
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbi)
      · rw [smoothGadgets] at hgad
        obtain ⟨x, _, hψx⟩ := Finset.mem_biUnion.mp hgad
        refine Finset.mem_union_right _ ?_
        rw [smoothGadgets]
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hψx⟩
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    ((subformulas φ).biUnion smoothNodeImage ∪ padNodes Finset.univ (toSmooth φ))
    (smoothGadgets (Finset.univ : Finset X))
  have hu2 := Finset.card_union_le
    ((subformulas φ).biUnion smoothNodeImage) (padNodes Finset.univ (toSmooth φ))
  have hbi : ((subformulas φ).biUnion smoothNodeImage).card ≤
      (Fintype.card X + 1) * (subformulas φ).card := by
    calc
      ((subformulas φ).biUnion smoothNodeImage).card
          ≤ ∑ ψ ∈ subformulas φ, (smoothNodeImage ψ).card := Finset.card_biUnion_le
      _ ≤ ∑ _ψ ∈ subformulas φ, (Fintype.card X + 1) :=
          Finset.sum_le_sum fun ψ _ ↦
            (card_smoothNodeImage_le ψ).trans (Nat.add_le_add_right (Finset.card_le_univ _) 1)
      _ = (Fintype.card X + 1) * (subformulas φ).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpn : (padNodes (Finset.univ : Finset X) (toSmooth φ)).card ≤ Fintype.card X :=
    (card_padNodes_le Finset.univ (toSmooth φ)).trans (Finset.card_le_univ _)
  have hsg : (smoothGadgets (Finset.univ : Finset X)).card ≤ 3 * Fintype.card X := by
    simpa [Finset.card_univ] using card_smoothGadgets_le (Finset.univ : Finset X)
  rw [dagSize_def, dagSize_def]
  omega

/-- Set $\mathcal{M}(\varphi)$ of total Boolean assignments satisfying $\varphi$. -/
def modelSet (φ : NNFFormula X) : Finset (X → Bool) := Finset.univ.filter (fun α ↦ φ.eval α = true)
lemma modelSet_def (φ : NNFFormula X) : modelSet φ = Finset.univ.filter (fun α ↦ φ.eval α = true) :=
  by rfl
@[simp, grind =] lemma mem_modelSet {φ : NNFFormula X} {α} : α ∈ modelSet φ ↔ φ.eval α = true := by
  simp [modelSet_def]
@[simp, grind =] lemma modelSet_const_true : modelSet (.const true : NNFFormula X) = Finset.univ :=
  by ext α; simp
@[simp, grind =] lemma modelSet_const_false : modelSet (.const false : NNFFormula X) = ∅ := by
  ext α; simp
@[simp, grind =] lemma modelSet_inf (φ₁ φ₂ : NNFFormula X) :
    modelSet (.inf φ₁ φ₂) = modelSet φ₁ ∩ modelSet φ₂ := by
  ext α; simp only [mem_modelSet, Finset.mem_inter, NNFFormula.eval_inf]
  cases φ₁.eval α <;> cases φ₂.eval α <;> decide
@[simp, grind =] lemma modelSet_sup (φ₁ φ₂ : NNFFormula X) :
    modelSet (.sup φ₁ φ₂) = modelSet φ₁ ∪ modelSet φ₂ := by
  ext α; simp only [mem_modelSet, Finset.mem_union, NNFFormula.eval_sup]
  cases φ₁.eval α <;> cases φ₂.eval α <;> decide
/-- Determinism of $\varphi_1 \vee \varphi_2$ makes child model sets disjoint. -/
theorem disjoint_modelSet_of_sup {φ₁ φ₂ : NNFFormula X} (h : IsDeterministic (.sup φ₁ φ₂)) :
    Disjoint (modelSet φ₁) (modelSet φ₂) :=
  Finset.disjoint_left.mpr fun α h₁ h₂ ↦ h.1 α ⟨mem_modelSet.mp h₁, mem_modelSet.mp h₂⟩

/-- Weighted model count $w(\varphi) = \sum_{\alpha \in \mathcal{M}(\varphi)} \prod_{\ell \in
\alpha} w(\ell)$. -/
def wmc [CommSemiring R] (w : WeightAssignment X R) (φ : NNFFormula X) : R :=
  ∑ α ∈ modelSet φ, w.assignWeight α
lemma wmc_def [CommSemiring R] (w : WeightAssignment X R) (φ : NNFFormula X) :
    wmc w φ = ∑ α ∈ modelSet φ, w.assignWeight α := by rfl
/-- Summing assignment weights over all total assignments factors as $\prod_{x \in X} s(x)$. -/
theorem sum_univ_assignWeight [CommSemiring R] (w : WeightAssignment X R) :
    (∑ α : X → Bool, w.assignWeight α) = ∏ x : X, w.varSum x :=
  (Finset.sum_prod_piFinset Finset.univ
    (fun x (b : Bool) ↦ if b then w.posWeight x else w.negWeight x)).trans
    (Finset.prod_congr rfl fun x _ ↦ by rw [Fintype.sum_bool, WeightAssignment.varSum_def]; simp)
/-- Under unit weights $w(x) = w(\overline{x}) = 1$, `wmc` equals $|\mathcal{M}(\varphi)|$. -/
theorem wmc_unit [CommSemiring R] (φ : NNFFormula X) :
    wmc (WeightAssignment.unit X R) φ = (modelSet φ).card := by simp [wmc_def]
/-- For a tautology where every literal has weight $c$, the weighted model count is $(2c)^{|X|}$. -/
theorem wmc_const_true_of_const_weight [CommSemiring R] (w : WeightAssignment X R) (c : R)
    (hpos : ∀ x, w.posWeight x = c) (hneg : ∀ x, w.negWeight x = c) :
    wmc w (.const true) = (2 * c) ^ Fintype.card X := by
  have hsum : ∀ x : X, w.varSum x = 2 * c := fun x ↦ by
    rw [WeightAssignment.varSum_def, hpos x, hneg x, two_mul]
  simp [wmc_def, sum_univ_assignWeight, hsum]
/-- Conjunction of all positive literals over $X$ has weighted model count $\prod_{x} w(x)$. -/
theorem wmc_all_posVar_conj [CommSemiring R] (w : WeightAssignment X R) (xs : List X)
    (hne : xs ≠ []) (huniv : ∀ x : X, x ∈ xs) :
    wmc w (conjLiterals (xs.map Literal.pos) (mt List.map_eq_nil_iff.mp hne)) =
      ∏ x : X, w.posWeight x := by
  have hmod : modelSet (conjLiterals (xs.map Literal.pos) (mt List.map_eq_nil_iff.mp hne)) =
      {fun _ : X ↦ true} := by
    ext α; simp only [mem_modelSet, eval_conjLiterals, List.all_map, List.all_eq_true,
      Function.comp_apply, Literal.eval_pos, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun x ↦ h x (huniv x), fun h x _ ↦ congrFun h x⟩
  rw [wmc_def, hmod, Finset.sum_singleton, WeightAssignment.assignWeight_def]
  exact Finset.prod_congr rfl fun x _ ↦ by simp [WeightAssignment.assignLitWeight_def]

private def pinFalseOutside [Zero R] [One R] (S : Finset X) (w : WeightAssignment X R) :
    WeightAssignment X R :=
  ⟨fun x ↦ if x ∈ S then w.posWeight x else 0, fun x ↦ if x ∈ S then w.negWeight x else 1⟩
private lemma wmc_pin_eq_filter [CommSemiring R] (S : Finset X) (w : WeightAssignment X R)
    (φ : NNFFormula X) : wmc (pinFalseOutside S w) φ =
      ∑ α ∈ (modelSet φ).filter (fun α ↦ ∀ x ∉ S, α x = false),
        (pinFalseOutside S w).assignWeight α := by
  rw [wmc_def]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; push Not at hnot; obtain ⟨x, hxS, hx⟩ := hnot hα
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by
    simp [WeightAssignment.assignLitWeight_def, pinFalseOutside, hxS,
      show α x = true by cases h : α x <;> simp_all])
private lemma wmc_inf_eq_mul_pinned [CommSemiring R] (w : WeightAssignment X R)
    {φ₁ φ₂ : NNFFormula X} (hdisj : Disjoint (nnfVars φ₁) (nnfVars φ₂)) :
    wmc w (.inf φ₁ φ₂) = wmc (pinFalseOutside (nnfVars φ₁) w) φ₁ *
        wmc (pinFalseOutside (Finset.univ \ nnfVars φ₁) w) φ₂ := by
  set S₁ := nnfVars φ₁; set S₂ := Finset.univ \ S₁
  have hS₂ : nnfVars φ₂ ⊆ S₂ := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj.symm⟩
  rw [wmc_pin_eq_filter S₁, wmc_pin_eq_filter S₂, Finset.sum_mul_sum, ← Finset.sum_product',
    wmc_def]; symm
  refine Finset.sum_bij' (fun p _ x ↦ if x ∈ S₁ then p.1 x else p.2 x)
    (fun α _ ↦ (fun x ↦ if x ∈ S₁ then α x else false, fun x ↦ if x ∈ S₂ then α x else false))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨α₁, α₂⟩ hp; simp only [Finset.mem_product, Finset.mem_filter, mem_modelSet] at hp ⊢
    have he₁ : φ₁.eval (fun x ↦ if x ∈ S₁ then α₁ x else α₂ x) = φ₁.eval α₁ :=
      eval_eq_of_eq_on_nnfVars fun x hx ↦ by simp [S₁, hx]
    have he₂ : φ₂.eval (fun x ↦ if x ∈ S₁ then α₁ x else α₂ x) = φ₂.eval α₂ :=
      eval_eq_of_eq_on_nnfVars fun x hx ↦ by simp [(Finset.mem_sdiff.mp (hS₂ hx)).2]
    simp [he₁, he₂, hp.1.1, hp.2.1]
  · intro α hα; rw [modelSet_inf, Finset.mem_inter, mem_modelSet, mem_modelSet] at hα
    simp only [Finset.mem_product, Finset.mem_filter, mem_modelSet]
    exact ⟨⟨(eval_eq_of_eq_on_nnfVars fun x hx ↦ by simp [S₁, hx]).trans hα.1,
        fun _ hx ↦ by simp [hx]⟩,
      ⟨(eval_eq_of_eq_on_nnfVars fun x hx ↦ by simp [hS₂ hx]).trans hα.2, fun _ hx ↦ by simp [hx]⟩⟩
  · rintro ⟨α₁, α₂⟩ hp; simp only [Finset.mem_product, Finset.mem_filter] at hp; ext x
    · by_cases hx : x ∈ S₁ <;> simp [hx, hp.1.2 x]
    · by_cases hx : x ∈ S₂
      · simp [hx, (Finset.mem_sdiff.mp hx).2]
      · simp [hx, hp.2.2 x hx]
  · intro α _; ext x; by_cases hx : x ∈ S₁ <;> simp [S₂, hx]
  · rintro ⟨α₁, α₂⟩ hp; simp only [Finset.mem_product, Finset.mem_filter] at hp
    rw [WeightAssignment.assignWeight_def, WeightAssignment.assignWeight_def,
      WeightAssignment.assignWeight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ S₁
    · have hx₂ : x ∉ S₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
      simp [WeightAssignment.assignLitWeight_def, pinFalseOutside, hx, hx₂, hp.2.2 x hx₂]
    · have hx₂ : x ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      simp [WeightAssignment.assignLitWeight_def, pinFalseOutside, hx, hx₂, hp.1.2 x hx]

private lemma wmc_litToNNF [CommSemiring R] (w : WeightAssignment X R) (ℓ : Literal X) :
    wmc w (litToNNF ℓ) = w.litWeight ℓ * ∏ x ∈ Finset.univ \ {ℓ.var}, w.varSum x := by
  set w' : WeightAssignment X R :=
    ⟨fun x ↦ if Literal.pos x = ℓ.negate then 0 else w.posWeight x,
      fun x ↦ if Literal.neg x = ℓ.negate then 0 else w.negWeight x⟩
  have hsum : wmc w (litToNNF ℓ) = ∑ α : X → Bool, w'.assignWeight α := by
    rw [wmc_def]; refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_)
    · rw [mem_modelSet, eval_litToNNF] at hα; refine Finset.prod_congr rfl fun x _ ↦ ?_
      cases ℓ with | pos a | neg a =>
        by_cases hx : x = a <;> cases hαx : α x <;> subst_vars <;>
          simp_all [WeightAssignment.assignLitWeight_def, w']
    · rw [mem_modelSet, eval_litToNNF] at hnot
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ.var) ?_
      cases ℓ with | pos a | neg a =>
        cases hα : α a <;> simp_all [WeightAssignment.assignLitWeight_def, w']
  rw [hsum, sum_univ_assignWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ.var),
    ← Finset.sdiff_singleton_eq_erase]; congr 1
  · cases ℓ <;> simp [WeightAssignment.varSum_def, w']
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    cases ℓ with | pos a | neg a =>
      have hxa : x ≠ a := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hx).2
      simp [WeightAssignment.varSum_def, w', hxa]

/-- **Smooth evaluation with missing-variable factor**: for smooth decomposable deterministic
$\varphi$, `wmc` equals `arithEval` times $\prod_{x \notin \mathcal{V}(\varphi)} s(x)$. -/
theorem wmc_eq_arithEval_mul_prod_sdiff_of_smooth [CommSemiring R] (w : WeightAssignment X R)
    {φ : NNFFormula X} (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) (hsmooth : IsSmooth φ) :
    wmc w φ = arithEval w.litWeight φ * ∏ x ∈ Finset.univ \ nnfVars φ, w.varSum x := by
  induction φ generalizing w with
  | const b =>
    cases b with | false => simp [wmc_def] | true => simpa [wmc_def] using sum_univ_assignWeight w
  | posVar a => exact wmc_litToNNF w (.pos a) | negVar a => exact wmc_litToNNF w (.neg a)
  | inf φ₁ φ₂ ih₁ ih₂ =>
    set S₁ := nnfVars φ₁; set S₂ := Finset.univ \ S₁
    rw [wmc_inf_eq_mul_pinned w hdec.1, ih₁ _ hdec.2.1 hdet.1 hsmooth.1,
      ih₂ _ hdec.2.2 hdet.2 hsmooth.2]
    have ha₁ : arithEval (pinFalseOutside S₁ w).litWeight φ₁ = arithEval w.litWeight φ₁ :=
      arithEval_congr_nnfVars fun x hx ↦ by simp [pinFalseOutside, S₁, hx]
    have hp₁ : ∏ x ∈ Finset.univ \ S₁, (pinFalseOutside S₁ w).varSum x = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        simp [WeightAssignment.varSum_def, pinFalseOutside, (Finset.mem_sdiff.mp hx).2]
    have ha₂ : arithEval (pinFalseOutside S₂ w).litWeight φ₂ = arithEval w.litWeight φ₂ :=
      arithEval_congr_nnfVars fun x hx ↦ by
        have hx₂ : x ∈ S₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdec.1 hx⟩
        simp [pinFalseOutside, hx₂]
    have hp₂ : ∏ x ∈ Finset.univ \ nnfVars φ₂, (pinFalseOutside S₂ w).varSum x =
        ∏ x ∈ Finset.univ \ (S₁ ∪ nnfVars φ₂), w.varSum x := by
      have hsub : Finset.univ \ (S₁ ∪ nnfVars φ₂) ⊆ Finset.univ \ nnfVars φ₂ := fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
      rw [← Finset.prod_subset hsub fun x hx hnot ↦ by
        have hx₁ : x ∈ S₁ := by
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx hnot; tauto
        simp [WeightAssignment.varSum_def, pinFalseOutside, S₂, hx₁]]
      exact Finset.prod_congr rfl fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
        simp [WeightAssignment.varSum_def, pinFalseOutside, S₂, hx.2.1]
    rw [ha₁, hp₁, mul_one, ha₂, hp₂]; exact (mul_assoc _ _ _).symm
  | sup φ₁ φ₂ ih₁ ih₂ =>
    rw [wmc_def, modelSet_sup, Finset.sum_union (disjoint_modelSet_of_sup hdet), ← wmc_def,
      ← wmc_def, ih₁ w hdec.1 hdet.2.1 hsmooth.2.1, ih₂ w hdec.2 hdet.2.2 hsmooth.2.2]
    simp [hsmooth.1, add_mul]

/-- **Full-dependency smooth evaluation**: when $\varphi$ is smooth, decomposable, and
deterministic with $\mathcal{V}(\varphi) = X$, arithmetic evaluation equals `wmc w φ`. -/
theorem wmc_eq_arithEval_of_smooth [CommSemiring R] (w : WeightAssignment X R) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) (hsmooth : IsSmooth φ)
    (hvars : nnfVars φ = Finset.univ) : wmc w φ = arithEval w.litWeight φ := by
  rw [wmc_eq_arithEval_mul_prod_sdiff_of_smooth w hdec hdet hsmooth, hvars, Finset.sdiff_self,
    Finset.prod_empty, mul_one]

/-- Sharpness witness: on $X = \mathrm{Fin}\,2$ over nontrivial $R$, smooth strict decision-DNNF
$x_0$ has $W(x_0) = 1 \neq w(x_0)$ under unit weights because $x_1 \notin \mathcal{V}(x_0)$. -/
theorem exists_smooth_ddnnf_wmc_ne_arithEval [CommRing R] [Nontrivial R] :
    ∃ (φ : NNFFormula (Fin 2)) (w : WeightAssignment (Fin 2) R),
      IsStrictDecisionDNNF φ ∧ IsDDNNF φ ∧ IsSmooth φ ∧ wmc w φ ≠ arithEval w.litWeight φ := by
  refine ⟨.posVar 0, .unit (Fin 2) R, .posVar 0,
    (IsStrictDecisionDNNF.posVar 0).isDecisionDNNF.isDDNNF, isSmooth_posVar 0, ?_⟩
  rw [wmc_eq_arithEval_mul_prod_sdiff_of_smooth _ (isDecomposable_posVar 0)
    (isDeterministic_posVar 0) (isSmooth_posVar 0),
    show (Finset.univ : Finset (Fin 2)) \ nnfVars (.posVar 0) = {1} by decide]
  simp only [Finset.prod_singleton, arithEval_posVar, WeightAssignment.litWeight_pos,
    WeightAssignment.varSum_def, WeightAssignment.posWeight_unit, WeightAssignment.negWeight_unit,
    one_mul]
  exact fun h ↦ one_ne_zero (by rw [← add_sub_cancel_right (1 : R) 1, h, sub_self])

/-- **Unit-variable-sum evaluation**: if $w(x) + w(\overline{x}) = 1$ for every $x \in X$,
arithmetic evaluation of any decomposable deterministic NNF formula equals `wmc w φ`. -/
theorem wmc_eq_arithEval_of_varSum_eq_one [CommSemiring R] (w : WeightAssignment X R)
    {φ : NNFFormula X} (hdec : IsDecomposable φ) (hdet : IsDeterministic φ)
    (hsum : ∀ x : X, w.varSum x = 1) : wmc w φ = arithEval w.litWeight φ := by
  have hwmc : wmc w φ = wmc w (toSmooth φ) := by simp only [wmc_def]; congr 1; ext α; simp
  rw [hwmc, wmc_eq_arithEval_mul_prod_sdiff_of_smooth w (isDecomposable_toSmooth hdec)
      (isDeterministic_toSmooth hdet) (isSmooth_toSmooth φ),
    arithEval_toSmooth_of_varSum_eq_one w hsum φ, Finset.prod_eq_one fun x _ ↦ hsum x, mul_one]

/-- Every variable with nonzero weight sum has unit weight sum after rescaling. -/
theorem varSum_rescaled {X K : Type*} [Field K] (w : WeightAssignment X K) {x : X}
    (hx : w.varSum x ≠ 0) : w.rescaled.varSum x = 1 := by
  rw [WeightAssignment.varSum_def, WeightAssignment.posWeight_rescaled,
    WeightAssignment.negWeight_rescaled, ← add_div, ← WeightAssignment.varSum_def, div_self hx]

/-- **Rescaled evaluation**: when $w(x) + w(\overline{x}) \neq 0$ for all $x$,
$w(\varphi) = W_{\mathrm{rescaled}}(\varphi) \cdot \prod_{x \in X} (w(x) + w(\overline{x}))$. -/
theorem wmc_eq_arithEval_rescaled_mul_prod [Field K] (w : WeightAssignment X K) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) (hsum : ∀ x : X, w.varSum x ≠ 0) :
    wmc w φ = arithEval w.rescaled.litWeight φ * ∏ x : X, w.varSum x := by
  rw [← wmc_eq_arithEval_of_varSum_eq_one w.rescaled hdec hdet fun x ↦ varSum_rescaled w (hsum x),
    wmc_def, wmc_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [WeightAssignment.assignWeight_def, WeightAssignment.assignWeight_def,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ by
    cases α x <;> simp [WeightAssignment.assignLitWeight_def, div_mul_cancel₀ _ (hsum x)]

/-- Partial rescaling keeping weights where $s(x) = 0$ and dividing by $s(x)$ otherwise. -/
def partialRescaled {X K : Type*} [Field K] [DecidableEq K] (w : WeightAssignment X K) :
    WeightAssignment X K :=
  ⟨fun x ↦ if w.varSum x = 0 then w.posWeight x else w.posWeight x / w.varSum x,
    fun x ↦ if w.varSum x = 0 then w.negWeight x else w.negWeight x / w.varSum x⟩

/-- Padding and smoothing preserve weighted model counts identically. -/
@[simp, grind =] theorem wmc_padVars_toSmooth [CommSemiring R] (w : WeightAssignment X R)
    (S : Finset X) (φ : NNFFormula X) : wmc w (padVars S (toSmooth φ)) = wmc w φ := by
  simp only [wmc_def]; congr 1; ext α; simp

/-- **Combined smoothing and rescaling**: smoothing $\varphi$ and padding zero-sum variables while
rescaling nonzero-sum variables computes the exact weighted model count over any field $K$. -/
theorem wmc_padVars_toSmooth_eq_arithEval_partialRescaled_mul_prod [Field K] [DecidableEq K]
    (w : WeightAssignment X K) {φ : NNFFormula X} (hdec : IsDecomposable φ)
    (hdet : IsDeterministic φ) :
    wmc w (padVars (Finset.univ.filter (fun x ↦ w.varSum x = 0)) (toSmooth φ)) =
      arithEval (partialRescaled w).litWeight
          (padVars (Finset.univ.filter (fun x ↦ w.varSum x = 0)) (toSmooth φ)) *
        ∏ x ∈ Finset.univ.filter (fun x ↦ w.varSum x ≠ 0), w.varSum x := by
  set Z := Finset.univ.filter (fun x : X ↦ w.varSum x = 0)
  set NZ := Finset.univ.filter (fun x : X ↦ w.varSum x ≠ 0); set ψ := padVars Z (toSmooth φ)
  have hwmc : wmc w ψ = wmc (partialRescaled w) ψ * ∏ x ∈ NZ, w.varSum x := by
    rw [wmc_def, wmc_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [WeightAssignment.assignWeight_def, WeightAssignment.assignWeight_def,
      show ∏ x ∈ NZ, w.varSum x = ∏ x : X, if w.varSum x ≠ 0 then w.varSum x else 1 from
        Finset.prod_filter _ _, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_; by_cases hx : w.varSum x = 0
    · cases α x <;> simp [WeightAssignment.assignLitWeight_def, partialRescaled, hx]
    · cases α x <;>
        simp [WeightAssignment.assignLitWeight_def, partialRescaled, hx, div_mul_cancel₀ _ hx]
  have hprod1 : ∏ x ∈ Finset.univ \ nnfVars ψ, (partialRescaled w).varSum x = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hxn : w.varSum x ≠ 0 := by
      simpa [Z] using fun h : x ∈ Z ↦ (Finset.mem_sdiff.mp hx).2 (by simp [ψ, Finset.mem_union, h])
    rw [WeightAssignment.varSum_def]; simp only [partialRescaled, hxn, ↓reduceIte]
    rw [← add_div, ← WeightAssignment.varSum_def, div_self hxn]
  rw [hwmc, wmc_eq_arithEval_mul_prod_sdiff_of_smooth (partialRescaled w)
      (isDecomposable_padVars Z (isDecomposable_toSmooth hdec))
      (isDeterministic_padVars Z (isDeterministic_toSmooth hdet))
      (isSmooth_padVars Z (isSmooth_toSmooth φ)), hprod1, mul_one]

/-- Direct corollary of `wmc_padVars_toSmooth_eq_arithEval_partialRescaled_mul_prod` rewritten to
`wmc w φ` on the left-hand side. -/
theorem wmc_eq_arithEval_partialRescaled_mul_prod [Field K] [DecidableEq K]
    (w : WeightAssignment X K) {φ : NNFFormula X} (hdec : IsDecomposable φ)
    (hdet : IsDeterministic φ) :
    wmc w φ = arithEval (partialRescaled w).litWeight
        (padVars (Finset.univ.filter (fun x ↦ w.varSum x = 0)) (toSmooth φ)) *
      ∏ x ∈ Finset.univ.filter (fun x ↦ w.varSum x ≠ 0), w.varSum x := by
  rw [← wmc_padVars_toSmooth w (Finset.univ.filter (fun x ↦ w.varSum x = 0)) φ,
    wmc_padVars_toSmooth_eq_arithEval_partialRescaled_mul_prod w hdec hdet]

/-- Non-vacuity witness for `wmc_eq_arithEval_partialRescaled_mul_prod`: on $X = \mathrm{Fin}\,2$
over $\mathbb{Q}$, $\varphi = x_0$ is a decision-DNNF formula (`IsDecisionDNNF`, hence decomposable
and deterministic) under weights with $s(0) = 0$ and $s(1) = 3 \neq 0$, giving $w(\varphi) = 3
\neq 0$ matching the partial-rescaled arithmetic evaluation formula. -/
theorem exists_partialRescaled_wmc_witness :
    ∃ (φ : NNFFormula (Fin 2)) (w : WeightAssignment (Fin 2) ℚ),
      IsDecisionDNNF φ ∧ IsDecomposable φ ∧ IsDeterministic φ ∧
        w.varSum 0 = 0 ∧ w.varSum 1 ≠ 0 ∧ wmc w φ ≠ 0 ∧
        wmc w φ = arithEval (partialRescaled w).litWeight
            (padVars (Finset.univ.filter (fun x ↦ w.varSum x = 0)) (toSmooth φ)) *
          ∏ x ∈ Finset.univ.filter (fun x ↦ w.varSum x ≠ 0), w.varSum x := by
  let w : WeightAssignment (Fin 2) ℚ :=
    ⟨fun i ↦ if i = 0 then 1 else 2, fun i ↦ if i = 0 then -1 else 1⟩
  have h0 : w.varSum 0 = 0 := by simp [w, WeightAssignment.varSum_def]
  have h1 : w.varSum 1 = 3 := by
    rw [WeightAssignment.varSum_def]
    norm_num [w]
  have hwmc : wmc w (.posVar 0) = 3 := by
    have hs := wmc_eq_arithEval_mul_prod_sdiff_of_smooth w (isDecomposable_posVar 0)
      (isDeterministic_posVar 0) (isSmooth_posVar 0)
    have hdiff : (Finset.univ : Finset (Fin 2)) \ nnfVars (.posVar 0) = {1} := by decide
    rw [hdiff, Finset.prod_singleton, arithEval_posVar, WeightAssignment.litWeight_pos, h1] at hs
    simpa [w] using hs
  refine ⟨.posVar 0, w, .posVar 0, isDecomposable_posVar 0, isDeterministic_posVar 0,
    h0, by rw [h1]; decide, by rw [hwmc]; decide,
    wmc_eq_arithEval_partialRescaled_mul_prod w (isDecomposable_posVar 0)
      (isDeterministic_posVar 0)⟩
end WMCAndReductions

end Papers.arxiv_2508_06264
