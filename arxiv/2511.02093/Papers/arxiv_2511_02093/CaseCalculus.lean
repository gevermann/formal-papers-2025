module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravani Boddepalli, Prathamesh Kothavale,
   "Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and
   Inventory Control Problems", arXiv:2511.02093 (v1), https://arxiv.org/abs/2511.02093v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Symbolic Case Calculus and Continuous Action Maximization

This module develops the symbolic case calculus and univariate/multivariate continuous
maximization operators for hybrid Markov decision processes (HMDPs) with mixed discrete and
continuous state and action variables. A symbolic case statement represents a piecewise function
over a state space `α` as a finite list of guarded branches `φᵢ : fᵢ`, typically with pairwise
disjoint (`IsMutuallyExclusive`) and optionally state-covering (`IsExhaustive`) Boolean guards,
mapping unmatched states to `⊥ = -∞` in the extended reals `EReal`.

## Main declarations

* `CaseBranch`, `CaseStmt`, `IsMutuallyExclusive`, `IsExhaustive`: representation and partition
  invariants of symbolic case statements.
* `evalCaseOpt`, `evalCaseTotal`, `evalCaseReal`, `evalCaseEReal`, `liftRealCase`: partial,
  default-valued, and extended-real evaluation semantics, including permutation invariance under
  mutual exclusivity (`evalCaseOpt_perm_of_isMutuallyExclusive`).
* `caseMap`, `caseScale`, `caseScaleEReal`, `caseNeg`: unary operations on branch values, together
  with `paperLiteralNeg`, `paperLiteralNeg_const_counterexample`, and
  `not_isMutuallyExclusive_paperLiteralNeg_tripartition`.
* `caseBinOp`, `caseAdd`, `caseSub`, `caseMul`, `caseAddEReal`, `caseMulEReal`, `pruneBranches`:
  binary cross-partition operations (`⊕`, `⊖`, `⊗`) and sound pruning of unsatisfiable branches.
* `casemax`, `casemin`, `completeWithBot`, `casemaxEReal`, `casemaxERealTotal`,
  `casemaxERealList`: symbolic pairwise and listwise maximization and minimization.
* `caseRestrict`, `caseSubst`, `NestedCaseBranch`, `NestedCaseStmt`, `flattenNestedCase`,
  `diracSubst`, `integral_dirac_evalCase`, `diracCondSubst`: guard restriction, symbolic
  substitution, nested case flattening, and Dirac `δ`-measure integration for deterministic and
  piecewise-linear conditional transitions.
* `evalCaseEReal_eq_finset_sup_branch`, `iSup_evalCaseEReal_eq_foldr_iSup`,
  `iSup_evalCaseEReal_casemaxERealList`, `iSup_pi_fin_succ`: commutativity of continuous supremum
  with symbolic `casemax` and multivariate coordinatewise reduction.
* `contMaxBranch`, `evalCaseEReal_contMaxBranch_eq_iSup`,
  `evalCaseEReal_contMaxBranch_eq_iSup_of_deriv`, `evalCaseEReal_contMaxAffine_eq_iSup`,
  `evalCaseEReal_contMaxQuadratic_eq_iSup`, `algContMaxLiteral`,
  `algContMaxLiteral_marsRover_counterexample`: symbolic bounded-interval continuous maximization
  over endpoints and interior stationary candidates, unconditional affine and quadratic soundness,
  and the single-guard Mars Rover boundary counterexample.

## Source correspondence

Formalizes Section 3.1 (`\label{SDP}`: case representation, scalar multiplication and negation,
binary cross-operations `⊕, ⊖, ⊗` and infeasible-partition pruning, symbolic maximization
`\label{symbolicMax}`, restriction, symbolic substitution and mutual-exclusivity preservation,
continuous Dirac `δ`-integration `\label{eq:gen_int}` and nested case flattening, and continuous
maximization `\label{eq:casemax_max}`) together with Section 3.2, Algorithm 3
(`\label{alg:contMax}` and `\label{eq:cond_sub}`) of `arXiv:2511.02093v1` (`ExactSDP-JAIR9.tex`).
All declarations and theorems in this module are proved under standard Lean axioms.

## Formalization Notes

Two discrepancies in the compiled text of `arXiv:2511.02093v1` are recorded and repaired here:

1. **Symbolic negation display (Section 3.1, lines 449–453)**: Following the prose specification
   that unary operations act on each branch value `fᵢ`, the displayed equation writes
   `-f = { ¬φᵢ : fᵢ }ᵢ`, negating the partition guards rather than the branch values. Guard
   negation leaves a total single-branch constant case statement undefined everywhere
   (`paperLiteralNeg_const_counterexample`) and breaks pairwise disjointness on any partition of
   `ℝ` into three nonempty regions (`not_isMutuallyExclusive_paperLiteralNeg_tripartition`).
   `caseNeg` applies negation to branch values `{ φᵢ : -fᵢ }ᵢ`, matching `caseScale (-1) f`.
2. **Single-branch consistency guard in univariate continuous maximization (Section 3.1, lines
   771–780, and Section 3.2, Algorithm 3 `\label{alg:contMax}`, lines 1009–1020)**: When an
   unconstrained stationary point `Root` exists, Algorithm 3 defines
   `CONS := (LB ≤ Root) ∧ (Root ≤ UB)` and returns the single guarded branch
   `IND ∧ CONS : casemax(fᵢ{y/LB}, fᵢ{y/UB}, fᵢ{y/Root})`. At states where `LB(s) ≤ UB(s)` so the
   feasible interval `[LB(s), UB(s)]` is nonempty, yet `Root(s) ∉ [LB(s), UB(s)]`, `CONS` fails
   and discards the valid endpoint candidates `LB(s)` and `UB(s)` as well
   (`algContMaxLiteral_marsRover_counterexample` on the Mars Rover quadratic reward partition at
   `x = 11`, where the true supremum over `y ∈ [-10, -9]` is `3` at `y = -10` while
   `algContMaxLiteral` evaluates to `⊥`). `contMaxBranch` guards the endpoint candidates by
   `IND ∧ (LB ≤ UB)` and each interior root candidate individually by `IND ∧ (LB ≤ r ≤ UB)`.
-/

@[expose] public section

namespace Papers.arxiv_2511_02093

noncomputable section

/-! ### Case representation, partition invariants, and evaluation semantics -/

/-- A single guarded branch `φᵢ : fᵢ` of a symbolic case statement over state space `α`. -/
@[ext]
structure CaseBranch (α β : Type*) where
  /-- Boolean partition condition `φᵢ` over states. -/
  guard : α → Bool
  /-- Symbolic value expression `fᵢ` evaluated when `guard` holds. -/
  val : α → β
@[simp] theorem CaseBranch.mk_guard {α β : Type*} (g : α → Bool) (v : α → β) :
    (CaseBranch.mk g v).guard = g := rfl
@[simp] theorem CaseBranch.mk_val {α β : Type*} (g : α → Bool) (v : α → β) :
    (CaseBranch.mk g v).val = v := rfl
/-- A symbolic case statement representing a piecewise partial function from `α` to `β`. -/
abbrev CaseStmt (α β : Type*) : Type _ := List (CaseBranch α β)
theorem caseStmt_def (α β : Type*) : CaseStmt α β = List (CaseBranch α β) := rfl
/-- Pairwise disjointness of branch guards in a symbolic case statement. -/
def IsMutuallyExclusive {α β : Type*} (f : CaseStmt α β) : Prop :=
  List.Pairwise (fun b₁ b₂ ↦ ∀ s, ¬(b₁.guard s = true ∧ b₂.guard s = true)) f
theorem isMutuallyExclusive_def {α β : Type*} (f : CaseStmt α β) :
    IsMutuallyExclusive f =
      List.Pairwise (fun b₁ b₂ ↦ ∀ s, ¬(b₁.guard s = true ∧ b₂.guard s = true)) f := rfl
@[simp] theorem isMutuallyExclusive_nil {α β : Type*} :
    IsMutuallyExclusive ([] : CaseStmt α β) := List.Pairwise.nil
@[simp] theorem isMutuallyExclusive_cons {α β : Type*} (b : CaseBranch α β) (bs : CaseStmt α β) :
    IsMutuallyExclusive (b :: bs) ↔
      (∀ b' ∈ bs, ∀ s, ¬(b.guard s = true ∧ b'.guard s = true)) ∧ IsMutuallyExclusive bs :=
  List.pairwise_cons
theorem isMutuallyExclusive_singleton {α β : Type*} (b : CaseBranch α β) :
    IsMutuallyExclusive [b] := by simp
theorem isMutuallyExclusive_append {α β : Type*} {f g : CaseStmt α β} :
    IsMutuallyExclusive (f ++ g) ↔ IsMutuallyExclusive f ∧ IsMutuallyExclusive g ∧
      ∀ b₁ ∈ f, ∀ b₂ ∈ g, ∀ s, ¬(b₁.guard s = true ∧ b₂.guard s = true) := List.pairwise_append
theorem IsMutuallyExclusive.perm {α β : Type*} {f g : CaseStmt α β}
    (hf : IsMutuallyExclusive f) (hp : List.Perm f g) : IsMutuallyExclusive g :=
  hp.pairwise_iff (fun {_ _} h s ⟨h₁, h₂⟩ ↦ h s ⟨h₂, h₁⟩) |>.mp hf
/-- Exhaustiveness of a symbolic case statement: every state satisfies at least one branch. -/
def IsExhaustive {α β : Type*} (f : CaseStmt α β) : Prop := ∀ s, ∃ b ∈ f, b.guard s = true
theorem isExhaustive_def {α β : Type*} (f : CaseStmt α β) :
    IsExhaustive f = (∀ s, ∃ b ∈ f, b.guard s = true) := rfl
@[simp] theorem isExhaustive_iff {α β : Type*} (f : CaseStmt α β) :
    IsExhaustive f ↔ ∀ s, ∃ b ∈ f, b.guard s = true := Iff.rfl
/-- Partial evaluation of a symbolic case statement at state `s`. -/
def evalCaseOpt {α β : Type*} : CaseStmt α β → α → Option β
  | [] => fun _ ↦ none
  | b :: bs => fun s ↦ if b.guard s then some (b.val s) else evalCaseOpt bs s
theorem evalCaseOpt_def {α β : Type*} (f : CaseStmt α β) (s : α) :
    evalCaseOpt f s = match f with
      | [] => none | b :: bs => if b.guard s then some (b.val s) else evalCaseOpt bs s := by
  cases f <;> rfl
@[simp] theorem evalCaseOpt_nil {α β : Type*} (s : α) :
    evalCaseOpt ([] : CaseStmt α β) s = none := rfl
@[simp] theorem evalCaseOpt_cons {α β : Type*} (b : CaseBranch α β) (bs : CaseStmt α β)
    (s : α) : evalCaseOpt (b :: bs) s = if b.guard s then some (b.val s) else evalCaseOpt bs s :=
  rfl
theorem evalCaseOpt_append {α β : Type*} (f g : CaseStmt α β) (s : α) :
    evalCaseOpt (f ++ g) s = (evalCaseOpt f s).or (evalCaseOpt g s) := by
  induction f with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, evalCaseOpt_cons]; cases b.guard s <;> [exact ih; rfl]
theorem evalCaseOpt_eq_none_iff {α β : Type*} (f : CaseStmt α β) (s : α) :
    evalCaseOpt f s = none ↔ ∀ b ∈ f, b.guard s = false := by
  induction f with
  | nil => simp
  | cons b bs ih =>
    simp only [evalCaseOpt_cons, List.mem_cons, forall_eq_or_imp]; cases b.guard s <;> simp [ih]
theorem isSome_evalCaseOpt_iff {α β : Type*} (f : CaseStmt α β) (s : α) :
    (evalCaseOpt f s).isSome = true ↔ ∃ b ∈ f, b.guard s = true := by
  induction f with
  | nil => simp
  | cons b bs ih =>
    simp only [evalCaseOpt_cons, List.mem_cons, exists_eq_or_imp]; cases b.guard s <;> simp [ih]
theorem evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive {α β : Type*} {f : CaseStmt α β}
    {b : CaseBranch α β} {s : α} (hf : IsMutuallyExclusive f) (hb : b ∈ f)
    (hg : b.guard s = true) : evalCaseOpt f s = some (b.val s) := by
  induction f with
  | nil => cases hb
  | cons b₀ bs ih =>
    rw [isMutuallyExclusive_cons] at hf
    rcases List.mem_cons.mp hb with rfl | hbs
    · simp [hg]
    · have hb₀ : b₀.guard s = false := Bool.eq_false_iff.mpr fun h0 ↦ hf.1 b hbs s ⟨h0, hg⟩
      simp only [evalCaseOpt_cons, hb₀, Bool.false_eq_true, ↓reduceIte]; exact ih hf.2 hbs
theorem evalCaseOpt_perm_of_isMutuallyExclusive {α β : Type*} {f g : CaseStmt α β}
    (hf : IsMutuallyExclusive f) (hp : List.Perm f g) (s : α) :
    evalCaseOpt f s = evalCaseOpt g s := by
  by_cases hex : ∃ b ∈ f, b.guard s = true
  · rcases hex with ⟨b, hb, hg⟩
    rw [evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive hf hb hg,
      evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive (hf.perm hp) (hp.subset hb) hg]
  · push Not at hex
    have hf_n : ∀ b ∈ f, b.guard s = false := fun b hb ↦ Bool.eq_false_iff.mpr (hex b hb)
    have hg_n : ∀ b ∈ g, b.guard s = false := fun b hb ↦ hf_n b (hp.symm.subset hb)
    rw [(evalCaseOpt_eq_none_iff f s).mpr hf_n, (evalCaseOpt_eq_none_iff g s).mpr hg_n]

/-- Total evaluation of a symbolic case statement with fallback default value `d`. -/
def evalCaseTotal {α β : Type*} (f : CaseStmt α β) (d : β) (s : α) : β := (evalCaseOpt f s).getD d
theorem evalCaseTotal_def {α β : Type*} (f : CaseStmt α β) (d : β) (s : α) :
    evalCaseTotal f d s = (evalCaseOpt f s).getD d := rfl
@[simp] theorem evalCaseTotal_nil {α β : Type*} (d : β) (s : α) :
    evalCaseTotal ([] : CaseStmt α β) d s = d := rfl
@[simp] theorem evalCaseTotal_cons {α β : Type*} (b : CaseBranch α β) (bs : CaseStmt α β)
    (d : β) (s : α) :
    evalCaseTotal (b :: bs) d s = if b.guard s then b.val s else evalCaseTotal bs d s := by
  simp only [evalCaseTotal, evalCaseOpt_cons]; cases b.guard s <;> rfl

/-- Extended-real evaluation of a real-valued case statement, sending unmatched states to `⊥`. -/
def evalCaseReal {α : Type*} (f : CaseStmt α ℝ) (s : α) : EReal :=
  match evalCaseOpt f s with | some r => (r : EReal) | none => ⊥
theorem evalCaseReal_def {α : Type*} (f : CaseStmt α ℝ) (s : α) :
    evalCaseReal f s = match evalCaseOpt f s with | some r => (r : EReal) | none => ⊥ := rfl
@[simp] theorem evalCaseReal_nil {α : Type*} (s : α) : evalCaseReal ([] : CaseStmt α ℝ) s = ⊥ :=
  rfl
@[simp] theorem evalCaseReal_cons {α : Type*} (b : CaseBranch α ℝ) (bs : CaseStmt α ℝ) (s : α) :
    evalCaseReal (b :: bs) s = if b.guard s then (b.val s : EReal) else evalCaseReal bs s := by
  simp only [evalCaseReal, evalCaseOpt_cons]; cases b.guard s <;> rfl

/-- Extended-real evaluation of an `EReal`-valued case statement, defaulting to `⊥`. -/
def evalCaseEReal {α : Type*} (f : CaseStmt α EReal) (s : α) : EReal := (evalCaseOpt f s).getD ⊥
theorem evalCaseEReal_def {α : Type*} (f : CaseStmt α EReal) (s : α) :
    evalCaseEReal f s = (evalCaseOpt f s).getD ⊥ := rfl
@[simp] theorem evalCaseEReal_nil {α : Type*} (s : α) :
    evalCaseEReal ([] : CaseStmt α EReal) s = ⊥ := rfl
@[simp] theorem evalCaseEReal_cons {α : Type*} (b : CaseBranch α EReal) (bs : CaseStmt α EReal)
    (s : α) :
    evalCaseEReal (b :: bs) s = if b.guard s then b.val s else evalCaseEReal bs s := by
  simp only [evalCaseEReal, evalCaseOpt_cons]; cases b.guard s <;> rfl
theorem evalCaseEReal_eq_of_mem_of_isMutuallyExclusive {α : Type*} {f : CaseStmt α EReal}
    {b : CaseBranch α EReal} {s : α} (hf : IsMutuallyExclusive f) (hb : b ∈ f)
    (hg : b.guard s = true) : evalCaseEReal f s = b.val s := by
  rw [evalCaseEReal, evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive hf hb hg]; rfl
theorem evalCaseEReal_perm_of_isMutuallyExclusive {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) (hp : List.Perm f g) (s : α) :
    evalCaseEReal f s = evalCaseEReal g s := by
  rw [evalCaseEReal, evalCaseEReal, evalCaseOpt_perm_of_isMutuallyExclusive hf hp s]

/-- Lifts a real-valued case statement into an `EReal`-valued case statement. -/
def liftRealCase {α : Type*} (f : CaseStmt α ℝ) : CaseStmt α EReal :=
  f.map fun b ↦ ⟨b.guard, fun s ↦ (b.val s : EReal)⟩
theorem liftRealCase_def {α : Type*} (f : CaseStmt α ℝ) :
    liftRealCase f = f.map fun b ↦ ⟨b.guard, fun s ↦ (b.val s : EReal)⟩ := rfl
@[simp] theorem evalCaseOpt_liftRealCase {α : Type*} (f : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (liftRealCase f) s = (evalCaseOpt f s).map Real.toEReal := by
  induction f with
  | nil => rfl
  | cons b bs ih =>
    rw [liftRealCase_def] at ih ⊢; simp only [List.map_cons, evalCaseOpt_cons]
    cases b.guard s <;> [exact ih; rfl]
@[simp] theorem evalCaseEReal_liftRealCase {α : Type*} (f : CaseStmt α ℝ) (s : α) :
    evalCaseEReal (liftRealCase f) s = evalCaseReal f s := by
  rw [evalCaseEReal, evalCaseOpt_liftRealCase, evalCaseReal]; cases evalCaseOpt f s <;> rfl
theorem isMutuallyExclusive_liftRealCase {α : Type*} {f : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (liftRealCase f) := by
  rw [IsMutuallyExclusive, liftRealCase, List.pairwise_map]; exact hf
theorem isExhaustive_liftRealCase {α : Type*} {f : CaseStmt α ℝ}
    (hf : IsExhaustive f) : IsExhaustive (liftRealCase f) := fun s ↦
  let ⟨b, hb, hg⟩ := hf s; ⟨⟨b.guard, fun s' ↦ (b.val s' : EReal)⟩, List.mem_map_of_mem hb, hg⟩

/-! ### Unary case operations and negation analysis -/

/-- Applies a unary operation `op` to every branch value while preserving all branch guards. -/
def caseMap {α β γ : Type*} (op : β → γ) (f : CaseStmt α β) : CaseStmt α γ :=
  f.map fun b ↦ ⟨b.guard, fun s ↦ op (b.val s)⟩
theorem caseMap_def {α β γ : Type*} (op : β → γ) (f : CaseStmt α β) :
    caseMap op f = f.map fun b ↦ ⟨b.guard, fun s ↦ op (b.val s)⟩ := rfl
@[simp] theorem caseMap_nil {α β γ : Type*} (op : β → γ) :
    caseMap op ([] : CaseStmt α β) = [] := rfl
@[simp] theorem caseMap_cons {α β γ : Type*} (op : β → γ) (b : CaseBranch α β)
    (bs : CaseStmt α β) :
    caseMap op (b :: bs) = ⟨b.guard, fun s ↦ op (b.val s)⟩ :: caseMap op bs := rfl
@[simp] theorem evalCaseOpt_caseMap {α β γ : Type*} (op : β → γ) (f : CaseStmt α β) (s : α) :
    evalCaseOpt (caseMap op f) s = (evalCaseOpt f s).map op := by
  induction f with
  | nil => rfl
  | cons b bs ih => simp only [caseMap_cons, evalCaseOpt_cons]; cases b.guard s <;> [exact ih; rfl]
theorem isMutuallyExclusive_caseMap {α β γ : Type*} (op : β → γ) {f : CaseStmt α β}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseMap op f) := by
  rw [IsMutuallyExclusive, caseMap, List.pairwise_map]; exact hf
theorem isExhaustive_caseMap {α β γ : Type*} (op : β → γ) {f : CaseStmt α β}
    (hf : IsExhaustive f) : IsExhaustive (caseMap op f) := fun s ↦
  let ⟨b, hb, hg⟩ := hf s; ⟨⟨b.guard, fun s' ↦ op (b.val s')⟩, List.mem_map_of_mem hb, hg⟩

/-- Scalar multiplication `c · f` of a real-valued symbolic case statement. -/
def caseScale {α : Type*} (c : ℝ) (f : CaseStmt α ℝ) : CaseStmt α ℝ := caseMap (c * ·) f
theorem caseScale_def {α : Type*} (c : ℝ) (f : CaseStmt α ℝ) :
    caseScale c f = caseMap (c * ·) f := rfl
@[simp] theorem evalCaseOpt_caseScale {α : Type*} (c : ℝ) (f : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (caseScale c f) s = (evalCaseOpt f s).map (c * ·) :=
  evalCaseOpt_caseMap (c * ·) f s
theorem isMutuallyExclusive_caseScale {α : Type*} (c : ℝ) {f : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseScale c f) :=
  isMutuallyExclusive_caseMap (c * ·) hf
theorem isExhaustive_caseScale {α : Type*} (c : ℝ) {f : CaseStmt α ℝ}
    (hf : IsExhaustive f) : IsExhaustive (caseScale c f) := isExhaustive_caseMap (c * ·) hf

/-- Scalar multiplication `c · f` of an `EReal`-valued symbolic case statement. -/
def caseScaleEReal {α : Type*} (c : ℝ) (f : CaseStmt α EReal) : CaseStmt α EReal :=
  caseMap (fun v ↦ (c : EReal) * v) f
theorem caseScaleEReal_def {α : Type*} (c : ℝ) (f : CaseStmt α EReal) :
    caseScaleEReal c f = caseMap (fun v ↦ (c : EReal) * v) f := rfl
@[simp] theorem evalCaseOpt_caseScaleEReal {α : Type*} (c : ℝ) (f : CaseStmt α EReal) (s : α) :
    evalCaseOpt (caseScaleEReal c f) s = (evalCaseOpt f s).map (fun v ↦ (c : EReal) * v) :=
  evalCaseOpt_caseMap (fun v ↦ (c : EReal) * v) f s
theorem evalCaseEReal_caseScaleEReal_of_isExhaustive {α : Type*} (c : ℝ) {f : CaseStmt α EReal}
    (hf : IsExhaustive f) (s : α) :
    evalCaseEReal (caseScaleEReal c f) s = (c : EReal) * evalCaseEReal f s := by
  have hsome := (isSome_evalCaseOpt_iff f s).mpr (hf s)
  rw [evalCaseEReal, evalCaseEReal, evalCaseOpt_caseScaleEReal]
  cases ho : evalCaseOpt f s with | none => simp [ho] at hsome | some _ => rfl
theorem evalCaseEReal_caseScaleEReal_of_pos {α : Type*} {c : ℝ} (hc : 0 < c)
    (f : CaseStmt α EReal) (s : α) :
    evalCaseEReal (caseScaleEReal c f) s = (c : EReal) * evalCaseEReal f s := by
  rw [evalCaseEReal, evalCaseEReal, evalCaseOpt_caseScaleEReal]
  cases evalCaseOpt f s <;> [exact (EReal.coe_mul_bot_of_pos hc).symm; rfl]
theorem isMutuallyExclusive_caseScaleEReal {α : Type*} (c : ℝ) {f : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseScaleEReal c f) :=
  isMutuallyExclusive_caseMap (fun v ↦ (c : EReal) * v) hf
theorem isExhaustive_caseScaleEReal {α : Type*} (c : ℝ) {f : CaseStmt α EReal}
    (hf : IsExhaustive f) : IsExhaustive (caseScaleEReal c f) :=
  isExhaustive_caseMap (fun v ↦ (c : EReal) * v) hf

/-- Symbolic negation `-f` of a real-valued case statement, negating each branch value. -/
def caseNeg {α : Type*} (f : CaseStmt α ℝ) : CaseStmt α ℝ := caseMap (- ·) f
theorem caseNeg_def {α : Type*} (f : CaseStmt α ℝ) : caseNeg f = caseMap (- ·) f := rfl
@[simp] theorem evalCaseOpt_caseNeg {α : Type*} (f : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (caseNeg f) s = (evalCaseOpt f s).map (- ·) := evalCaseOpt_caseMap (- ·) f s
theorem caseNeg_eq_caseScale_neg_one {α : Type*} (f : CaseStmt α ℝ) :
    caseNeg f = caseScale (-1) f := by
  simp only [caseNeg, caseScale, caseMap]; congr 1; funext b; ext s <;> simp
theorem isMutuallyExclusive_caseNeg {α : Type*} {f : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseNeg f) :=
  isMutuallyExclusive_caseMap (- ·) hf
theorem isExhaustive_caseNeg {α : Type*} {f : CaseStmt α ℝ}
    (hf : IsExhaustive f) : IsExhaustive (caseNeg f) := isExhaustive_caseMap (- ·) hf

/-- Literal guard-negating operation `{ ¬φᵢ : fᵢ }ᵢ`, formalized to analyze its divergence from
value negation on total and multi-branch partitions. -/
def paperLiteralNeg {α β : Type*} (f : CaseStmt α β) : CaseStmt α β :=
  f.map fun b ↦ ⟨fun s ↦ !b.guard s, b.val⟩
theorem paperLiteralNeg_def {α β : Type*} (f : CaseStmt α β) :
    paperLiteralNeg f = f.map fun b ↦ ⟨fun s ↦ !b.guard s, b.val⟩ := rfl

/-- On the total constant case statement `f = [true : 1]`, `caseNeg f` evaluates at `0` to
`some (-1)` whereas `paperLiteralNeg f` evaluates to `none`. -/
theorem paperLiteralNeg_const_counterexample :
    let f : CaseStmt ℝ ℝ := [⟨fun _ ↦ true, fun _ ↦ 1⟩]
    IsMutuallyExclusive f ∧ IsExhaustive f ∧
      evalCaseOpt f 0 = some 1 ∧
      evalCaseOpt (caseNeg f) 0 = some (-1) ∧
      evalCaseOpt (paperLiteralNeg f) 0 = none :=
  ⟨by simp, fun _ ↦ ⟨_, List.mem_singleton.mpr rfl, rfl⟩, rfl, by simp, rfl⟩

/-- On the mutually exclusive, exhaustive, continuous three-branch sign partition of `ℝ`,
`paperLiteralNeg` fails to preserve mutual exclusivity because `!(x < 0)` and `!(x > 0)` both hold
at `x = 0`. -/
theorem not_isMutuallyExclusive_paperLiteralNeg_tripartition :
    let f : CaseStmt ℝ ℝ :=
      [⟨fun x ↦ decide (x < 0), fun x ↦ x⟩,
       ⟨fun x ↦ decide (x = 0), fun _ ↦ 0⟩,
       ⟨fun x ↦ decide (x > 0), fun x ↦ x⟩]
    IsMutuallyExclusive f ∧ IsExhaustive f ∧ ¬IsMutuallyExclusive (paperLiteralNeg f) := by
  intro f; refine ⟨?_, ?_, ?_⟩
  · rw [isMutuallyExclusive_cons, isMutuallyExclusive_cons]
    refine ⟨?_, ?_, isMutuallyExclusive_singleton _⟩
    · intro b' hb' s ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1
      rcases List.mem_cons.mp hb' with rfl | hb''
      · simp only [decide_eq_true_eq] at h2; linarith
      · rw [List.mem_singleton.mp hb''] at h2; simp only [decide_eq_true_eq] at h2; linarith
    · intro b' hb' s ⟨h1, h2⟩
      rw [List.mem_singleton.mp hb'] at h2; simp only [decide_eq_true_eq] at h1 h2; linarith
  · intro s
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · exact ⟨⟨fun x ↦ decide (x < 0), fun x ↦ x⟩, by simp [f], decide_eq_true hlt⟩
    · exact ⟨⟨fun x ↦ decide (x = 0), fun _ ↦ 0⟩, by simp [f], decide_eq_true rfl⟩
    · exact ⟨⟨fun x ↦ decide (x > 0), fun x ↦ x⟩, by simp [f], decide_eq_true hgt⟩
  · simp only [f, paperLiteralNeg, List.map_cons, List.map_nil, isMutuallyExclusive_cons,
      List.mem_cons, forall_eq_or_imp]
    exact fun h ↦ h.1.2.1 0 ⟨by simp, by simp⟩

/-! ### Binary cross-partition operations and unsatisfiable-branch pruning -/

/-- Binary cross-partition operation combining branches under conjoined guards. -/
def caseBinOp {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    (f : CaseStmt α β₁) (g : CaseStmt α β₂) : CaseStmt α γ :=
  f.flatMap fun b₁ ↦ g.map fun b₂ ↦
    ⟨fun s ↦ b₁.guard s && b₂.guard s, fun s ↦ op (b₁.val s) (b₂.val s)⟩
theorem caseBinOp_def {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    (f : CaseStmt α β₁) (g : CaseStmt α β₂) :
    caseBinOp op f g =
      f.flatMap fun b₁ ↦ g.map fun b₂ ↦
        ⟨fun s ↦ b₁.guard s && b₂.guard s, fun s ↦ op (b₁.val s) (b₂.val s)⟩ := rfl
private theorem evalCaseOpt_map_and_guard {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    (b₁ : CaseBranch α β₁) (g : CaseStmt α β₂) (s : α) :
    evalCaseOpt (g.map fun b₂ ↦
      (⟨fun s' ↦ b₁.guard s' && b₂.guard s',
        fun s' ↦ op (b₁.val s') (b₂.val s')⟩ : CaseBranch α γ)) s =
      if b₁.guard s then (evalCaseOpt g s).map (op (b₁.val s)) else none := by
  induction g with
  | nil => cases b₁.guard s <;> rfl
  | cons b₂ gs ih =>
    simp only [List.map_cons, evalCaseOpt_cons]
    cases hb₁ : b₁.guard s
    · simpa [hb₁] using ih
    · cases hb₂ : b₂.guard s <;> [simpa [hb₁, hb₂] using ih; rfl]
@[simp] theorem evalCaseOpt_caseBinOp {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    (f : CaseStmt α β₁) (g : CaseStmt α β₂) (s : α) :
    evalCaseOpt (caseBinOp op f g) s =
      match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (op v₁ v₂) | _, _ => none := by
  induction f with
  | nil => rfl
  | cons b₁ fs ih =>
    rw [caseBinOp_def] at ih ⊢
    simp only [List.flatMap_cons, evalCaseOpt_append, evalCaseOpt_map_and_guard, evalCaseOpt_cons]
    cases hb₁ : b₁.guard s
    · simpa using ih
    · simp only [↓reduceIte]
      cases hg : evalCaseOpt g s with
      | none => rw [Option.map_none, Option.none_or, ih, hg]; cases evalCaseOpt fs s <;> rfl
      | some _ => rfl
theorem isMutuallyExclusive_caseBinOp {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    {f : CaseStmt α β₁} {g : CaseStmt α β₂}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseBinOp op f g) := by
  induction f with
  | nil => simp [caseBinOp]
  | cons b₁ fs ih =>
    rw [isMutuallyExclusive_cons] at hf
    simp only [caseBinOp, List.flatMap_cons, isMutuallyExclusive_append]
    refine ⟨?_, ih hf.2, ?_⟩
    · rw [IsMutuallyExclusive, List.pairwise_map]
      exact hg.imp fun hc s ⟨h₁, h₂⟩ ↦
        hc s ⟨(Bool.and_eq_true _ _).mp h₁ |>.2, (Bool.and_eq_true _ _).mp h₂ |>.2⟩
    · intro x hx y hy s ⟨hx_t, hy_t⟩
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨b₁', hb₁'fs, hy'⟩
      rcases List.mem_map.mp hy' with ⟨_, _, rfl⟩
      exact hf.1 b₁' hb₁'fs s
        ⟨(Bool.and_eq_true _ _).mp hx_t |>.1, (Bool.and_eq_true _ _).mp hy_t |>.1⟩
theorem isExhaustive_caseBinOp {α β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    {f : CaseStmt α β₁} {g : CaseStmt α β₂}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseBinOp op f g) := fun s ↦ by
  rcases hf s with ⟨b₁, hb₁, hg₁⟩; rcases hg s with ⟨b₂, hb₂, hg₂⟩
  exact ⟨⟨fun s' ↦ b₁.guard s' && b₂.guard s', fun s' ↦ op (b₁.val s') (b₂.val s')⟩,
    List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_map_of_mem hb₂⟩, by simp [hg₁, hg₂]⟩

/-- Symbolic cross-sum `f ⊕ g` of real-valued case statements. -/
def caseAdd {α : Type*} (f g : CaseStmt α ℝ) : CaseStmt α ℝ := caseBinOp (· + ·) f g
theorem caseAdd_def {α : Type*} (f g : CaseStmt α ℝ) : caseAdd f g = caseBinOp (· + ·) f g := rfl
@[simp] theorem evalCaseOpt_caseAdd {α : Type*} (f g : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (caseAdd f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (v₁ + v₂) | _, _ => none := by
  rw [caseAdd_def, evalCaseOpt_caseBinOp]; cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem isMutuallyExclusive_caseAdd {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseAdd f g) := isMutuallyExclusive_caseBinOp (· + ·) hf hg
theorem isExhaustive_caseAdd {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseAdd f g) := isExhaustive_caseBinOp (· + ·) hf hg

/-- Symbolic cross-difference `f ⊖ g` of real-valued case statements. -/
def caseSub {α : Type*} (f g : CaseStmt α ℝ) : CaseStmt α ℝ := caseBinOp (· - ·) f g
theorem caseSub_def {α : Type*} (f g : CaseStmt α ℝ) : caseSub f g = caseBinOp (· - ·) f g := rfl
@[simp] theorem evalCaseOpt_caseSub {α : Type*} (f g : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (caseSub f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (v₁ - v₂) | _, _ => none := by
  rw [caseSub_def, evalCaseOpt_caseBinOp]; cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem isMutuallyExclusive_caseSub {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseSub f g) := isMutuallyExclusive_caseBinOp (· - ·) hf hg
theorem isExhaustive_caseSub {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseSub f g) := isExhaustive_caseBinOp (· - ·) hf hg

/-- Symbolic cross-product `f ⊗ g` of real-valued case statements. -/
def caseMul {α : Type*} (f g : CaseStmt α ℝ) : CaseStmt α ℝ := caseBinOp (· * ·) f g
theorem caseMul_def {α : Type*} (f g : CaseStmt α ℝ) : caseMul f g = caseBinOp (· * ·) f g := rfl
@[simp] theorem evalCaseOpt_caseMul {α : Type*} (f g : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (caseMul f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (v₁ * v₂) | _, _ => none := by
  rw [caseMul_def, evalCaseOpt_caseBinOp]; cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem isMutuallyExclusive_caseMul {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseMul f g) := isMutuallyExclusive_caseBinOp (· * ·) hf hg
theorem isExhaustive_caseMul {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseMul f g) := isExhaustive_caseBinOp (· * ·) hf hg

/-- Symbolic cross-sum `f ⊕ g` of `EReal`-valued case statements. -/
def caseAddEReal {α : Type*} (f g : CaseStmt α EReal) : CaseStmt α EReal := caseBinOp (· + ·) f g
theorem caseAddEReal_def {α : Type*} (f g : CaseStmt α EReal) :
    caseAddEReal f g = caseBinOp (· + ·) f g := rfl
@[simp] theorem evalCaseOpt_caseAddEReal {α : Type*} (f g : CaseStmt α EReal) (s : α) :
    evalCaseOpt (caseAddEReal f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (v₁ + v₂) | _, _ => none := by
  rw [caseAddEReal_def, evalCaseOpt_caseBinOp]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
@[simp] theorem evalCaseEReal_caseAddEReal {α : Type*} (f g : CaseStmt α EReal) (s : α) :
    evalCaseEReal (caseAddEReal f g) s = evalCaseEReal f s + evalCaseEReal g s := by
  simp only [evalCaseEReal, evalCaseOpt_caseAddEReal]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> simp
theorem isMutuallyExclusive_caseAddEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseAddEReal f g) := isMutuallyExclusive_caseBinOp (· + ·) hf hg
theorem isExhaustive_caseAddEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseAddEReal f g) := isExhaustive_caseBinOp (· + ·) hf hg

/-- Symbolic cross-product `f ⊗ g` of `EReal`-valued case statements. -/
def caseMulEReal {α : Type*} (f g : CaseStmt α EReal) : CaseStmt α EReal := caseBinOp (· * ·) f g
theorem caseMulEReal_def {α : Type*} (f g : CaseStmt α EReal) :
    caseMulEReal f g = caseBinOp (· * ·) f g := rfl
@[simp] theorem evalCaseOpt_caseMulEReal {α : Type*} (f g : CaseStmt α EReal) (s : α) :
    evalCaseOpt (caseMulEReal f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (v₁ * v₂) | _, _ => none := by
  rw [caseMulEReal_def, evalCaseOpt_caseBinOp]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem evalCaseEReal_caseMulEReal_of_isExhaustive {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsExhaustive f) (hg : IsExhaustive g) (s : α) :
    evalCaseEReal (caseMulEReal f g) s = evalCaseEReal f s * evalCaseEReal g s := by
  have hfs := (isSome_evalCaseOpt_iff f s).mpr (hf s)
  have hgs := (isSome_evalCaseOpt_iff g s).mpr (hg s)
  simp only [evalCaseEReal, evalCaseOpt_caseMulEReal]
  cases hfo : evalCaseOpt f s with
  | none => simp [hfo] at hfs
  | some _ => cases hgo : evalCaseOpt g s with | none => simp [hgo] at hgs | some _ => rfl
theorem isMutuallyExclusive_caseMulEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseMulEReal f g) := isMutuallyExclusive_caseBinOp (· * ·) hf hg
theorem isExhaustive_caseMulEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseMulEReal f g) := isExhaustive_caseBinOp (· * ·) hf hg

/-- Filters branches of a case statement according to a Boolean retention predicate `keep`. -/
def pruneBranches {α β : Type*} (keep : CaseBranch α β → Bool) (f : CaseStmt α β) :
    CaseStmt α β := f.filter keep
theorem pruneBranches_def {α β : Type*} (keep : CaseBranch α β → Bool) (f : CaseStmt α β) :
    pruneBranches keep f = f.filter keep := rfl
theorem isMutuallyExclusive_pruneBranches {α β : Type*} (keep : CaseBranch α β → Bool)
    {f : CaseStmt α β} (hf : IsMutuallyExclusive f) :
    IsMutuallyExclusive (pruneBranches keep f) := List.Pairwise.filter keep hf
theorem evalCaseOpt_pruneBranches_eq {α β : Type*} (keep : CaseBranch α β → Bool)
    (f : CaseStmt α β) (hunsat : ∀ b ∈ f, keep b = false → ∀ s, b.guard s = false) (s : α) :
    evalCaseOpt (pruneBranches keep f) s = evalCaseOpt f s := by
  induction f with
  | nil => rfl
  | cons b bs ih =>
    have ih' := ih (fun b' hb' hk ↦ hunsat b' (List.mem_cons_of_mem b hb') hk)
    rw [pruneBranches_def] at ih' ⊢; simp only [List.filter_cons]
    cases hk : keep b
    · have hb_f : b.guard s = false := hunsat b List.mem_cons_self hk s
      simp only [Bool.false_eq_true, ↓reduceIte, evalCaseOpt_cons, hb_f]; exact ih'
    · simp only [↓reduceIte, evalCaseOpt_cons]; cases b.guard s <;> [exact ih'; rfl]
theorem evalCaseEReal_pruneBranches_eq {α : Type*} (keep : CaseBranch α EReal → Bool)
    (f : CaseStmt α EReal) (hunsat : ∀ b ∈ f, keep b = false → ∀ s, b.guard s = false) (s : α) :
    evalCaseEReal (pruneBranches keep f) s = evalCaseEReal f s := by
  rw [evalCaseEReal, evalCaseEReal, evalCaseOpt_pruneBranches_eq keep f hunsat s]
theorem isExhaustive_pruneBranches {α β : Type*} (keep : CaseBranch α β → Bool)
    {f : CaseStmt α β} (hunsat : ∀ b ∈ f, keep b = false → ∀ s, b.guard s = false)
    (hf : IsExhaustive f) : IsExhaustive (pruneBranches keep f) := fun s ↦ by
  rcases hf s with ⟨b, hb, hg⟩
  have hk : keep b = true := by
    cases hkb : keep b
    · rw [hunsat b hb hkb s] at hg; cases hg
    · rfl
  exact ⟨b, List.mem_filter.mpr ⟨hb, hk⟩, hg⟩

/-! ### Symbolic pairwise and listwise maximization and minimization -/

private def caseSplit {α β : Type*} (dp dq : β → β → Bool) (f g : CaseStmt α β) :
    CaseStmt α β :=
  f.flatMap fun b₁ ↦ g.flatMap fun b₂ ↦
    [⟨fun s ↦ b₁.guard s && b₂.guard s && dp (b₁.val s) (b₂.val s), b₁.val⟩,
     ⟨fun s ↦ b₁.guard s && b₂.guard s && dq (b₁.val s) (b₂.val s), b₂.val⟩]
private theorem evalCaseOpt_splitPair {α β : Type*} (dp dq : β → β → Bool)
    (comb : β → β → β) (hdisj : ∀ x y, ¬(dp x y = true ∧ dq x y = true))
    (htot : ∀ x y, dp x y = true ∨ dq x y = true)
    (hp : ∀ x y, dp x y = true → comb x y = x) (hq : ∀ x y, dq x y = true → comb x y = y)
    (b₁ b₂ : CaseBranch α β) (rest : CaseStmt α β) (s : α) :
    evalCaseOpt
      (⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dp (b₁.val s') (b₂.val s'), b₁.val⟩ ::
       ⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dq (b₁.val s') (b₂.val s'), b₂.val⟩ ::
       rest) s =
      if b₁.guard s && b₂.guard s then some (comb (b₁.val s) (b₂.val s))
      else evalCaseOpt rest s := by
  simp only [evalCaseOpt_cons]
  by_cases h12 : (b₁.guard s && b₂.guard s) = true
  · rcases htot (b₁.val s) (b₂.val s) with hdp | hdq
    · simp only [h12, hdp, Bool.true_and, ↓reduceIte, hp _ _ hdp]
    · have hdp_f : dp (b₁.val s) (b₂.val s) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hdisj _ _ ⟨h, hdq⟩
      simp only [h12, hdp_f, hdq, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hq _ _ hdq]
  · simp only [Bool.eq_false_iff.mpr h12, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
private theorem evalCaseOpt_caseSplit_inner {α β : Type*} (dp dq : β → β → Bool)
    (comb : β → β → β) (hdisj : ∀ x y, ¬(dp x y = true ∧ dq x y = true))
    (htot : ∀ x y, dp x y = true ∨ dq x y = true)
    (hp : ∀ x y, dp x y = true → comb x y = x) (hq : ∀ x y, dq x y = true → comb x y = y)
    (b₁ : CaseBranch α β) (g : CaseStmt α β) (s : α) :
    evalCaseOpt (g.flatMap fun b₂ ↦
      ([⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dp (b₁.val s') (b₂.val s'), b₁.val⟩,
        ⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dq (b₁.val s') (b₂.val s'), b₂.val⟩] :
        CaseStmt α β)) s =
      evalCaseOpt (g.map fun b₂ ↦ (⟨fun s' ↦ b₁.guard s' && b₂.guard s',
        fun s' ↦ comb (b₁.val s') (b₂.val s')⟩ : CaseBranch α β)) s := by
  induction g with
  | nil => rfl
  | cons b₂ gs ihg =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    rw [evalCaseOpt_splitPair dp dq comb hdisj htot hp hq, evalCaseOpt_cons, ihg]
private theorem evalCaseOpt_caseSplit {α β : Type*} (dp dq : β → β → Bool)
    (comb : β → β → β) (hdisj : ∀ x y, ¬(dp x y = true ∧ dq x y = true))
    (htot : ∀ x y, dp x y = true ∨ dq x y = true)
    (hp : ∀ x y, dp x y = true → comb x y = x) (hq : ∀ x y, dq x y = true → comb x y = y)
    (f g : CaseStmt α β) (s : α) :
    evalCaseOpt (caseSplit dp dq f g) s = evalCaseOpt (caseBinOp comb f g) s := by
  induction f with
  | nil => rfl
  | cons b₁ fs ihf =>
    simp only [caseSplit, caseBinOp, List.flatMap_cons, evalCaseOpt_append] at ihf ⊢
    rw [evalCaseOpt_caseSplit_inner dp dq comb hdisj htot hp hq, ihf]
private theorem isMutuallyExclusive_caseSplit_inner {α β : Type*} (dp dq : β → β → Bool)
    (hdisj : ∀ x y, ¬(dp x y = true ∧ dq x y = true))
    (b₁ : CaseBranch α β) {g : CaseStmt α β} (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (g.flatMap fun b₂ ↦
      ([⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dp (b₁.val s') (b₂.val s'), b₁.val⟩,
        ⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dq (b₁.val s') (b₂.val s'), b₂.val⟩] :
        CaseStmt α β)) := by
  induction g with
  | nil => simp
  | cons b₂ gs ihg =>
    rw [isMutuallyExclusive_cons] at hg
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, isMutuallyExclusive_cons]
    refine ⟨?_, ?_, ihg hg.2⟩
    · intro b' hb' s ⟨h₁, h₂⟩; simp only [Bool.and_eq_true] at h₁
      rcases List.mem_cons.mp hb' with rfl | hb'gs
      · exact hdisj _ _ ⟨h₁.2, ((Bool.and_eq_true _ _).mp h₂).2⟩
      · rcases List.mem_flatMap.mp hb'gs with ⟨b₂', hb₂'gs, hmem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact hg.1 b₂' hb₂'gs s
          ⟨h₁.1.2, ((Bool.and_eq_true _ _).mp (((Bool.and_eq_true _ _).mp h₂).1)).2⟩
    · intro b' hb' s ⟨h₁, h₂⟩; simp only [Bool.and_eq_true] at h₁
      rcases List.mem_flatMap.mp hb' with ⟨b₂', hb₂'gs, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact hg.1 b₂' hb₂'gs s
        ⟨h₁.1.2, ((Bool.and_eq_true _ _).mp (((Bool.and_eq_true _ _).mp h₂).1)).2⟩
private theorem isMutuallyExclusive_caseSplit {α β : Type*} (dp dq : β → β → Bool)
    (hdisj : ∀ x y, ¬(dp x y = true ∧ dq x y = true))
    {f g : CaseStmt α β} (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (caseSplit dp dq f g) := by
  induction f with
  | nil => simp [caseSplit]
  | cons b₁ fs ihf =>
    rw [isMutuallyExclusive_cons] at hf
    simp only [caseSplit, List.flatMap_cons, isMutuallyExclusive_append] at ihf ⊢
    refine ⟨isMutuallyExclusive_caseSplit_inner dp dq hdisj b₁ hg, ihf hf.2, ?_⟩
    intro x hx y hy s ⟨hx_t, hy_t⟩
    rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩
    rcases List.mem_flatMap.mp hy with ⟨b₁', hb₁'fs, hy'⟩
    rcases List.mem_flatMap.mp hy' with ⟨_, _, hy''⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy''
    have h1 : b₁.guard s = true := by
      rcases hx' with rfl | rfl <;> exact ((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp hx_t).1)).1
    have h2 : b₁'.guard s = true := by
      rcases hy'' with rfl | rfl <;> exact ((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp hy_t).1)).1
    exact hf.1 b₁' hb₁'fs s ⟨h1, h2⟩
private theorem isExhaustive_caseSplit {α β : Type*} (dp dq : β → β → Bool)
    (htot : ∀ x y, dp x y = true ∨ dq x y = true)
    {f g : CaseStmt α β} (hf : IsExhaustive f) (hg : IsExhaustive g) :
    IsExhaustive (caseSplit dp dq f g) := fun s ↦ by
  rcases hf s with ⟨b₁, hb₁, hg₁⟩; rcases hg s with ⟨b₂, hb₂, hg₂⟩
  rcases htot (b₁.val s) (b₂.val s) with hdp | hdq
  · exact ⟨⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dp (b₁.val s') (b₂.val s'), b₁.val⟩,
      List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_flatMap.mpr ⟨b₂, hb₂, by simp⟩⟩,
      by simp [hg₁, hg₂, hdp]⟩
  · exact ⟨⟨fun s' ↦ b₁.guard s' && b₂.guard s' && dq (b₁.val s') (b₂.val s'), b₂.val⟩,
      List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_flatMap.mpr ⟨b₂, hb₂, by simp⟩⟩,
      by simp [hg₁, hg₂, hdq]⟩

/-- Symbolic pairwise maximization `casemax(f, g)` on real-valued case statements. -/
def casemax {α : Type*} (f g : CaseStmt α ℝ) : CaseStmt α ℝ :=
  f.flatMap fun b₁ ↦ g.flatMap fun b₂ ↦
    [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s > b₂.val s), b₁.val⟩,
     ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≤ b₂.val s), b₂.val⟩]
theorem casemax_def {α : Type*} (f g : CaseStmt α ℝ) : casemax f g = f.flatMap fun b₁ ↦
    g.flatMap fun b₂ ↦
      [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s > b₂.val s), b₁.val⟩,
       ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≤ b₂.val s), b₂.val⟩] := rfl
@[simp] theorem evalCaseOpt_casemax {α : Type*} (f g : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (casemax f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (max v₁ v₂) | _, _ => none := by
  have h : casemax f g =
      caseSplit (fun x y : ℝ ↦ decide (x > y)) (fun x y : ℝ ↦ decide (x ≤ y)) f g := rfl
  rw [h, evalCaseOpt_caseSplit _ _ max
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1))
    (fun x y ↦ (lt_or_ge y x).imp decide_eq_true decide_eq_true)
    (fun _ _ h1 ↦ max_eq_left (le_of_lt (of_decide_eq_true h1)))
    (fun _ _ h2 ↦ max_eq_right (of_decide_eq_true h2)), evalCaseOpt_caseBinOp]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem isMutuallyExclusive_casemax {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (casemax f g) :=
  isMutuallyExclusive_caseSplit (fun x y : ℝ ↦ decide (x > y)) (fun x y : ℝ ↦ decide (x ≤ y))
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1)) hf hg
theorem isExhaustive_casemax {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsExhaustive f) (hg : IsExhaustive g) : IsExhaustive (casemax f g) :=
  isExhaustive_caseSplit (fun x y : ℝ ↦ decide (x > y)) (fun x y : ℝ ↦ decide (x ≤ y))
    (fun x y ↦ (lt_or_ge y x).imp decide_eq_true decide_eq_true) hf hg

/-- Symbolic pairwise minimization `casemin(f, g)` on real-valued case statements. -/
def casemin {α : Type*} (f g : CaseStmt α ℝ) : CaseStmt α ℝ :=
  f.flatMap fun b₁ ↦ g.flatMap fun b₂ ↦
    [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s < b₂.val s), b₁.val⟩,
     ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≥ b₂.val s), b₂.val⟩]
theorem casemin_def {α : Type*} (f g : CaseStmt α ℝ) : casemin f g = f.flatMap fun b₁ ↦
    g.flatMap fun b₂ ↦
      [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s < b₂.val s), b₁.val⟩,
       ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≥ b₂.val s), b₂.val⟩] := rfl
@[simp] theorem evalCaseOpt_casemin {α : Type*} (f g : CaseStmt α ℝ) (s : α) :
    evalCaseOpt (casemin f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (min v₁ v₂) | _, _ => none := by
  have h : casemin f g =
      caseSplit (fun x y : ℝ ↦ decide (x < y)) (fun x y : ℝ ↦ decide (x ≥ y)) f g := rfl
  rw [h, evalCaseOpt_caseSplit _ _ min
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1))
    (fun x y ↦ (lt_or_ge x y).imp decide_eq_true decide_eq_true)
    (fun _ _ h1 ↦ min_eq_left (le_of_lt (of_decide_eq_true h1)))
    (fun _ _ h2 ↦ min_eq_right (of_decide_eq_true h2)), evalCaseOpt_caseBinOp]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem isMutuallyExclusive_casemin {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (casemin f g) :=
  isMutuallyExclusive_caseSplit (fun x y : ℝ ↦ decide (x < y)) (fun x y : ℝ ↦ decide (x ≥ y))
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1)) hf hg
theorem isExhaustive_casemin {α : Type*} {f g : CaseStmt α ℝ}
    (hf : IsExhaustive f) (hg : IsExhaustive g) : IsExhaustive (casemin f g) :=
  isExhaustive_caseSplit (fun x y : ℝ ↦ decide (x < y)) (fun x y : ℝ ↦ decide (x ≥ y))
    (fun x y ↦ (lt_or_ge x y).imp decide_eq_true decide_eq_true) hf hg

/-- Completes a potentially partial `EReal` case statement with an explicit `⊥` fallback branch. -/
def completeWithBot {α : Type*} (f : CaseStmt α EReal) : CaseStmt α EReal :=
  f ++ [⟨fun s ↦ !(f.any fun b ↦ b.guard s), fun _ ↦ ⊥⟩]
theorem completeWithBot_def {α : Type*} (f : CaseStmt α EReal) :
    completeWithBot f = f ++ [⟨fun s ↦ !(f.any fun b ↦ b.guard s), fun _ ↦ ⊥⟩] := rfl
theorem isMutuallyExclusive_completeWithBot {α : Type*} {f : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (completeWithBot f) := by
  rw [completeWithBot, isMutuallyExclusive_append]
  refine ⟨hf, isMutuallyExclusive_singleton _, fun b₁ hb₁ b₂ hb₂ s ⟨hg₁, hg₂⟩ ↦ ?_⟩
  rw [List.mem_singleton] at hb₂; subst hb₂
  have hany : (f.any fun b ↦ b.guard s) = true := List.any_eq_true.mpr ⟨b₁, hb₁, hg₁⟩
  change !(f.any fun b ↦ b.guard s) = true at hg₂; rw [hany] at hg₂; cases hg₂
theorem isExhaustive_completeWithBot {α : Type*} (f : CaseStmt α EReal) :
    IsExhaustive (completeWithBot f) := fun s ↦ by
  cases hany : f.any (fun b ↦ b.guard s)
  · exact ⟨⟨fun s' ↦ !(f.any fun b ↦ b.guard s'), fun _ ↦ ⊥⟩,
      by simp [completeWithBot], by simp [hany]⟩
  · rcases List.any_eq_true.mp hany with ⟨b, hb, hg⟩; exact ⟨b, List.mem_append_left _ hb, hg⟩
@[simp] theorem evalCaseEReal_completeWithBot {α : Type*} (f : CaseStmt α EReal) (s : α) :
    evalCaseEReal (completeWithBot f) s = evalCaseEReal f s := by
  simp only [completeWithBot, evalCaseEReal, evalCaseOpt_append]
  cases ho : evalCaseOpt f s with
  | some _ => rfl
  | none =>
    have hall := (evalCaseOpt_eq_none_iff f s).mp ho
    have hany : (f.any fun b ↦ b.guard s) = false :=
      List.any_eq_false.mpr fun b hb ↦ by simp [hall b hb]
    simp [hany]

/-- Symbolic pairwise maximization on `EReal`-valued case statements. -/
def casemaxEReal {α : Type*} (f g : CaseStmt α EReal) : CaseStmt α EReal :=
  f.flatMap fun b₁ ↦ g.flatMap fun b₂ ↦
    [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s > b₂.val s), b₁.val⟩,
     ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≤ b₂.val s), b₂.val⟩]
theorem casemaxEReal_def {α : Type*} (f g : CaseStmt α EReal) :
    casemaxEReal f g = f.flatMap fun b₁ ↦ g.flatMap fun b₂ ↦
      [⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s > b₂.val s), b₁.val⟩,
       ⟨fun s ↦ b₁.guard s && b₂.guard s && decide (b₁.val s ≤ b₂.val s), b₂.val⟩] := rfl
@[simp] theorem evalCaseOpt_casemaxEReal {α : Type*} (f g : CaseStmt α EReal) (s : α) :
    evalCaseOpt (casemaxEReal f g) s = match evalCaseOpt f s, evalCaseOpt g s with
      | some v₁, some v₂ => some (max v₁ v₂) | _, _ => none := by
  have h : casemaxEReal f g =
      caseSplit (fun x y : EReal ↦ decide (x > y)) (fun x y : EReal ↦ decide (x ≤ y)) f g := rfl
  rw [h, evalCaseOpt_caseSplit _ _ max
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1))
    (fun x y ↦ (lt_or_ge y x).imp decide_eq_true decide_eq_true)
    (fun _ _ h1 ↦ max_eq_left (le_of_lt (of_decide_eq_true h1)))
    (fun _ _ h2 ↦ max_eq_right (of_decide_eq_true h2)), evalCaseOpt_caseBinOp]
  cases evalCaseOpt f s <;> cases evalCaseOpt g s <;> rfl
theorem evalCaseEReal_casemaxEReal_of_isExhaustive {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsExhaustive f) (hg : IsExhaustive g) (s : α) :
    evalCaseEReal (casemaxEReal f g) s = max (evalCaseEReal f s) (evalCaseEReal g s) := by
  have hfs := (isSome_evalCaseOpt_iff f s).mpr (hf s)
  have hgs := (isSome_evalCaseOpt_iff g s).mpr (hg s)
  simp only [evalCaseEReal, evalCaseOpt_casemaxEReal]
  cases hfo : evalCaseOpt f s with
  | none => simp [hfo] at hfs
  | some _ => cases hgo : evalCaseOpt g s with | none => simp [hgo] at hgs | some _ => rfl
theorem isMutuallyExclusive_casemaxEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (casemaxEReal f g) :=
  isMutuallyExclusive_caseSplit (fun x y : EReal ↦ decide (x > y))
    (fun x y : EReal ↦ decide (x ≤ y))
    (fun _ _ ⟨h1, h2⟩ ↦ not_lt_of_ge (of_decide_eq_true h2) (of_decide_eq_true h1)) hf hg
theorem isExhaustive_casemaxEReal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsExhaustive f) (hg : IsExhaustive g) : IsExhaustive (casemaxEReal f g) :=
  isExhaustive_caseSplit (fun x y : EReal ↦ decide (x > y)) (fun x y : EReal ↦ decide (x ≤ y))
    (fun x y ↦ (lt_or_ge y x).imp decide_eq_true decide_eq_true) hf hg

/-- Totalized symbolic pairwise maximization on potentially partial `EReal` case statements. -/
def casemaxERealTotal {α : Type*} (f g : CaseStmt α EReal) : CaseStmt α EReal :=
  casemaxEReal (completeWithBot f) (completeWithBot g)
theorem casemaxERealTotal_def {α : Type*} (f g : CaseStmt α EReal) :
    casemaxERealTotal f g = casemaxEReal (completeWithBot f) (completeWithBot g) := rfl
@[simp] theorem evalCaseEReal_casemaxERealTotal {α : Type*} (f g : CaseStmt α EReal) (s : α) :
    evalCaseEReal (casemaxERealTotal f g) s = max (evalCaseEReal f s) (evalCaseEReal g s) := by
  rw [casemaxERealTotal,
    evalCaseEReal_casemaxEReal_of_isExhaustive (isExhaustive_completeWithBot f)
      (isExhaustive_completeWithBot g),
    evalCaseEReal_completeWithBot, evalCaseEReal_completeWithBot]
theorem isMutuallyExclusive_casemaxERealTotal {α : Type*} {f g : CaseStmt α EReal}
    (hf : IsMutuallyExclusive f) (hg : IsMutuallyExclusive g) :
    IsMutuallyExclusive (casemaxERealTotal f g) :=
  isMutuallyExclusive_casemaxEReal (isMutuallyExclusive_completeWithBot hf)
    (isMutuallyExclusive_completeWithBot hg)
theorem isExhaustive_casemaxERealTotal {α : Type*} (f g : CaseStmt α EReal) :
    IsExhaustive (casemaxERealTotal f g) :=
  isExhaustive_casemaxEReal (isExhaustive_completeWithBot f) (isExhaustive_completeWithBot g)

/-- Folds `casemaxERealTotal` across a finite list of `EReal` case statements. -/
def casemaxERealList {α : Type*} : List (CaseStmt α EReal) → CaseStmt α EReal
  | [] => [] | c :: cs => casemaxERealTotal c (casemaxERealList cs)
theorem casemaxERealList_def {α : Type*} (cs : List (CaseStmt α EReal)) :
    casemaxERealList cs =
      match cs with | [] => [] | c :: rest => casemaxERealTotal c (casemaxERealList rest) := by
  cases cs <;> rfl
@[simp] theorem casemaxERealList_nil {α : Type*} :
    casemaxERealList ([] : List (CaseStmt α EReal)) = [] := rfl
@[simp] theorem casemaxERealList_cons {α : Type*} (c : CaseStmt α EReal)
    (cs : List (CaseStmt α EReal)) :
    casemaxERealList (c :: cs) = casemaxERealTotal c (casemaxERealList cs) := rfl
@[simp] theorem evalCaseEReal_casemaxERealList {α : Type*} (cs : List (CaseStmt α EReal))
    (s : α) :
    evalCaseEReal (casemaxERealList cs) s =
      cs.foldr (fun c acc ↦ max (evalCaseEReal c s) acc) ⊥ := by
  induction cs with | nil => rfl | cons c cs ih => simp [ih]
theorem isMutuallyExclusive_casemaxERealList {α : Type*} {cs : List (CaseStmt α EReal)}
    (hcs : ∀ c ∈ cs, IsMutuallyExclusive c) :
    IsMutuallyExclusive (casemaxERealList cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    exact isMutuallyExclusive_casemaxERealTotal (hcs c List.mem_cons_self)
      (ih fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc'))
theorem le_evalCaseEReal_casemaxERealList_of_mem {α : Type*} {cs : List (CaseStmt α EReal)}
    {c : CaseStmt α EReal} (hc : c ∈ cs) (s : α) :
    evalCaseEReal c s ≤ evalCaseEReal (casemaxERealList cs) s := by
  rw [evalCaseEReal_casemaxERealList]
  induction cs with
  | nil => cases hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)
theorem evalCaseEReal_casemaxERealList_le_iff {α : Type*} (cs : List (CaseStmt α EReal))
    (s : α) (u : EReal) :
    evalCaseEReal (casemaxERealList cs) s ≤ u ↔ ∀ c ∈ cs, evalCaseEReal c s ≤ u := by
  rw [evalCaseEReal_casemaxERealList]
  induction cs with | nil => simp | cons _ _ ih => simp [max_le_iff, ih]

/-! ### Restriction, symbolic substitution, nested flattening, and Dirac integration -/

/-- Restricts a case statement `f` to states satisfying `φ`, written `f|_φ`. -/
def caseRestrict {α β : Type*} (φ : α → Bool) (f : CaseStmt α β) : CaseStmt α β :=
  f.map fun b ↦ ⟨fun s ↦ b.guard s && φ s, b.val⟩
theorem caseRestrict_def {α β : Type*} (φ : α → Bool) (f : CaseStmt α β) :
    caseRestrict φ f = f.map fun b ↦ ⟨fun s ↦ b.guard s && φ s, b.val⟩ := rfl
@[simp] theorem evalCaseOpt_caseRestrict {α β : Type*} (φ : α → Bool) (f : CaseStmt α β)
    (s : α) : evalCaseOpt (caseRestrict φ f) s = if φ s then evalCaseOpt f s else none := by
  induction f with
  | nil => cases φ s <;> rfl
  | cons b bs ih =>
    rw [caseRestrict_def] at ih ⊢; simp only [List.map_cons, evalCaseOpt_cons]
    cases hφ : φ s
    · simpa [hφ] using ih
    · cases hb : b.guard s <;> [simpa [hφ, hb] using ih; rfl]
@[simp] theorem evalCaseEReal_caseRestrict {α : Type*} (φ : α → Bool) (f : CaseStmt α EReal)
    (s : α) : evalCaseEReal (caseRestrict φ f) s = if φ s then evalCaseEReal f s else ⊥ := by
  rw [evalCaseEReal, evalCaseOpt_caseRestrict]; cases φ s <;> rfl
theorem isMutuallyExclusive_caseRestrict {α β : Type*} (φ : α → Bool) {f : CaseStmt α β}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseRestrict φ f) := by
  rw [IsMutuallyExclusive, caseRestrict, List.pairwise_map]
  exact hf.imp fun h s ⟨h₁, h₂⟩ ↦
    h s ⟨(Bool.and_eq_true _ _).mp h₁ |>.1, (Bool.and_eq_true _ _).mp h₂ |>.1⟩

/-- Symbolic substitution `fσ` pulling back guards and values of `f` along `σ : α → α'`. -/
def caseSubst {α α' β : Type*} (σ : α → α') (f : CaseStmt α' β) : CaseStmt α β :=
  f.map fun b ↦ ⟨fun s ↦ b.guard (σ s), fun s ↦ b.val (σ s)⟩
theorem caseSubst_def {α α' β : Type*} (σ : α → α') (f : CaseStmt α' β) :
    caseSubst σ f = f.map fun b ↦ ⟨fun s ↦ b.guard (σ s), fun s ↦ b.val (σ s)⟩ := rfl
@[simp] theorem evalCaseOpt_caseSubst {α α' β : Type*} (σ : α → α') (f : CaseStmt α' β)
    (s : α) : evalCaseOpt (caseSubst σ f) s = evalCaseOpt f (σ s) := by
  induction f with
  | nil => rfl
  | cons b bs ih =>
    rw [caseSubst_def] at ih ⊢; simp only [List.map_cons, evalCaseOpt_cons]
    cases b.guard (σ s) <;> [exact ih; rfl]
@[simp] theorem evalCaseTotal_caseSubst {α α' β : Type*} (σ : α → α') (f : CaseStmt α' β)
    (d : β) (s : α) : evalCaseTotal (caseSubst σ f) d s = evalCaseTotal f d (σ s) := by
  rw [evalCaseTotal, evalCaseTotal, evalCaseOpt_caseSubst]
@[simp] theorem evalCaseEReal_caseSubst {α α' : Type*} (σ : α → α') (f : CaseStmt α' EReal)
    (s : α) : evalCaseEReal (caseSubst σ f) s = evalCaseEReal f (σ s) := by
  rw [evalCaseEReal, evalCaseEReal, evalCaseOpt_caseSubst]
theorem isMutuallyExclusive_caseSubst {α α' β : Type*} (σ : α → α') {f : CaseStmt α' β}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (caseSubst σ f) := by
  rw [IsMutuallyExclusive, caseSubst, List.pairwise_map]; exact hf.imp fun h s hboth ↦ h (σ s) hboth
theorem isExhaustive_caseSubst {α α' β : Type*} (σ : α → α') {f : CaseStmt α' β}
    (hf : IsExhaustive f) : IsExhaustive (caseSubst σ f) := fun s ↦
  let ⟨b, hb, hg⟩ := hf (σ s)
  ⟨⟨fun s' ↦ b.guard (σ s'), fun s' ↦ b.val (σ s')⟩, List.mem_map_of_mem hb, hg⟩

/-- A single outer branch `φᵢ : innerᵢ` of a nested symbolic case statement. -/
@[ext]
structure NestedCaseBranch (α β : Type*) where
  /-- Outer partition condition `φᵢ`. -/
  guard : α → Bool
  /-- Inner symbolic case statement evaluated when `guard` holds. -/
  inner : CaseStmt α β
@[simp] theorem NestedCaseBranch.mk_guard {α β : Type*} (g : α → Bool) (inn : CaseStmt α β) :
    (NestedCaseBranch.mk g inn).guard = g := rfl
@[simp] theorem NestedCaseBranch.mk_inner {α β : Type*} (g : α → Bool) (inn : CaseStmt α β) :
    (NestedCaseBranch.mk g inn).inner = inn := rfl

/-- A nested symbolic case statement represented as a list of guarded inner case statements. -/
abbrev NestedCaseStmt (α β : Type*) : Type _ := List (NestedCaseBranch α β)
theorem nestedCaseStmt_def (α β : Type*) : NestedCaseStmt α β = List (NestedCaseBranch α β) := rfl

/-- Flattens a nested case statement by conjoining outer and inner branch guards. -/
def flattenNestedCase {α β : Type*} (outer : NestedCaseStmt α β) : CaseStmt α β :=
  outer.flatMap fun b ↦ b.inner.map fun c ↦ ⟨fun s ↦ b.guard s && c.guard s, c.val⟩
theorem flattenNestedCase_def {α β : Type*} (outer : NestedCaseStmt α β) :
    flattenNestedCase outer =
      outer.flatMap fun b ↦ b.inner.map fun c ↦ ⟨fun s ↦ b.guard s && c.guard s, c.val⟩ := rfl
@[simp] theorem flattenNestedCase_nil {α β : Type*} :
    flattenNestedCase ([] : NestedCaseStmt α β) = [] := rfl
private theorem evalCaseOpt_map_outer_guard {α β : Type*} (g : α → Bool) (inner : CaseStmt α β)
    (s : α) :
    evalCaseOpt (inner.map fun c ↦ (⟨fun s' ↦ g s' && c.guard s', c.val⟩ : CaseBranch α β)) s =
      if g s then evalCaseOpt inner s else none := by
  induction inner with
  | nil => cases g s <;> rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalCaseOpt_cons]
    cases hg : g s
    · simpa [hg] using ih
    · cases hc : c.guard s <;> [simpa [hg, hc] using ih; rfl]
@[simp] theorem evalCaseOpt_flattenNestedCase_cons {α β : Type*} (b : NestedCaseBranch α β)
    (bs : NestedCaseStmt α β) (s : α) :
    evalCaseOpt (flattenNestedCase (b :: bs)) s =
      Option.or (if b.guard s then evalCaseOpt b.inner s else none)
        (evalCaseOpt (flattenNestedCase bs) s) := by
  simp only [flattenNestedCase, List.flatMap_cons, evalCaseOpt_append, evalCaseOpt_map_outer_guard]
theorem evalCaseOpt_flattenNestedCase {α β : Type*} {outer : NestedCaseStmt α β}
    {b : NestedCaseBranch α β} {s : α}
    (houter : List.Pairwise (fun b₁ b₂ : NestedCaseBranch α β ↦
      ∀ s', ¬(b₁.guard s' = true ∧ b₂.guard s' = true)) outer)
    (hb : b ∈ outer) (hg : b.guard s = true) :
    evalCaseOpt (flattenNestedCase outer) s = evalCaseOpt b.inner s := by
  induction outer with
  | nil => cases hb
  | cons b₀ bs ih =>
    rw [List.pairwise_cons] at houter
    rcases List.mem_cons.mp hb with rfl | hbs
    · have hbs_none : evalCaseOpt (flattenNestedCase bs) s = none := by
        rw [evalCaseOpt_eq_none_iff]
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨b', hb'bs, hc'⟩
        rcases List.mem_map.mp hc' with ⟨_, _, rfl⟩
        simp [Bool.eq_false_iff.mpr fun h' ↦ houter.1 b' hb'bs s ⟨hg, h'⟩]
      simp [hg, hbs_none]
    · have hb₀_f : b₀.guard s = false := Bool.eq_false_iff.mpr fun h0 ↦ houter.1 b hbs s ⟨h0, hg⟩
      simp only [evalCaseOpt_flattenNestedCase_cons, hb₀_f, Bool.false_eq_true, ↓reduceIte]
      rw [Option.none_or]; exact ih houter.2 hbs
theorem isMutuallyExclusive_flattenNestedCase {α β : Type*} {outer : NestedCaseStmt α β}
    (houter : List.Pairwise (fun b₁ b₂ : NestedCaseBranch α β ↦
      ∀ s, ¬(b₁.guard s = true ∧ b₂.guard s = true)) outer)
    (hinner : ∀ b ∈ outer, IsMutuallyExclusive b.inner) :
    IsMutuallyExclusive (flattenNestedCase outer) := by
  induction outer with
  | nil => simp
  | cons b₀ bs ih =>
    rw [List.pairwise_cons] at houter
    simp only [flattenNestedCase, List.flatMap_cons, isMutuallyExclusive_append]
    refine ⟨?_, ih houter.2 (fun b hb ↦ hinner b (List.mem_cons_of_mem b₀ hb)), ?_⟩
    · rw [IsMutuallyExclusive, List.pairwise_map]
      exact (hinner b₀ List.mem_cons_self).imp fun hc s ⟨h₁, h₂⟩ ↦
        hc s ⟨(Bool.and_eq_true _ _).mp h₁ |>.2, (Bool.and_eq_true _ _).mp h₂ |>.2⟩
    · intro x hx y hy s ⟨hx_t, hy_t⟩
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨b', hb'bs, hy'⟩
      rcases List.mem_map.mp hy' with ⟨_, _, rfl⟩
      exact houter.1 b' hb'bs s
        ⟨(Bool.and_eq_true _ _).mp hx_t |>.1, (Bool.and_eq_true _ _).mp hy_t |>.1⟩
theorem isExhaustive_flattenNestedCase {α β : Type*} {outer : NestedCaseStmt α β}
    (houter : ∀ s, ∃ b ∈ outer, b.guard s = true)
    (hinner : ∀ b ∈ outer, IsExhaustive b.inner) :
    IsExhaustive (flattenNestedCase outer) := fun s ↦ by
  rcases houter s with ⟨b, hb, hbg⟩; rcases hinner b hb s with ⟨c, hc, hcg⟩
  exact ⟨⟨fun s' ↦ b.guard s' && c.guard s', c.val⟩,
    List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem hc⟩, by simp [hbg, hcg]⟩

/-- Deterministic continuous-variable substitution `f{x' / g(s)}` induced by Dirac integration. -/
def diracSubst {α : Type*} (g : α → ℝ) (f : CaseStmt (α × ℝ) ℝ) : CaseStmt α ℝ :=
  caseSubst (fun s ↦ (s, g s)) f
theorem diracSubst_def {α : Type*} (g : α → ℝ) (f : CaseStmt (α × ℝ) ℝ) :
    diracSubst g f = caseSubst (fun s ↦ (s, g s)) f := rfl
@[simp] theorem evalCaseOpt_diracSubst {α : Type*} (g : α → ℝ) (f : CaseStmt (α × ℝ) ℝ)
    (s : α) : evalCaseOpt (diracSubst g f) s = evalCaseOpt f (s, g s) :=
  evalCaseOpt_caseSubst (fun s ↦ (s, g s)) f s
@[simp] theorem evalCaseTotal_diracSubst {α : Type*} (g : α → ℝ) (f : CaseStmt (α × ℝ) ℝ)
    (d : ℝ) (s : α) : evalCaseTotal (diracSubst g f) d s = evalCaseTotal f d (s, g s) :=
  evalCaseTotal_caseSubst (fun s ↦ (s, g s)) f d s
theorem isMutuallyExclusive_diracSubst {α : Type*} (g : α → ℝ) {f : CaseStmt (α × ℝ) ℝ}
    (hf : IsMutuallyExclusive f) : IsMutuallyExclusive (diracSubst g f) :=
  isMutuallyExclusive_caseSubst (fun s ↦ (s, g s)) hf
theorem isExhaustive_diracSubst {α : Type*} (g : α → ℝ) {f : CaseStmt (α × ℝ) ℝ}
    (hf : IsExhaustive f) : IsExhaustive (diracSubst g f) :=
  isExhaustive_caseSubst (fun s ↦ (s, g s)) hf

/-- Bochner integration of a symbolic case function with respect to `Measure.dirac (g s)` equals
symbolic substitution `diracSubst g f`. -/
theorem integral_dirac_evalCase {α : Type*} (g : α → ℝ) (f : CaseStmt (α × ℝ) ℝ)
    (d : ℝ) (s : α) :
    ∫ x', evalCaseTotal f d (s, x') ∂(MeasureTheory.Measure.dirac (g s)) =
      evalCaseTotal (diracSubst g f) d s := by
  rw [MeasureTheory.integral_dirac, evalCaseTotal_diracSubst]
theorem coe_integral_dirac_evalCase_eq_evalCaseReal {α : Type*} (g : α → ℝ)
    {f : CaseStmt (α × ℝ) ℝ} (hf : IsExhaustive f) (s : α) :
    ((∫ x', evalCaseTotal f 0 (s, x') ∂(MeasureTheory.Measure.dirac (g s)) : ℝ) : EReal) =
      evalCaseReal (diracSubst g f) s := by
  rw [integral_dirac_evalCase, evalCaseTotal_diracSubst, evalCaseReal, evalCaseOpt_diracSubst,
    evalCaseTotal]
  have hsome := (isSome_evalCaseOpt_iff f (s, g s)).mpr (hf (s, g s))
  cases ho : evalCaseOpt f (s, g s) with | none => simp [ho] at hsome | some _ => rfl

/-- Conditional Dirac transition substitution along a piecewise transition case statement `ple`. -/
def diracCondSubst {α : Type*} (ple : CaseStmt α ℝ) (f : CaseStmt (α × ℝ) EReal) :
    CaseStmt α EReal :=
  flattenNestedCase (ple.map fun b ↦ ⟨b.guard, caseSubst (fun s ↦ (s, b.val s)) f⟩)
theorem diracCondSubst_def {α : Type*} (ple : CaseStmt α ℝ) (f : CaseStmt (α × ℝ) EReal) :
    diracCondSubst ple f =
      flattenNestedCase (ple.map fun b ↦ ⟨b.guard, caseSubst (fun s ↦ (s, b.val s)) f⟩) := rfl
private theorem isMutuallyExclusive_nested_map {α β γ : Type*} (ple : CaseStmt α β)
    (hple : IsMutuallyExclusive ple) (fn : CaseBranch α β → CaseStmt α γ) :
    List.Pairwise (fun b₁ b₂ : NestedCaseBranch α γ ↦
      ∀ s', ¬(b₁.guard s' = true ∧ b₂.guard s' = true))
      (ple.map fun b ↦ ⟨b.guard, fn b⟩) :=
  List.pairwise_map.mpr (hple.imp fun h s' hboth ↦ h s' hboth)
theorem isMutuallyExclusive_diracCondSubst {α : Type*} {ple : CaseStmt α ℝ}
    {f : CaseStmt (α × ℝ) EReal} (hple : IsMutuallyExclusive ple) (hf : IsMutuallyExclusive f) :
    IsMutuallyExclusive (diracCondSubst ple f) := by
  refine isMutuallyExclusive_flattenNestedCase (isMutuallyExclusive_nested_map ple hple _)
    fun nb hnb ↦ ?_
  rcases List.mem_map.mp hnb with ⟨_, _, rfl⟩; exact isMutuallyExclusive_caseSubst _ hf
theorem isExhaustive_diracCondSubst {α : Type*} {ple : CaseStmt α ℝ}
    {f : CaseStmt (α × ℝ) EReal} (hple : IsExhaustive ple) (hf : IsExhaustive f) :
    IsExhaustive (diracCondSubst ple f) := by
  refine isExhaustive_flattenNestedCase (fun s ↦ ?_) fun nb hnb ↦ ?_
  · rcases hple s with ⟨b, hb, hg⟩
    exact ⟨⟨b.guard, caseSubst (fun s' ↦ (s', b.val s')) f⟩, List.mem_map_of_mem hb, hg⟩
  · rcases List.mem_map.mp hnb with ⟨_, _, rfl⟩; exact isExhaustive_caseSubst _ hf
@[simp] theorem evalCaseEReal_diracCondSubst {α : Type*} {ple : CaseStmt α ℝ}
    (hple : IsMutuallyExclusive ple) (f : CaseStmt (α × ℝ) EReal) (s : α) :
    evalCaseEReal (diracCondSubst ple f) s =
      match evalCaseOpt ple s with | some x' => evalCaseEReal f (s, x') | none => ⊥ := by
  by_cases hex : ∃ b ∈ ple, b.guard s = true
  · rcases hex with ⟨b, hb, hg⟩
    rw [evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive hple hb hg]
    have hmem : (⟨b.guard, caseSubst (fun s' ↦ (s', b.val s')) f⟩ : NestedCaseBranch α EReal) ∈
        ple.map (fun b' ↦ ⟨b'.guard, caseSubst (fun s' ↦ (s', b'.val s')) f⟩) :=
      List.mem_map_of_mem hb
    rw [diracCondSubst, evalCaseEReal,
      evalCaseOpt_flattenNestedCase (isMutuallyExclusive_nested_map ple hple _) hmem hg,
      evalCaseOpt_caseSubst, ← evalCaseEReal]
  · push Not at hex
    have hple_f : ∀ b ∈ ple, b.guard s = false := fun b hb ↦ Bool.eq_false_iff.mpr (hex b hb)
    rw [(evalCaseOpt_eq_none_iff ple s).mpr hple_f]
    have hflat_none : evalCaseOpt (diracCondSubst ple f) s = none := by
      rw [diracCondSubst, flattenNestedCase, evalCaseOpt_eq_none_iff]
      intro c hc
      rcases List.mem_flatMap.mp hc with ⟨nb, hnb, hc'⟩
      rcases List.mem_map.mp hnb with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hc' with ⟨_, _, rfl⟩
      simp [hple_f b hb]
    simp [evalCaseEReal, hflat_none]
theorem evalCaseEReal_diracCondSubst_of_mem {α : Type*} {ple : CaseStmt α ℝ}
    {b : CaseBranch α ℝ} {s : α} (hple : IsMutuallyExclusive ple) (hb : b ∈ ple)
    (hg : b.guard s = true) (f : CaseStmt (α × ℝ) EReal) :
    evalCaseEReal (diracCondSubst ple f) s = evalCaseEReal f (s, b.val s) := by
  rw [evalCaseEReal_diracCondSubst hple f s,
    evalCaseOpt_eq_some_of_mem_of_isMutuallyExclusive hple hb hg]

/-! ### Continuous maximization, supremum–casemax commutativity, and bounded-interval soundness -/

/-- Under mutual exclusivity, `evalCaseEReal F z` equals the `foldr max ⊥` of its branches. -/
theorem evalCaseEReal_eq_finset_sup_branch {α : Type*} {F : CaseStmt α EReal}
    (hF : IsMutuallyExclusive F) (z : α) :
    evalCaseEReal F z =
      F.foldr (fun b acc ↦ max (if b.guard z then b.val z else ⊥) acc) ⊥ := by
  induction F with
  | nil => rfl
  | cons b bs ih =>
    rw [isMutuallyExclusive_cons] at hF
    simp only [evalCaseEReal_cons, List.foldr_cons, ← ih hF.2]
    cases hb : b.guard z
    · simp
    · have hbs_none : evalCaseOpt bs z = none :=
        (evalCaseOpt_eq_none_iff bs z).mpr fun b' hb' ↦
          Bool.eq_false_iff.mpr fun h' ↦ hF.1 b' hb' z ⟨hb, h'⟩
      simp [evalCaseEReal, hbs_none]
private theorem iSup_max_ereal (φ ψ : ℝ → EReal) :
    (⨆ y : ℝ, max (φ y) (ψ y)) = max (⨆ y : ℝ, φ y) (⨆ y : ℝ, ψ y) := by
  apply le_antisymm
  · exact iSup_le fun y ↦ max_le_max (le_iSup φ y) (le_iSup ψ y)
  · refine max_le (iSup_le fun y ↦ ?_) (iSup_le fun y ↦ ?_)
    · exact le_trans (le_max_left (φ y) (ψ y)) (le_iSup (fun y' ↦ max (φ y') (ψ y')) y)
    · exact le_trans (le_max_right (φ y) (ψ y)) (le_iSup (fun y' ↦ max (φ y') (ψ y')) y)
private theorem iSup_foldr_branch_eq {α : Type*} (F : CaseStmt (α × ℝ) EReal) (s : α) :
    (⨆ y : ℝ, F.foldr (fun b acc ↦ max (if b.guard (s, y) then b.val (s, y) else ⊥) acc) ⊥) =
      F.foldr (fun b acc ↦
        max (⨆ y : ℝ, if b.guard (s, y) then b.val (s, y) else ⊥) acc) ⊥ := by
  induction F with
  | nil => simp
  | cons b bs ih => simp only [List.foldr_cons]; rw [iSup_max_ereal, ih]

/-- Commutativity of continuous supremum `⨆ y : ℝ` with symbolic case partitioning. -/
theorem iSup_evalCaseEReal_eq_foldr_iSup {α : Type*} {F : CaseStmt (α × ℝ) EReal}
    (hF : IsMutuallyExclusive F) (s : α) :
    (⨆ y : ℝ, evalCaseEReal F (s, y)) =
      F.foldr (fun b acc ↦
        max (⨆ y : ℝ, if b.guard (s, y) then b.val (s, y) else ⊥) acc) ⊥ := by
  rw [iSup_congr fun y ↦ evalCaseEReal_eq_finset_sup_branch hF (s, y), iSup_foldr_branch_eq]

/-- If `M` computes the univariate supremum of each branch `b ∈ F` at `s`, then
`casemaxERealList (F.map M)` evaluates at `s` to `⨆ y : ℝ, evalCaseEReal F (s, y)`. -/
theorem iSup_evalCaseEReal_casemaxERealList {α : Type*} {F : CaseStmt (α × ℝ) EReal}
    (hF : IsMutuallyExclusive F) (M : CaseBranch (α × ℝ) EReal → CaseStmt α EReal) (s : α)
    (hM : ∀ b ∈ F, evalCaseEReal (M b) s =
      ⨆ y : ℝ, if b.guard (s, y) then b.val (s, y) else ⊥) :
    evalCaseEReal (casemaxERealList (F.map M)) s = ⨆ y : ℝ, evalCaseEReal F (s, y) := by
  rw [iSup_evalCaseEReal_eq_foldr_iSup hF s, evalCaseEReal_casemaxERealList]
  induction F with
  | nil => rfl
  | cons b bs ih =>
    rw [isMutuallyExclusive_cons] at hF; simp only [List.map_cons, List.foldr_cons]
    rw [hM b List.mem_cons_self, ih hF.2 fun b' hb' ↦ hM b' (List.mem_cons_of_mem b hb')]
theorem iSup_pi_fin_zero (φ : (Fin 0 → ℝ) → EReal) :
    (⨆ y : Fin 0 → ℝ, φ y) = φ Fin.elim0 :=
  le_antisymm (iSup_le fun y ↦ Subsingleton.elim y Fin.elim0 ▸ le_rfl) (le_iSup φ Fin.elim0)

/-- Multivariate continuous maximization over `Fin (d + 1) → ℝ` reduces coordinatewise. -/
theorem iSup_pi_fin_succ {d : ℕ} (φ : (Fin (d + 1) → ℝ) → EReal) :
    (⨆ y : Fin (d + 1) → ℝ, φ y) =
      ⨆ y₀ : ℝ, ⨆ y_rest : Fin d → ℝ, φ (Fin.cons y₀ y_rest) := by
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    have hy : φ y = φ (Fin.cons (y 0) (Fin.tail y)) := by rw [Fin.cons_self_tail]
    rw [hy]
    exact le_trans (le_iSup (fun y_rest : Fin d → ℝ ↦ φ (Fin.cons (y 0) y_rest)) (Fin.tail y))
      (le_iSup (fun y₀ : ℝ ↦ ⨆ y_rest : Fin d → ℝ, φ (Fin.cons y₀ y_rest)) (y 0))
  · exact iSup_le fun y₀ ↦ iSup_le fun y_rest ↦ le_iSup φ (Fin.cons y₀ y_rest)

/-- Symbolic greatest lower bound constructed via `casemax` over `lb₀ :: lbs`. -/
def symbolicLB {α : Type*} (lb₀ : α → ℝ) (lbs : List (α → ℝ)) : CaseStmt α ℝ :=
  lbs.foldr (fun g acc ↦ casemax [⟨fun _ ↦ true, g⟩] acc) [⟨fun _ ↦ true, lb₀⟩]
theorem symbolicLB_def {α : Type*} (lb₀ : α → ℝ) (lbs : List (α → ℝ)) : symbolicLB lb₀ lbs =
    lbs.foldr (fun g acc ↦ casemax [⟨fun _ ↦ true, g⟩] acc) [⟨fun _ ↦ true, lb₀⟩] := rfl
@[simp] theorem evalCaseOpt_symbolicLB {α : Type*} (lb₀ : α → ℝ) (lbs : List (α → ℝ)) (s : α) :
    evalCaseOpt (symbolicLB lb₀ lbs) s = some (lbs.foldr (fun g acc ↦ max (g s) acc) (lb₀ s)) := by
  induction lbs with
  | nil => rfl
  | cons g gs ih =>
    change evalCaseOpt (casemax [⟨fun _ ↦ true, g⟩] (symbolicLB lb₀ gs)) s = _
    rw [evalCaseOpt_casemax, ih]; rfl
/-- Symbolic least upper bound constructed via `casemin` over `ub₀ :: ubs`. -/
def symbolicUB {α : Type*} (ub₀ : α → ℝ) (ubs : List (α → ℝ)) : CaseStmt α ℝ :=
  ubs.foldr (fun g acc ↦ casemin [⟨fun _ ↦ true, g⟩] acc) [⟨fun _ ↦ true, ub₀⟩]
theorem symbolicUB_def {α : Type*} (ub₀ : α → ℝ) (ubs : List (α → ℝ)) : symbolicUB ub₀ ubs =
    ubs.foldr (fun g acc ↦ casemin [⟨fun _ ↦ true, g⟩] acc) [⟨fun _ ↦ true, ub₀⟩] := rfl
@[simp] theorem evalCaseOpt_symbolicUB {α : Type*} (ub₀ : α → ℝ) (ubs : List (α → ℝ)) (s : α) :
    evalCaseOpt (symbolicUB ub₀ ubs) s = some (ubs.foldr (fun g acc ↦ min (g s) acc) (ub₀ s)) := by
  induction ubs with
  | nil => rfl
  | cons g gs ih =>
    change evalCaseOpt (casemin [⟨fun _ ↦ true, g⟩] (symbolicUB ub₀ gs)) s = _
    rw [evalCaseOpt_casemin, ih]; rfl
/-- Symbolic univariate continuous maximization over `[lb s, ub s]` under guard `ind`, combining
both endpoints (guarded by `ind s && (lb s ≤ ub s)`) with each interior candidate `r ∈ roots`
(individually guarded by `ind s && (lb s ≤ r s ∧ r s ≤ ub s)`). -/
def contMaxBranch {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) : CaseStmt α EReal := casemaxERealList
  ([([⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (lb s) : EReal)⟩] : CaseStmt α EReal),
    [⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (ub s) : EReal)⟩]] ++
   roots.map fun r ↦ ([⟨fun s ↦ ind s && decide (lb s ≤ r s ∧ r s ≤ ub s),
     fun s ↦ (f s (r s) : EReal)⟩] : CaseStmt α EReal))
theorem contMaxBranch_def {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) : contMaxBranch ind lb ub f roots = casemaxERealList
  ([([⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (lb s) : EReal)⟩] : CaseStmt α EReal),
    [⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (ub s) : EReal)⟩]] ++
   roots.map fun r ↦ ([⟨fun s ↦ ind s && decide (lb s ≤ r s ∧ r s ≤ ub s),
     fun s ↦ (f s (r s) : EReal)⟩] : CaseStmt α EReal)) := rfl
theorem isMutuallyExclusive_contMaxBranch {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) :
    IsMutuallyExclusive (contMaxBranch ind lb ub f roots) := by
  rw [contMaxBranch_def]; apply isMutuallyExclusive_casemaxERealList; intro c hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  rcases hc with (rfl | rfl) | ⟨_, _, rfl⟩ <;> exact isMutuallyExclusive_singleton _

/-- Unconditional feasibility bound: every active candidate in `contMaxBranch` lies in
`[lb s, ub s]`, so `contMaxBranch` never overestimates the true supremum. -/
theorem evalCaseEReal_contMaxBranch_le_iSup {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) (s : α) :
    evalCaseEReal (contMaxBranch ind lb ub f roots) s ≤
      ⨆ y : ℝ, if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then (f s y : EReal) else ⊥ := by
  let φ : ℝ → EReal := fun y ↦
    if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then (f s y : EReal) else ⊥
  change evalCaseEReal (contMaxBranch ind lb ub f roots) s ≤ ⨆ y : ℝ, φ y
  rw [contMaxBranch_def, evalCaseEReal_casemaxERealList_le_iff]; intro c hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  by_cases hind : ind s = true
  · have hpt : ∀ y, lb s ≤ y ∧ y ≤ ub s → (f s y : EReal) ≤ ⨆ z, φ z := fun y hy ↦ by
      have hφ : (f s y : EReal) = φ y := by simp [φ, hind, hy]
      exact hφ ▸ le_iSup φ y
    rcases hc with (rfl | rfl) | ⟨r, _, rfl⟩
    · by_cases hlu : lb s ≤ ub s
      · simpa [hind, hlu] using hpt (lb s) ⟨le_rfl, hlu⟩
      · simp [hind, hlu]
    · by_cases hlu : lb s ≤ ub s
      · simpa [hind, hlu] using hpt (ub s) ⟨hlu, le_rfl⟩
      · simp [hind, hlu]
    · by_cases hr : lb s ≤ r s ∧ r s ≤ ub s
      · simpa [hind, hr] using hpt (r s) hr
      · simp [hind, hr]
  · have hf_ind : ind s = false := Bool.eq_false_iff.mpr hind
    rcases hc with (rfl | rfl) | ⟨r, _, rfl⟩ <;> simp [hf_ind]
private theorem le_evalCaseEReal_contMaxBranch_lb {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) {s : α} (hind : ind s = true) (hlu : lb s ≤ ub s) :
    (f s (lb s) : EReal) ≤ evalCaseEReal (contMaxBranch ind lb ub f roots) s := by
  let c : CaseStmt α EReal :=
    [⟨fun s' ↦ ind s' && decide (lb s' ≤ ub s'), fun s' ↦ (f s' (lb s') : EReal)⟩]
  have hc : evalCaseEReal c s = (f s (lb s) : EReal) := by simp [c, hind, hlu]
  rw [← hc, contMaxBranch_def]
  exact le_evalCaseEReal_casemaxERealList_of_mem (List.mem_append_left _ List.mem_cons_self) s
private theorem le_evalCaseEReal_contMaxBranch_ub {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) {s : α} (hind : ind s = true) (hlu : lb s ≤ ub s) :
    (f s (ub s) : EReal) ≤ evalCaseEReal (contMaxBranch ind lb ub f roots) s := by
  let c : CaseStmt α EReal :=
    [⟨fun s' ↦ ind s' && decide (lb s' ≤ ub s'), fun s' ↦ (f s' (ub s') : EReal)⟩]
  have hc : evalCaseEReal c s = (f s (ub s) : EReal) := by simp [c, hind, hlu]
  rw [← hc, contMaxBranch_def]
  exact le_evalCaseEReal_casemaxERealList_of_mem
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) s
private theorem le_evalCaseEReal_contMaxBranch_root {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) {roots : List (α → ℝ)} {r : α → ℝ} {s : α} (hr_mem : r ∈ roots)
    (hind : ind s = true) (hr_in : lb s ≤ r s ∧ r s ≤ ub s) :
    (f s (r s) : EReal) ≤ evalCaseEReal (contMaxBranch ind lb ub f roots) s := by
  let c : CaseStmt α EReal :=
    [⟨fun s' ↦ ind s' && decide (lb s' ≤ r s' ∧ r s' ≤ ub s'), fun s' ↦ (f s' (r s') : EReal)⟩]
  have hc : evalCaseEReal c s = (f s (r s) : EReal) := by simp [c, hind, hr_in]
  have hmem : c ∈
      ([([⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (lb s) : EReal)⟩] :
           CaseStmt α EReal),
        [⟨fun s ↦ ind s && decide (lb s ≤ ub s), fun s ↦ (f s (ub s) : EReal)⟩]] ++
       roots.map fun r' ↦ ([⟨fun s ↦ ind s && decide (lb s ≤ r' s ∧ r' s ≤ ub s),
         fun s ↦ (f s (r' s) : EReal)⟩] : CaseStmt α EReal)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
  rw [← hc, contMaxBranch_def]; exact le_evalCaseEReal_casemaxERealList_of_mem hmem s

/-- Soundness of symbolic univariate continuous maximization: if `f s` is continuous on
`[lb s, ub s]` and every interior local maximizer in `(lb s, ub s)` is attained by some `r ∈ roots`,
then `contMaxBranch` evaluates to the exact extended-real supremum over `y : ℝ`. -/
theorem evalCaseEReal_contMaxBranch_eq_iSup {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (roots : List (α → ℝ)) (s : α)
    (hcont : ind s = true → lb s ≤ ub s → ContinuousOn (f s) (Set.Icc (lb s) (ub s)))
    (hroots : ind s = true → lb s ≤ ub s →
      ∀ y ∈ Set.Ioo (lb s) (ub s), IsLocalMax (f s) y → ∃ r ∈ roots, r s = y) :
    evalCaseEReal (contMaxBranch ind lb ub f roots) s =
      ⨆ y : ℝ, if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then (f s y : EReal) else ⊥ := by
  apply le_antisymm (evalCaseEReal_contMaxBranch_le_iSup ind lb ub f roots s)
  refine iSup_le fun y ↦ ?_
  by_cases hind : ind s = true
  · by_cases hy : lb s ≤ y ∧ y ≤ ub s
    · simp only [hind, decide_eq_true hy, Bool.true_and, ↓reduceIte]
      have hlu : lb s ≤ ub s := le_trans hy.1 hy.2
      obtain ⟨z, hz_mem, hz_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlu) (hcont hind hlu)
      refine le_trans (EReal.coe_le_coe_iff.mpr (hz_max hy)) ?_
      rcases eq_or_lt_of_le hz_mem.1 with h_eq_lb | h_gt_lb
      · rw [← h_eq_lb]; exact le_evalCaseEReal_contMaxBranch_lb ind lb ub f roots hind hlu
      · rcases eq_or_lt_of_le hz_mem.2 with h_eq_ub | h_lt_ub
        · rw [h_eq_ub]; exact le_evalCaseEReal_contMaxBranch_ub ind lb ub f roots hind hlu
        · have hloc : IsLocalMax (f s) z := hz_max.isLocalMax (Icc_mem_nhds h_gt_lb h_lt_ub)
          rcases hroots hind hlu z ⟨h_gt_lb, h_lt_ub⟩ hloc with ⟨r, hr_mem, hr_eq⟩
          rw [← hr_eq]
          exact le_evalCaseEReal_contMaxBranch_root ind lb ub f hr_mem hind (hr_eq.symm ▸ hz_mem)
    · simp only [hind, decide_eq_false hy, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bot_le]
  · simp only [Bool.eq_false_iff.mpr hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bot_le]
theorem evalCaseEReal_contMaxBranch_eq_iSup_of_deriv {α : Type*} (ind : α → Bool)
    (lb ub : α → ℝ) (f : α → ℝ → ℝ) (roots : List (α → ℝ)) (s : α)
    (hcont : ind s = true → lb s ≤ ub s → ContinuousOn (f s) (Set.Icc (lb s) (ub s)))
    (hdiff : ind s = true → lb s ≤ ub s → DifferentiableOn ℝ (f s) (Set.Ioo (lb s) (ub s)))
    (hroots : ind s = true → lb s ≤ ub s →
      ∀ y ∈ Set.Ioo (lb s) (ub s), deriv (f s) y = 0 → ∃ r ∈ roots, r s = y) :
    evalCaseEReal (contMaxBranch ind lb ub f roots) s =
      ⨆ y : ℝ, if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then (f s y : EReal) else ⊥ := by
  refine evalCaseEReal_contMaxBranch_eq_iSup ind lb ub f roots s hcont ?_
  intro hind hlu y hy hloc
  have hd : DifferentiableAt ℝ (f s) y := (hdiff hind hlu).differentiableAt (isOpen_Ioo.mem_nhds hy)
  exact hroots hind hlu y hy (hloc.hasDerivAt_eq_zero hd.hasDerivAt)

/-- Unconditional soundness of symbolic univariate continuous maximization for any affine branch. -/
theorem evalCaseEReal_contMaxAffine_eq_iSup {α : Type*} (ind : α → Bool)
    (lb ub c₀ c₁ : α → ℝ) (s : α) :
    evalCaseEReal (contMaxBranch ind lb ub (fun s y ↦ c₀ s + c₁ s * y) []) s =
      ⨆ y : ℝ,
        if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then
          ((c₀ s + c₁ s * y : ℝ) : EReal) else ⊥ := by
  let f : α → ℝ → ℝ := fun s' y ↦ c₀ s' + c₁ s' * y
  apply le_antisymm (evalCaseEReal_contMaxBranch_le_iSup ind lb ub f [] s)
  refine iSup_le fun y ↦ ?_
  by_cases hind : ind s = true
  · by_cases hy : lb s ≤ y ∧ y ≤ ub s
    · simp only [hind, decide_eq_true hy, Bool.true_and, ↓reduceIte]
      have hlu : lb s ≤ ub s := le_trans hy.1 hy.2
      by_cases hc₁ : 0 ≤ c₁ s
      · exact le_trans (EReal.coe_le_coe_iff.mpr (by dsimp [f]; nlinarith [hy.2]))
          (le_evalCaseEReal_contMaxBranch_ub ind lb ub f [] hind hlu)
      · exact le_trans (EReal.coe_le_coe_iff.mpr (by dsimp [f]; nlinarith [hy.1]))
          (le_evalCaseEReal_contMaxBranch_lb ind lb ub f [] hind hlu)
    · simp only [hind, decide_eq_false hy, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bot_le]
  · simp only [Bool.eq_false_iff.mpr hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bot_le]

/-- Symbolic stationary-point candidate `-c₁ s / (2 * c₂ s)` of a univariate quadratic branch. -/
def quadRoot {α : Type*} (c₂ c₁ : α → ℝ) (s : α) : ℝ := -c₁ s / (2 * c₂ s)
theorem quadRoot_def {α : Type*} (c₂ c₁ : α → ℝ) (s : α) :
    quadRoot c₂ c₁ s = -c₁ s / (2 * c₂ s) := rfl
private theorem quad_le_endpoint_of_nonneg {a b c lo hi y : ℝ} (ha : 0 ≤ a)
    (hlo : lo ≤ y) (hhi : y ≤ hi) :
    a * y ^ 2 + b * y + c ≤ a * lo ^ 2 + b * lo + c ∨
      a * y ^ 2 + b * y + c ≤ a * hi ^ 2 + b * hi + c := by
  by_contra! hlt
  let q : ℝ → ℝ := fun z ↦ a * z ^ 2 + b * z + c
  have hyl : lo < y := lt_of_le_of_ne hlo fun h ↦ ne_of_lt hlt.1 (congrArg q h)
  have hyu : y < hi := lt_of_le_of_ne hhi fun h ↦ ne_of_lt hlt.2 (congrArg q h.symm)
  have hid : (hi - y) * (q y - q lo) + (y - lo) * (q y - q hi) =
      -a * (hi - lo) * (hi - y) * (y - lo) := by dsimp [q]; ring
  have hpos : 0 < (hi - y) * (q y - q lo) + (y - lo) * (q y - q hi) :=
    add_pos (mul_pos (sub_pos.mpr hyu) (sub_pos.mpr hlt.1))
      (mul_pos (sub_pos.mpr hyl) (sub_pos.mpr hlt.2))
  have hnonneg : 0 ≤ a * (hi - lo) * (hi - y) * (y - lo) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (le_trans hlo hhi)))
      (sub_nonneg.mpr hhi)) (sub_nonneg.mpr hlo)
  linarith
private theorem quad_le_max_of_neg {a b c lo hi y : ℝ} (ha : a < 0)
    (hlo : lo ≤ y) (hhi : y ≤ hi) :
    let r : ℝ := -b / (2 * a)
    (r < lo ∧ a * y ^ 2 + b * y + c ≤ a * lo ^ 2 + b * lo + c) ∨
      (hi < r ∧ a * y ^ 2 + b * y + c ≤ a * hi ^ 2 + b * hi + c) ∨
      (lo ≤ r ∧ r ≤ hi ∧ a * y ^ 2 + b * y + c ≤ a * r ^ 2 + b * r + c) := by
  intro r; have ha_ne : a ≠ 0 := ne_of_lt ha
  have hcomp : ∀ z : ℝ, a * z ^ 2 + b * z + c = (a * r ^ 2 + b * r + c) + a * (z - r) ^ 2 :=
    fun z ↦ by dsimp [r]; field_simp [ha_ne]; ring
  by_cases hrl : r < lo
  · exact Or.inl ⟨hrl, by
      rw [hcomp y, hcomp lo]; nlinarith [show (lo - r) ^ 2 ≤ (y - r) ^ 2 by nlinarith]⟩
  · by_cases hru : hi < r
    · exact Or.inr (Or.inl ⟨hru, by
        rw [hcomp y, hcomp hi]; nlinarith [show (hi - r) ^ 2 ≤ (y - r) ^ 2 by nlinarith]⟩)
    · exact Or.inr (Or.inr ⟨le_of_not_gt hrl, le_of_not_gt hru,
        by rw [hcomp y]; nlinarith [sq_nonneg (y - r)]⟩)

/-- Unconditional soundness of symbolic univariate continuous maximization for arbitrary quadratic
branches `f s y = c₂ s * y ^ 2 + c₁ s * y + c₀ s` across all real coefficients `c₂, c₁, c₀`. -/
theorem evalCaseEReal_contMaxQuadratic_eq_iSup {α : Type*} (ind : α → Bool)
    (lb ub c₂ c₁ c₀ : α → ℝ) (s : α) :
    evalCaseEReal
        (contMaxBranch ind lb ub (fun s y ↦ c₂ s * y ^ 2 + c₁ s * y + c₀ s) [quadRoot c₂ c₁]) s =
      ⨆ y : ℝ,
        if (ind s && decide (lb s ≤ y ∧ y ≤ ub s)) then
          ((c₂ s * y ^ 2 + c₁ s * y + c₀ s : ℝ) : EReal) else ⊥ := by
  let f : α → ℝ → ℝ := fun s' y ↦ c₂ s' * y ^ 2 + c₁ s' * y + c₀ s'
  apply le_antisymm (evalCaseEReal_contMaxBranch_le_iSup ind lb ub f [quadRoot c₂ c₁] s)
  refine iSup_le fun y ↦ ?_
  by_cases hind : ind s = true
  · by_cases hy : lb s ≤ y ∧ y ≤ ub s
    · simp only [hind, decide_eq_true hy, Bool.true_and, ↓reduceIte]
      have hlu : lb s ≤ ub s := le_trans hy.1 hy.2
      by_cases hc₂ : 0 ≤ c₂ s
      · rcases quad_le_endpoint_of_nonneg hc₂ hy.1 hy.2 with hle_lb | hle_ub
        · exact le_trans (EReal.coe_le_coe_iff.mpr hle_lb)
            (le_evalCaseEReal_contMaxBranch_lb ind lb ub f [quadRoot c₂ c₁] hind hlu)
        · exact le_trans (EReal.coe_le_coe_iff.mpr hle_ub)
            (le_evalCaseEReal_contMaxBranch_ub ind lb ub f [quadRoot c₂ c₁] hind hlu)
      · rcases quad_le_max_of_neg (lt_of_not_ge hc₂) hy.1 hy.2 with
            ⟨_, hle_lb⟩ | ⟨_, hle_ub⟩ | ⟨hrl, hru, hle_r⟩
        · exact le_trans (EReal.coe_le_coe_iff.mpr hle_lb)
            (le_evalCaseEReal_contMaxBranch_lb ind lb ub f [quadRoot c₂ c₁] hind hlu)
        · exact le_trans (EReal.coe_le_coe_iff.mpr hle_ub)
            (le_evalCaseEReal_contMaxBranch_ub ind lb ub f [quadRoot c₂ c₁] hind hlu)
        · exact le_trans (EReal.coe_le_coe_iff.mpr hle_r)
            (le_evalCaseEReal_contMaxBranch_root ind lb ub f
              (by simp : quadRoot c₂ c₁ ∈ [quadRoot c₂ c₁]) hind ⟨hrl, hru⟩)
    · simp only [hind, decide_eq_false hy, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bot_le]
  · simp only [Bool.eq_false_iff.mpr hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bot_le]

/-! ### Literal single-guard continuous maximization and Mars Rover counterexample -/

/-- Literal single-branch continuous maximization guarding the combined endpoint-and-root maximum
by `ind s && decide (lb s ≤ root s ∧ root s ≤ ub s)`. -/
def algContMaxLiteral {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (root : α → ℝ) : CaseStmt α EReal :=
  [⟨fun s ↦ ind s && decide (lb s ≤ root s ∧ root s ≤ ub s),
    fun s ↦ (max (f s (lb s)) (max (f s (ub s)) (f s (root s))) : EReal)⟩]
theorem algContMaxLiteral_def {α : Type*} (ind : α → Bool) (lb ub : α → ℝ)
    (f : α → ℝ → ℝ) (root : α → ℝ) :
    algContMaxLiteral ind lb ub f root =
      [⟨fun s ↦ ind s && decide (lb s ≤ root s ∧ root s ≤ ub s),
        fun s ↦ (max (f s (lb s)) (max (f s (ub s)) (f s (root s))) : EReal)⟩] := rfl

/-- On the Mars Rover quadratic reward partition at `x = 11`, the feasible interval `[-10, -9]` is
nonempty with supremum `3` (recovered by `contMaxBranch`), whereas `algContMaxLiteral` evaluates to
`⊥` because the unconstrained stationary point `root 11 = -11` lies below `lb 11 = -10`. -/
theorem algContMaxLiteral_marsRover_counterexample :
    let ind : ℝ → Bool := fun x ↦ decide (x > 2)
    let lb : ℝ → ℝ := fun x ↦ max (-10) (-2 - x)
    let ub : ℝ → ℝ := fun x ↦ min 10 (2 - x)
    let f : ℝ → ℝ → ℝ := fun x y ↦ 4 - (x + y) ^ 2
    let root : ℝ → ℝ := fun x ↦ -x
    (⨆ y : ℝ, if (ind 11 && decide (lb 11 ≤ y ∧ y ≤ ub 11)) then (f 11 y : EReal) else ⊥) =
        (3 : EReal) ∧
      evalCaseEReal (contMaxBranch ind lb ub f [root]) 11 = (3 : EReal) ∧
      evalCaseEReal (algContMaxLiteral ind lb ub f root) 11 = ⊥ := by
  intro ind lb ub f root
  have hlb11 : lb 11 = -10 := by dsimp [lb]; norm_num
  have hub11 : ub 11 = -9 := by dsimp [ub]; norm_num
  have hind11 : ind 11 = true := decide_eq_true (by norm_num : (11 : ℝ) > 2)
  let φ : ℝ → EReal := fun y ↦
    if (ind 11 && decide (lb 11 ≤ y ∧ y ≤ ub 11)) then (f 11 y : EReal) else ⊥
  have hsup : (⨆ y : ℝ, φ y) = (3 : EReal) := by
    apply le_antisymm
    · refine iSup_le fun y ↦ ?_; dsimp only [φ]; rw [hind11, Bool.true_and, hlb11, hub11]
      by_cases hy : (-10 : ℝ) ≤ y ∧ y ≤ -9
      · simp only [decide_eq_true hy, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by dsimp [f]; nlinarith [hy.1, hy.2])
      · simp only [decide_eq_false hy, Bool.false_eq_true, ↓reduceIte, bot_le]
    · have hfeas : (ind 11 && decide (lb 11 ≤ (-10 : ℝ) ∧ (-10 : ℝ) ≤ ub 11)) = true := by
        rw [hind11, hlb11, hub11, Bool.true_and]; exact decide_eq_true (by norm_num)
      have hf10 : f 11 (-10) = 3 := by dsimp [f]; norm_num
      have hφ10 : φ (-10) = (3 : EReal) := by simp only [φ, hfeas, ↓reduceIte, hf10]; rfl
      rw [← hφ10]; exact le_iSup φ (-10)
  have hcont_eq : evalCaseEReal (contMaxBranch ind lb ub f [root]) 11 = (3 : EReal) := by
    have hq := evalCaseEReal_contMaxQuadratic_eq_iSup ind lb ub
      (fun _ ↦ -1) (fun x ↦ -2 * x) (fun x ↦ 4 - x ^ 2) 11
    have hf_eq : (fun s y ↦ (-1 : ℝ) * y ^ 2 + (-2 * s) * y + (4 - s ^ 2)) = f := by
      ext s y; dsimp [f]; ring
    have hroot_eq : quadRoot (fun _ : ℝ ↦ (-1 : ℝ)) (fun x : ℝ ↦ -2 * x) = root := by
      ext x; dsimp [quadRoot, root]; ring
    rw [hf_eq, hroot_eq] at hq; rw [hq, ← hsup]
    exact iSup_congr fun y ↦ by dsimp only [φ, f]; ring_nf
  have hlit_bot : evalCaseEReal (algContMaxLiteral ind lb ub f root) 11 = ⊥ := by
    have hdec : decide (lb 11 ≤ root 11 ∧ root 11 ≤ ub 11) = false := by
      rw [hlb11, hub11]; dsimp [root]; exact decide_eq_false (by norm_num)
    simp only [algContMaxLiteral, evalCaseEReal_cons, evalCaseEReal_nil, hdec, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  exact ⟨hsup, hcont_eq, hlit_bot⟩

end

end Papers.arxiv_2511_02093
