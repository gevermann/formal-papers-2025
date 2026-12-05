module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.Types
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Core CLASS Process Syntax, Permutations, Weights, and Typing Rules

This module defines the core CLASS process calculus syntax (`Process`), pure base value
expressions (`IntExpr`, `StrExpr`), nominal channel permutations (`Process.perm`), value
substitutions, structural weight and exponential-usage measures, linear/shared/exponential
typing contexts (`LCtx`), and the CLASS typing judgment (`Typing`).

## Main definitions

- `Papers.arxiv_2505_20848.Chan`, `Papers.arxiv_2505_20848.VVar`: Channel and value variables.
- `Papers.arxiv_2505_20848.IntExpr`, `Papers.arxiv_2505_20848.StrExpr`: Base expressions.
- `Papers.arxiv_2505_20848.ShareMode`: Cell-sharing mode (`both`, `left`, `right`).
- `Papers.arxiv_2505_20848.Process`: Core CLASS processes.
- `Papers.arxiv_2505_20848.LCtx`, `Papers.arxiv_2505_20848.Typing`: Contexts and typing.
- `Papers.arxiv_2505_20848.Process.weight`, `Papers.arxiv_2505_20848.Process.expUses`:
  Termination measures preserved by channel permutations and value substitutions.
-/

public section

namespace Papers.arxiv_2505_20848

/-- Channel identifiers in CLASS processes. -/
abbrev Chan : Type := ℕ

/-- Pure value variable identifiers (bound by `letInt` / `letStr`). -/
abbrev VVar : Type := ℕ

/-- First-order integer expressions used in CLASS processes. -/
inductive IntExpr : Type where
  /-- Integer literal. -/
  | lit (n : ℤ)
  /-- Integer variable. -/
  | var (v : VVar)
  /-- Integer addition `e₁ + e₂`. -/
  | add (e₁ e₂ : IntExpr)
  /-- Integer subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : IntExpr)
  /-- Integer multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : IntExpr)
deriving DecidableEq, Repr

/-- First-order string expressions used in `println` and `valStr`. -/
inductive StrExpr : Type where
  /-- String literal. -/
  | lit (s : String)
  /-- String variable. -/
  | var (v : VVar)
  /-- String formatting of an integer expression. -/
  | showInt (e : IntExpr)
  /-- String concatenation `e₁ + e₂`. -/
  | append (e₁ e₂ : StrExpr)
deriving DecidableEq, Repr

/-- Evaluate a closed integer expression (unbound variables default to `0`). -/
@[expose, simp] def IntExpr.eval : IntExpr → ℤ
  | .lit n => n
  | .var _ => 0
  | .add e₁ e₂ => e₁.eval + e₂.eval
  | .sub e₁ e₂ => e₁.eval - e₂.eval
  | .mul e₁ e₂ => e₁.eval * e₂.eval

/-- Substitute integer `n` for variable `v` in an integer expression. -/
@[expose, simp] def IntExpr.subst (v : VVar) (n : ℤ) : IntExpr → IntExpr
  | .lit m => .lit m
  | .var w => if w = v then .lit n else .var w
  | .add e₁ e₂ => .add (e₁.subst v n) (e₂.subst v n)
  | .sub e₁ e₂ => .sub (e₁.subst v n) (e₂.subst v n)
  | .mul e₁ e₂ => .mul (e₁.subst v n) (e₂.subst v n)

/-- Single decimal digit formatted as a string. -/
@[expose] def digitStr : ℕ → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"

/-- Fuel-bounded base-10 decimal formatting for natural numbers (kernel-reducible under
Lean 4's `module` system). -/
@[expose] def natToDecimalAux : ℕ → ℕ → String
  | 0, _ => ""
  | fuel + 1, n =>
    if n < 10 then digitStr n
    else natToDecimalAux fuel (n / 10) ++ digitStr (n % 10)

/-- Kernel-reducible decimal formatting of an integer. -/
@[expose] def intToDecimal : ℤ → String
  | Int.ofNat n => natToDecimalAux (n + 1) n
  | Int.negSucc n => "-" ++ natToDecimalAux (n + 2) (n + 1)

/-- Evaluate a closed string expression (unbound variables default to `""`). -/
@[expose, simp] def StrExpr.eval : StrExpr → String
  | .lit s => s
  | .var _ => ""
  | .showInt e => intToDecimal e.eval
  | .append e₁ e₂ => e₁.eval ++ e₂.eval

/-- Substitute integer `n` for variable `v` inside a string expression. -/
@[expose, simp] def StrExpr.substInt (v : VVar) (n : ℤ) : StrExpr → StrExpr
  | .lit s => .lit s
  | .var w => .var w
  | .showInt e => .showInt (e.subst v n)
  | .append e₁ e₂ => .append (e₁.substInt v n) (e₂.substInt v n)

/-- Substitute string `s` for variable `v` inside a string expression. -/
@[expose, simp] def StrExpr.substStr (v : VVar) (s : String) : StrExpr → StrExpr
  | .lit t => .lit t
  | .var w => if w = v then .lit s else .var w
  | .showInt e => .showInt e
  | .append e₁ e₂ => .append (e₁.substStr v s) (e₂.substStr v s)

/-- Runtime sharing mode for a shared reference cell (`share`, `shareL`, `shareR`). -/
inductive ShareMode : Type where
  /-- Both threads hold unlocked `usage` handles (`share`). -/
  | both
  /-- Left thread currently holds the taken `usageL` lock (`shareL`). -/
  | left
  /-- Right thread currently holds the taken `usageL` lock (`shareR`). -/
  | right
deriving DecidableEq, Repr

/-- Core CLASS processes covering linear sessions, base values, `println`, affine sessions,
shared mutable cells, and replicated exponential sessions (`arXiv:2505.20848`, §1.1–§1.6). -/
inductive Process : Type where
  /-- Terminated inaction process `()` / `0`. -/
  | zero
  /-- Parallel composition `par { P || Q }` (Mix). -/
  | par (p q : Process)
  /-- Session composition `cut { P | x : ~A | Q }` (`p` has `x : A`, `q` has `x : ~A`). -/
  | cut (x : Chan) (a : SessTy) (p q : Process)
  /-- Linear forwarder `fwd x y`. -/
  | fwd (x y : Chan)
  /-- Observable print action `println(msg); P`. -/
  | println (msg : StrExpr) (p : Process)
  /-- Session closing `close x`. -/
  | close (x : Chan)
  /-- Session waiting `wait x; P`. -/
  | wait (x : Chan) (p : Process)
  /-- Linear integer value producer on `x : lint`. -/
  | valInt (x : Chan) (e : IntExpr)
  /-- Linear integer value consumer on `x : ~lint`, binding `v` in `p`. -/
  | letInt (x : Chan) (v : VVar) (p : Process)
  /-- Linear string value producer on `x : lstring`. -/
  | valStr (x : Chan) (e : StrExpr)
  /-- Linear string value consumer on `x : ~lstring`, binding `v` in `p`. -/
  | letStr (x : Chan) (v : VVar) (p : Process)
  /-- Bound output `send x (y. P); Q`. -/
  | send (x y : Chan) (p q : Process)
  /-- Input `recv x(y); P`. -/
  | recv (x y : Chan) (p : Process)
  /-- Internal choice `#lbl x; P`. -/
  | select (x : Chan) (lbl : String) (p : Process)
  /-- External offer `case x of { | #l_i : P_i }`. -/
  | offer (x : Chan) (branches : List (String × Process))
  /-- Affine promotion `affine_{env} x; P` (`main.tex:377`), recording ambient discardable
  channels (`true` = co-affine `discard`, `false` = cell `drop`). -/
  | affine (x : Chan) (env : List (Chan × Bool)) (p : Process)
  /-- Co-affine use `use x; P`. -/
  | use (x : Chan) (p : Process)
  /-- Co-affine disposal `discard x`. -/
  | discard (x : Chan)
  /-- Full reference cell `cell x (y. P)`. -/
  | cell (x y : Chan) (p : Process)
  /-- Empty (taken) reference cell `empty x`. -/
  | empty (x : Chan)
  /-- Linear cell move-out `take x(y); P`. -/
  | take (x y : Chan) (p : Process)
  /-- Linear cell move-in `put x (y. P); Q`. -/
  | put (x y : Chan) (p q : Process)
  /-- Cell handle release `drop x`. -/
  | drop (x : Chan)
  /-- Cell reference sharing `share` / `shareL` / `shareR`. -/
  | share (mode : ShareMode) (x : Chan) (p q : Process)
  /-- Replicated server `!x(y); P`. -/
  | bang (x y : Chan) (p : Process)
  /-- Replicated call `call x(y); P`. -/
  | call (x y : Chan) (p : Process)
  /-- Exponential contraction sharing `x : ?A` across `p` and `q`. -/
  | shareExp (x : Chan) (p q : Process)
  /-- Exponential weakening discarding unused `x : ?A`. -/
  | weaken (x : Chan) (p : Process)
deriving Repr

/-- Sugar `letc c : A { P }; Q` defined identically to `cut { P | c : ~A | Q }` (§1.2). -/
abbrev Process.letc (c : Chan) (a : SessTy) (p q : Process) : Process :=
  .cut c a p q

/-- Apply a channel bijection `σ : Equiv.Perm Chan` structurally to all channel names in `P`. -/
@[expose, simp] def Process.perm (σ : Equiv.Perm Chan) : Process → Process
  | .zero => .zero
  | .par p q => .par (p.perm σ) (q.perm σ)
  | .cut x a p q => .cut (σ x) a (p.perm σ) (q.perm σ)
  | .fwd x y => .fwd (σ x) (σ y)
  | .println msg p => .println msg (p.perm σ)
  | .close x => .close (σ x)
  | .wait x p => .wait (σ x) (p.perm σ)
  | .valInt x e => .valInt (σ x) e
  | .letInt x v p => .letInt (σ x) v (p.perm σ)
  | .valStr x e => .valStr (σ x) e
  | .letStr x v p => .letStr (σ x) v (p.perm σ)
  | .send x y p q => .send (σ x) (σ y) (p.perm σ) (q.perm σ)
  | .recv x y p => .recv (σ x) (σ y) (p.perm σ)
  | .select x lbl p => .select (σ x) lbl (p.perm σ)
  | .offer x bs => .offer (σ x) (permBranches σ bs)
  | .affine x env p => .affine (σ x) (env.map (fun e ↦ (σ e.1, e.2))) (p.perm σ)
  | .use x p => .use (σ x) (p.perm σ)
  | .discard x => .discard (σ x)
  | .cell x y p => .cell (σ x) (σ y) (p.perm σ)
  | .empty x => .empty (σ x)
  | .take x y p => .take (σ x) (σ y) (p.perm σ)
  | .put x y p q => .put (σ x) (σ y) (p.perm σ) (q.perm σ)
  | .drop x => .drop (σ x)
  | .share m x p q => .share m (σ x) (p.perm σ) (q.perm σ)
  | .bang x y p => .bang (σ x) (σ y) (p.perm σ)
  | .call x y p => .call (σ x) (σ y) (p.perm σ)
  | .shareExp x p q => .shareExp (σ x) (p.perm σ) (q.perm σ)
  | .weaken x p => .weaken (σ x) (p.perm σ)
where
  /-- Pointwise channel permutation on offer branches. -/
  permBranches (σ : Equiv.Perm Chan) : List (String × Process) → List (String × Process)
    | [] => []
    | (lbl, p) :: rest => (lbl, p.perm σ) :: permBranches σ rest

/-- Pointwise `permBranches` equals `List.map`. -/
theorem Process.permBranches_eq_map (σ : Equiv.Perm Chan) (bs : List (String × Process)) :
    Process.perm.permBranches σ bs = bs.map (fun p ↦ (p.1, p.2.perm σ)) := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simp [Process.perm.permBranches, ih]

/-- Substitute integer `n` for value variable `v` in `P` (respecting `letInt` shadowing). -/
@[expose, simp] def Process.substInt (v : VVar) (n : ℤ) : Process → Process
  | .zero => .zero
  | .par p q => .par (p.substInt v n) (q.substInt v n)
  | .cut x a p q => .cut x a (p.substInt v n) (q.substInt v n)
  | .fwd x y => .fwd x y
  | .println msg p => .println (msg.substInt v n) (p.substInt v n)
  | .close x => .close x
  | .wait x p => .wait x (p.substInt v n)
  | .valInt x e => .valInt x (e.subst v n)
  | .letInt x w p => if w = v then .letInt x w p else .letInt x w (p.substInt v n)
  | .valStr x e => .valStr x (e.substInt v n)
  | .letStr x w p => .letStr x w (p.substInt v n)
  | .send x y p q => .send x y (p.substInt v n) (q.substInt v n)
  | .recv x y p => .recv x y (p.substInt v n)
  | .select x lbl p => .select x lbl (p.substInt v n)
  | .offer x bs => .offer x (substIntBranches v n bs)
  | .affine x env p => .affine x env (p.substInt v n)
  | .use x p => .use x (p.substInt v n)
  | .discard x => .discard x
  | .cell x y p => .cell x y (p.substInt v n)
  | .empty x => .empty x
  | .take x y p => .take x y (p.substInt v n)
  | .put x y p q => .put x y (p.substInt v n) (q.substInt v n)
  | .drop x => .drop x
  | .share m x p q => .share m x (p.substInt v n) (q.substInt v n)
  | .bang x y p => .bang x y (p.substInt v n)
  | .call x y p => .call x y (p.substInt v n)
  | .shareExp x p q => .shareExp x (p.substInt v n) (q.substInt v n)
  | .weaken x p => .weaken x (p.substInt v n)
where
  /-- Pointwise integer substitution on offer branches. -/
  substIntBranches (v : VVar) (n : ℤ) : List (String × Process) → List (String × Process)
    | [] => []
    | (lbl, p) :: rest => (lbl, p.substInt v n) :: substIntBranches v n rest

/-- Pointwise `substIntBranches` equals `List.map`. -/
theorem Process.substIntBranches_eq_map (v : VVar) (n : ℤ) (bs : List (String × Process)) :
    Process.substInt.substIntBranches v n bs = bs.map (fun p ↦ (p.1, p.2.substInt v n)) := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simp [Process.substInt.substIntBranches, ih]

/-- Substitute string `s` for value variable `v` in `P` (respecting `letStr` shadowing). -/
@[expose, simp] def Process.substStr (v : VVar) (s : String) : Process → Process
  | .zero => .zero
  | .par p q => .par (p.substStr v s) (q.substStr v s)
  | .cut x a p q => .cut x a (p.substStr v s) (q.substStr v s)
  | .fwd x y => .fwd x y
  | .println msg p => .println (msg.substStr v s) (p.substStr v s)
  | .close x => .close x
  | .wait x p => .wait x (p.substStr v s)
  | .valInt x e => .valInt x e
  | .letInt x w p => .letInt x w (p.substStr v s)
  | .valStr x e => .valStr x (e.substStr v s)
  | .letStr x w p => if w = v then .letStr x w p else .letStr x w (p.substStr v s)
  | .send x y p q => .send x y (p.substStr v s) (q.substStr v s)
  | .recv x y p => .recv x y (p.substStr v s)
  | .select x lbl p => .select x lbl (p.substStr v s)
  | .offer x bs => .offer x (substStrBranches v s bs)
  | .affine x env p => .affine x env (p.substStr v s)
  | .use x p => .use x (p.substStr v s)
  | .discard x => .discard x
  | .cell x y p => .cell x y (p.substStr v s)
  | .empty x => .empty x
  | .take x y p => .take x y (p.substStr v s)
  | .put x y p q => .put x y (p.substStr v s) (q.substStr v s)
  | .drop x => .drop x
  | .share m x p q => .share m x (p.substStr v s) (q.substStr v s)
  | .bang x y p => .bang x y (p.substStr v s)
  | .call x y p => .call x y (p.substStr v s)
  | .shareExp x p q => .shareExp x (p.substStr v s) (q.substStr v s)
  | .weaken x p => .weaken x (p.substStr v s)
where
  /-- Pointwise string substitution on offer branches. -/
  substStrBranches (v : VVar) (s : String) : List (String × Process) → List (String × Process)
    | [] => []
    | (lbl, p) :: rest => (lbl, p.substStr v s) :: substStrBranches v s rest

/-- Pointwise `substStrBranches` equals `List.map`. -/
theorem Process.substStrBranches_eq_map (v : VVar) (s : String) (bs : List (String × Process)) :
    Process.substStr.substStrBranches v s bs = bs.map (fun p ↦ (p.1, p.2.substStr v s)) := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simp [Process.substStr.substStrBranches, ih]

/-- Finite set of all channel names (free or bound) occurring in `P`. -/
@[expose, simp] def Process.allChans : Process → Finset Chan
  | .zero => ∅
  | .par p q => p.allChans ∪ q.allChans
  | .cut x _ p q => insert x (p.allChans ∪ q.allChans)
  | .fwd x y => {x, y}
  | .println _ p => p.allChans
  | .close x | .valInt x _ | .valStr x _ | .discard x | .empty x | .drop x => {x}
  | .wait x p | .letInt x _ p | .letStr x _ p | .select x _ p
  | .use x p | .weaken x p => insert x p.allChans
  | .affine x env p => insert x (p.allChans ∪ (env.map Prod.fst).toFinset)
  | .send x y p q | .put x y p q => insert x (insert y (p.allChans ∪ q.allChans))
  | .recv x y p | .cell x y p | .take x y p | .bang x y p | .call x y p =>
      insert x (insert y p.allChans)
  | .offer x bs => insert x (allChansBranches bs)
  | .share _ x p q | .shareExp x p q => insert x (p.allChans ∪ q.allChans)
where
  /-- Union of all channel names across offer branches. -/
  allChansBranches : List (String × Process) → Finset Chan
    | [] => ∅
    | (_, p) :: rest => p.allChans ∪ allChansBranches rest

/-- Finite set of free channel names occurring in `P`. -/
@[expose, simp] def Process.freeChans : Process → Finset Chan
  | .zero => ∅
  | .par p q => p.freeChans ∪ q.freeChans
  | .cut x _ p q => p.freeChans.erase x ∪ q.freeChans.erase x
  | .fwd x y => {x, y}
  | .println _ p => p.freeChans
  | .close x | .valInt x _ | .valStr x _ | .discard x | .empty x | .drop x => {x}
  | .wait x p | .letInt x _ p | .letStr x _ p | .select x _ p
  | .affine x _ p | .use x p | .weaken x p => insert x p.freeChans
  | .send x y p q | .put x y p q => insert x (p.freeChans.erase y ∪ q.freeChans)
  | .recv x y p | .cell x y p | .take x y p | .bang x y p | .call x y p =>
      insert x (p.freeChans.erase y)
  | .offer x bs => insert x (freeChansBranches bs)
  | .share _ x p q | .shareExp x p q => insert x (p.freeChans ∪ q.freeChans)
where
  /-- Union of free channel names across offer branches. -/
  freeChansBranches : List (String × Process) → Finset Chan
    | [] => ∅
    | (_, p) :: rest => p.freeChans ∪ freeChansBranches rest

/-- Pick a fresh channel strictly larger than every channel in `s`. -/
@[expose] def freshChan (s : Finset Chan) : Chan :=
  s.sup id + 1

/-- `freshChan s` does not belong to `s`. -/
theorem freshChan_not_mem (s : Finset Chan) : freshChan s ∉ s := fun hmem ↦
  Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) hmem)

/-- Structural weight of a CLASS process, strictly decreasing under every linear, affine, and
shared-cell reduction step. -/
@[expose, simp] def Process.weight : Process → ℕ
  | .zero => 1
  | .par p q => p.weight + q.weight
  | .cut _ _ p q => 1 + p.weight + q.weight
  | .fwd _ _ => 6
  | .println _ p => 1 + p.weight
  | .close _ => 3
  | .wait _ p => 3 + p.weight
  | .valInt _ _ => 3
  | .letInt _ _ p => 3 + p.weight
  | .valStr _ _ => 3
  | .letStr _ _ p => 3 + p.weight
  | .send _ _ p q => 4 + p.weight + q.weight
  | .recv _ _ p => 4 + p.weight
  | .select _ _ p => 3 + p.weight
  | .offer _ bs => 3 + weightBranches bs
  | .affine _ _ p => 4 + p.weight
  | .use _ p => 3 + p.weight
  | .discard _ => 3
  | .cell _ _ p => 6 + p.weight
  | .empty _ => 3
  | .take _ _ p => 6 + p.weight
  | .put _ _ p q => 6 + p.weight + q.weight
  | .drop _ => 3
  | .share _ _ p q => 3 + p.weight + q.weight
  | .bang _ _ p => 3 + p.weight
  | .call _ _ p => 3 + p.weight
  | .shareExp _ p q => 3 + p.weight + q.weight
  | .weaken _ p => 3 + p.weight
where
  /-- Sum of structural weights across offer branches. -/
  weightBranches : List (String × Process) → ℕ
    | [] => 0
    | (_, p) :: rest => p.weight + weightBranches rest

/-- Every branch process in `ps` has weight at most `weightBranches ps`. -/
theorem Process.weight_le_weightBranches_of_mem {lbl : String} {q : Process}
    {ps : List (String × Process)} (hmem : (lbl, q) ∈ ps) :
    q.weight ≤ Process.weight.weightBranches ps := by
  induction ps with
  | nil => simp at hmem
  | cons pr rest ih =>
    rcases pr with ⟨l', r'⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead; simp only [Process.weight.weightBranches]; omega
    · simp only [Process.weight.weightBranches]; have := ih htail; omega

/-- Permuting channel names preserves process weight. -/
@[simp]
theorem Process.weight_perm (σ : Equiv.Perm Chan) (p : Process) :
    (p.perm σ).weight = p.weight := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.weight.weightBranches (Process.perm.permBranches σ bs) =
        Process.weight.weightBranches bs)
      (motive_3 := fun pr ↦ (pr.2.perm σ).weight = pr.2.weight) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.perm, Process.weight, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.perm, Process.weight, ih]
  | offer _ _ ihbs =>
    simp [Process.perm, Process.weight, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, Process.weight.weightBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Integer value substitution preserves process weight. -/
@[simp]
theorem Process.weight_substInt (v : VVar) (n : ℤ) (p : Process) :
    (p.substInt v n).weight = p.weight := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.weight.weightBranches
        (Process.substInt.substIntBranches v n bs) = Process.weight.weightBranches bs)
      (motive_3 := fun pr ↦ (pr.2.substInt v n).weight = pr.2.weight) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | letInt x w body ih =>
    by_cases h : w = v <;> simp [Process.substInt, Process.weight, h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.substInt, Process.weight, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.substInt, Process.weight, ih]
  | offer _ _ ihbs =>
    simp [Process.substInt, Process.weight, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.substInt.substIntBranches, Process.weight.weightBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- String value substitution preserves process weight. -/
@[simp]
theorem Process.weight_substStr (v : VVar) (s : String) (p : Process) :
    (p.substStr v s).weight = p.weight := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.weight.weightBranches
        (Process.substStr.substStrBranches v s bs) = Process.weight.weightBranches bs)
      (motive_3 := fun pr ↦ (pr.2.substStr v s).weight = pr.2.weight) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | letStr x w body ih =>
    by_cases h : w = v <;> simp [Process.substStr, Process.weight, h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.substStr, Process.weight, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.substStr, Process.weight, ih]
  | offer _ _ ihbs =>
    simp [Process.substStr, Process.weight, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.substStr.substStrBranches, Process.weight.weightBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Count of exponential client usages (`call`, `shareExp`, `weaken`) in `P`. -/
@[expose, simp] def Process.expUses : Process → ℕ
  | .zero | .fwd _ _ | .close _ | .valInt _ _ | .valStr _ _
  | .discard _ | .empty _ | .drop _ => 0
  | .par p q | .cut _ _ p q | .send _ _ p q | .put _ _ p q | .share _ _ p q =>
      p.expUses + q.expUses
  | .println _ p | .wait _ p | .letInt _ _ p | .letStr _ _ p | .recv _ _ p
  | .select _ _ p | .affine _ _ p | .use _ p | .cell _ _ p | .take _ _ p | .bang _ _ p =>
      p.expUses
  | .offer _ bs => expUsesBranches bs
  | .call _ _ p | .weaken _ p => 1 + p.expUses
  | .shareExp _ p q => 1 + p.expUses + q.expUses
where
  /-- Sum of exponential usage counts across offer branches. -/
  expUsesBranches : List (String × Process) → ℕ
    | [] => 0
    | (_, p) :: rest => p.expUses + expUsesBranches rest

/-- Every branch process in `ps` has `expUses` at most `expUsesBranches ps`. -/
theorem Process.expUses_le_expUsesBranches_of_mem {lbl : String} {q : Process}
    {ps : List (String × Process)} (hmem : (lbl, q) ∈ ps) :
    q.expUses ≤ Process.expUses.expUsesBranches ps := by
  induction ps with
  | nil => simp at hmem
  | cons pr rest ih =>
    rcases pr with ⟨l', r'⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead; simp only [Process.expUses.expUsesBranches]; omega
    · simp only [Process.expUses.expUsesBranches]; have := ih htail; omega

/-- Permuting channel names preserves `expUses`. -/
@[simp]
theorem Process.expUses_perm (σ : Equiv.Perm Chan) (p : Process) :
    (p.perm σ).expUses = p.expUses := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.expUses.expUsesBranches (Process.perm.permBranches σ bs) =
        Process.expUses.expUsesBranches bs)
      (motive_3 := fun pr ↦ (pr.2.perm σ).expUses = pr.2.expUses) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.perm, Process.expUses, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.perm, Process.expUses, ih]
  | offer _ _ ihbs =>
    simp [Process.perm, Process.expUses, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, Process.expUses.expUsesBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Integer substitution preserves `expUses`. -/
@[simp]
theorem Process.expUses_substInt (v : VVar) (n : ℤ) (p : Process) :
    (p.substInt v n).expUses = p.expUses := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.expUses.expUsesBranches
        (Process.substInt.substIntBranches v n bs) = Process.expUses.expUsesBranches bs)
      (motive_3 := fun pr ↦ (pr.2.substInt v n).expUses = pr.2.expUses) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | letInt x w body ih =>
    by_cases h : w = v <;> simp [Process.substInt, Process.expUses, h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.substInt, Process.expUses, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.substInt, Process.expUses, ih]
  | offer _ _ ihbs =>
    simp [Process.substInt, Process.expUses, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.substInt.substIntBranches, Process.expUses.expUsesBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- String substitution preserves `expUses`. -/
@[simp]
theorem Process.expUses_substStr (v : VVar) (s : String) (p : Process) :
    (p.substStr v s).expUses = p.expUses := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.expUses.expUsesBranches
        (Process.substStr.substStrBranches v s bs) = Process.expUses.expUsesBranches bs)
      (motive_3 := fun pr ↦ (pr.2.substStr v s).expUses = pr.2.expUses) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ => rfl
  | letStr x w body ih =>
    by_cases h : w = v <;> simp [Process.substStr, Process.expUses, h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Process.substStr, Process.expUses, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Process.substStr, Process.expUses, ih]
  | offer _ _ ihbs =>
    simp [Process.substStr, Process.expUses, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.substStr.substStrBranches, Process.expUses.expUsesBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- A process satisfies `FirstOrderExp` if every replicated server body `!x(y); P` contains no
exponential client calls (`P.expUses = 0`). This holds for all linear + shared-state processes
and all first-order replicated servers such as `rserver` in §1.3. -/
@[expose, simp] def Process.FirstOrderExp : Process → Prop
  | .zero | .fwd _ _ | .close _ | .valInt _ _ | .valStr _ _
  | .discard _ | .empty _ | .drop _ => True
  | .par p q | .cut _ _ p q | .send _ _ p q | .put _ _ p q
  | .share _ _ p q | .shareExp _ p q => p.FirstOrderExp ∧ q.FirstOrderExp
  | .println _ p | .wait _ p | .letInt _ _ p | .letStr _ _ p | .recv _ _ p
  | .select _ _ p | .affine _ _ p | .use _ p | .cell _ _ p | .take _ _ p
  | .call _ _ p | .weaken _ p => p.FirstOrderExp
  | .offer _ bs => firstOrderExpBranches bs
  | .bang _ _ p => p.expUses = 0 ∧ p.FirstOrderExp
where
  /-- Pointwise `FirstOrderExp` conjunction across offer branches. -/
  firstOrderExpBranches : List (String × Process) → Prop
    | [] => True
    | (_, p) :: rest => p.FirstOrderExp ∧ firstOrderExpBranches rest

/-- Every branch process in `ps` satisfies `FirstOrderExp` when `firstOrderExpBranches ps` holds. -/
theorem Process.firstOrderExp_of_mem_branches {lbl : String} {q : Process}
    {ps : List (String × Process)} (hmem : (lbl, q) ∈ ps)
    (hfo : Process.FirstOrderExp.firstOrderExpBranches ps) :
    q.FirstOrderExp := by
  induction ps with
  | nil => simp at hmem
  | cons pr rest ih =>
    rcases pr with ⟨l', r'⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead; exact hfo.1
    · exact ih htail hfo.2

/-- Permuting channels preserves `FirstOrderExp`. -/
theorem Process.FirstOrderExp.perm {p : Process} (σ : Equiv.Perm Chan) (h : p.FirstOrderExp) :
    (p.perm σ).FirstOrderExp := by
  revert h
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.FirstOrderExp.firstOrderExpBranches bs →
        Process.FirstOrderExp.firstOrderExpBranches (Process.perm.permBranches σ bs))
      (motive_3 := fun pr ↦ pr.2.FirstOrderExp → (pr.2.perm σ).FirstOrderExp) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    intro _; trivial
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    intro h; exact ⟨ihp h.1, ihq h.2⟩
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | call _ _ _ ih | weaken _ _ ih =>
    intro h; exact ih h
  | offer _ _ ihbs => intro h; exact ihbs h
  | bang _ _ _ ih =>
    intro h; exact ⟨by simpa [Process.expUses_perm] using h.1, ih h.2⟩
  | nil => trivial
  | cons pr rest ihpr ihrest =>
    cases pr
    rename_i h
    exact ⟨ihpr h.1, ihrest h.2⟩
  | mk _ _ ihp =>
    rename_i h
    exact ihp h

/-- Integer substitution preserves `FirstOrderExp`. -/
theorem Process.FirstOrderExp.substInt {p : Process} (v : VVar) (n : ℤ) (h : p.FirstOrderExp) :
    (p.substInt v n).FirstOrderExp := by
  revert h
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.FirstOrderExp.firstOrderExpBranches bs →
        Process.FirstOrderExp.firstOrderExpBranches
          (Process.substInt.substIntBranches v n bs))
      (motive_3 := fun pr ↦ pr.2.FirstOrderExp → (pr.2.substInt v n).FirstOrderExp) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    intro _; trivial
  | letInt _ w _ ih =>
    intro h
    dsimp only [Process.substInt]
    split_ifs
    · exact h
    · exact ih h
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    intro h; exact ⟨ihp h.1, ihq h.2⟩
  | println _ _ ih | wait _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | call _ _ _ ih | weaken _ _ ih =>
    intro h; exact ih h
  | offer _ _ ihbs => intro h; exact ihbs h
  | bang _ _ _ ih =>
    intro h; exact ⟨by simpa [Process.expUses_substInt] using h.1, ih h.2⟩
  | nil => trivial
  | cons pr rest ihpr ihrest =>
    cases pr
    rename_i h
    exact ⟨ihpr h.1, ihrest h.2⟩
  | mk _ _ ihp =>
    rename_i h
    exact ihp h

/-- String substitution preserves `FirstOrderExp`. -/
theorem Process.FirstOrderExp.substStr {p : Process} (v : VVar) (s : String) (h : p.FirstOrderExp) :
    (p.substStr v s).FirstOrderExp := by
  revert h
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.FirstOrderExp.firstOrderExpBranches bs →
        Process.FirstOrderExp.firstOrderExpBranches
          (Process.substStr.substStrBranches v s bs))
      (motive_3 := fun pr ↦ pr.2.FirstOrderExp → (pr.2.substStr v s).FirstOrderExp) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    intro _; trivial
  | letStr _ w _ ih =>
    intro h
    dsimp only [Process.substStr]
    split_ifs
    · exact h
    · exact ih h
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    intro h; exact ⟨ihp h.1, ihq h.2⟩
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | call _ _ _ ih | weaken _ _ ih =>
    intro h; exact ih h
  | offer _ _ ihbs => intro h; exact ihbs h
  | bang _ _ _ ih =>
    intro h; exact ⟨by simpa [Process.expUses_substStr] using h.1, ih h.2⟩
  | nil => trivial
  | cons pr rest ihpr ihrest =>
    cases pr
    rename_i h
    exact ⟨ihpr h.1, ihrest h.2⟩
  | mk _ _ ihp =>
    rename_i h
    exact ihp h

/-! ### Typing Contexts and CLASS Typing Judgment -/

/-- A CLASS typing context is a multiset of channel-type bindings `x : A`. -/
abbrev LCtx : Type := Multiset (Chan × SessTy)

/-- Multiset of channel names bound in `Γ`. -/
@[expose] def LCtx.chans (Γ : LCtx) : Multiset Chan :=
  Γ.map Prod.fst

/-- Two typing contexts bind disjoint sets of channels. -/
def LCtx.Disjoint (Γ₁ Γ₂ : LCtx) : Prop :=
  ∀ c, c ∈ Γ₁.chans → c ∉ Γ₂.chans

/-- Extract non-membership from `LCtx.Disjoint`. -/
theorem LCtx.Disjoint.not_mem_right {Γ₁ Γ₂ : LCtx} (h : LCtx.Disjoint Γ₁ Γ₂) {c : Chan}
    (hc : c ∈ Γ₁.chans) : c ∉ Γ₂.chans :=
  h c hc

/-- Construct `LCtx.Disjoint` from a channel non-membership condition. -/
theorem LCtx.Disjoint.mk {Γ₁ Γ₂ : LCtx} (h : ∀ c, c ∈ Γ₁.chans → c ∉ Γ₂.chans) :
    LCtx.Disjoint Γ₁ Γ₂ :=
  h

/-- Apply a channel permutation to a typing context. -/
@[expose] def LCtx.mapChans (σ : Equiv.Perm Chan) (Γ : LCtx) : LCtx :=
  Γ.map (fun p ↦ (σ p.1, p.2))

@[simp]
theorem LCtx.chans_zero : LCtx.chans 0 = 0 := rfl

/-- Channel names of a singleton typing context. -/
@[simp]
theorem LCtx.chans_singleton (x : Chan) (a : SessTy) :
    LCtx.chans {(x, a)} = {x} := rfl

@[simp]
theorem LCtx.chans_cons (x : Chan) (a : SessTy) (Γ : LCtx) :
    LCtx.chans ((x, a) ::ₘ Γ) = x ::ₘ Γ.chans :=
  Multiset.map_cons _ _ _

@[simp]
theorem LCtx.chans_add (Γ₁ Γ₂ : LCtx) :
    LCtx.chans (Γ₁ + Γ₂) = Γ₁.chans + Γ₂.chans :=
  Multiset.map_add _ _ _

@[simp]
theorem LCtx.mapChans_zero (σ : Equiv.Perm Chan) : LCtx.mapChans σ 0 = 0 := rfl

@[simp]
theorem LCtx.mapChans_cons (σ : Equiv.Perm Chan) (x : Chan) (a : SessTy) (Γ : LCtx) :
    LCtx.mapChans σ ((x, a) ::ₘ Γ) = (σ x, a) ::ₘ LCtx.mapChans σ Γ :=
  Multiset.map_cons _ _ _

@[simp]
theorem LCtx.mapChans_add (σ : Equiv.Perm Chan) (Γ₁ Γ₂ : LCtx) :
    LCtx.mapChans σ (Γ₁ + Γ₂) = LCtx.mapChans σ Γ₁ + LCtx.mapChans σ Γ₂ :=
  Multiset.map_add _ _ _

/-- Membership of a channel in `mapChans σ Γ`. -/
theorem LCtx.mem_chans_mapChans {σ : Equiv.Perm Chan} {Γ : LCtx} {c : Chan} :
    c ∈ (LCtx.mapChans σ Γ).chans ↔ σ.symm c ∈ Γ.chans := by
  simp only [LCtx.chans, LCtx.mapChans, Multiset.mem_map]
  constructor
  · rintro ⟨⟨x, a⟩, ⟨⟨y, b⟩, hy, hxy⟩, rfl⟩
    have hx : σ y = x := congrArg Prod.fst hxy
    refine ⟨(y, b), hy, ?_⟩
    simp [← hx]
  · rintro ⟨⟨y, b⟩, hy, hyc⟩
    refine ⟨(σ y, b), ⟨(y, b), hy, rfl⟩, ?_⟩
    have hy' : y = σ.symm c := hyc
    simp [hy']

/-- Channel membership under `σ` in `mapChans σ Γ`. -/
theorem LCtx.mem_chans_mapChans_apply {σ : Equiv.Perm Chan} {Γ : LCtx} {c : Chan} :
    σ c ∈ (LCtx.mapChans σ Γ).chans ↔ c ∈ Γ.chans := by
  rw [LCtx.mem_chans_mapChans, Equiv.symm_apply_apply]

/-- Swapping two channels absent from `Γ` leaves `Γ` unchanged. -/
theorem LCtx.mapChans_swap_of_not_mem {Γ : LCtx} {x y : Chan}
    (hx : x ∉ Γ.chans) (hy : y ∉ Γ.chans) :
    LCtx.mapChans (Equiv.swap x y) Γ = Γ := by
  unfold LCtx.mapChans
  have hcongr : Γ.map (fun p ↦ (Equiv.swap x y p.1, p.2)) = Γ.map id := by
    refine Multiset.map_congr rfl ?_
    intro p hp
    have hmem : p.1 ∈ Γ.chans := Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    have hne1 : p.1 ≠ x := fun h ↦ hx (h ▸ hmem)
    have hne2 : p.1 ≠ y := fun h ↦ hy (h ▸ hmem)
    cases p
    simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hcongr, Multiset.map_id]

/-- `LCtx.Disjoint` is preserved by channel permutations. -/
theorem LCtx.Disjoint.mapChans {Γ₁ Γ₂ : LCtx} (σ : Equiv.Perm Chan)
    (h : LCtx.Disjoint Γ₁ Γ₂) :
    LCtx.Disjoint (LCtx.mapChans σ Γ₁) (LCtx.mapChans σ Γ₂) := by
  intro c hc₁ hc₂
  rw [LCtx.mem_chans_mapChans] at hc₁ hc₂
  exact h (σ.symm c) hc₁ hc₂

/-- `LCtx.Disjoint` is symmetric. -/
theorem LCtx.Disjoint.symm {Γ₁ Γ₂ : LCtx} (h : LCtx.Disjoint Γ₁ Γ₂) :
    LCtx.Disjoint Γ₂ Γ₁ :=
  fun c hc₂ hc₁ ↦ h c hc₁ hc₂

/-- `LCtx.Disjoint` with empty left context. -/
theorem LCtx.disjoint_zero_left (Γ : LCtx) : LCtx.Disjoint 0 Γ :=
  fun _ h ↦ absurd h (by simp)

/-- `LCtx.Disjoint` with empty right context. -/
theorem LCtx.disjoint_zero_right (Γ : LCtx) : LCtx.Disjoint Γ 0 :=
  fun _ _ h ↦ absurd h (by simp)

/-- `LCtx.Disjoint` over context union on the left. -/
theorem LCtx.disjoint_add_left {Γ₁ Γ₂ Δ : LCtx} :
    LCtx.Disjoint (Γ₁ + Γ₂) Δ ↔ LCtx.Disjoint Γ₁ Δ ∧ LCtx.Disjoint Γ₂ Δ := by
  constructor
  · intro h
    refine ⟨fun c hc ↦ h c ?_, fun c hc ↦ h c ?_⟩
    · simp [hc]
    · simp [hc]
  · rintro ⟨h₁, h₂⟩ c hc
    rw [LCtx.chans_add, Multiset.mem_add] at hc
    rcases hc with hc | hc
    · exact h₁ c hc
    · exact h₂ c hc

/-- `LCtx.Disjoint` over context union on the right. -/
theorem LCtx.disjoint_add_right {Γ Δ₁ Δ₂ : LCtx} :
    LCtx.Disjoint Γ (Δ₁ + Δ₂) ↔ LCtx.Disjoint Γ Δ₁ ∧ LCtx.Disjoint Γ Δ₂ := by
  constructor
  · intro h
    exact ⟨fun c hc₁ hc₂ ↦ h c hc₁ (by simp [hc₂]),
           fun c hc₁ hc₂ ↦ h c hc₁ (by simp [hc₂])⟩
  · rintro ⟨h₁, h₂⟩ c hc hc'
    rw [LCtx.chans_add, Multiset.mem_add] at hc'
    rcases hc' with hc' | hc'
    · exact h₁ c hc hc'
    · exact h₂ c hc hc'

/-- A type is discardable (can be dropped when an enclosing `affine` session is discarded,
matching `main.tex:796, 941`): `coaffine` or `usage` on a disposable payload. -/
inductive IsDiscardableTy : SessTy → Prop where
  /-- Co-affine handles can be discarded via `discard`. -/
  | coaffine (a : SessTy) : IsDiscardableTy (.coaffine a)
  /-- Cell usage handles on disposable payloads can be released via `drop`. -/
  | usage {a : SessTy} (h : a.IsDisposable) : IsDiscardableTy (.usage a.dual)

/-- Every channel in `Γ` has a discardable type (`coaffine`, `usage`, or `quest`). -/
def IsDiscardableCtx (Γ : LCtx) : Prop :=
  ∀ p ∈ Γ, IsDiscardableTy p.2

/-- Extract `IsDiscardableTy` for an element of a discardable context. -/
theorem IsDiscardableCtx.mem {Γ : LCtx} (h : IsDiscardableCtx Γ) {p : Chan × SessTy}
    (hp : p ∈ Γ) : IsDiscardableTy p.2 :=
  h p hp

/-- Construct `IsDiscardableCtx` pointwise. -/
theorem IsDiscardableCtx.mk {Γ : LCtx} (h : ∀ p ∈ Γ, IsDiscardableTy p.2) :
    IsDiscardableCtx Γ :=
  h

/-- Discardability of a context is preserved by channel permutations. -/
theorem IsDiscardableCtx.mapChans {Γ : LCtx} (σ : Equiv.Perm Chan) (h : IsDiscardableCtx Γ) :
    IsDiscardableCtx (LCtx.mapChans σ Γ) := by
  intro p hp
  rw [LCtx.mapChans, Multiset.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact h q hq

/-- Match a disposal annotation list `env : List (Chan × Bool)` to a discardable context `Γ`
(`true` = `coaffine`, `false` = `usage` on a disposable payload). -/
inductive EnvMatchesCtx : List (Chan × Bool) → LCtx → Prop where
  /-- Empty disposal list matches the empty context. -/
  | nil : EnvMatchesCtx [] 0
  /-- Co-affine entry (`true`) matches `(c, coaffine b)`. -/
  | consCoaffine {c : Chan} {b : SessTy} {env : List (Chan × Bool)} {Γ : LCtx} :
      c ∉ Γ.chans → EnvMatchesCtx env Γ →
      EnvMatchesCtx ((c, true) :: env) ((c, .coaffine b) ::ₘ Γ)
  /-- Cell usage entry (`false`) matches `(c, usage b.dual)` for disposable `b`. -/
  | consUsage {c : Chan} {b : SessTy} {env : List (Chan × Bool)} {Γ : LCtx} :
      b.IsDisposable → c ∉ Γ.chans → EnvMatchesCtx env Γ →
      EnvMatchesCtx ((c, false) :: env) ((c, .usage b.dual) ::ₘ Γ)

/-- Build the pure operational disposal process for an affine channel's ambient environment. -/
@[expose, simp] def disposeEnv : List (Chan × Bool) → Process
  | [] => .zero
  | (c, true) :: rest => .par (.discard c) (disposeEnv rest)
  | (c, false) :: rest => .par (.drop c) (disposeEnv rest)

/-- `EnvMatchesCtx` is preserved by channel permutations. -/
theorem EnvMatchesCtx.mapChans {env : List (Chan × Bool)} {Γ : LCtx} (σ : Equiv.Perm Chan)
    (h : EnvMatchesCtx env Γ) :
    EnvMatchesCtx (env.map (fun e ↦ (σ e.1, e.2))) (LCtx.mapChans σ Γ) := by
  induction h with
  | nil => exact .nil
  | consCoaffine hc _ ih =>
    rw [LCtx.mapChans_cons]
    exact .consCoaffine (by simpa [LCtx.mem_chans_mapChans_apply] using hc) ih
  | consUsage hdisp hc _ ih =>
    rw [LCtx.mapChans_cons]
    exact .consUsage hdisp (by simpa [LCtx.mem_chans_mapChans_apply] using hc) ih

/-- Exact weight of `disposeEnv env`: `3 * env.length + 1`. -/
theorem disposeEnv_weight (env : List (Chan × Bool)) :
    (disposeEnv env).weight = 3 * env.length + 1 := by
  induction env with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | mk c b =>
      cases b <;> simp [disposeEnv, Process.weight, ih] <;> omega

/-- Length of `env` equals `Γ.card` whenever `EnvMatchesCtx env Γ`. -/
theorem EnvMatchesCtx.length_eq_card {env : List (Chan × Bool)} {Γ : LCtx}
    (h : EnvMatchesCtx env Γ) : env.length = Multiset.card Γ := by
  induction h with
  | nil => rfl
  | consCoaffine _ _ ih | consUsage _ _ _ ih => simp [ih]

/-- `disposeEnv` uses zero exponential client operations. -/
@[simp]
theorem disposeEnv_expUses (env : List (Chan × Bool)) : (disposeEnv env).expUses = 0 := by
  induction env with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | mk c b => cases b <;> simp [disposeEnv, Process.expUses, ih]

/-- `disposeEnv` is always `FirstOrderExp`. -/
theorem disposeEnv_firstOrderExp (env : List (Chan × Bool)) : (disposeEnv env).FirstOrderExp := by
  induction env with
  | nil => trivial
  | cons e rest ih =>
    cases e with
    | mk c b => cases b <;> exact ⟨trivial, ih⟩

/-- Typing judgment `Typing Γ P` (`Γ ⊢ P`) for the core CLASS calculus. -/
inductive Typing : LCtx → Process → Prop where
  /-- `0 ⊢ ∅` (empty process). -/
  | zero : Typing 0 .zero
  /-- `par { P || Q }` (Mix rule). -/
  | par {Γ₁ Γ₂ : LCtx} {p q : Process} :
      Typing Γ₁ p → Typing Γ₂ q → LCtx.Disjoint Γ₁ Γ₂ →
      Typing (Γ₁ + Γ₂) (.par p q)
  /-- `cut { P | x : ~A | Q }` (linear cut). -/
  | cut {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      Typing ((x, a) ::ₘ Γ₁) p → Typing ((x, a.dual) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing (Γ₁ + Γ₂) (.cut x a p q)
  /-- `fwd x y` (identity / forwarding). -/
  | fwd {x y : Chan} {a : SessTy} :
      x ≠ y → Typing ((x, a) ::ₘ (y, a.dual) ::ₘ 0) (.fwd x y)
  /-- `println(msg); P` preserves the session context. -/
  | println {Γ : LCtx} {msg : StrExpr} {p : Process} :
      Typing Γ p → Typing Γ (.println msg p)
  /-- `close x` (`1`). -/
  | close {x : Chan} : Typing ((x, .close) ::ₘ 0) (.close x)
  /-- `wait x; P` (`⊥`). -/
  | wait {Γ : LCtx} {x : Chan} {p : Process} :
      Typing Γ p → x ∉ Γ.chans → Typing ((x, .wait) ::ₘ Γ) (.wait x p)
  /-- Integer value producer `valInt x e : lint`. -/
  | valInt {x : Chan} {e : IntExpr} : Typing ((x, lintTy) ::ₘ 0) (.valInt x e)
  /-- Integer value consumer `letInt x v P : ~lint`. -/
  | letInt {Γ : LCtx} {x : Chan} {v : VVar} {p : Process} :
      Typing Γ p → x ∉ Γ.chans → Typing ((x, lintTy.dual) ::ₘ Γ) (.letInt x v p)
  /-- String value producer `valStr x e : lstring`. -/
  | valStr {x : Chan} {e : StrExpr} : Typing ((x, lstringTy) ::ₘ 0) (.valStr x e)
  /-- String value consumer `letStr x v P : ~lstring`. -/
  | letStr {Γ : LCtx} {x : Chan} {v : VVar} {p : Process} :
      Typing Γ p → x ∉ Γ.chans → Typing ((x, lstringTy.dual) ::ₘ Γ) (.letStr x v p)
  /-- Bound output `send x (y. P); Q` (`⊗`). -/
  | send {Γ₁ Γ₂ : LCtx} {x y : Chan} {a b : SessTy} {p q : Process} :
      Typing ((y, a) ::ₘ Γ₁) p → Typing ((x, b) ::ₘ Γ₂) q →
      y ∉ Γ₁.chans → x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .send a b) ::ₘ (Γ₁ + Γ₂)) (.send x y p q)
  /-- Input `recv x(y); P` (`⅋`). -/
  | recv {Γ : LCtx} {x y : Chan} {a b : SessTy} {p : Process} :
      Typing ((y, a) ::ₘ (x, b) ::ₘ Γ) p →
      x ≠ y → y ∉ Γ.chans → x ∉ Γ.chans →
      Typing ((x, .recv a b) ::ₘ Γ) (.recv x y p)
  /-- Internal choice `#lbl x; P` (`⊕`). -/
  | select {Γ : LCtx} {x : Chan} {lbl : String} {a : SessTy}
      {bs : List (String × SessTy)} {p : Process} :
      bs.lookup lbl = some a → Typing ((x, a) ::ₘ Γ) p → x ∉ Γ.chans →
      Typing ((x, .choice bs) ::ₘ Γ) (.select x lbl p)
  /-- External offer `case x of { | #l_i : P_i }` (`&`, non-empty distinct labels matching `bs`). -/
  | offer {Γ : LCtx} {x : Chan} {bs : List (String × SessTy)}
      {ps : List (String × Process)} :
      bs ≠ [] → (bs.map Prod.fst).Nodup → ps.map Prod.fst = bs.map Prod.fst →
      (∀ lbl a q, bs.lookup lbl = some a → ps.lookup lbl = some q →
        Typing ((x, a) ::ₘ Γ) q) →
      x ∉ Γ.chans →
      Typing ((x, .offer bs) ::ₘ Γ) (.offer x ps)
  /-- Affine promotion `affine_{env} x; P` (`∧ A`, `main.tex:377`), requiring ambient context
  `Γ` to match the discardable environment `env`. -/
  | affine {Γ : LCtx} {x : Chan} {env : List (Chan × Bool)} {a : SessTy} {p : Process} :
      EnvMatchesCtx env Γ → Typing ((x, a) ::ₘ Γ) p → x ∉ Γ.chans →
      Typing ((x, .affine a) ::ₘ Γ) (.affine x env p)
  /-- Co-affine use `use x; P` (`∨ A`). -/
  | use {Γ : LCtx} {x : Chan} {a : SessTy} {p : Process} :
      Typing ((x, a) ::ₘ Γ) p → x ∉ Γ.chans →
      Typing ((x, .coaffine a) ::ₘ Γ) (.use x p)
  /-- Co-affine disposal `discard x`. -/
  | discard {x : Chan} {a : SessTy} :
      Typing ((x, .coaffine a) ::ₘ 0) (.discard x)
  /-- Full reference cell `cell x (y. P) : state A` (payload `A` must be disposable). -/
  | cell {Γ : LCtx} {x y : Chan} {a : SessTy} {p : Process} :
      a.IsDisposable → Typing ((y, a) ::ₘ Γ) p →
      y ∉ Γ.chans → x ∉ Γ.chans →
      Typing ((x, .state a) ::ₘ Γ) (.cell x y p)
  /-- Empty (taken) reference cell `empty x : stateL A`. -/
  | empty {x : Chan} {a : SessTy} :
      a.IsDisposable → Typing ((x, .stateL a) ::ₘ 0) (.empty x)
  /-- Linear move-out `take x(y); P` transitions `x` from `usage ~A` to `usageL ~A`. -/
  | take {Γ : LCtx} {x y : Chan} {a : SessTy} {p : Process} :
      a.IsDisposable → Typing ((y, a.dual) ::ₘ (x, .usageL a.dual) ::ₘ Γ) p →
      x ≠ y → y ∉ Γ.chans → x ∉ Γ.chans →
      Typing ((x, .usage a.dual) ::ₘ Γ) (.take x y p)
  /-- Linear move-in `put x (y. P); Q` restores `x` from `usageL ~A` to `usage ~A`. -/
  | put {Γ₁ Γ₂ : LCtx} {x y : Chan} {a : SessTy} {p q : Process} :
      a.IsDisposable → Typing ((y, a) ::ₘ Γ₁) p → Typing ((x, .usage a.dual) ::ₘ Γ₂) q →
      y ∉ Γ₁.chans → x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .usageL a.dual) ::ₘ (Γ₁ + Γ₂)) (.put x y p q)
  /-- Reference release `drop x : usage ~A`. -/
  | drop {x : Chan} {a : SessTy} :
      a.IsDisposable → Typing ((x, .usage a.dual) ::ₘ 0) (.drop x)
  /-- Sharing `share x { P || Q }` splits `usage ~A` across two threads with disjoint contexts. -/
  | shareBoth {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      a.IsDisposable →
      Typing ((x, .usage a.dual) ::ₘ Γ₁) p → Typing ((x, .usage a.dual) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .usage a.dual) ::ₘ (Γ₁ + Γ₂)) (.share .both x p q)
  /-- Runtime `shareL x { P || Q }`: left thread holds the cell lock (`usageL`). -/
  | shareLeft {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      a.IsDisposable →
      Typing ((x, .usageL a.dual) ::ₘ Γ₁) p → Typing ((x, .usage a.dual) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .usageL a.dual) ::ₘ (Γ₁ + Γ₂)) (.share .left x p q)
  /-- Runtime `shareR x { P || Q }`: right thread holds the cell lock (`usageL`). -/
  | shareRight {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      a.IsDisposable →
      Typing ((x, .usage a.dual) ::ₘ Γ₁) p → Typing ((x, .usageL a.dual) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .usageL a.dual) ::ₘ (Γ₁ + Γ₂)) (.share .right x p q)
  /-- Replicated server `!x(y); P` (exponential promotion; closed ambient context). -/
  | bang {x y : Chan} {a : SessTy} {p : Process} :
      Typing ((y, a) ::ₘ 0) p →
      Typing ((x, .bang a) ::ₘ 0) (.bang x y p)
  /-- Replicated call `call x(y); P` (dereliction `?A`). -/
  | call {Γ : LCtx} {x y : Chan} {a : SessTy} {p : Process} :
      Typing ((y, a) ::ₘ Γ) p → y ∉ Γ.chans → x ∉ Γ.chans →
      Typing ((x, .quest a) ::ₘ Γ) (.call x y p)
  /-- Exponential contraction sharing `x : ?A`. -/
  | shareExp {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      Typing ((x, .quest a) ::ₘ Γ₁) p → Typing ((x, .quest a) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      Typing ((x, .quest a) ::ₘ (Γ₁ + Γ₂)) (.shareExp x p q)
  /-- Exponential weakening discarding unused `x : ?A`. -/
  | weaken {Γ : LCtx} {x : Chan} {a : SessTy} {p : Process} :
      Typing Γ p → x ∉ Γ.chans →
      Typing ((x, .quest a) ::ₘ Γ) (.weaken x p)

end Papers.arxiv_2505_20848
