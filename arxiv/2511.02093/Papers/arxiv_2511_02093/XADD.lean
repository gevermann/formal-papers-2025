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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extended Algebraic Decision Diagrams (XADDs): Grammar, Reduction, and Pruning

Formalizes the XADD data structure over `m` boolean (`Fin m → Bool`) and `n` real
(`Fin n → ℝ`) variables with `MvPolynomial (Fin n) ℝ` at leaves and decision tests: unary
operations, path partitions, `GetNode`/`ReduceXADD`, ordering, inconsistency and redundancy
pruning, and non-canonicity of XADDs vs. Bryant's canonicity theorem for boolean ADDs.

## Main declarations

* `XTest`, `XADD`, `XTest.eval`, `XADD.eval`, `XADD.nodeCount`, `XADD.scale`, `XADD.neg`,
  `XADD.restrictBool`, `XTest.subst`, `XADD.subst`: grammar, semantics, and unary operations.
* `XPath`, `XPath.holds`, `XADD.leafPaths`, `XADD.internalPaths`, `XADD.nodeFormula`,
  `XADD.existsUnique_leafPath_holds`, `XADD.eval_eq_of_mem_leafPaths`: path partitions.
* `XADD.mkNode`, `XADD.reduce`, `XADD.IsReduced`, `XADD.tests`, `XADD.AllTestsSatisfy`,
  `XADD.IsOrdered`: bottom-up reduction (`GetNode` / `ReduceXADD`), finite test list, and ordering.
* `XPath.IsConsistent`, `XADD.pruneInconsistent`, `XADD.HasNoInconsistentNodes`,
  `XADD.pruneRedundant`, `XADD.HasNoRedundantNodes`, `XADD.hasNoRedundantNodes_pruneRedundant`,
  `XADD.isReduced_pruneRedundant`, `inconsistEqCounterexample`: inconsistency and redundancy
  pruning.
* `xaddNonCanonLeft`, `xaddNonCanonRight`, `xadd_non_canonicity_counterexample`,
  `XADD.IsBooleanADD`, `add_canonical_of_ordered_reduced`: non-canonicity vs. ADD uniqueness.

## Source correspondence

Section 4.1 (`\label{XADD}`, lines 1148–1509: Equation (18) `\label{eq:rho_i}`, Equation (19)
`\label{inconsist}`, Equation (20) `\label{redundant}`, Algorithm 4 `\label{algReduceXADD}`,
Algorithm 5 `\label{algGetNode}`, Algorithm 6 `\label{algPrune}`, Algorithm 7
`\label{algRedundant}`, Figure 7 `\label{fig:path_formula}`, and Figure 8 `\label{fig:canonical}`)
of `arXiv:2511.02093v1` (`ExactSDP-JAIR9.tex`), following lines 1219–1223 rather than the repeated
`$F = \mathit{Poly}$` slip in lines 1214–1215. Proved under standard Lean axioms.

## Formalization Notes

1. **Inconsistent-node implication condition (Section 4.1, Eq. (19) `\eqref{inconsist}`, lines
   1270–1276)**: `\eqref{inconsist}` marks child `F_i^{var}` inconsistent whenever
   `\phi_i \Rightarrow \phi_k` for an ancestor `\phi_k`, firing on valid refinements
   (`inconsistEqCounterexample`). `XADD.HasNoInconsistentNodes` and `XADD.pruneInconsistent` check
   path satisfiability instead.
-/

@[expose] public section

namespace Papers.arxiv_2511_02093

noncomputable section

/-- Classical boolean decision of an arbitrary proposition. -/
def cBool (P : Prop) : Bool := @decide P (Classical.propDecidable P)
theorem cBool_def (P : Prop) : cBool P = @decide P (Classical.propDecidable P) := rfl
@[simp] theorem cBool_eq_true (P : Prop) : cBool P = true ↔ P := by simp [cBool]
@[simp] theorem cBool_eq_false (P : Prop) : cBool P = false ↔ ¬P := by simp [cBool]

/-- Classical conditional expression branching on an arbitrary proposition. -/
def cIte {α : Type*} (P : Prop) (a b : α) : α := @ite α P (Classical.propDecidable P) a b
theorem cIte_def {α : Type*} (P : Prop) (a b : α) :
    cIte P a b = @ite α P (Classical.propDecidable P) a b := rfl
@[simp] theorem cIte_pos {α : Type*} {P : Prop} (h : P) (a b : α) : cIte P a b = a :=
  (@ite_eq_left_iff _ P (Classical.propDecidable P) a b).mpr fun hn ↦ absurd h hn
@[simp] theorem cIte_neg {α : Type*} {P : Prop} (h : ¬P) (a b : α) : cIte P a b = b :=
  (@ite_eq_right_iff _ P (Classical.propDecidable P) a b).mpr fun hp ↦ absurd hp h
/-- `cIte` agrees with `if P then a else b` for any decidable proposition `P`. -/
theorem cIte_eq_ite {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    cIte P a b = if P then a else b := by by_cases h : P <;> simp [h]

/-! ### XADD Grammar, Evaluation, and Unary Operations -/

/-- Atomic decision test `F^{var}` in an XADD over `m` boolean and `n` real variables. -/
inductive XTest (m n : ℕ) : Type
  | boolVar (b : Fin m) : XTest m n
  | polyLe (p : MvPolynomial (Fin n) ℝ) : XTest m n
  | polyGe (p : MvPolynomial (Fin n) ℝ) : XTest m n
  | polyLt (p : MvPolynomial (Fin n) ℝ) : XTest m n

/-- Extended Algebraic Decision Diagram (XADD) with multivariate polynomials at leaves. -/
inductive XADD (m n : ℕ) : Type
  | leaf (p : MvPolynomial (Fin n) ℝ) : XADD m n
  | node (test : XTest m n) (hi lo : XADD m n) : XADD m n

section
variable {m n : ℕ}

/-- Boolean evaluation of an atomic XADD decision test under assignment `(b, x)`. -/
def XTest.eval (t : XTest m n) (b : Fin m → Bool) (x : Fin n → ℝ) : Bool :=
  match t with
  | .boolVar i => b i | .polyLe p => cBool (MvPolynomial.eval x p ≤ 0)
  | .polyGe p => cBool (0 ≤ MvPolynomial.eval x p) | .polyLt p => cBool (MvPolynomial.eval x p < 0)
theorem XTest.eval_def (t : XTest m n) (b : Fin m → Bool) (x : Fin n → ℝ) : t.eval b x =
    match t with
    | .boolVar i => b i | .polyLe p => cBool (MvPolynomial.eval x p ≤ 0)
    | .polyGe p => cBool (0 ≤ MvPolynomial.eval x p)
    | .polyLt p => cBool (MvPolynomial.eval x p < 0) := rfl
@[simp] theorem XTest.eval_boolVar (i : Fin m) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XTest.boolVar i : XTest m n).eval b x = b i := rfl
@[simp] theorem XTest.eval_polyLe (p : MvPolynomial (Fin n) ℝ) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XTest.polyLe p : XTest m n).eval b x = cBool (MvPolynomial.eval x p ≤ 0) := rfl
@[simp] theorem XTest.eval_polyGe (p : MvPolynomial (Fin n) ℝ) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XTest.polyGe p : XTest m n).eval b x = cBool (0 ≤ MvPolynomial.eval x p) := rfl
@[simp] theorem XTest.eval_polyLt (p : MvPolynomial (Fin n) ℝ) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XTest.polyLt p : XTest m n).eval b x = cBool (MvPolynomial.eval x p < 0) := rfl

/-- Recursive evaluation `Val(F, (b, x))` of an XADD `F` at hybrid assignment `(b, x)`. -/
def XADD.eval (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  match F with
  | .leaf p => MvPolynomial.eval x p
  | .node t hi lo => if t.eval b x then hi.eval b x else lo.eval b x
theorem XADD.eval_def (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) : F.eval b x =
    match F with
    | .leaf p => MvPolynomial.eval x p
    | .node t hi lo => if t.eval b x then hi.eval b x else lo.eval b x := by cases F <;> rfl
@[simp] theorem XADD.eval_leaf (p : MvPolynomial (Fin n) ℝ) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XADD.leaf p : XADD m n).eval b x = MvPolynomial.eval x p := rfl
@[simp] theorem XADD.eval_node (t : XTest m n) (hi lo : XADD m n) (b : Fin m → Bool)
    (x : Fin n → ℝ) :
    (XADD.node t hi lo).eval b x = if t.eval b x then hi.eval b x else lo.eval b x := rfl

/-- Total number of nodes (internal decision nodes plus leaves) in an XADD syntax tree. -/
def XADD.nodeCount : XADD m n → ℕ
  | .leaf _ => 1 | .node _ hi lo => 1 + hi.nodeCount + lo.nodeCount
theorem XADD.nodeCount_def (F : XADD m n) : F.nodeCount =
    match F with | .leaf _ => 1 | .node _ hi lo => 1 + hi.nodeCount + lo.nodeCount := by
  cases F <;> rfl
@[simp] theorem XADD.nodeCount_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).nodeCount = 1 := rfl
@[simp] theorem XADD.nodeCount_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).nodeCount = 1 + hi.nodeCount + lo.nodeCount := rfl
/-- Every XADD syntax tree has strictly positive node count. -/
theorem XADD.nodeCount_pos (F : XADD m n) : 0 < F.nodeCount := by cases F <;> simp

/-- Scalar multiplication `c * F` acting on leaf polynomials. -/
def XADD.scale (c : ℝ) : XADD m n → XADD m n
  | .leaf p => .leaf (MvPolynomial.C c * p) | .node t hi lo => .node t (hi.scale c) (lo.scale c)
theorem XADD.scale_def (c : ℝ) (F : XADD m n) : F.scale c = match F with
    | .leaf p => .leaf (MvPolynomial.C c * p)
    | .node t hi lo => .node t (hi.scale c) (lo.scale c) := by cases F <;> rfl
@[simp] theorem XADD.scale_leaf (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).scale c = .leaf (MvPolynomial.C c * p) := rfl
@[simp] theorem XADD.scale_node (c : ℝ) (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).scale c = .node t (hi.scale c) (lo.scale c) := rfl
@[simp] theorem XADD.eval_scale (c : ℝ) (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (F.scale c).eval b x = c * F.eval b x := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ => simp; cases t.eval b x <;> simp [ih₁, ih₂]

/-- Symbolic negation `-F` acting on leaf polynomials. -/
def XADD.neg : XADD m n → XADD m n
  | .leaf p => .leaf (-p) | .node t hi lo => .node t hi.neg lo.neg
theorem XADD.neg_def (F : XADD m n) : F.neg =
    match F with | .leaf p => .leaf (-p) | .node t hi lo => .node t hi.neg lo.neg := by
  cases F <;> rfl
@[simp] theorem XADD.neg_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).neg = .leaf (-p) := rfl
@[simp] theorem XADD.neg_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).neg = .node t hi.neg lo.neg := rfl
@[simp] theorem XADD.eval_neg (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    F.neg.eval b x = -F.eval b x := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ => simp; cases t.eval b x <;> simp [ih₁, ih₂]

/-- Restriction `F|_{b_i = v}` fixing boolean variable `i` to truth value `v`. -/
def XADD.restrictBool (i : Fin m) (v : Bool) : XADD m n → XADD m n
  | .leaf p => .leaf p
  | .node (.boolVar j) hi lo => if j = i then (if v then hi.restrictBool i v else
      lo.restrictBool i v) else .node (.boolVar j) (hi.restrictBool i v) (lo.restrictBool i v)
  | .node t hi lo => .node t (hi.restrictBool i v) (lo.restrictBool i v)
theorem XADD.restrictBool_def (i : Fin m) (v : Bool) (F : XADD m n) : F.restrictBool i v =
    match F with
    | .leaf p => .leaf p
    | .node (.boolVar j) hi lo => if j = i then (if v then hi.restrictBool i v else
        lo.restrictBool i v) else .node (.boolVar j) (hi.restrictBool i v) (lo.restrictBool i v)
    | .node t hi lo => .node t (hi.restrictBool i v) (lo.restrictBool i v) := by
  cases F with | leaf _ => rfl | node t _ _ => cases t <;> rfl
@[simp] theorem XADD.restrictBool_leaf (i : Fin m) (v : Bool) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).restrictBool i v = .leaf p := rfl
@[simp] theorem XADD.restrictBool_node_boolVar (i j : Fin m) (v : Bool) (hi lo : XADD m n) :
    (XADD.node (.boolVar j) hi lo).restrictBool i v = if j = i then (if v then
      hi.restrictBool i v else lo.restrictBool i v)
      else .node (.boolVar j) (hi.restrictBool i v) (lo.restrictBool i v) := rfl
@[simp] theorem XADD.eval_restrictBool (i : Fin m) (v : Bool) (F : XADD m n) (b : Fin m → Bool)
    (x : Fin n → ℝ) : (F.restrictBool i v).eval b x = F.eval (Function.update b i v) x := by
  induction F with
  | leaf _ => simp
  | node t hi lo ih₁ ih₂ => cases t with
    | boolVar j =>
      simp only [restrictBool_node_boolVar, eval_node, XTest.eval_boolVar]
      by_cases hj : j = i
      · subst hj; cases v <;> simp [ih₁, ih₂]
      · simp only [hj, ↓reduceIte, eval_node, XTest.eval_boolVar, Function.update_of_ne hj]
        by_cases hbj : b j = true <;> simp [hbj, ih₁, ih₂]
    | polyLe _ | polyGe _ | polyLt _ =>
      change (XADD.node _ (hi.restrictBool i v) (lo.restrictBool i v)).eval b x = _
      simp only [eval_node, XTest.eval_polyLe, XTest.eval_polyGe, XTest.eval_polyLt]
      split_ifs <;> simp [ih₁, ih₂]

private theorem eval_bind₁_real (σ : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial.eval x (MvPolynomial.bind₁ σ p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (σ i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x σ p

/-- Symbolic polynomial variable substitution `σ` on an atomic decision test. -/
def XTest.subst (σ : Fin n → MvPolynomial (Fin n) ℝ) : XTest m n → XTest m n
  | .boolVar i => .boolVar i | .polyLe p => .polyLe (MvPolynomial.bind₁ σ p)
  | .polyGe p => .polyGe (MvPolynomial.bind₁ σ p) | .polyLt p => .polyLt (MvPolynomial.bind₁ σ p)
theorem XTest.subst_def (σ : Fin n → MvPolynomial (Fin n) ℝ) (t : XTest m n) : t.subst σ =
    match t with
    | .boolVar i => .boolVar i | .polyLe p => .polyLe (MvPolynomial.bind₁ σ p)
    | .polyGe p => .polyGe (MvPolynomial.bind₁ σ p)
    | .polyLt p => .polyLt (MvPolynomial.bind₁ σ p) := by cases t <;> rfl
@[simp] theorem XTest.eval_subst (σ : Fin n → MvPolynomial (Fin n) ℝ) (t : XTest m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    (t.subst σ).eval b x = t.eval b (fun i ↦ MvPolynomial.eval x (σ i)) := by
  cases t <;> simp [XTest.subst, eval_bind₁_real]

/-- Symbolic polynomial variable substitution `σ` acting on decision tests and leaves. -/
def XADD.subst (σ : Fin n → MvPolynomial (Fin n) ℝ) : XADD m n → XADD m n
  | .leaf p => .leaf (MvPolynomial.bind₁ σ p)
  | .node t hi lo => .node (t.subst σ) (hi.subst σ) (lo.subst σ)
theorem XADD.subst_def (σ : Fin n → MvPolynomial (Fin n) ℝ) (F : XADD m n) : F.subst σ =
    match F with
    | .leaf p => .leaf (MvPolynomial.bind₁ σ p)
    | .node t hi lo => .node (t.subst σ) (hi.subst σ) (lo.subst σ) := by cases F <;> rfl
@[simp] theorem XADD.subst_leaf (σ : Fin n → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).subst σ = .leaf (MvPolynomial.bind₁ σ p) := rfl
@[simp] theorem XADD.subst_node (σ : Fin n → MvPolynomial (Fin n) ℝ) (t : XTest m n)
    (hi lo : XADD m n) :
    (XADD.node t hi lo).subst σ = .node (t.subst σ) (hi.subst σ) (lo.subst σ) := rfl
@[simp] theorem XADD.eval_subst (σ : Fin n → MvPolynomial (Fin n) ℝ) (F : XADD m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    (F.subst σ).eval b x = F.eval b (fun i ↦ MvPolynomial.eval x (σ i)) := by
  induction F with
  | leaf _ => simp [eval_bind₁_real]
  | node t _ _ ih₁ ih₂ =>
    simp only [subst_node, eval_node, XTest.eval_subst]
    cases t.eval b (fun i ↦ MvPolynomial.eval x (σ i)) <;> simp [ih₁, ih₂]

/-! ### Paths, Node Formulas, and Path-Partition Equivalence -/

/-- A path in an XADD is a finite sequence of `(test, dec)` branch choices. -/
abbrev XPath (m n : ℕ) : Type := List (XTest m n × Bool)
theorem xPath_def (m n : ℕ) : XPath m n = List (XTest m n × Bool) := rfl

/-- Conjunctive evaluation of a path formula `\bigwedge \rho_i` at assignment `(b, x)`. -/
def XPath.holds (π : XPath m n) (b : Fin m → Bool) (x : Fin n → ℝ) : Bool :=
  π.all fun p ↦ decide (p.1.eval b x = p.2)
theorem XPath.holds_def (π : XPath m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    XPath.holds π b x = π.all fun p ↦ decide (p.1.eval b x = p.2) := rfl
@[simp] theorem XPath.holds_nil (b : Fin m → Bool) (x : Fin n → ℝ) :
    XPath.holds ([] : XPath m n) b x = true := rfl
@[simp] theorem XPath.holds_cons (t : XTest m n) (dec : Bool) (π : XPath m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    XPath.holds ((t, dec) :: π) b x = (decide (t.eval b x = dec) && XPath.holds π b x) := rfl
@[simp] theorem XPath.holds_append (π₁ π₂ : XPath m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    XPath.holds (π₁ ++ π₂) b x = (XPath.holds π₁ b x && XPath.holds π₂ b x) := by
  simp [XPath.holds, List.all_append]

/-- All root-to-leaf path-and-polynomial pairs of an XADD. -/
def XADD.leafPaths : XADD m n → List (XPath m n × MvPolynomial (Fin n) ℝ)
  | .leaf p => [([], p)]
  | .node t hi lo => (hi.leafPaths.map fun e ↦ ((t, true) :: e.1, e.2)) ++
      (lo.leafPaths.map fun e ↦ ((t, false) :: e.1, e.2))
theorem XADD.leafPaths_def (F : XADD m n) : F.leafPaths = match F with
    | .leaf p => [([], p)]
    | .node t hi lo => (hi.leafPaths.map fun e ↦ ((t, true) :: e.1, e.2)) ++
        (lo.leafPaths.map fun e ↦ ((t, false) :: e.1, e.2)) := by cases F <;> rfl
@[simp] theorem XADD.leafPaths_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).leafPaths = [([], p)] := rfl
@[simp] theorem XADD.leafPaths_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).leafPaths = (hi.leafPaths.map fun e ↦ ((t, true) :: e.1, e.2)) ++
      (lo.leafPaths.map fun e ↦ ((t, false) :: e.1, e.2)) := rfl

/-- All root-to-node ancestor paths reaching occurrences of test `target` inside `F`. -/
def XADD.internalPaths (F : XADD m n) (target : XTest m n) : List (XPath m n) :=
  match F with
  | .leaf _ => []
  | .node t hi lo => cIte (t = target) [[]] [] ++
      (hi.internalPaths target).map ((t, true) :: ·) ++
      (lo.internalPaths target).map ((t, false) :: ·)
theorem XADD.internalPaths_def (F : XADD m n) (target : XTest m n) : F.internalPaths target =
    match F with
    | .leaf _ => []
    | .node t hi lo => cIte (t = target) [[]] [] ++
        (hi.internalPaths target).map ((t, true) :: ·) ++
        (lo.internalPaths target).map ((t, false) :: ·) := by cases F <;> rfl
@[simp] theorem XADD.internalPaths_leaf (p : MvPolynomial (Fin n) ℝ) (target : XTest m n) :
    (XADD.leaf p : XADD m n).internalPaths target = [] := rfl
@[simp] theorem XADD.internalPaths_node (t : XTest m n) (hi lo : XADD m n) (target : XTest m n) :
    (XADD.node t hi lo).internalPaths target = cIte (t = target) [[]] [] ++
      (hi.internalPaths target).map ((t, true) :: ·) ++
      (lo.internalPaths target).map ((t, false) :: ·) := rfl

/-- Disjunctive reachability formula `\psi_{target}` for node test `target` in `F`. -/
def XADD.nodeFormula (F : XADD m n) (target : XTest m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    Bool := (F.internalPaths target).any fun π ↦ XPath.holds π b x
theorem XADD.nodeFormula_def (F : XADD m n) (target : XTest m n) (b : Fin m → Bool)
    (x : Fin n → ℝ) :
    F.nodeFormula target b x = (F.internalPaths target).any fun π ↦ XPath.holds π b x := rfl
@[simp] theorem XADD.nodeFormula_leaf (p : MvPolynomial (Fin n) ℝ) (target : XTest m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XADD.leaf p : XADD m n).nodeFormula target b x = false := rfl
@[simp] theorem XADD.nodeFormula_node (t : XTest m n) (hi lo : XADD m n) (target : XTest m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XADD.node t hi lo).nodeFormula target b x = (cBool (t = target) ||
      ((t.eval b x && hi.nodeFormula target b x) ||
        (!t.eval b x && lo.nodeFormula target b x))) := by
  rw [nodeFormula, internalPaths_node]
  simp only [List.any_append, List.any_map, Function.comp_def, XPath.holds_cons]
  have h0 : ((cIte (t = target) [[]] []).any fun π ↦ XPath.holds π b x) = cBool (t = target) := by
    by_cases h : t = target <;> simp [h]
  have hf : ∀ l : List (XPath m n), (l.any fun _ ↦ false) = false :=
    fun l ↦ by induction l <;> simp [*]
  rw [h0]; cases ht : t.eval b x <;> simp [nodeFormula, hf]

/-- Evaluation of `F` agrees with any leaf polynomial whose root-to-leaf path holds at `(b, x)`. -/
theorem XADD.eval_eq_of_mem_leafPaths {F : XADD m n} {π : XPath m n}
    {p : MvPolynomial (Fin n) ℝ} {b : Fin m → Bool} {x : Fin n → ℝ}
    (hmem : (π, p) ∈ F.leafPaths) (hholds : XPath.holds π b x = true) :
    F.eval b x = MvPolynomial.eval x p := by
  induction F generalizing π with
  | leaf q =>
    simp only [leafPaths_leaf, List.mem_singleton, Prod.mk.injEq] at hmem; rw [hmem.2]; rfl
  | node t _ _ ih₁ ih₂ =>
    simp only [leafPaths_node, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨π', q'⟩, hq, heq⟩ | ⟨⟨π', q'⟩, hq, heq⟩ <;>
      simp only [Prod.mk.injEq] at heq <;> rcases heq with ⟨rfl, rfl⟩ <;>
      simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at hholds
    · simp only [eval_node, hholds.1, ↓reduceIte]; exact ih₁ hq hholds.2
    · simp only [eval_node, hholds.1, Bool.false_eq_true, ↓reduceIte]; exact ih₂ hq hholds.2

/-- Distinct entries in `F.leafPaths` have mutually exclusive path conditions. -/
theorem XADD.leafPaths_pairwise_disjoint (F : XADD m n) :
    List.Pairwise (fun e₁ e₂ : XPath m n × MvPolynomial (Fin n) ℝ ↦
      ∀ b x, ¬(XPath.holds e₁.1 b x = true ∧ XPath.holds e₂.1 b x = true)) F.leafPaths := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [leafPaths_node, List.pairwise_append]; refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact ih₁.imp fun h b x ⟨h₁, h₂⟩ ↦ by
        simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
        exact h b x ⟨h₁.2, h₂.2⟩
    · rw [List.pairwise_map]; exact ih₂.imp fun h b x ⟨h₁, h₂⟩ ↦ by
        simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
        exact h b x ⟨h₁.2, h₂.2⟩
    · intro e₁ he₁ e₂ he₂ b x ⟨h₁, h₂⟩
      rcases List.mem_map.mp he₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp he₂ with ⟨_, _, rfl⟩
      simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      rw [h₁.1] at h₂; cases h₂.1

/-- Every hybrid assignment `(b, x)` satisfies at least one root-to-leaf path of `F`. -/
theorem XADD.exists_leafPath_holds (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    ∃ e ∈ F.leafPaths, XPath.holds e.1 b x = true := by
  induction F with
  | leaf p => exact ⟨([], p), by simp, rfl⟩
  | node t _ _ ih₁ ih₂ =>
    cases ht : t.eval b x
    · rcases ih₂ with ⟨e, he, hh⟩
      exact ⟨((t, false) :: e.1, e.2), by simp [he], by simp [ht, hh]⟩
    · rcases ih₁ with ⟨e, he, hh⟩
      exact ⟨((t, true) :: e.1, e.2), by simp [he], by simp [ht, hh]⟩

/-- Path-partition theorem: every assignment `(b, x)` selects a unique root-to-leaf path in `F`. -/
theorem XADD.existsUnique_leafPath_holds (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    ∃! e, e ∈ F.leafPaths ∧ XPath.holds e.1 b x = true := by
  rcases F.exists_leafPath_holds b x with ⟨e₀, he₀, hh₀⟩
  refine ⟨e₀, ⟨he₀, hh₀⟩, fun e ⟨he, hh⟩ ↦ ?_⟩; by_contra hne
  rcases List.mem_iff_getElem.mp he₀ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp F.leafPaths_pairwise_disjoint i j hi hj hlt b x ⟨hh₀, hh⟩
  · subst heq; exact hne rfl
  · exact List.pairwise_iff_getElem.mp F.leafPaths_pairwise_disjoint j i hj hi hgt b x ⟨hh, hh₀⟩

/-! ### `GetNode`, `ReduceXADD`, Reducedness, and Ordering -/

/-- Canonical node constructor (`GetNode`): collapses identical branches `hi = lo`. -/
def XADD.mkNode (t : XTest m n) (hi lo : XADD m n) : XADD m n := cIte (hi = lo) lo (.node t hi lo)
theorem XADD.mkNode_def (t : XTest m n) (hi lo : XADD m n) :
    XADD.mkNode t hi lo = cIte (hi = lo) lo (.node t hi lo) := rfl
@[simp] theorem XADD.mkNode_self (t : XTest m n) (F : XADD m n) : XADD.mkNode t F F = F := by
  simp [XADD.mkNode]
@[simp] theorem XADD.eval_mkNode (t : XTest m n) (hi lo : XADD m n) (b : Fin m → Bool)
    (x : Fin n → ℝ) :
    (XADD.mkNode t hi lo).eval b x = if t.eval b x then hi.eval b x else lo.eval b x := by
  by_cases h : hi = lo <;> [subst h; skip] <;> simp [mkNode, *]
/-- `mkNode` adds at most one node beyond `hi` and `lo`. -/
theorem XADD.nodeCount_mkNode_le (t : XTest m n) (hi lo : XADD m n) :
    (XADD.mkNode t hi lo).nodeCount ≤ 1 + hi.nodeCount + lo.nodeCount := by
  by_cases h : hi = lo <;> simp [mkNode, h]

/-- Reducedness of an XADD: no internal node has equal `hi` and `lo` branches. -/
def XADD.IsReduced : XADD m n → Prop
  | .leaf _ => True | .node _ hi lo => hi ≠ lo ∧ hi.IsReduced ∧ lo.IsReduced
theorem XADD.isReduced_def (F : XADD m n) : F.IsReduced = match F with
    | .leaf _ => True | .node _ hi lo => hi ≠ lo ∧ hi.IsReduced ∧ lo.IsReduced := by
  cases F <;> rfl
@[simp] theorem XADD.isReduced_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).IsReduced := trivial
@[simp] theorem XADD.isReduced_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).IsReduced ↔ hi ≠ lo ∧ hi.IsReduced ∧ lo.IsReduced := Iff.rfl
/-- `mkNode` preserves reducedness when both child diagrams are reduced. -/
theorem XADD.isReduced_mkNode (t : XTest m n) {hi lo : XADD m n} (hhi : hi.IsReduced)
    (hlo : lo.IsReduced) : (XADD.mkNode t hi lo).IsReduced := by
  by_cases h : hi = lo <;> simp [mkNode, h, hhi, hlo]

/-- Bottom-up branch reduction (`ReduceXADD`), eliminating redundant nodes with `hi = lo`. -/
def XADD.reduce : XADD m n → XADD m n
  | .leaf p => .leaf p | .node t hi lo => XADD.mkNode t hi.reduce lo.reduce
theorem XADD.reduce_def (F : XADD m n) : F.reduce = match F with
    | .leaf p => .leaf p | .node t hi lo => XADD.mkNode t hi.reduce lo.reduce := by cases F <;> rfl
@[simp] theorem XADD.reduce_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).reduce = .leaf p := rfl
@[simp] theorem XADD.reduce_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).reduce = XADD.mkNode t hi.reduce lo.reduce := rfl
@[simp] theorem XADD.eval_reduce (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    F.reduce.eval b x = F.eval b x := by
  induction F with | leaf _ => rfl | node t _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Bottom-up reduction `F.reduce` always produces a reduced XADD. -/
theorem XADD.isReduced_reduce (F : XADD m n) : F.reduce.IsReduced := by
  induction F with | leaf _ => simp | node t _ _ ih₁ ih₂ => exact isReduced_mkNode t ih₁ ih₂
/-- Bottom-up reduction never increases syntax-tree `nodeCount`. -/
theorem XADD.nodeCount_reduce_le (F : XADD m n) : F.reduce.nodeCount ≤ F.nodeCount := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [reduce_node, nodeCount_node]; exact (nodeCount_mkNode_le t _ _).trans (by omega)
/-- `F.reduce = F` whenever `F` is already reduced. -/
theorem XADD.reduce_eq_self_of_isReduced {F : XADD m n} (hF : F.IsReduced) : F.reduce = F := by
  induction F with
  | leaf _ => rfl
  | node t _ _ ih₁ ih₂ => rcases hF with ⟨hne, hhi, hlo⟩; simp [ih₁ hhi, ih₂ hlo, mkNode, hne]

/-- Finite list of all decision tests appearing at internal nodes of an XADD. -/
def XADD.tests : XADD m n → List (XTest m n)
  | .leaf _ => []
  | .node t hi lo => t :: (hi.tests ++ lo.tests)
theorem XADD.tests_def (F : XADD m n) : F.tests = match F with
    | .leaf _ => [] | .node t hi lo => t :: (hi.tests ++ lo.tests) := by cases F <;> rfl
@[simp] theorem XADD.tests_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).tests = [] := rfl
@[simp] theorem XADD.tests_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).tests = t :: (hi.tests ++ lo.tests) := rfl

/-- Universal predicate lifted over every internal decision test of an XADD. -/
def XADD.AllTestsSatisfy (P : XTest m n → Prop) : XADD m n → Prop
  | .leaf _ => True | .node t hi lo => P t ∧ hi.AllTestsSatisfy P ∧ lo.AllTestsSatisfy P
theorem XADD.allTestsSatisfy_def (P : XTest m n → Prop) (F : XADD m n) :
    F.AllTestsSatisfy P = match F with
      | .leaf _ => True
      | .node t hi lo => P t ∧ hi.AllTestsSatisfy P ∧ lo.AllTestsSatisfy P := by cases F <;> rfl
@[simp] theorem XADD.allTestsSatisfy_leaf (P : XTest m n → Prop) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).AllTestsSatisfy P := trivial
@[simp] theorem XADD.allTestsSatisfy_node (P : XTest m n → Prop) (t : XTest m n)
    (hi lo : XADD m n) :
    (XADD.node t hi lo).AllTestsSatisfy P ↔ P t ∧ hi.AllTestsSatisfy P ∧ lo.AllTestsSatisfy P :=
  Iff.rfl
/-- `F.AllTestsSatisfy P` holds iff every test in `F.tests` satisfies `P`. -/
theorem XADD.allTestsSatisfy_iff_mem_tests (P : XTest m n → Prop) (F : XADD m n) :
    F.AllTestsSatisfy P ↔ ∀ t ∈ F.tests, P t := by
  induction F with
  | leaf _ => simp
  | node t hi lo ih₁ ih₂ =>
    simp only [allTestsSatisfy_node, tests_node, List.mem_cons, List.mem_append, ih₁, ih₂]
    exact ⟨fun ⟨ht, h1, h2⟩ x hx ↦ hx.elim (fun e ↦ e ▸ ht) (fun h ↦ h.elim (h1 x) (h2 x)),
      fun h ↦ ⟨h t (.inl rfl), fun x hx ↦ h x (.inr (.inl hx)),
        fun x hx ↦ h x (.inr (.inr hx))⟩⟩
/-- Monotonicity of `XADD.AllTestsSatisfy` in the test predicate. -/
theorem XADD.AllTestsSatisfy.mono {P Q : XTest m n → Prop} (hPQ : ∀ t, P t → Q t)
    {F : XADD m n} (hF : F.AllTestsSatisfy P) : F.AllTestsSatisfy Q := by
  induction F with
  | leaf _ => trivial | node t _ _ ih₁ ih₂ => exact ⟨hPQ t hF.1, ih₁ hF.2.1, ih₂ hF.2.2⟩
/-- `mkNode` preserves `AllTestsSatisfy P` when `t`, `hi`, and `lo` satisfy `P`. -/
theorem XADD.allTestsSatisfy_mkNode {P : XTest m n → Prop} {t : XTest m n} {hi lo : XADD m n}
    (ht : P t) (hhi : hi.AllTestsSatisfy P) (hlo : lo.AllTestsSatisfy P) :
    (XADD.mkNode t hi lo).AllTestsSatisfy P := by
  by_cases h : hi = lo <;> simp [mkNode, h, ht, hhi, hlo]
/-- Bottom-up reduction `F.reduce` preserves `AllTestsSatisfy P`. -/
theorem XADD.allTestsSatisfy_reduce {P : XTest m n → Prop} {F : XADD m n}
    (hF : F.AllTestsSatisfy P) : F.reduce.AllTestsSatisfy P := by
  induction F with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ => exact allTestsSatisfy_mkNode hF.1 (ih₁ hF.2.1) (ih₂ hF.2.2)

/-- Orderedness of an XADD with respect to a test-ranking key `rank : XTest m n → ℕ`. -/
def XADD.IsOrdered (rank : XTest m n → ℕ) : XADD m n → Prop
  | .leaf _ => True
  | .node t hi lo => hi.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧
      lo.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧ hi.IsOrdered rank ∧ lo.IsOrdered rank
theorem XADD.isOrdered_def (rank : XTest m n → ℕ) (F : XADD m n) : F.IsOrdered rank =
    match F with
    | .leaf _ => True
    | .node t hi lo => hi.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧
        lo.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧
        hi.IsOrdered rank ∧ lo.IsOrdered rank := by cases F <;> rfl
@[simp] theorem XADD.isOrdered_leaf (rank : XTest m n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).IsOrdered rank := trivial
@[simp] theorem XADD.isOrdered_node (rank : XTest m n → ℕ) (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).IsOrdered rank ↔ hi.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧
      lo.AllTestsSatisfy (fun t' ↦ rank t < rank t') ∧ hi.IsOrdered rank ∧ lo.IsOrdered rank :=
  Iff.rfl
/-- `mkNode` preserves `IsOrdered rank` when `t` precedes all tests in ordered `hi` and `lo`. -/
theorem XADD.isOrdered_mkNode (rank : XTest m n → ℕ) (t : XTest m n) {hi lo : XADD m n}
    (hahi : hi.AllTestsSatisfy (fun t' ↦ rank t < rank t'))
    (halo : lo.AllTestsSatisfy (fun t' ↦ rank t < rank t'))
    (hhi : hi.IsOrdered rank) (hlo : lo.IsOrdered rank) : (XADD.mkNode t hi lo).IsOrdered rank := by
  by_cases h : hi = lo <;> simp [mkNode, h, hahi, halo, hhi, hlo]
/-- Bottom-up reduction `F.reduce` preserves `IsOrdered rank`. -/
theorem XADD.isOrdered_reduce {rank : XTest m n → ℕ} {F : XADD m n} (hF : F.IsOrdered rank) :
    F.reduce.IsOrdered rank := by
  induction F with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    exact isOrdered_mkNode rank t
      (allTestsSatisfy_reduce hF.1) (allTestsSatisfy_reduce hF.2.1) (ih₁ hF.2.2.1) (ih₂ hF.2.2.2)

/-! ### Inconsistency Pruning, Redundancy Pruning, and Parent-Implication Erratum -/

/-- Satisfiability (`IsConsistent`) of a path condition `π` by some assignment `(b, x)`. -/
def XPath.IsConsistent (π : XPath m n) : Prop := ∃ b x, XPath.holds π b x = true
theorem XPath.isConsistent_def (π : XPath m n) :
    XPath.IsConsistent π = ∃ b x, XPath.holds π b x = true := rfl
@[simp] theorem XPath.isConsistent_nil : XPath.IsConsistent ([] : XPath m n) :=
  ⟨fun _ ↦ false, fun _ ↦ 0, rfl⟩

/-- Path-context inconsistency pruning (`PruneInconsistent`). -/
def XADD.pruneInconsistent (ctx : XPath m n) : XADD m n → XADD m n
  | .leaf p => .leaf p
  | .node t hi lo =>
    cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = true) (hi.pruneInconsistent ctx)
      (cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = false) (lo.pruneInconsistent ctx)
        (XADD.mkNode t (hi.pruneInconsistent ((t, true) :: ctx))
          (lo.pruneInconsistent ((t, false) :: ctx))))
theorem XADD.pruneInconsistent_def (ctx : XPath m n) (F : XADD m n) : F.pruneInconsistent ctx =
    match F with
    | .leaf p => .leaf p
    | .node t hi lo =>
      cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = true) (hi.pruneInconsistent ctx)
        (cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = false) (lo.pruneInconsistent ctx)
          (XADD.mkNode t (hi.pruneInconsistent ((t, true) :: ctx))
            (lo.pruneInconsistent ((t, false) :: ctx)))) := by cases F <;> rfl
@[simp] theorem XADD.pruneInconsistent_leaf (ctx : XPath m n) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).pruneInconsistent ctx = .leaf p := rfl
@[simp] theorem XADD.pruneInconsistent_node (ctx : XPath m n) (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).pruneInconsistent ctx =
      cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = true) (hi.pruneInconsistent ctx)
        (cIte (∀ b x, XPath.holds ctx b x = true → t.eval b x = false) (lo.pruneInconsistent ctx)
          (XADD.mkNode t (hi.pruneInconsistent ((t, true) :: ctx))
            (lo.pruneInconsistent ((t, false) :: ctx)))) := rfl

/-- Consistency invariant on an XADD under context `ctx`. -/
def XADD.HasNoInconsistentNodes (ctx : XPath m n) : XADD m n → Prop
  | .leaf _ => True
  | .node t hi lo => XPath.IsConsistent ((t, true) :: ctx) ∧ XPath.IsConsistent ((t, false) :: ctx)
      ∧ hi.HasNoInconsistentNodes ((t, true) :: ctx) ∧ lo.HasNoInconsistentNodes ((t, false) :: ctx)
theorem XADD.hasNoInconsistentNodes_def (ctx : XPath m n) (F : XADD m n) :
    F.HasNoInconsistentNodes ctx = match F with
      | .leaf _ => True
      | .node t hi lo => XPath.IsConsistent ((t, true) :: ctx) ∧
          XPath.IsConsistent ((t, false) :: ctx) ∧ hi.HasNoInconsistentNodes ((t, true) :: ctx) ∧
          lo.HasNoInconsistentNodes ((t, false) :: ctx) := by cases F <;> rfl
@[simp] theorem XADD.hasNoInconsistentNodes_leaf (ctx : XPath m n) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).HasNoInconsistentNodes ctx := trivial
@[simp] theorem XADD.hasNoInconsistentNodes_node (ctx : XPath m n) (t : XTest m n)
    (hi lo : XADD m n) : (XADD.node t hi lo).HasNoInconsistentNodes ctx ↔
      XPath.IsConsistent ((t, true) :: ctx) ∧ XPath.IsConsistent ((t, false) :: ctx) ∧
        hi.HasNoInconsistentNodes ((t, true) :: ctx) ∧
        lo.HasNoInconsistentNodes ((t, false) :: ctx) := Iff.rfl

/-- Weakening the path context preserves `HasNoInconsistentNodes`. -/
theorem XADD.HasNoInconsistentNodes.mono_ctx {ctx₁ ctx₂ : XPath m n} {F : XADD m n}
    (hsub : ∀ b x, XPath.holds ctx₁ b x = true → XPath.holds ctx₂ b x = true)
    (hF : F.HasNoInconsistentNodes ctx₁) : F.HasNoInconsistentNodes ctx₂ := by
  induction F generalizing ctx₁ ctx₂ with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rcases hF with ⟨⟨b₁, x₁, hb₁⟩, ⟨b₂, x₂, hb₂⟩, hhi, hlo⟩
    simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at hb₁ hb₂
    refine ⟨⟨b₁, x₁, by simp [hb₁.1, hsub b₁ x₁ hb₁.2]⟩,
      ⟨b₂, x₂, by simp [hb₂.1, hsub b₂ x₂ hb₂.2]⟩, ih₁ ?_ hhi, ih₂ ?_ hlo⟩ <;>
    exact fun b x h ↦ by
      simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, hsub b x h.2⟩

/-- Inconsistency pruning preserves XADD semantics on every assignment satisfying `ctx`. -/
theorem XADD.eval_pruneInconsistent (F : XADD m n) (ctx : XPath m n)
    {b : Fin m → Bool} {x : Fin n → ℝ} (hctx : XPath.holds ctx b x = true) :
    (F.pruneInconsistent ctx).eval b x = F.eval b x := by
  induction F generalizing ctx with
  | leaf _ => rfl
  | node t _ _ ih₁ ih₂ =>
    rw [pruneInconsistent_node]; simp only [cIte_def]; split_ifs with hT hF
    · simp only [eval_node, hT b x hctx, ↓reduceIte]; exact ih₁ ctx hctx
    · simp only [eval_node, hF b x hctx, Bool.false_eq_true, ↓reduceIte]; exact ih₂ ctx hctx
    · simp only [eval_mkNode, eval_node]
      cases ht : t.eval b x <;> [exact ih₂ _ (by simp [ht, hctx]); exact ih₁ _ (by simp [ht, hctx])]
@[simp] theorem XADD.eval_pruneInconsistent_nil (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (F.pruneInconsistent []).eval b x = F.eval b x := F.eval_pruneInconsistent [] rfl

/-- `F.pruneInconsistent ctx` contains no inconsistent branch nodes under `ctx`. -/
theorem XADD.hasNoInconsistentNodes_pruneInconsistent (F : XADD m n) (ctx : XPath m n) :
    (F.pruneInconsistent ctx).HasNoInconsistentNodes ctx := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t hi lo ih₁ ih₂ =>
    rw [pruneInconsistent_node]
    by_cases hT : ∀ b x, XPath.holds ctx b x = true → t.eval b x = true
    · simp only [cIte_pos hT]; exact ih₁ ctx
    · simp only [cIte_neg hT]
      by_cases hF : ∀ b x, XPath.holds ctx b x = true → t.eval b x = false
      · simp only [cIte_pos hF]; exact ih₂ ctx
      · simp only [cIte_neg hF]
        have hconsF : XPath.IsConsistent ((t, false) :: ctx) := by
          push Not at hT; rcases hT with ⟨b, x, hc, hn⟩
          exact ⟨b, x, by simp [Bool.eq_false_iff.mpr hn, hc]⟩
        have hconsT : XPath.IsConsistent ((t, true) :: ctx) := by
          push Not at hF; rcases hF with ⟨b, x, hc, hn⟩
          exact ⟨b, x, by cases ht : t.eval b x <;> simp_all⟩
        by_cases heq : hi.pruneInconsistent ((t, true) :: ctx) =
            lo.pruneInconsistent ((t, false) :: ctx)
        · simp only [mkNode, cIte_pos heq]
          exact (ih₂ ((t, false) :: ctx)).mono_ctx fun b x h ↦ by
            simp only [XPath.holds_cons, Bool.and_eq_true] at h; exact h.2
        · simp only [mkNode, cIte_neg heq, hasNoInconsistentNodes_node]
          exact ⟨hconsT, hconsF, ih₁ _, ih₂ _⟩

/-- Inconsistency pruning always produces a reduced XADD. -/
theorem XADD.isReduced_pruneInconsistent (F : XADD m n) (ctx : XPath m n) :
    (F.pruneInconsistent ctx).IsReduced := by
  induction F generalizing ctx with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [pruneInconsistent_node]; simp only [cIte_def]; split_ifs
    exacts [ih₁ _, ih₂ _, isReduced_mkNode t (ih₁ _) (ih₂ _)]
/-- Inconsistency pruning preserves `AllTestsSatisfy P`. -/
theorem XADD.allTestsSatisfy_pruneInconsistent {P : XTest m n → Prop} {F : XADD m n}
    (hF : F.AllTestsSatisfy P) (ctx : XPath m n) :
    (F.pruneInconsistent ctx).AllTestsSatisfy P := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rw [pruneInconsistent_node]; simp only [cIte_def]; split_ifs
    exacts [ih₁ hF.2.1 _, ih₂ hF.2.2 _, allTestsSatisfy_mkNode hF.1 (ih₁ hF.2.1 _) (ih₂ hF.2.2 _)]
/-- Inconsistency pruning preserves `IsOrdered rank`. -/
theorem XADD.isOrdered_pruneInconsistent {rank : XTest m n → ℕ} {F : XADD m n}
    (hF : F.IsOrdered rank) (ctx : XPath m n) : (F.pruneInconsistent ctx).IsOrdered rank := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rw [pruneInconsistent_node]; simp only [cIte_def]; split_ifs
    exacts [ih₁ hF.2.2.1 _, ih₂ hF.2.2.2 _, isOrdered_mkNode rank t
      (allTestsSatisfy_pruneInconsistent hF.1 _) (allTestsSatisfy_pruneInconsistent hF.2.1 _)
      (ih₁ hF.2.2.1 _) (ih₂ hF.2.2.2 _)]

/-- Semantic branch-redundancy invariant under context `ctx`. -/
def XADD.HasNoRedundantNodes (ctx : XPath m n) : XADD m n → Prop
  | .leaf _ => True
  | .node t hi lo =>
    (∃ b x, XPath.holds ((t, true) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
      (∃ b x, XPath.holds ((t, false) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
      hi.HasNoRedundantNodes ((t, true) :: ctx) ∧ lo.HasNoRedundantNodes ((t, false) :: ctx)
theorem XADD.hasNoRedundantNodes_def (ctx : XPath m n) (F : XADD m n) :
    F.HasNoRedundantNodes ctx = match F with
      | .leaf _ => True
      | .node t hi lo =>
        (∃ b x, XPath.holds ((t, true) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
          (∃ b x, XPath.holds ((t, false) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
          hi.HasNoRedundantNodes ((t, true) :: ctx) ∧
          lo.HasNoRedundantNodes ((t, false) :: ctx) := by cases F <;> rfl
@[simp] theorem XADD.hasNoRedundantNodes_leaf (ctx : XPath m n) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).HasNoRedundantNodes ctx := trivial
@[simp] theorem XADD.hasNoRedundantNodes_node (ctx : XPath m n) (t : XTest m n)
    (hi lo : XADD m n) : (XADD.node t hi lo).HasNoRedundantNodes ctx ↔
      (∃ b x, XPath.holds ((t, true) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
        (∃ b x, XPath.holds ((t, false) :: ctx) b x = true ∧ hi.eval b x ≠ lo.eval b x) ∧
        hi.HasNoRedundantNodes ((t, true) :: ctx) ∧
        lo.HasNoRedundantNodes ((t, false) :: ctx) := Iff.rfl

/-- Weakening the path context preserves `HasNoRedundantNodes`. -/
theorem XADD.HasNoRedundantNodes.mono_ctx {ctx₁ ctx₂ : XPath m n} {F : XADD m n}
    (hsub : ∀ b x, XPath.holds ctx₁ b x = true → XPath.holds ctx₂ b x = true)
    (hF : F.HasNoRedundantNodes ctx₁) : F.HasNoRedundantNodes ctx₂ := by
  induction F generalizing ctx₁ ctx₂ with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rcases hF with ⟨⟨b₁, x₁, hb₁, hne₁⟩, ⟨b₂, x₂, hb₂, hne₂⟩, hhi, hlo⟩
    simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at hb₁ hb₂
    refine ⟨⟨b₁, x₁, by simp [hb₁.1, hsub b₁ x₁ hb₁.2], hne₁⟩,
      ⟨b₂, x₂, by simp [hb₂.1, hsub b₂ x₂ hb₂.2], hne₂⟩, ih₁ ?_ hhi, ih₂ ?_ hlo⟩ <;>
    exact fun b x h ↦ by
      simp only [XPath.holds_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, hsub b x h.2⟩

/-- Bottom-up redundancy pruning (`PruneRedundancy`) under accumulated path context `ctx`. -/
def XADD.pruneRedundant (ctx : XPath m n) : XADD m n → XADD m n
  | .leaf p => .leaf p
  | .node t hi lo =>
    let hi' := hi.pruneRedundant ((t, true) :: ctx)
    let lo' := lo.pruneRedundant ((t, false) :: ctx)
    cIte (∀ b x, XPath.holds ((t, true) :: ctx) b x = true → hi'.eval b x = lo'.eval b x) lo'
      (cIte (∀ b x, XPath.holds ((t, false) :: ctx) b x = true → hi'.eval b x = lo'.eval b x) hi'
        (XADD.mkNode t hi' lo'))
theorem XADD.pruneRedundant_def (ctx : XPath m n) (F : XADD m n) : F.pruneRedundant ctx =
    match F with
    | .leaf p => .leaf p
    | .node t hi lo => let hi' := hi.pruneRedundant ((t, true) :: ctx)
        let lo' := lo.pruneRedundant ((t, false) :: ctx)
        cIte (∀ b x, XPath.holds ((t, true) :: ctx) b x = true → hi'.eval b x = lo'.eval b x) lo'
          (cIte (∀ b x, XPath.holds ((t, false) :: ctx) b x = true → hi'.eval b x = lo'.eval b x)
            hi' (XADD.mkNode t hi' lo')) := by cases F <;> rfl
@[simp] theorem XADD.pruneRedundant_leaf (ctx : XPath m n) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).pruneRedundant ctx = .leaf p := rfl
@[simp] theorem XADD.pruneRedundant_node (ctx : XPath m n) (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).pruneRedundant ctx = let hi' := hi.pruneRedundant ((t, true) :: ctx)
      let lo' := lo.pruneRedundant ((t, false) :: ctx)
      cIte (∀ b x, XPath.holds ((t, true) :: ctx) b x = true → hi'.eval b x = lo'.eval b x) lo'
        (cIte (∀ b x, XPath.holds ((t, false) :: ctx) b x = true → hi'.eval b x = lo'.eval b x) hi'
          (XADD.mkNode t hi' lo')) := rfl

/-- Redundancy pruning preserves XADD evaluation on every assignment satisfying `ctx`. -/
theorem XADD.eval_pruneRedundant (F : XADD m n) (ctx : XPath m n) {b : Fin m → Bool}
    {x : Fin n → ℝ} (hctx : XPath.holds ctx b x = true) :
    (F.pruneRedundant ctx).eval b x = F.eval b x := by
  induction F generalizing ctx with
  | leaf _ => rfl
  | node t hi lo ih₁ ih₂ =>
    simp only [pruneRedundant_node]
    set hi' := hi.pruneRedundant ((t, true) :: ctx)
    set lo' := lo.pruneRedundant ((t, false) :: ctx)
    have hhi : t.eval b x = true → hi'.eval b x = hi.eval b x :=
      fun ht ↦ ih₁ _ (by simp [ht, hctx])
    have hlo : t.eval b x = false → lo'.eval b x = lo.eval b x :=
      fun ht ↦ ih₂ _ (by simp [ht, hctx])
    simp only [cIte_def]; split_ifs with hT hF
    · cases ht : t.eval b x <;>
        [simp [ht, hlo ht]; simp [ht, ← hT b x (by simp [ht, hctx]), hhi ht]]
    · cases ht : t.eval b x <;>
        [simp [ht, hF b x (by simp [ht, hctx]), hlo ht]; simp [ht, hhi ht]]
    · simp only [eval_mkNode, eval_node]; cases ht : t.eval b x <;> simp [hlo, hhi, ht]
@[simp] theorem XADD.eval_pruneRedundant_nil (F : XADD m n) (b : Fin m → Bool) (x : Fin n → ℝ) :
    (F.pruneRedundant []).eval b x = F.eval b x := F.eval_pruneRedundant [] rfl

/-- Redundancy pruning always produces a reduced XADD. -/
theorem XADD.isReduced_pruneRedundant (F : XADD m n) (ctx : XPath m n) :
    (F.pruneRedundant ctx).IsReduced := by
  induction F generalizing ctx with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [pruneRedundant_node]; simp only [cIte_def]; split_ifs
    exacts [ih₂ _, ih₁ _, isReduced_mkNode t (ih₁ _) (ih₂ _)]

/-- Redundancy pruning preserves `AllTestsSatisfy P`. -/
theorem XADD.allTestsSatisfy_pruneRedundant {P : XTest m n → Prop} {F : XADD m n}
    (hF : F.AllTestsSatisfy P) (ctx : XPath m n) :
    (F.pruneRedundant ctx).AllTestsSatisfy P := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rw [pruneRedundant_node]; simp only [cIte_def]; split_ifs
    exacts [ih₂ hF.2.2 _, ih₁ hF.2.1 _, allTestsSatisfy_mkNode hF.1 (ih₁ hF.2.1 _) (ih₂ hF.2.2 _)]

/-- Redundancy pruning preserves `IsOrdered rank`. -/
theorem XADD.isOrdered_pruneRedundant {rank : XTest m n → ℕ} {F : XADD m n}
    (hF : F.IsOrdered rank) (ctx : XPath m n) : (F.pruneRedundant ctx).IsOrdered rank := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rw [pruneRedundant_node]; simp only [cIte_def]; split_ifs
    exacts [ih₂ hF.2.2.2 _, ih₁ hF.2.2.1 _, isOrdered_mkNode rank t
      (allTestsSatisfy_pruneRedundant hF.1 _) (allTestsSatisfy_pruneRedundant hF.2.1 _)
      (ih₁ hF.2.2.1 _) (ih₂ hF.2.2.2 _)]

/-- `F.pruneRedundant ctx` eliminates all semantically redundant decision nodes under `ctx`. -/
theorem XADD.hasNoRedundantNodes_pruneRedundant (F : XADD m n) (ctx : XPath m n) :
    (F.pruneRedundant ctx).HasNoRedundantNodes ctx := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t hi lo ih₁ ih₂ =>
    rw [pruneRedundant_node]
    set hi' := hi.pruneRedundant ((t, true) :: ctx)
    set lo' := lo.pruneRedundant ((t, false) :: ctx)
    by_cases hT : ∀ b x, XPath.holds ((t, true) :: ctx) b x = true → hi'.eval b x = lo'.eval b x
    · simp only [cIte_pos hT]
      exact (ih₂ ((t, false) :: ctx)).mono_ctx fun b x h ↦ by
        simp only [XPath.holds_cons, Bool.and_eq_true] at h; exact h.2
    · simp only [cIte_neg hT]
      by_cases hF : ∀ b x, XPath.holds ((t, false) :: ctx) b x = true → hi'.eval b x = lo'.eval b x
      · simp only [cIte_pos hF]
        exact (ih₁ ((t, true) :: ctx)).mono_ctx fun b x h ↦ by
          simp only [XPath.holds_cons, Bool.and_eq_true] at h; exact h.2
      · simp only [cIte_neg hF]
        push Not at hT hF
        rcases hT with ⟨b₁, x₁, hb₁, hne₁⟩
        rcases hF with ⟨b₂, x₂, hb₂, hne₂⟩
        have hne : hi' ≠ lo' := fun h ↦ hne₁ (congrArg (fun G ↦ G.eval b₁ x₁) h)
        simp only [mkNode, cIte_neg hne, hasNoRedundantNodes_node]
        exact ⟨⟨b₁, x₁, hb₁, hne₁⟩, ⟨b₂, x₂, hb₂, hne₂⟩, ih₁ _, ih₂ _⟩

/-- `F.pruneRedundant ctx` also contains no inconsistent decision nodes under `ctx`. -/
theorem XADD.hasNoInconsistentNodes_pruneRedundant (F : XADD m n) (ctx : XPath m n) :
    (F.pruneRedundant ctx).HasNoInconsistentNodes ctx := by
  induction F generalizing ctx with
  | leaf _ => trivial
  | node t hi lo ih₁ ih₂ =>
    rw [pruneRedundant_node]
    set hi' := hi.pruneRedundant ((t, true) :: ctx)
    set lo' := lo.pruneRedundant ((t, false) :: ctx)
    by_cases hT : ∀ b x, XPath.holds ((t, true) :: ctx) b x = true → hi'.eval b x = lo'.eval b x
    · simp only [cIte_pos hT]
      exact (ih₂ ((t, false) :: ctx)).mono_ctx fun b x h ↦ by
        simp only [XPath.holds_cons, Bool.and_eq_true] at h; exact h.2
    · simp only [cIte_neg hT]
      by_cases hF : ∀ b x, XPath.holds ((t, false) :: ctx) b x = true → hi'.eval b x = lo'.eval b x
      · simp only [cIte_pos hF]
        exact (ih₁ ((t, true) :: ctx)).mono_ctx fun b x h ↦ by
          simp only [XPath.holds_cons, Bool.and_eq_true] at h; exact h.2
      · simp only [cIte_neg hF]
        push Not at hT hF
        rcases hT with ⟨b₁, x₁, hb₁, hne₁⟩
        rcases hF with ⟨b₂, x₂, hb₂, _⟩
        have hne : hi' ≠ lo' := fun h ↦ hne₁ (congrArg (fun G ↦ G.eval b₁ x₁) h)
        simp only [mkNode, cIte_neg hne, hasNoInconsistentNodes_node]
        exact ⟨⟨b₁, x₁, hb₁⟩, ⟨b₂, x₂, hb₂⟩, ih₁ _, ih₂ _⟩

/-- Witness for the parent-implication inconsistency criterion: parent `x ≥ 0` and child `x ≥ 1`
satisfy `(x ≥ 1) ⇒ (x ≥ 0)`, yet `x ≥ 1` is neither inconsistent nor eliminable. -/
def inconsistEqCounterexample : XADD 0 1 :=
  .node (.polyGe (MvPolynomial.X 0))
    (.node (.polyGe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 0)) (.leaf 0)
theorem inconsistEqCounterexample_def :
    inconsistEqCounterexample = .node (.polyGe (MvPolynomial.X 0))
      (.node (.polyGe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 0)) (.leaf 0) := rfl
/-- The child test `x ≥ 1` strictly implies the parent test `x ≥ 0`. -/
theorem inconsistEqCounterexample_implication (b : Fin 0 → Bool) (x : Fin 1 → ℝ) :
    (XTest.polyGe (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℝ) : XTest 0 1).eval b x = true →
      (XTest.polyGe (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) : XTest 0 1).eval b x = true := by
  simp only [XTest.eval_polyGe, cBool_eq_true, map_sub, MvPolynomial.eval_X, map_one]
  intro hx; linarith
/-- All root-to-child paths in `inconsistEqCounterexample` are satisfiable. -/
theorem inconsistEqCounterexample_consistent :
    inconsistEqCounterexample.HasNoInconsistentNodes [] := by
  simp only [inconsistEqCounterexample, XADD.hasNoInconsistentNodes_node,
    XADD.hasNoInconsistentNodes_leaf, and_true]
  exact ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![-1], by norm_num⟩,
    ⟨Fin.elim0, ![2], by norm_num⟩, ⟨Fin.elim0, ![1 / 2], by norm_num⟩⟩
/-- Eliminating the child node changes evaluation since `eval 2 ≠ eval (1 / 2)`. -/
theorem eval_inconsistEqCounterexample_differs (b : Fin 0 → Bool) :
    inconsistEqCounterexample.eval b ![2] ≠ inconsistEqCounterexample.eval b ![1 / 2] := by
  simp only [inconsistEqCounterexample, XADD.eval_node, XTest.eval_polyGe, map_sub,
    MvPolynomial.eval_X, map_one, Matrix.cons_val_zero]; norm_num

/-! ### Non-Canonicity of XADDs vs. Canonicity of Ordered Reduced Boolean ADDs -/

/-- Left (3-internal-node) diagram from the non-canonicity counterexample (`x < 2` at root). -/
def xaddNonCanonLeft : XADD 0 1 :=
  .node (.polyLt (MvPolynomial.X 0 - 2))
    (.node (.polyLe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 2))
    (.node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3) (.leaf 2))
theorem xaddNonCanonLeft_def : xaddNonCanonLeft = .node (.polyLt (MvPolynomial.X 0 - 2))
    (.node (.polyLe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 2))
    (.node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3) (.leaf 2)) := rfl

/-- Minimal equivalent (2-internal-node) diagram omitting the `x < 2` split. -/
def xaddNonCanonRight : XADD 0 1 :=
  .node (.polyLe (MvPolynomial.X 0 - 1)) (.leaf 1)
    (.node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3) (.leaf 2))
theorem xaddNonCanonRight_def : xaddNonCanonRight = .node (.polyLe (MvPolynomial.X 0 - 1))
    (.leaf 1) (.node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3) (.leaf 2)) := rfl

/-- Shared test ordering placing `x < 2` at rank `0`, `x ≤ 1` at rank `1`, and `x ≥ 3` at `2`. -/
def nonCanonRank : XTest 0 1 → ℕ
  | .polyLt _ => 0 | .polyLe _ => 1 | .polyGe _ => 2 | .boolVar b => Fin.elim0 b
theorem nonCanonRank_def (t : XTest 0 1) : nonCanonRank t = match t with
    | .polyLt _ => 0 | .polyLe _ => 1 | .polyGe _ => 2 | .boolVar b => Fin.elim0 b := by
  cases t <;> rfl

/-- Ordered, reduced, consistent, non-redundant XADDs need not be canonical or minimal. -/
theorem xadd_non_canonicity_counterexample :
    (∀ b x, xaddNonCanonLeft.eval b x = xaddNonCanonRight.eval b x) ∧
      xaddNonCanonLeft.IsOrdered nonCanonRank ∧ xaddNonCanonRight.IsOrdered nonCanonRank ∧
      xaddNonCanonLeft.IsReduced ∧ xaddNonCanonRight.IsReduced ∧
      xaddNonCanonLeft.HasNoInconsistentNodes [] ∧ xaddNonCanonRight.HasNoInconsistentNodes [] ∧
      xaddNonCanonLeft.HasNoRedundantNodes [] ∧ xaddNonCanonRight.HasNoRedundantNodes [] ∧
      xaddNonCanonLeft.nodeCount ≠ xaddNonCanonRight.nodeCount ∧
      xaddNonCanonLeft ≠ xaddNonCanonRight := by
  have heval : ∀ b x, xaddNonCanonLeft.eval b x = xaddNonCanonRight.eval b x := by
    intro b x; simp only [xaddNonCanonLeft, xaddNonCanonRight, XADD.eval_node, XADD.eval_leaf,
      XTest.eval_polyLt, XTest.eval_polyLe, XTest.eval_polyGe, map_sub, MvPolynomial.eval_X,
      map_ofNat, map_one]
    by_cases h2 : x 0 - 2 < 0 <;> by_cases h1 : x 0 - 1 ≤ 0 <;> by_cases h3 : 0 ≤ x 0 - 3 <;>
      simp [h2, h1, h3] <;> linarith
  have hne : ∀ {A B : XADD 0 1}, A.eval Fin.elim0 ![0] ≠ B.eval Fin.elim0 ![0] → A ≠ B :=
    fun hv h ↦ hv (congrArg (fun F ↦ F.eval Fin.elim0 ![0]) h)
  have hredL : xaddNonCanonLeft.IsReduced :=
    ⟨hne (by simp; norm_num),
      ⟨hne (by simp), trivial, trivial⟩, ⟨hne (by simp), trivial, trivial⟩⟩
  have hredR : xaddNonCanonRight.IsReduced :=
    ⟨hne (by simp; norm_num), trivial, ⟨hne (by simp), trivial, trivial⟩⟩
  have hcnt : xaddNonCanonLeft.nodeCount ≠ xaddNonCanonRight.nodeCount := by
    simp [xaddNonCanonLeft, xaddNonCanonRight]
  refine ⟨heval, by simp [xaddNonCanonLeft, nonCanonRank],
    by simp [xaddNonCanonRight, nonCanonRank], hredL, hredR, ?_, ?_, ?_, ?_, hcnt,
    fun h ↦ hcnt (congrArg XADD.nodeCount h)⟩
  · exact ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![4], by norm_num⟩,
      ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![3 / 2], by norm_num⟩, trivial, trivial⟩,
      ⟨⟨Fin.elim0, ![4], by norm_num⟩, ⟨Fin.elim0, ![5 / 2], by norm_num⟩, trivial, trivial⟩⟩
  · exact ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![4], by norm_num⟩, trivial,
      ⟨⟨Fin.elim0, ![4], by norm_num⟩, ⟨Fin.elim0, ![5 / 2], by norm_num⟩, trivial, trivial⟩⟩
  · exact ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![4], by norm_num⟩,
      ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![3 / 2], by norm_num⟩, trivial, trivial⟩,
      ⟨⟨Fin.elim0, ![4], by norm_num⟩, ⟨Fin.elim0, ![5 / 2], by norm_num⟩, trivial, trivial⟩⟩
  · exact ⟨⟨Fin.elim0, ![0], by norm_num⟩, ⟨Fin.elim0, ![4], by norm_num⟩, trivial,
      ⟨⟨Fin.elim0, ![4], by norm_num⟩, ⟨Fin.elim0, ![5 / 2], by norm_num⟩, trivial, trivial⟩⟩

/-- Predicate identifying an Algebraic Decision Diagram (ADD): boolean tests and constant leaves. -/
def XADD.IsBooleanADD : XADD m n → Prop
  | .leaf p => ∃ c : ℝ, p = MvPolynomial.C c
  | .node (.boolVar _) hi lo => hi.IsBooleanADD ∧ lo.IsBooleanADD | .node _ _ _ => False
theorem XADD.isBooleanADD_def (F : XADD m n) : F.IsBooleanADD = match F with
    | .leaf p => ∃ c : ℝ, p = MvPolynomial.C c
    | .node (.boolVar _) hi lo => hi.IsBooleanADD ∧ lo.IsBooleanADD | .node _ _ _ => False := by
  cases F with | leaf _ => rfl | node t _ _ => cases t <;> rfl
@[simp] theorem XADD.isBooleanADD_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).IsBooleanADD ↔ ∃ c : ℝ, p = MvPolynomial.C c := Iff.rfl
@[simp] theorem XADD.isBooleanADD_node_boolVar (i : Fin m) (hi lo : XADD m n) :
    (XADD.node (.boolVar i) hi lo).IsBooleanADD ↔ hi.IsBooleanADD ∧ lo.IsBooleanADD := Iff.rfl

private theorem XADD.eval_update_of_allTestsSatisfy {rank : XTest m n → ℕ} {F : XADD m n}
    (hbool : F.IsBooleanADD) {r : ℕ} (hall : F.AllTestsSatisfy (fun t ↦ r < rank t))
    {i : Fin m} (hi : rank (.boolVar i) ≤ r) (b : Fin m → Bool) (v : Bool) (x : Fin n → ℝ) :
    F.eval (Function.update b i v) x = F.eval b x := by
  induction F with
  | leaf p => rfl
  | node t _ _ ih₁ ih₂ => cases t with
    | boolVar j =>
      have hne : j ≠ i := fun hji ↦ by subst hji; exact absurd hall.1 (by omega)
      simp only [eval_node, XTest.eval_boolVar, Function.update_of_ne hne]
      by_cases hbj : b j = true <;> simp [hbj, ih₁ hbool.1 hall.2.1, ih₂ hbool.2 hall.2.2]
    | polyLe _ | polyGe _ | polyLt _ => cases hbool

private theorem add_canonical_aux (rank : XTest m n → ℕ)
    (hinj : ∀ i j : Fin m, rank (.boolVar i) = rank (.boolVar j) → i = j) :
    ∀ k : ℕ, ∀ F₁ F₂ : XADD m n,
      F₁.nodeCount + F₂.nodeCount ≤ k → F₁.IsBooleanADD → F₂.IsBooleanADD →
      F₁.IsOrdered rank → F₂.IsOrdered rank → F₁.IsReduced → F₂.IsReduced →
      (∀ b x, F₁.eval b x = F₂.eval b x) → F₁ = F₂ := by
  intro k; induction k with
  | zero => intro F₁ _ hk; exact absurd F₁.nodeCount_pos (by omega)
  | succ k ih =>
    intro F₁ F₂ hk hb₁ hb₂ ho₁ ho₂ hr₁ hr₂ hev
    have hsplit : ∀ {i : Fin m} {hi lo F : XADD m n}, hi.nodeCount + lo.nodeCount ≤ k →
        hi.IsBooleanADD → lo.IsBooleanADD → F.IsBooleanADD →
        hi.AllTestsSatisfy (fun t ↦ rank (.boolVar i) < rank t) →
        lo.AllTestsSatisfy (fun t ↦ rank (.boolVar i) < rank t) →
        F.AllTestsSatisfy (fun t ↦ rank (.boolVar i) < rank t) → hi.IsOrdered rank →
        lo.IsOrdered rank → hi.IsReduced → lo.IsReduced → hi ≠ lo →
        (∀ b x, (XADD.node (.boolVar i) hi lo).eval b x = F.eval b x) → False := by
      intro i hi lo F hcnt hbh hbl hbF hah hal haF hoh hol hrh hrl hne heq
      apply hne; apply ih hi lo hcnt hbh hbl hoh hol hrh hrl; intro b x
      have hT := heq (Function.update b i true) x; have hF := heq (Function.update b i false) x
      simp only [XADD.eval_node, XTest.eval_boolVar, Function.update_self, ↓reduceIte] at hT hF
      rw [XADD.eval_update_of_allTestsSatisfy hbh hah le_rfl b true x,
        XADD.eval_update_of_allTestsSatisfy hbF haF le_rfl b true x] at hT
      rw [XADD.eval_update_of_allTestsSatisfy hbl hal le_rfl b false x,
        XADD.eval_update_of_allTestsSatisfy hbF haF le_rfl b false x] at hF
      exact hT.trans hF.symm
    cases F₁ with
    | leaf p₁ => cases F₂ with
      | leaf p₂ =>
        rcases hb₁ with ⟨c₁, rfl⟩; rcases hb₂ with ⟨c₂, rfl⟩
        have hc := hev (fun _ ↦ false) 0; simp only [XADD.eval_leaf, MvPolynomial.eval_C] at hc
        rw [hc]
      | node t₂ _ _ => cases t₂ with
        | boolVar i₂ => exact absurd (hsplit (by simp at hk; omega) hb₂.1 hb₂.2 hb₁ ho₂.1
            ho₂.2.1 (by simp) ho₂.2.2.1 ho₂.2.2.2 hr₂.2.1 hr₂.2.2 hr₂.1
            fun b x ↦ (hev b x).symm) id
        | polyLe _ | polyGe _ | polyLt _ => cases hb₂
    | node t₁ hi₁ lo₁ => cases t₁ with
      | boolVar i₁ => cases F₂ with
        | leaf _ => exact absurd (hsplit (by simp at hk; omega) hb₁.1 hb₁.2 hb₂ ho₁.1 ho₁.2.1
            (by simp) ho₁.2.2.1 ho₁.2.2.2 hr₁.2.1 hr₁.2.2 hr₁.1 hev) id
        | node t₂ hi₂ lo₂ => cases t₂ with
          | boolVar i₂ =>
            rcases lt_trichotomy (rank (.boolVar i₁)) (rank (.boolVar i₂)) with hlt | heq | hgt
            · exact absurd (hsplit (by simp at hk; omega) hb₁.1 hb₁.2 hb₂ ho₁.1 ho₁.2.1
                ⟨hlt, ho₂.1.mono fun _ h ↦ hlt.trans h, ho₂.2.1.mono fun _ h ↦ hlt.trans h⟩
                ho₁.2.2.1 ho₁.2.2.2 hr₁.2.1 hr₁.2.2 hr₁.1 hev) id
            · have hi_eq := hinj i₁ i₂ heq; subst hi_eq
              have hbr : ∀ v : Bool, (if v then hi₁ else lo₁) = (if v then hi₂ else lo₂) :=
                fun v ↦ by
                  cases v
                  · apply ih lo₁ lo₂ (by simp at hk; omega)
                      hb₁.2 hb₂.2 ho₁.2.2.2 ho₂.2.2.2 hr₁.2.2 hr₂.2.2
                    intro b x; have hF := hev (Function.update b i₁ false) x
                    simp only [XADD.eval_node, XTest.eval_boolVar, Function.update_self,
                      Bool.false_eq_true, ↓reduceIte] at hF
                    rwa [XADD.eval_update_of_allTestsSatisfy hb₁.2 ho₁.2.1 le_rfl b false x,
                      XADD.eval_update_of_allTestsSatisfy hb₂.2 ho₂.2.1 le_rfl b false x] at hF
                  · apply ih hi₁ hi₂ (by simp at hk; omega)
                      hb₁.1 hb₂.1 ho₁.2.2.1 ho₂.2.2.1 hr₁.2.1 hr₂.2.1
                    intro b x; have hT := hev (Function.update b i₁ true) x
                    simp only [XADD.eval_node, XTest.eval_boolVar, Function.update_self,
                      ↓reduceIte] at hT
                    rwa [XADD.eval_update_of_allTestsSatisfy hb₁.1 ho₁.1 le_rfl b true x,
                      XADD.eval_update_of_allTestsSatisfy hb₂.1 ho₂.1 le_rfl b true x] at hT
              rw [show hi₁ = hi₂ from hbr true, show lo₁ = lo₂ from hbr false]
            · exact absurd (hsplit (by simp at hk; omega) hb₂.1 hb₂.2 hb₁ ho₂.1 ho₂.2.1
                ⟨hgt, ho₁.1.mono fun _ h ↦ hgt.trans h, ho₁.2.1.mono fun _ h ↦ hgt.trans h⟩
                ho₂.2.2.1 ho₂.2.2.2 hr₂.2.1 hr₂.2.2 hr₂.1 fun b x ↦ (hev b x).symm) id
          | polyLe _ | polyGe _ | polyLt _ => cases hb₂
      | polyLe _ | polyGe _ | polyLt _ => cases hb₁

/-- Bryant's canonicity theorem for ordered, reduced boolean Algebraic Decision Diagrams (ADDs). -/
theorem add_canonical_of_ordered_reduced (rank : XTest m n → ℕ)
    (hinj : ∀ i j : Fin m, rank (.boolVar i) = rank (.boolVar j) → i = j)
    {F₁ F₂ : XADD m n} (hb₁ : F₁.IsBooleanADD) (hb₂ : F₂.IsBooleanADD)
    (ho₁ : F₁.IsOrdered rank) (ho₂ : F₂.IsOrdered rank) (hr₁ : F₁.IsReduced) (hr₂ : F₂.IsReduced)
    (heq : ∀ b x, F₁.eval b x = F₂.eval b x) : F₁ = F₂ :=
  add_canonical_aux rank hinj (F₁.nodeCount + F₂.nodeCount) F₁ F₂ le_rfl
    hb₁ hb₂ ho₁ ho₂ hr₁ hr₂ heq

end

end

end Papers.arxiv_2511_02093
