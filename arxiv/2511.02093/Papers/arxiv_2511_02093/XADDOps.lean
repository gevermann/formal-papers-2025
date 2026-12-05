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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2511_02093.XADD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# XADD Binary Operations, Reordering, and Quadratic Root-Splitting Linearization

Formalizes binary symbolic operations (`Apply`, `ComputeResult`, `ChooseEarliestVar`),
extended-real `ComputeResult` rules, `Reorder`, boolean marginalization, and univariate
quadratic root-splitting linearization (`ReduceLinearize` / `GetRoots`) on `XADD`s.

## Main declarations

* `XBinOp`, `XADD.computeResult?`, `XExtVal`, `XExtVal.computeResult?`,
  `XADD.chooseEarliestVar?`, `XADD.apply`, `XADD.isReduced_apply`, `XADD.isOrdered_apply`,
  `XADD.indicator`, `XADD.reorder`, `XADD.isReduced_reorder`, `XADD.isOrdered_reorder`,
  `XADD.exists_rank_isOrdered_reorder`, `xaddPolyReorderWitness_reordered`,
  `XADD.marginalizeBool`: binary operations, extended-real rules, non-vacuous finite-diagram
  reordering, and marginalization.
* `XTest.IsLinear`, `XTest.IsQuadraticOrBool`, `XADD.IsLinear`, `XQuadCmp`,
  `XADD.linearizeQuadTest`, `XADD.linearizeNode`, `XADD.reduceLinearize`: quadratic linearization.

## Source correspondence

Section 4.2 (`\label{XADD}`, lines 1510–1731: Algorithm 8 `\label{alg:reorder}`, Algorithm 9
`\label{algLinearize}`, Algorithm 10 `\label{algChooseVarBranch}`, and Table 1
`\label{tab:ComputeResultXADD}`) of `arXiv:2511.02093v1` (`ExactSDP-JAIR9.tex`). Proved under
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_02093

noncomputable section

section
variable {m n : ℕ}

/-! ### Binary Operations: `ComputeResult`, `ChooseEarliestVar`, `Apply`, and `Reorder` -/

/-- Binary operations supported by XADD `Apply` (`⊕`, `⊖`, `⊗`, `max`, `min`). -/
inductive XBinOp : Type | add | sub | mul | max | min deriving DecidableEq, Repr

/-- Real-valued semantics of a binary XADD operation. -/
def XBinOp.eval (op : XBinOp) (a b : ℝ) : ℝ := match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .max => _root_.Max.max a b | .min => _root_.Min.min a b
theorem XBinOp.eval_def (op : XBinOp) (a b : ℝ) : op.eval a b = match op with
    | .add => a + b | .sub => a - b | .mul => a * b
    | .max => _root_.Max.max a b | .min => _root_.Min.min a b := by cases op <;> rfl
@[simp] theorem XBinOp.eval_add (a b : ℝ) : XBinOp.add.eval a b = a + b := rfl
@[simp] theorem XBinOp.eval_sub (a b : ℝ) : XBinOp.sub.eval a b = a - b := rfl
@[simp] theorem XBinOp.eval_mul (a b : ℝ) : XBinOp.mul.eval a b = a * b := rfl
@[simp] theorem XBinOp.eval_max (a b : ℝ) : XBinOp.max.eval a b = _root_.Max.max a b := rfl
@[simp] theorem XBinOp.eval_min (a b : ℝ) : XBinOp.min.eval a b = _root_.Min.min a b := rfl

/-- Predicate distinguishing arithmetic operations (`add`, `sub`, `mul`) from `max`/`min`. -/
def XBinOp.IsArith : XBinOp → Prop | .add | .sub | .mul => True | .max | .min => False
theorem XBinOp.isArith_def (op : XBinOp) :
    op.IsArith = match op with | .add | .sub | .mul => True | .max | .min => False := by
  cases op <;> rfl
@[simp] theorem XBinOp.isArith_add : XBinOp.add.IsArith := trivial
@[simp] theorem XBinOp.isArith_mul : XBinOp.mul.IsArith := trivial

/-- Short-circuit leaf and algebraic identity rules (`ComputeResult`) for XADDs. -/
def XADD.computeResult? (op : XBinOp) (F₁ F₂ : XADD m n) : Option (XADD m n) :=
  match F₁, F₂ with
  | .leaf p₁, .leaf p₂ => match op with
    | .add => some (.leaf (p₁ + p₂)) | .sub => some (.leaf (p₁ - p₂))
    | .mul => some (.leaf (p₁ * p₂))
    | .max => some (XADD.mkNode (.polyLt (p₂ - p₁)) (.leaf p₁) (.leaf p₂))
    | .min => some (XADD.mkNode (.polyLt (p₁ - p₂)) (.leaf p₁) (.leaf p₂))
  | _, .leaf p₂ => cIte (op = .add ∧ p₂ = 0) (some F₁) (cIte (op = .sub ∧ p₂ = 0) (some F₁)
      (cIte (op = .mul ∧ p₂ = 1) (some F₁) (cIte (op = .mul ∧ p₂ = 0) (some (.leaf 0)) none)))
  | .leaf p₁, _ => cIte (op = .add ∧ p₁ = 0) (some F₂)
      (cIte (op = .mul ∧ p₁ = 1) (some F₂) (cIte (op = .mul ∧ p₁ = 0) (some (.leaf 0)) none))
  | _, _ => none
theorem XADD.computeResult?_def (op : XBinOp) (F₁ F₂ : XADD m n) : XADD.computeResult? op F₁ F₂ =
    match F₁, F₂ with
    | .leaf p₁, .leaf p₂ => match op with
      | .add => some (.leaf (p₁ + p₂)) | .sub => some (.leaf (p₁ - p₂))
      | .mul => some (.leaf (p₁ * p₂))
      | .max => some (XADD.mkNode (.polyLt (p₂ - p₁)) (.leaf p₁) (.leaf p₂))
      | .min => some (XADD.mkNode (.polyLt (p₁ - p₂)) (.leaf p₁) (.leaf p₂))
    | _, .leaf p₂ => cIte (op = .add ∧ p₂ = 0) (some F₁) (cIte (op = .sub ∧ p₂ = 0) (some F₁)
        (cIte (op = .mul ∧ p₂ = 1) (some F₁) (cIte (op = .mul ∧ p₂ = 0) (some (.leaf 0)) none)))
    | .leaf p₁, _ => cIte (op = .add ∧ p₁ = 0) (some F₂)
        (cIte (op = .mul ∧ p₁ = 1) (some F₂) (cIte (op = .mul ∧ p₁ = 0) (some (.leaf 0)) none))
    | _, _ => none := by cases F₁ <;> cases F₂ <;> rfl
@[simp] theorem XADD.computeResult?_leaf_leaf (op : XBinOp) (p₁ p₂ : MvPolynomial (Fin n) ℝ) :
    XADD.computeResult? op (.leaf p₁ : XADD m n) (.leaf p₂) = match op with
      | .add => some (.leaf (p₁ + p₂)) | .sub => some (.leaf (p₁ - p₂))
      | .mul => some (.leaf (p₁ * p₂))
      | .max => some (XADD.mkNode (.polyLt (p₂ - p₁)) (.leaf p₁) (.leaf p₂))
      | .min => some (XADD.mkNode (.polyLt (p₁ - p₂)) (.leaf p₁) (.leaf p₂)) := rfl

private theorem XADD.computeResult?_cases {op : XBinOp} {F₁ F₂ R : XADD m n}
    (h : XADD.computeResult? op F₁ F₂ = some R) :
    (∃ p₁ p₂, F₁ = .leaf p₁ ∧ F₂ = .leaf p₂) ∨
      (op = .add ∧ ((F₂ = .leaf 0 ∧ R = F₁) ∨ (F₁ = .leaf 0 ∧ R = F₂))) ∨
      (op = .sub ∧ F₂ = .leaf 0 ∧ R = F₁) ∨
      (op = .mul ∧ ((F₂ = .leaf 1 ∧ R = F₁) ∨ (F₁ = .leaf 1 ∧ R = F₂) ∨
        ((F₂ = .leaf 0 ∨ F₁ = .leaf 0) ∧ R = .leaf 0))) := by
  cases F₁ <;> cases F₂
  · exact Or.inl ⟨_, _, rfl, rfl⟩
  · simp only [computeResult?, cIte_def] at h; split_ifs at h <;> cases h <;> simp_all
  · simp only [computeResult?, cIte_def] at h; split_ifs at h <;> cases h <;> simp_all
  · simp [computeResult?] at h

private theorem XADD.computeResult?_mem {op : XBinOp} {F₁ F₂ R : XADD m n}
    (h : XADD.computeResult? op F₁ F₂ = some R) :
    (∃ p₁ p₂, F₁ = .leaf p₁ ∧ F₂ = .leaf p₂) ∨ R = F₁ ∨ R = F₂ ∨ R = .leaf 0 := by
  rcases computeResult?_cases h with
    h | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> simp_all

/-- `XADD.computeResult?` agrees with `XBinOp.eval` on every returned result. -/
theorem XADD.eval_computeResult? {op : XBinOp} {F₁ F₂ R : XADD m n}
    (hres : XADD.computeResult? op F₁ F₂ = some R) (b : Fin m → Bool) (x : Fin n → ℝ) :
    R.eval b x = op.eval (F₁.eval b x) (F₂.eval b x) := by
  rcases XADD.computeResult?_cases hres with
    ⟨p₁, p₂, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
  · cases op <;> simp only [computeResult?_leaf_leaf, Option.some.injEq] at hres <;> subst hres <;>
      simp only [eval_leaf, eval_mkNode, XTest.eval_polyLt, cBool_eq_true, map_add, map_sub,
        map_mul, XBinOp.eval_add, XBinOp.eval_sub, XBinOp.eval_mul, XBinOp.eval_max,
        XBinOp.eval_min]
    · by_cases h : MvPolynomial.eval x p₂ - MvPolynomial.eval x p₁ < 0 <;>
        [simp [h, max_eq_left_of_lt (sub_lt_zero.mp h)];
         simp [h, max_eq_right (sub_nonneg.mp (not_lt.mp h))]]
    · by_cases h : MvPolynomial.eval x p₁ - MvPolynomial.eval x p₂ < 0 <;>
        [simp [h, min_eq_left_of_lt (sub_lt_zero.mp h)];
         simp [h, min_eq_right (sub_nonneg.mp (not_lt.mp h))]]
  all_goals simp

/-- `XADD.computeResult?` preserves reducedness. -/
theorem XADD.isReduced_computeResult? {op : XBinOp} {F₁ F₂ R : XADD m n} (hr₁ : F₁.IsReduced)
    (hr₂ : F₂.IsReduced) (hres : XADD.computeResult? op F₁ F₂ = some R) : R.IsReduced := by
  rcases XADD.computeResult?_mem hres with ⟨p₁, p₂, rfl, rfl⟩ | rfl | rfl | rfl
  · cases op <;> simp only [computeResult?_leaf_leaf, Option.some.injEq] at hres <;>
      subst hres <;> simp [isReduced_mkNode]
  all_goals simp [hr₁, hr₂]

/-- Arithmetic `computeResult?` preserves `AllTestsSatisfy P`. -/
theorem XADD.allTestsSatisfy_computeResult? {P : XTest m n → Prop} {op : XBinOp}
    (hop : op.IsArith) {F₁ F₂ R : XADD m n} (h₁ : F₁.AllTestsSatisfy P)
    (h₂ : F₂.AllTestsSatisfy P) (hres : XADD.computeResult? op F₁ F₂ = some R) :
    R.AllTestsSatisfy P := by
  rcases XADD.computeResult?_mem hres with ⟨p₁, p₂, rfl, rfl⟩ | rfl | rfl | rfl
  · cases op <;> simp only [computeResult?_leaf_leaf, Option.some.injEq] at hres <;>
      first | exact False.elim hop | (rw [← hres]; simp)
  all_goals simp [h₁, h₂]

/-- Arithmetic `computeResult?` preserves `IsOrdered rank`. -/
theorem XADD.isOrdered_computeResult? {rank : XTest m n → ℕ} {op : XBinOp} (hop : op.IsArith)
    {F₁ F₂ R : XADD m n} (h₁ : F₁.IsOrdered rank) (h₂ : F₂.IsOrdered rank)
    (hres : XADD.computeResult? op F₁ F₂ = some R) : R.IsOrdered rank := by
  rcases XADD.computeResult?_mem hres with ⟨p₁, p₂, rfl, rfl⟩ | rfl | rfl | rfl
  · cases op <;> simp only [computeResult?_leaf_leaf, Option.some.injEq] at hres <;>
      first | exact False.elim hop | (rw [← hres]; simp)
  all_goals simp [h₁, h₂]

/-- Extended-real leaf values (`-∞`, `Poly`, `+∞`) supporting extended `ComputeResult` entries. -/
inductive XExtVal (n : ℕ) : Type
  | bot : XExtVal n | fin (p : MvPolynomial (Fin n) ℝ) : XExtVal n | top : XExtVal n

/-- Extended-real evaluation of an `XExtVal` in `EReal`. -/
def XExtVal.eval (v : XExtVal n) (x : Fin n → ℝ) : EReal :=
  match v with | .bot => ⊥ | .fin p => (MvPolynomial.eval x p : EReal) | .top => ⊤
theorem XExtVal.eval_def (v : XExtVal n) (x : Fin n → ℝ) : v.eval x = match v with
    | .bot => ⊥ | .fin p => (MvPolynomial.eval x p : EReal) | .top => ⊤ := by cases v <;> rfl

/-- Binary evaluation on `EReal` corresponding to `XBinOp`. -/
def XBinOp.evalEReal (op : XBinOp) (a b : EReal) : EReal := match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .max => _root_.Max.max a b | .min => _root_.Min.min a b
theorem XBinOp.evalEReal_def (op : XBinOp) (a b : EReal) : op.evalEReal a b = match op with
    | .add => a + b | .sub => a - b | .mul => a * b
    | .max => _root_.Max.max a b | .min => _root_.Min.min a b := by cases op <;> rfl

/-- Short-circuit `ComputeResult` rules for extended-real values `⊥ = -∞`, `fin p`, `⊤ = +∞`. -/
def XExtVal.computeResult? (op : XBinOp) (v₁ v₂ : XExtVal n) : Option (XExtVal n) :=
  match op, v₁, v₂ with
  | .add, .fin p₁, .fin p₂ => some (.fin (p₁ + p₂))
  | .sub, .fin p₁, .fin p₂ => some (.fin (p₁ - p₂))
  | .mul, .fin p₁, .fin p₂ => some (.fin (p₁ * p₂))
  | .add, .fin _, .top | .add, .top, .fin _ | .add, .top, .top => some .top
  | .mul, .fin p, .top => cIte (∀ x, 0 < MvPolynomial.eval x p) (some .top) none
  | .mul, .top, .top => some .top | .max, _, .top | .max, .top, _ => some .top
  | .max, x, .bot | .max, .bot, x => some x | _, _, _ => none
theorem XExtVal.computeResult?_def (op : XBinOp) (v₁ v₂ : XExtVal n) :
    XExtVal.computeResult? op v₁ v₂ = match op, v₁, v₂ with
      | .add, .fin p₁, .fin p₂ => some (.fin (p₁ + p₂))
      | .sub, .fin p₁, .fin p₂ => some (.fin (p₁ - p₂))
      | .mul, .fin p₁, .fin p₂ => some (.fin (p₁ * p₂))
      | .add, .fin _, .top | .add, .top, .fin _ | .add, .top, .top => some .top
      | .mul, .fin p, .top => cIte (∀ x, 0 < MvPolynomial.eval x p) (some .top) none
      | .mul, .top, .top => some .top | .max, _, .top | .max, .top, _ => some .top
      | .max, x, .bot | .max, .bot, x => some x | _, _, _ => none := by
  cases op <;> cases v₁ <;> cases v₂ <;> rfl

/-- Extended-real `computeResult?` rules agree with `op.evalEReal` on `EReal`. -/
theorem XExtVal.eval_computeResult? {op : XBinOp} {v₁ v₂ r : XExtVal n}
    (hres : XExtVal.computeResult? op v₁ v₂ = some r) (x : Fin n → ℝ) :
    r.eval x = op.evalEReal (v₁.eval x) (v₂.eval x) := by
  cases op <;> cases v₁ <;> cases v₂ <;> simp only [computeResult?, cIte_def] at hres <;>
    try contradiction
  all_goals first
    | (split_ifs at hres with hp; cases hres; exact (EReal.coe_mul_top_of_pos (hp x)).symm)
    | (cases hres; simp [XExtVal.eval, XBinOp.evalEReal, EReal.coe_add])

/-- `ChooseEarliestVar`: selects the smallest-ranked root decision test between two XADDs. -/
def XADD.chooseEarliestVar? (rank : XTest m n → ℕ) (F₁ F₂ : XADD m n) : Option (XTest m n) :=
  match F₁, F₂ with
  | .node t₁ _ _, .node t₂ _ _ => some (if rank t₁ ≤ rank t₂ then t₁ else t₂)
  | .node t₁ _ _, .leaf _ => some t₁ | .leaf _, .node t₂ _ _ => some t₂ | .leaf _, .leaf _ => none
theorem XADD.chooseEarliestVar?_def (rank : XTest m n → ℕ) (F₁ F₂ : XADD m n) :
    XADD.chooseEarliestVar? rank F₁ F₂ = match F₁, F₂ with
      | .node t₁ _ _, .node t₂ _ _ => some (if rank t₁ ≤ rank t₂ then t₁ else t₂)
      | .node t₁ _ _, .leaf _ => some t₁ | .leaf _, .node t₂ _ _ => some t₂
      | .leaf _, .leaf _ => none := by cases F₁ <;> cases F₂ <;> rfl
@[simp] theorem XADD.chooseEarliestVar?_leaf_leaf (rank : XTest m n → ℕ)
    (p₁ p₂ : MvPolynomial (Fin n) ℝ) :
    XADD.chooseEarliestVar? rank (.leaf p₁ : XADD m n) (.leaf p₂) = none := rfl
@[simp] theorem XADD.chooseEarliestVar?_node_node (rank : XTest m n → ℕ) (t₁ t₂ : XTest m n)
    (hi₁ lo₁ hi₂ lo₂ : XADD m n) : XADD.chooseEarliestVar? rank (.node t₁ hi₁ lo₁)
      (.node t₂ hi₂ lo₂) = some (if rank t₁ ≤ rank t₂ then t₁ else t₂) := rfl

/-- Recursive binary `Apply` algorithm for XADDs using `computeResult?`, `rank`, and `mkNode`. -/
def XADD.apply (rank : XTest m n → ℕ) (op : XBinOp) (F₁ F₂ : XADD m n) : XADD m n :=
  match XADD.computeResult? op F₁ F₂ with
  | some res => res
  | none => match F₁, F₂ with
    | .leaf _, .leaf _ => .leaf 0
    | .node t₁ hi₁ lo₁, .leaf p₂ =>
      XADD.mkNode t₁ (XADD.apply rank op hi₁ (.leaf p₂)) (XADD.apply rank op lo₁ (.leaf p₂))
    | .leaf p₁, .node t₂ hi₂ lo₂ =>
      XADD.mkNode t₂ (XADD.apply rank op (.leaf p₁) hi₂) (XADD.apply rank op (.leaf p₁) lo₂)
    | .node t₁ hi₁ lo₁, .node t₂ hi₂ lo₂ => cIte (t₁ = t₂)
        (XADD.mkNode t₁ (XADD.apply rank op hi₁ hi₂) (XADD.apply rank op lo₁ lo₂))
        (if rank t₁ ≤ rank t₂ then XADD.mkNode t₁ (XADD.apply rank op hi₁ (.node t₂ hi₂ lo₂))
            (XADD.apply rank op lo₁ (.node t₂ hi₂ lo₂))
        else XADD.mkNode t₂ (XADD.apply rank op (.node t₁ hi₁ lo₁) hi₂)
            (XADD.apply rank op (.node t₁ hi₁ lo₁) lo₂))
termination_by F₁.nodeCount + F₂.nodeCount
decreasing_by all_goals first
  | (simp [XADD.nodeCount_leaf, XADD.nodeCount_node]; done)
  | (simp [XADD.nodeCount_leaf, XADD.nodeCount_node]; omega)

theorem XADD.apply_def (rank : XTest m n → ℕ) (op : XBinOp) (F₁ F₂ : XADD m n) :
    XADD.apply rank op F₁ F₂ = match XADD.computeResult? op F₁ F₂ with
      | some res => res
      | none => match F₁, F₂ with
        | .leaf _, .leaf _ => .leaf 0
        | .node t₁ hi₁ lo₁, .leaf p₂ =>
          XADD.mkNode t₁ (XADD.apply rank op hi₁ (.leaf p₂)) (XADD.apply rank op lo₁ (.leaf p₂))
        | .leaf p₁, .node t₂ hi₂ lo₂ =>
          XADD.mkNode t₂ (XADD.apply rank op (.leaf p₁) hi₂) (XADD.apply rank op (.leaf p₁) lo₂)
        | .node t₁ hi₁ lo₁, .node t₂ hi₂ lo₂ => cIte (t₁ = t₂)
            (XADD.mkNode t₁ (XADD.apply rank op hi₁ hi₂) (XADD.apply rank op lo₁ lo₂))
            (if rank t₁ ≤ rank t₂ then XADD.mkNode t₁ (XADD.apply rank op hi₁ (.node t₂ hi₂ lo₂))
                (XADD.apply rank op lo₁ (.node t₂ hi₂ lo₂))
            else XADD.mkNode t₂ (XADD.apply rank op (.node t₁ hi₁ lo₁) hi₂)
                (XADD.apply rank op (.node t₁ hi₁ lo₁) lo₂)) := XADD.apply.eq_def _ _ _ _

private theorem XADD.apply_induct_aux (rank : XTest m n → ℕ) (op : XBinOp)
    (P : XADD m n → XADD m n → XADD m n → Prop)
    (hbase : ∀ F₁ F₂ R, XADD.computeResult? op F₁ F₂ = some R → P F₁ F₂ R)
    (hsame : ∀ t₁ hi₁ lo₁ hi₂ lo₂, P hi₁ hi₂ (XADD.apply rank op hi₁ hi₂) →
      P lo₁ lo₂ (XADD.apply rank op lo₁ lo₂) → P (.node t₁ hi₁ lo₁) (.node t₁ hi₂ lo₂)
        (XADD.mkNode t₁ (XADD.apply rank op hi₁ hi₂) (XADD.apply rank op lo₁ lo₂)))
    (hleft : ∀ t₁ hi₁ lo₁ F₂,
      (∀ t₂ hi₂ lo₂, F₂ = .node t₂ hi₂ lo₂ → t₁ ≠ t₂ ∧ rank t₁ ≤ rank t₂) →
      P hi₁ F₂ (XADD.apply rank op hi₁ F₂) → P lo₁ F₂ (XADD.apply rank op lo₁ F₂) →
      P (.node t₁ hi₁ lo₁) F₂
        (XADD.mkNode t₁ (XADD.apply rank op hi₁ F₂) (XADD.apply rank op lo₁ F₂)))
    (hright : ∀ F₁ t₂ hi₂ lo₂,
      (∀ t₁ hi₁ lo₁, F₁ = .node t₁ hi₁ lo₁ → rank t₂ < rank t₁) →
      P F₁ hi₂ (XADD.apply rank op F₁ hi₂) → P F₁ lo₂ (XADD.apply rank op F₁ lo₂) →
      P F₁ (.node t₂ hi₂ lo₂)
        (XADD.mkNode t₂ (XADD.apply rank op F₁ hi₂) (XADD.apply rank op F₁ lo₂))) :
    ∀ k : ℕ, ∀ F₁ F₂ : XADD m n, F₁.nodeCount + F₂.nodeCount ≤ k →
      P F₁ F₂ (XADD.apply rank op F₁ F₂) := by
  intro k; induction k with
  | zero => intro F₁ _ hk; exact absurd F₁.nodeCount_pos (by omega)
  | succ k ih =>
    intro F₁ F₂ hk; rw [XADD.apply_def]
    cases hcr : XADD.computeResult? op F₁ F₂ with
    | some res => exact hbase F₁ F₂ res hcr
    | none => cases F₁ with
      | leaf p₁ => cases F₂ with
        | leaf _ => cases op <;> simp at hcr
        | node t₂ hi₂ lo₂ =>
          dsimp only
          exact hright (.leaf p₁) t₂ hi₂ lo₂ (fun _ _ _ h ↦ nomatch h)
            (ih _ hi₂ (by simp at hk ⊢; omega)) (ih _ lo₂ (by simp at hk ⊢; omega))
      | node t₁ hi₁ lo₁ => cases F₂ with
        | leaf p₂ =>
          dsimp only
          exact hleft t₁ hi₁ lo₁ (.leaf p₂) (fun _ _ _ h ↦ nomatch h)
            (ih hi₁ _ (by simp at hk ⊢; omega)) (ih lo₁ _ (by simp at hk ⊢; omega))
        | node t₂ hi₂ lo₂ =>
          dsimp only; by_cases heq : t₁ = t₂
          · subst heq; rw [cIte_pos rfl]; exact hsame t₁ hi₁ lo₁ hi₂ lo₂
              (ih hi₁ hi₂ (by simp at hk ⊢; omega)) (ih lo₁ lo₂ (by simp at hk ⊢; omega))
          · rw [cIte_neg heq]; split_ifs with hrank
            · exact hleft t₁ hi₁ lo₁ (.node t₂ hi₂ lo₂)
                (fun _ _ _ h ↦ by cases h; exact ⟨heq, hrank⟩)
                (ih hi₁ _ (by simp at hk ⊢; omega)) (ih lo₁ _ (by simp at hk ⊢; omega))
            · exact hright (.node t₁ hi₁ lo₁) t₂ hi₂ lo₂
                (fun _ _ _ h ↦ by cases h; exact Nat.lt_of_not_le hrank)
                (ih _ hi₂ (by simp at hk ⊢; omega)) (ih _ lo₂ (by simp at hk ⊢; omega))

@[simp] theorem XADD.eval_apply (rank : XTest m n → ℕ) (op : XBinOp) (F₁ F₂ : XADD m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) :
    (XADD.apply rank op F₁ F₂).eval b x = op.eval (F₁.eval b x) (F₂.eval b x) := by
  refine XADD.apply_induct_aux rank op
    (fun A B R ↦ R.eval b x = op.eval (A.eval b x) (B.eval b x))
    (fun _ _ _ h ↦ XADD.eval_computeResult? h b x) ?_ ?_ ?_
    (F₁.nodeCount + F₂.nodeCount) F₁ F₂ le_rfl
  · intro t _ _ _ _ ih₁ ih₂; simp [ih₁, ih₂]; cases t.eval b x <;> rfl
  · intro t _ _ _ _ ih₁ ih₂; simp [ih₁, ih₂]; cases t.eval b x <;> rfl
  · intro _ t _ _ _ ih₁ ih₂; simp [ih₁, ih₂]; cases t.eval b x <;> rfl

/-- Binary `Apply` preserves reducedness when both operands are reduced. -/
theorem XADD.isReduced_apply (rank : XTest m n → ℕ) (op : XBinOp) {F₁ F₂ : XADD m n}
    (hr₁ : F₁.IsReduced) (hr₂ : F₂.IsReduced) : (XADD.apply rank op F₁ F₂).IsReduced :=
  XADD.apply_induct_aux rank op (fun A B R ↦ A.IsReduced → B.IsReduced → R.IsReduced)
    (fun _ _ _ h hA hB ↦ XADD.isReduced_computeResult? hA hB h)
    (fun t₁ _ _ _ _ ih₁ ih₂ hA hB ↦
      XADD.isReduced_mkNode t₁ (ih₁ hA.2.1 hB.2.1) (ih₂ hA.2.2 hB.2.2))
    (fun t₁ _ _ _ _ ih₁ ih₂ hA hB ↦ XADD.isReduced_mkNode t₁ (ih₁ hA.2.1 hB) (ih₂ hA.2.2 hB))
    (fun _ t₂ _ _ _ ih₁ ih₂ hA hB ↦ XADD.isReduced_mkNode t₂ (ih₁ hA hB.2.1) (ih₂ hA hB.2.2))
    (F₁.nodeCount + F₂.nodeCount) F₁ F₂ le_rfl hr₁ hr₂

/-- Arithmetic `Apply` (`⊕`, `⊖`, `⊗`) preserves test invariants lifted across nodes. -/
theorem XADD.allTestsSatisfy_apply (rank : XTest m n → ℕ) {P : XTest m n → Prop} {op : XBinOp}
    (hop : op.IsArith) {F₁ F₂ : XADD m n} (h₁ : F₁.AllTestsSatisfy P)
    (h₂ : F₂.AllTestsSatisfy P) : (XADD.apply rank op F₁ F₂).AllTestsSatisfy P :=
  XADD.apply_induct_aux rank op
    (fun A B R ↦ A.AllTestsSatisfy P → B.AllTestsSatisfy P → R.AllTestsSatisfy P)
    (fun _ _ _ h hA hB ↦ XADD.allTestsSatisfy_computeResult? hop hA hB h)
    (fun _ _ _ _ _ ih₁ ih₂ hA hB ↦
      XADD.allTestsSatisfy_mkNode hA.1 (ih₁ hA.2.1 hB.2.1) (ih₂ hA.2.2 hB.2.2))
    (fun _ _ _ _ _ ih₁ ih₂ hA hB ↦ XADD.allTestsSatisfy_mkNode hA.1 (ih₁ hA.2.1 hB) (ih₂ hA.2.2 hB))
    (fun _ _ _ _ _ ih₁ ih₂ hA hB ↦ XADD.allTestsSatisfy_mkNode hB.1 (ih₁ hA hB.2.1) (ih₂ hA hB.2.2))
    (F₁.nodeCount + F₂.nodeCount) F₁ F₂ le_rfl h₁ h₂

private theorem allTestsSatisfy_lt_of_ordered {rank : XTest m n → ℕ} {r : ℕ} {F : XADD m n}
    (ho : F.IsOrdered rank) (hlt : ∀ t hi lo, F = .node t hi lo → r < rank t) :
    F.AllTestsSatisfy (fun t ↦ r < rank t) := by
  cases F with
  | leaf _ => simp
  | node t hi lo => exact ⟨hlt t hi lo rfl, ho.1.mono fun _ h ↦ (hlt t hi lo rfl).trans h,
      ho.2.1.mono fun _ h ↦ (hlt t hi lo rfl).trans h⟩

/-- Arithmetic `Apply` (`⊕`, `⊖`, `⊗`) preserves `rank`-orderedness whenever `rank` assigns
distinct keys to distinct tests satisfying `P` and both operands satisfy `AllTestsSatisfy P`. -/
theorem XADD.isOrdered_apply_of_allTestsSatisfy {P : XTest m n → Prop} {rank : XTest m n → ℕ}
    (hinj : ∀ ⦃t₁ t₂⦄, P t₁ → P t₂ → rank t₁ = rank t₂ → t₁ = t₂)
    {op : XBinOp} (hop : op.IsArith) {F₁ F₂ : XADD m n}
    (hP₁ : F₁.AllTestsSatisfy P) (hP₂ : F₂.AllTestsSatisfy P)
    (ho₁ : F₁.IsOrdered rank) (ho₂ : F₂.IsOrdered rank) :
    (XADD.apply rank op F₁ F₂).IsOrdered rank := by
  refine XADD.apply_induct_aux rank op
    (fun A B R ↦ A.AllTestsSatisfy P → B.AllTestsSatisfy P →
      A.IsOrdered rank → B.IsOrdered rank → R.IsOrdered rank)
    (fun _ _ _ h _ _ hA hB ↦ XADD.isOrdered_computeResult? hop hA hB h) ?_ ?_ ?_
    (F₁.nodeCount + F₂.nodeCount) F₁ F₂ le_rfl hP₁ hP₂ ho₁ ho₂
  · intro t₁ _ _ _ _ ih₁ ih₂ hAP hBP hA hB
    exact XADD.isOrdered_mkNode rank t₁ (XADD.allTestsSatisfy_apply rank hop hA.1 hB.1)
      (XADD.allTestsSatisfy_apply rank hop hA.2.1 hB.2.1)
      (ih₁ hAP.2.1 hBP.2.1 hA.2.2.1 hB.2.2.1) (ih₂ hAP.2.2 hBP.2.2 hA.2.2.2 hB.2.2.2)
  · intro t₁ _ _ F₂ hcmp ih₁ ih₂ hAP hBP hA hB
    have ha₂ := allTestsSatisfy_lt_of_ordered hB fun t₂ hi₂ lo₂ h ↦ by
      rcases hcmp t₂ hi₂ lo₂ h with ⟨hne, hle⟩
      have ht₂ : P t₂ := by rw [h] at hBP; exact hBP.1
      exact lt_of_le_of_ne hle (fun heq ↦ hne (hinj hAP.1 ht₂ heq))
    exact XADD.isOrdered_mkNode rank t₁ (XADD.allTestsSatisfy_apply rank hop hA.1 ha₂)
      (XADD.allTestsSatisfy_apply rank hop hA.2.1 ha₂)
      (ih₁ hAP.2.1 hBP hA.2.2.1 hB) (ih₂ hAP.2.2 hBP hA.2.2.2 hB)
  · intro F₁ t₂ _ _ hcmp ih₁ ih₂ hAP hBP hA hB
    have ha₁ := allTestsSatisfy_lt_of_ordered hA hcmp
    exact XADD.isOrdered_mkNode rank t₂ (XADD.allTestsSatisfy_apply rank hop ha₁ hB.1)
      (XADD.allTestsSatisfy_apply rank hop ha₁ hB.2.1)
      (ih₁ hAP hBP.2.1 hA hB.2.2.1) (ih₂ hAP hBP.2.2 hA hB.2.2.2)

/-- Arithmetic `Apply` (`⊕`, `⊖`, `⊗`) preserves `rank`-orderedness whenever `rank` assigns
distinct keys to distinct decision tests occurring in `F₁` or `F₂`. -/
theorem XADD.isOrdered_apply {rank : XTest m n → ℕ} {op : XBinOp} (hop : op.IsArith)
    {F₁ F₂ : XADD m n}
    (hinj : ∀ ⦃t₁ t₂⦄, t₁ ∈ F₁.tests ++ F₂.tests → t₂ ∈ F₁.tests ++ F₂.tests →
      rank t₁ = rank t₂ → t₁ = t₂)
    (ho₁ : F₁.IsOrdered rank) (ho₂ : F₂.IsOrdered rank) :
    (XADD.apply rank op F₁ F₂).IsOrdered rank :=
  isOrdered_apply_of_allTestsSatisfy hinj hop
    ((XADD.allTestsSatisfy_iff_mem_tests _ F₁).mpr fun _ ht ↦ List.mem_append_left _ ht)
    ((XADD.allTestsSatisfy_iff_mem_tests _ F₂).mpr fun _ ht ↦ List.mem_append_right _ ht)
    ho₁ ho₂

/-- Indicator XADD `\mathbb{I}[t = val]` evaluating to `1` when `t` equals `val`, else `0`. -/
def XADD.indicator (t : XTest m n) (val : Bool) : XADD m n :=
  if val then .node t (.leaf 1) (.leaf 0) else .node t (.leaf 0) (.leaf 1)
theorem XADD.indicator_def (t : XTest m n) (val : Bool) : XADD.indicator t val =
    if val then .node t (.leaf 1) (.leaf 0) else .node t (.leaf 0) (.leaf 1) := rfl
@[simp] theorem XADD.eval_indicator (t : XTest m n) (val : Bool) (b : Fin m → Bool)
    (x : Fin n → ℝ) : (XADD.indicator t val).eval b x = if t.eval b x = val then 1 else 0 := by
  cases val <;> cases ht : t.eval b x <;> simp [XADD.indicator, ht]
/-- Every indicator XADD `XADD.indicator t val` is reduced. -/
theorem XADD.isReduced_indicator (t : XTest m n) (val : Bool) :
    (XADD.indicator t val).IsReduced := by cases val <;> simp [XADD.indicator]
/-- Every single-test indicator XADD `XADD.indicator t val` is `rank`-ordered. -/
theorem XADD.isOrdered_indicator (rank : XTest m n → ℕ) (t : XTest m n) (val : Bool) :
    (XADD.indicator t val).IsOrdered rank := by cases val <;> simp [XADD.indicator]
private theorem XADD.allTestsSatisfy_indicator {P : XTest m n → Prop} {t : XTest m n} (ht : P t)
    (val : Bool) : (XADD.indicator t val).AllTestsSatisfy P := by
  cases val <;> simp [XADD.indicator, ht]

/-- `Reorder`: converts an arbitrarily ordered XADD into an ordered, reduced XADD. -/
def XADD.reorder (rank : XTest m n → ℕ) : XADD m n → XADD m n
  | .leaf p => .leaf p
  | .node t hi lo => XADD.apply rank .add
      (XADD.apply rank .mul (hi.reorder rank) (XADD.indicator t true))
      (XADD.apply rank .mul (lo.reorder rank) (XADD.indicator t false))
theorem XADD.reorder_def (rank : XTest m n → ℕ) (F : XADD m n) : F.reorder rank = match F with
    | .leaf p => .leaf p
    | .node t hi lo => XADD.apply rank .add
        (XADD.apply rank .mul (hi.reorder rank) (XADD.indicator t true))
        (XADD.apply rank .mul (lo.reorder rank) (XADD.indicator t false)) := by cases F <;> rfl
@[simp] theorem XADD.reorder_leaf (rank : XTest m n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).reorder rank = .leaf p := rfl
@[simp] theorem XADD.reorder_node (rank : XTest m n → ℕ) (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).reorder rank = XADD.apply rank .add
      (XADD.apply rank .mul (hi.reorder rank) (XADD.indicator t true))
      (XADD.apply rank .mul (lo.reorder rank) (XADD.indicator t false)) := rfl
@[simp] theorem XADD.eval_reorder (rank : XTest m n → ℕ) (F : XADD m n) (b : Fin m → Bool)
    (x : Fin n → ℝ) : (F.reorder rank).eval b x = F.eval b x := by
  induction F with
  | leaf _ => rfl
  | node t _ _ ih₁ ih₂ => simp [ih₁, ih₂]; cases t.eval b x <;> simp
/-- `XADD.reorder` always produces a reduced XADD. -/
theorem XADD.isReduced_reorder (rank : XTest m n → ℕ) (F : XADD m n) :
    (F.reorder rank).IsReduced := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [reorder_node]; exact isReduced_apply rank .add
      (isReduced_apply rank .mul ih₁ (isReduced_indicator t true))
      (isReduced_apply rank .mul ih₂ (isReduced_indicator t false))

/-- `XADD.reorder` introduces no decision tests outside those already satisfying `P` in `F`. -/
theorem XADD.allTestsSatisfy_reorder (rank : XTest m n → ℕ) {P : XTest m n → Prop}
    {F : XADD m n} (hF : F.AllTestsSatisfy P) : (F.reorder rank).AllTestsSatisfy P := by
  induction F with
  | leaf _ => trivial
  | node t _ _ ih₁ ih₂ =>
    rw [reorder_node]; exact allTestsSatisfy_apply rank XBinOp.isArith_add
      (allTestsSatisfy_apply rank XBinOp.isArith_mul (ih₁ hF.2.1)
        (allTestsSatisfy_indicator hF.1 true))
      (allTestsSatisfy_apply rank XBinOp.isArith_mul (ih₂ hF.2.2)
        (allTestsSatisfy_indicator hF.1 false))

private theorem XADD.isOrdered_reorder_of_allTestsSatisfy {P : XTest m n → Prop}
    {rank : XTest m n → ℕ} (hinj : ∀ ⦃t₁ t₂⦄, P t₁ → P t₂ → rank t₁ = rank t₂ → t₁ = t₂)
    {F : XADD m n} (hF : F.AllTestsSatisfy P) : (F.reorder rank).IsOrdered rank := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    rw [reorder_node]
    exact isOrdered_apply_of_allTestsSatisfy hinj XBinOp.isArith_add
      (allTestsSatisfy_apply rank XBinOp.isArith_mul (allTestsSatisfy_reorder rank hF.2.1)
        (allTestsSatisfy_indicator hF.1 true))
      (allTestsSatisfy_apply rank XBinOp.isArith_mul (allTestsSatisfy_reorder rank hF.2.2)
        (allTestsSatisfy_indicator hF.1 false))
      (isOrdered_apply_of_allTestsSatisfy hinj XBinOp.isArith_mul
        (allTestsSatisfy_reorder rank hF.2.1) (allTestsSatisfy_indicator hF.1 true)
        (ih₁ hF.2.1) (isOrdered_indicator rank t true))
      (isOrdered_apply_of_allTestsSatisfy hinj XBinOp.isArith_mul
        (allTestsSatisfy_reorder rank hF.2.2) (allTestsSatisfy_indicator hF.1 false)
        (ih₂ hF.2.2) (isOrdered_indicator rank t false))

/-- `XADD.reorder` produces a `rank`-ordered XADD whenever `rank` assigns distinct keys to the
finitely many decision tests occurring in `F`. -/
theorem XADD.isOrdered_reorder {rank : XTest m n → ℕ} {F : XADD m n}
    (hinj : ∀ ⦃t₁ t₂⦄, t₁ ∈ F.tests → t₂ ∈ F.tests → rank t₁ = rank t₂ → t₁ = t₂) :
    (F.reorder rank).IsOrdered rank :=
  isOrdered_reorder_of_allTestsSatisfy hinj
    ((XADD.allTestsSatisfy_iff_mem_tests _ F).mpr fun _ h ↦ h)

private def listTestRank : List (XTest m n) → XTest m n → ℕ
  | [], _ => 0
  | a :: as, t => cIte (t = a) 0 (listTestRank as t + 1)

private theorem listTestRank_injOn (ts : List (XTest m n)) :
    ∀ ⦃t₁ t₂⦄, t₁ ∈ ts → t₂ ∈ ts → listTestRank ts t₁ = listTestRank ts t₂ → t₁ = t₂ := by
  induction ts with
  | nil => intro _ _ h; cases h
  | cons a as ih =>
    intro t₁ t₂ h₁ h₂ heq
    simp only [listTestRank] at heq
    by_cases e₁ : t₁ = a <;> by_cases e₂ : t₂ = a
    · exact e₁.trans e₂.symm
    · simp only [cIte_pos e₁, cIte_neg e₂] at heq; omega
    · simp only [cIte_neg e₁, cIte_pos e₂] at heq; omega
    · simp only [cIte_neg e₁, cIte_neg e₂] at heq
      have m₁ : t₁ ∈ as := (List.mem_cons.mp h₁).resolve_left e₁
      have m₂ : t₂ ∈ as := (List.mem_cons.mp h₂).resolve_left e₂
      exact ih m₁ m₂ (by omega)

/-- Every finite XADD `F` admits a ranking key `rank : XTest m n → ℕ` injective on `F.tests` so
`F.reorder rank` is simultaneously `rank`-ordered, reduced, and evaluation-equivalent to `F`. -/
theorem XADD.exists_rank_isOrdered_reorder (F : XADD m n) :
    ∃ rank : XTest m n → ℕ,
      (∀ ⦃t₁ t₂⦄, t₁ ∈ F.tests → t₂ ∈ F.tests → rank t₁ = rank t₂ → t₁ = t₂) ∧
      (F.reorder rank).IsOrdered rank ∧ (F.reorder rank).IsReduced ∧
      ∀ b x, (F.reorder rank).eval b x = F.eval b x :=
  ⟨listTestRank F.tests, listTestRank_injOn F.tests,
    isOrdered_reorder (listTestRank_injOn F.tests), isReduced_reorder _ F, eval_reorder _ F⟩

/-- Concrete unordered polynomial XADD (`x ≥ 3` above `x ≤ 1` under `nonCanonRank`) verifying
non-vacuously that `XADD.reorder` restores `nonCanonRank`-ordering while preserving semantics. -/
def xaddPolyReorderWitness : XADD 0 1 :=
  .node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3)
    (.node (.polyLe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 2))
theorem xaddPolyReorderWitness_def : xaddPolyReorderWitness =
    .node (.polyGe (MvPolynomial.X 0 - 3)) (.leaf 3)
      (.node (.polyLe (MvPolynomial.X 0 - 1)) (.leaf 1) (.leaf 2)) := rfl

/-- `xaddPolyReorderWitness` is unordered under `nonCanonRank`, whereas reordering it via
`XADD.reorder nonCanonRank` yields an ordered, reduced, semantically identical polynomial XADD. -/
theorem xaddPolyReorderWitness_reordered :
    ¬xaddPolyReorderWitness.IsOrdered nonCanonRank ∧
      (xaddPolyReorderWitness.reorder nonCanonRank).IsOrdered nonCanonRank ∧
      (xaddPolyReorderWitness.reorder nonCanonRank).IsReduced ∧
      ∀ b x, (xaddPolyReorderWitness.reorder nonCanonRank).eval b x =
        xaddPolyReorderWitness.eval b x := by
  have hunord : ¬xaddPolyReorderWitness.IsOrdered nonCanonRank := by
    simp [xaddPolyReorderWitness, nonCanonRank_def]
  have hinj : ∀ ⦃t₁ t₂⦄, t₁ ∈ xaddPolyReorderWitness.tests → t₂ ∈ xaddPolyReorderWitness.tests →
      nonCanonRank t₁ = nonCanonRank t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hr
    simp only [xaddPolyReorderWitness, XADD.tests_node, XADD.tests_leaf, List.append_nil,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [nonCanonRank_def] at hr ⊢
  exact ⟨hunord, XADD.isOrdered_reorder hinj, XADD.isReduced_reorder nonCanonRank _,
    XADD.eval_reorder nonCanonRank _⟩

/-- Boolean variable marginalization `\sum_{b_i} F = F|_{b_i = true} \oplus F|_{b_i = false}`. -/
def XADD.marginalizeBool (rank : XTest m n → ℕ) (i : Fin m) (F : XADD m n) : XADD m n :=
  XADD.apply rank .add (F.restrictBool i true) (F.restrictBool i false)
theorem XADD.marginalizeBool_def (rank : XTest m n → ℕ) (i : Fin m) (F : XADD m n) :
    F.marginalizeBool rank i =
      XADD.apply rank .add (F.restrictBool i true) (F.restrictBool i false) := rfl
@[simp] theorem XADD.eval_marginalizeBool (rank : XTest m n → ℕ) (i : Fin m) (F : XADD m n)
    (b : Fin m → Bool) (x : Fin n → ℝ) : (F.marginalizeBool rank i).eval b x =
      F.eval (Function.update b i true) x + F.eval (Function.update b i false) x := by
  simp [marginalizeBool]

/-! ### Quadratic Root-Splitting Linearization (`ReduceLinearize` / `GetRoots`) -/

/-- Predicate asserting that an atomic decision test is boolean or linear (`totalDegree ≤ 1`). -/
def XTest.IsLinear : XTest m n → Prop
  | .boolVar _ => True | .polyLe p | .polyGe p | .polyLt p => p.totalDegree ≤ 1
theorem XTest.isLinear_def (t : XTest m n) : t.IsLinear = match t with
    | .boolVar _ => True | .polyLe p | .polyGe p | .polyLt p => p.totalDegree ≤ 1 := by
  cases t <;> rfl
@[simp] theorem XTest.isLinear_boolVar (i : Fin m) : (XTest.boolVar i : XTest m n).IsLinear :=
  trivial
@[simp] theorem XTest.isLinear_polyLe (p : MvPolynomial (Fin n) ℝ) :
    (XTest.polyLe p : XTest m n).IsLinear ↔ p.totalDegree ≤ 1 := Iff.rfl
@[simp] theorem XTest.isLinear_polyGe (p : MvPolynomial (Fin n) ℝ) :
    (XTest.polyGe p : XTest m n).IsLinear ↔ p.totalDegree ≤ 1 := Iff.rfl
@[simp] theorem XTest.isLinear_polyLt (p : MvPolynomial (Fin n) ℝ) :
    (XTest.polyLt p : XTest m n).IsLinear ↔ p.totalDegree ≤ 1 := Iff.rfl

/-- Predicate asserting that an atomic test is boolean or at most quadratic (`totalDegree ≤ 2`). -/
def XTest.IsQuadraticOrBool : XTest m n → Prop
  | .boolVar _ => True | .polyLe p | .polyGe p | .polyLt p => p.totalDegree ≤ 2
theorem XTest.isQuadraticOrBool_def (t : XTest m n) : t.IsQuadraticOrBool = match t with
    | .boolVar _ => True | .polyLe p | .polyGe p | .polyLt p => p.totalDegree ≤ 2 := by
  cases t <;> rfl

/-- Predicate asserting that every internal decision test of an XADD is linear. -/
def XADD.IsLinear (F : XADD m n) : Prop := F.AllTestsSatisfy XTest.IsLinear
theorem XADD.isLinear_def (F : XADD m n) : F.IsLinear = F.AllTestsSatisfy XTest.IsLinear := rfl
@[simp] theorem XADD.isLinear_leaf (p : MvPolynomial (Fin n) ℝ) :
    (XADD.leaf p : XADD m n).IsLinear := trivial
@[simp] theorem XADD.isLinear_node (t : XTest m n) (hi lo : XADD m n) :
    (XADD.node t hi lo).IsLinear ↔ t.IsLinear ∧ hi.IsLinear ∧ lo.IsLinear := Iff.rfl

end

private theorem totalDegree_sub_C_le {r : ℝ} :
    (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C r : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)

private theorem totalDegree_C_sub_le {r : ℝ} :
    (MvPolynomial.C r - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (MvPolynomial.X 0)]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp)))

/-- Quadratic coefficient `a` of `x^2` in `MvPolynomial (Fin 1) ℝ`. -/
def quadCoeffA (p : MvPolynomial (Fin 1) ℝ) : ℝ := p.coeff (Finsupp.single 0 2)
theorem quadCoeffA_def (p : MvPolynomial (Fin 1) ℝ) :
    quadCoeffA p = p.coeff (Finsupp.single 0 2) := rfl
/-- Linear coefficient `b` of `x` in `MvPolynomial (Fin 1) ℝ`. -/
def quadCoeffB (p : MvPolynomial (Fin 1) ℝ) : ℝ := p.coeff (Finsupp.single 0 1)
theorem quadCoeffB_def (p : MvPolynomial (Fin 1) ℝ) :
    quadCoeffB p = p.coeff (Finsupp.single 0 1) := rfl
/-- Constant coefficient `c` in `MvPolynomial (Fin 1) ℝ`. -/
def quadCoeffC (p : MvPolynomial (Fin 1) ℝ) : ℝ := p.coeff 0
theorem quadCoeffC_def (p : MvPolynomial (Fin 1) ℝ) : quadCoeffC p = p.coeff 0 := rfl

/-- Any univariate polynomial of total degree at most `2` evaluates as `a * x^2 + b * x + c`. -/
theorem eval_eq_quadratic_of_totalDegree_le_two {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ 2) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x p = quadCoeffA p * (x 0) ^ 2 + quadCoeffB p * x 0 + quadCoeffC p := by
  let S : Finset (Fin 1 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 0 2}
  have hsub : p.support ⊆ S := fun d hd ↦ by
    have hd0 : d 0 ≤ 2 := by
      have h1 := (MvPolynomial.le_totalDegree hd).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h1; omega
    have heq : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [heq]; rcases Nat.le_succ_iff.mp hd0 with h01 | h2
    · rcases Nat.le_succ_iff.mp h01 with h0 | h1 <;> [rw [Nat.le_zero.mp h0]; rw [h1]] <;> simp [S]
    · rw [h2]; simp [S]
  have has : p = ∑ d ∈ S, MvPolynomial.monomial d (p.coeff d) := by
    conv_lhs => rw [p.as_sum]
    exact Finset.sum_subset hsub fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
  have hne : ∀ a b : ℕ, a ≠ b → Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun a b hab h ↦ hab (by simpa using DFunLike.congr_fun h 0)
  have h01 : (0 : Fin 1 →₀ ℕ) ∉ ({Finsupp.single 0 1, Finsupp.single 0 2} : Finset _) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> have h0 := DFunLike.congr_fun h 0 <;> simp at h0
  have h12 : Finsupp.single (0 : Fin 1) 1 ∉ ({Finsupp.single 0 2} : Finset _) := by
    simp [hne 1 2 (by decide)]
  conv_lhs => rw [has, map_sum]
  simp only [S, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
    MvPolynomial.eval_monomial, Finsupp.prod_zero_index, Finsupp.prod_single_index,
    pow_zero, pow_one, mul_one, quadCoeffA, quadCoeffB, quadCoeffC]; ring

private theorem totalDegree_le_one_of_quadCoeffA_eq_zero {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ 2) (ha : quadCoeffA p = 0) : p.totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro d hd
  have hd0 : d.sum (fun _ e ↦ e) ≤ 2 := (MvPolynomial.le_totalDegree hd).trans hp
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hd0 ⊢
  by_contra hgt; have hd2 : d 0 = 2 := by omega
  have heq : d = Finsupp.single 0 2 := Finsupp.ext fun i ↦ by fin_cases i; simp [hd2]
  subst heq; exact MvPolynomial.mem_support_iff.mp hd ha

/-- Comparison kind (`≤ 0`, `≥ 0`, `< 0`) for polynomial inequality tests. -/
inductive XQuadCmp : Type | le | ge | lt deriving DecidableEq, Repr

/-- Wraps a polynomial `p` into the corresponding `XTest m n`. -/
def XQuadCmp.toTest {m n : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin n) ℝ) : XTest m n :=
  match cmp with | .le => .polyLe p | .ge => .polyGe p | .lt => .polyLt p
theorem XQuadCmp.toTest_def {m n : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin n) ℝ) :
    XQuadCmp.toTest (m := m) cmp p = match cmp with
      | .le => .polyLe p | .ge => .polyGe p | .lt => .polyLt p := by cases cmp <;> rfl

/-- Real comparison predicate represented by `XQuadCmp`. -/
def XQuadCmp.holdsReal (cmp : XQuadCmp) (v : ℝ) : Prop :=
  match cmp with | .le => v ≤ 0 | .ge => 0 ≤ v | .lt => v < 0
theorem XQuadCmp.holdsReal_def (cmp : XQuadCmp) (v : ℝ) : cmp.holdsReal v = match cmp with
    | .le => v ≤ 0 | .ge => 0 ≤ v | .lt => v < 0 := by cases cmp <;> rfl

/-- Root-splitting linearization for a quadratic polynomial with positive leading term `a > 0`. -/
def XADD.linearizePosQuad {m : ℕ} (a b c : ℝ) (cmp : XQuadCmp) (hi lo : XADD m 1) : XADD m 1 :=
  let disc := b ^ 2 - 4 * a * c
  cIte (disc < 0) (match cmp with | .le => lo | .ge => hi | .lt => lo)
    (let r₁ := (-b - Real.sqrt disc) / (2 * a); let r₂ := (-b + Real.sqrt disc) / (2 * a)
     match cmp with
     | .le => XADD.mkNode (.polyGe (MvPolynomial.X 0 - MvPolynomial.C r₁))
         (XADD.mkNode (.polyLe (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo) lo
     | .ge => XADD.mkNode (.polyLe (MvPolynomial.X 0 - MvPolynomial.C r₁)) hi
         (XADD.mkNode (.polyGe (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo)
     | .lt => XADD.mkNode (.polyLt (MvPolynomial.C r₁ - MvPolynomial.X 0))
         (XADD.mkNode (.polyLt (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo) lo)
theorem XADD.linearizePosQuad_def {m : ℕ} (a b c : ℝ) (cmp : XQuadCmp) (hi lo : XADD m 1) :
    XADD.linearizePosQuad a b c cmp hi lo = let disc := b ^ 2 - 4 * a * c
      cIte (disc < 0) (match cmp with | .le => lo | .ge => hi | .lt => lo)
        (let r₁ := (-b - Real.sqrt disc) / (2 * a); let r₂ := (-b + Real.sqrt disc) / (2 * a)
         match cmp with
         | .le => XADD.mkNode (.polyGe (MvPolynomial.X 0 - MvPolynomial.C r₁))
             (XADD.mkNode (.polyLe (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo) lo
         | .ge => XADD.mkNode (.polyLe (MvPolynomial.X 0 - MvPolynomial.C r₁)) hi
             (XADD.mkNode (.polyGe (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo)
         | .lt => XADD.mkNode (.polyLt (MvPolynomial.C r₁ - MvPolynomial.X 0))
             (XADD.mkNode (.polyLt (MvPolynomial.X 0 - MvPolynomial.C r₂)) hi lo) lo) := rfl

private theorem quad_factor_ge {a u v x : ℝ} (ha : 0 < a) (huv : u ≤ v) :
    0 ≤ a * (x - u) * (x - v) ↔ x ≤ u ∨ v ≤ x := by
  refine ⟨fun h ↦ ?_, fun h12 ↦ ?_⟩
  · by_contra hc; rw [not_or, not_le, not_le] at hc
    have := mul_neg_of_pos_of_neg (mul_pos ha (by linarith : 0 < x - u)) (by linarith : x - v < 0)
    linarith
  · rcases h12 with h1 | h2
    · have := mul_nonneg_of_nonpos_of_nonpos (by linarith : x - u ≤ 0) (by linarith : x - v ≤ 0)
      nlinarith
    · exact mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)

private theorem quad_factor_le {a u v x : ℝ} (ha : 0 < a) (huv : u ≤ v) :
    a * (x - u) * (x - v) ≤ 0 ↔ u ≤ x ∧ x ≤ v := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (by linarith)) (by linarith)⟩
  by_contra hc; rcases not_and_or.mp hc with h1 | h2
  · have := mul_pos_of_neg_of_neg (by linarith : x - u < 0) (by linarith : x - v < 0); nlinarith
  · have := mul_pos (mul_pos ha (by linarith : 0 < x - u)) (by linarith : 0 < x - v); linarith

private theorem quad_factor_lt {a u v x : ℝ} (ha : 0 < a) (huv : u ≤ v) :
    a * (x - u) * (x - v) < 0 ↔ u < x ∧ x < v := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg (mul_pos ha (by linarith)) (by linarith)⟩
  by_contra hc; rcases not_and_or.mp hc with h1 | h2 <;>
    [have := (quad_factor_ge ha huv).mpr (Or.inl (not_lt.mp h1));
     have := (quad_factor_ge ha huv).mpr (Or.inr (not_lt.mp h2))] <;> linarith

@[simp] theorem XADD.eval_linearizePosQuad {m : ℕ} {a b c : ℝ} (ha : 0 < a) (cmp : XQuadCmp)
    (hi lo : XADD m 1) (hb : Fin m → Bool) (x : Fin 1 → ℝ) :
    (XADD.linearizePosQuad a b c cmp hi lo).eval hb x =
      cIte (cmp.holdsReal (a * (x 0) ^ 2 + b * x 0 + c)) (hi.eval hb x) (lo.eval hb x) := by
  rw [linearizePosQuad_def]; set disc := b ^ 2 - 4 * a * c
  by_cases hdisc : disc < 0
  · simp only [cIte_pos hdisc]
    have hpos : 0 < a * (x 0) ^ 2 + b * x 0 + c := by
      have := sq_nonneg (2 * a * x 0 + b)
      nlinarith [show 4 * a * (a * (x 0) ^ 2 + b * x 0 + c) = (2 * a * x 0 + b) ^ 2 - disc by
        dsimp [disc]; ring]
    cases cmp <;>
      simp [XQuadCmp.holdsReal, not_le.mpr hpos, le_of_lt hpos, not_lt.mpr (le_of_lt hpos)]
  · simp only [cIte_neg hdisc]
    have hs2 : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (not_lt.mp hdisc)
    have hs0 : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg disc
    set r₁ := (-b - Real.sqrt disc) / (2 * a); set r₂ := (-b + Real.sqrt disc) / (2 * a)
    have hr12 : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hfac : a * (x 0) ^ 2 + b * x 0 + c = a * (x 0 - r₁) * (x 0 - r₂) := by
      have h2a : 2 * a ≠ 0 := by linarith
      dsimp [r₁, r₂]; field_simp
      nlinarith [hs2, show 4 * a * c = b ^ 2 - disc by dsimp [disc]; ring]
    rw [hfac]; cases cmp
    · simp only [eval_mkNode, XTest.eval_polyGe, XTest.eval_polyLe, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_nonneg, sub_nonpos, XQuadCmp.holdsReal, quad_factor_le ha hr12,
        cIte_eq_ite]
      by_cases h1 : r₁ ≤ x 0 <;> by_cases h2 : x 0 ≤ r₂ <;> simp [h1, h2]
    · simp only [eval_mkNode, XTest.eval_polyLe, XTest.eval_polyGe, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_nonpos, sub_nonneg, XQuadCmp.holdsReal, quad_factor_ge ha hr12,
        cIte_eq_ite]
      by_cases h1 : x 0 ≤ r₁ <;> by_cases h2 : r₂ ≤ x 0 <;> simp [h1, h2]
    · simp only [eval_mkNode, XTest.eval_polyLt, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        sub_lt_zero, XQuadCmp.holdsReal, quad_factor_lt ha hr12, cIte_eq_ite]
      by_cases h1 : r₁ < x 0 <;> by_cases h2 : x 0 < r₂ <;> simp [h1, h2]

/-- `linearizePosQuad` produces a linear XADD whenever both child diagrams are linear. -/
theorem XADD.isLinear_linearizePosQuad {m : ℕ} (a b c : ℝ) (cmp : XQuadCmp) {hi lo : XADD m 1}
    (hhi : hi.IsLinear) (hlo : lo.IsLinear) : (XADD.linearizePosQuad a b c cmp hi lo).IsLinear := by
  rw [linearizePosQuad_def]; simp only [cIte_def]; split_ifs
  · cases cmp <;> assumption
  · cases cmp <;> [exact allTestsSatisfy_mkNode totalDegree_sub_C_le
        (allTestsSatisfy_mkNode totalDegree_sub_C_le hhi hlo) hlo;
      exact allTestsSatisfy_mkNode totalDegree_sub_C_le hhi
        (allTestsSatisfy_mkNode totalDegree_sub_C_le hhi hlo);
      exact allTestsSatisfy_mkNode totalDegree_C_sub_le
        (allTestsSatisfy_mkNode totalDegree_sub_C_le hhi hlo) hlo]

/-- `linearizePosQuad` preserves reducedness when both child diagrams are reduced. -/
theorem XADD.isReduced_linearizePosQuad {m : ℕ} (a b c : ℝ) (cmp : XQuadCmp) {hi lo : XADD m 1}
    (hhi : hi.IsReduced) (hlo : lo.IsReduced) :
    (XADD.linearizePosQuad a b c cmp hi lo).IsReduced := by
  rw [linearizePosQuad_def]; simp only [cIte_def]; split_ifs
  · cases cmp <;> assumption
  · cases cmp <;> [exact isReduced_mkNode _ (isReduced_mkNode _ hhi hlo) hlo;
      exact isReduced_mkNode _ hhi (isReduced_mkNode _ hhi hlo);
      exact isReduced_mkNode _ (isReduced_mkNode _ hhi hlo) hlo]

/-- Linearizes a single univariate polynomial inequality test `cmp.toTest p` via root splitting. -/
def XADD.linearizeQuadTest {m : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin 1) ℝ)
    (hi lo : XADD m 1) : XADD m 1 :=
  cIte (p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0)
    (let a := quadCoeffA p; let b := quadCoeffB p; let c := quadCoeffC p
     cIte (0 < a) (XADD.linearizePosQuad a b c cmp hi lo)
       (match cmp with
        | .le => XADD.linearizePosQuad (-a) (-b) (-c) .ge hi lo
        | .ge => XADD.linearizePosQuad (-a) (-b) (-c) .le hi lo
        | .lt => XADD.linearizePosQuad (-a) (-b) (-c) .le lo hi))
    (XADD.mkNode (cmp.toTest p) hi lo)
theorem XADD.linearizeQuadTest_def {m : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin 1) ℝ)
    (hi lo : XADD m 1) :
    XADD.linearizeQuadTest cmp p hi lo = cIte (p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0)
      (let a := quadCoeffA p; let b := quadCoeffB p; let c := quadCoeffC p
       cIte (0 < a) (XADD.linearizePosQuad a b c cmp hi lo)
         (match cmp with
          | .le => XADD.linearizePosQuad (-a) (-b) (-c) .ge hi lo
          | .ge => XADD.linearizePosQuad (-a) (-b) (-c) .le hi lo
          | .lt => XADD.linearizePosQuad (-a) (-b) (-c) .le lo hi))
      (XADD.mkNode (cmp.toTest p) hi lo) := rfl

@[simp] theorem XADD.eval_linearizeQuadTest {m : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin 1) ℝ)
    (hi lo : XADD m 1) (hb : Fin m → Bool) (x : Fin 1 → ℝ) :
    (XADD.linearizeQuadTest cmp p hi lo).eval hb x =
      if (cmp.toTest p).eval hb x then hi.eval hb x else lo.eval hb x := by
  rw [linearizeQuadTest_def]
  by_cases hq : p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0
  · rw [cIte_pos hq]; have hp := eval_eq_quadratic_of_totalDegree_le_two hq.1 x
    rcases lt_or_gt_of_ne hq.2 with hlt | hgt
    · have hneg : 0 < -quadCoeffA p := by linarith
      rw [cIte_neg (not_lt.mpr (le_of_lt hlt))]
      cases cmp <;> simp only [eval_linearizePosQuad hneg, XQuadCmp.toTest, XTest.eval_polyLe,
        XTest.eval_polyGe, XTest.eval_polyLt, hp, XQuadCmp.holdsReal, cBool_eq_true,
        cIte_eq_ite] <;> split_ifs <;> (try rfl) <;> linarith
    · rw [cIte_pos hgt, eval_linearizePosQuad hgt]
      cases cmp <;> simp [XQuadCmp.toTest, XQuadCmp.holdsReal, hp, cIte_eq_ite]
  · simp [cIte_neg hq]

/-- `linearizeQuadTest` preserves reducedness when both child diagrams are reduced. -/
theorem XADD.isReduced_linearizeQuadTest {m : ℕ} (cmp : XQuadCmp) (p : MvPolynomial (Fin 1) ℝ)
    {hi lo : XADD m 1} (hhi : hi.IsReduced) (hlo : lo.IsReduced) :
    (XADD.linearizeQuadTest cmp p hi lo).IsReduced := by
  rw [linearizeQuadTest_def]; by_cases hq : p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0
  · simp only [cIte_pos hq]; by_cases ha : 0 < quadCoeffA p
    · simp only [cIte_pos ha]; exact isReduced_linearizePosQuad _ _ _ _ hhi hlo
    · simp only [cIte_neg ha]; cases cmp <;> exact isReduced_linearizePosQuad _ _ _ _ ‹_› ‹_›
  · simp only [cIte_neg hq]; exact isReduced_mkNode _ hhi hlo

/-- `linearizeQuadTest` produces a linear XADD from any degree-`≤ 2` polynomial test. -/
theorem XADD.isLinear_linearizeQuadTest {m : ℕ} (cmp : XQuadCmp) {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ 2) {hi lo : XADD m 1} (hhi : hi.IsLinear) (hlo : lo.IsLinear) :
    (XADD.linearizeQuadTest cmp p hi lo).IsLinear := by
  rw [linearizeQuadTest_def]; by_cases ha : quadCoeffA p = 0
  · have hnq : ¬(p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0) := fun h ↦ h.2 ha
    simp only [cIte_neg hnq]; have h1 := totalDegree_le_one_of_quadCoeffA_eq_zero hp ha
    cases cmp <;> exact allTestsSatisfy_mkNode h1 hhi hlo
  · have hq : p.totalDegree ≤ 2 ∧ quadCoeffA p ≠ 0 := ⟨hp, ha⟩
    simp only [cIte_pos hq]; by_cases hp0 : 0 < quadCoeffA p
    · simp only [cIte_pos hp0]; exact isLinear_linearizePosQuad _ _ _ _ hhi hlo
    · simp only [cIte_neg hp0]; cases cmp <;> exact isLinear_linearizePosQuad _ _ _ _ ‹_› ‹_›

/-- Linearizes a single univariate decision node (`GetRoots` step of `ReduceLinearize`). -/
def XADD.linearizeNode {m : ℕ} (t : XTest m 1) (hi lo : XADD m 1) : XADD m 1 := match t with
  | .boolVar i => XADD.mkNode (.boolVar i) hi lo | .polyLe p => XADD.linearizeQuadTest .le p hi lo
  | .polyGe p => XADD.linearizeQuadTest .ge p hi lo
  | .polyLt p => XADD.linearizeQuadTest .lt p hi lo
theorem XADD.linearizeNode_def {m : ℕ} (t : XTest m 1) (hi lo : XADD m 1) :
    XADD.linearizeNode t hi lo = match t with
      | .boolVar i => XADD.mkNode (.boolVar i) hi lo
      | .polyLe p => XADD.linearizeQuadTest .le p hi lo
      | .polyGe p => XADD.linearizeQuadTest .ge p hi lo
      | .polyLt p => XADD.linearizeQuadTest .lt p hi lo := by cases t <;> rfl
@[simp] theorem XADD.eval_linearizeNode {m : ℕ} (t : XTest m 1) (hi lo : XADD m 1)
    (hb : Fin m → Bool) (x : Fin 1 → ℝ) :
    (XADD.linearizeNode t hi lo).eval hb x = if t.eval hb x then hi.eval hb x else lo.eval hb x :=
  by cases t <;> simp [linearizeNode, XQuadCmp.toTest]

/-- Bottom-up univariate quadratic linearization (`ReduceLinearize`). -/
def XADD.reduceLinearize {m : ℕ} : XADD m 1 → XADD m 1
  | .leaf p => .leaf p | .node t hi lo => XADD.linearizeNode t hi.reduceLinearize lo.reduceLinearize
theorem XADD.reduceLinearize_def {m : ℕ} (F : XADD m 1) : F.reduceLinearize = match F with
    | .leaf p => .leaf p
    | .node t hi lo => XADD.linearizeNode t hi.reduceLinearize lo.reduceLinearize := by
  cases F <;> rfl
@[simp] theorem XADD.reduceLinearize_leaf {m : ℕ} (p : MvPolynomial (Fin 1) ℝ) :
    (XADD.leaf p : XADD m 1).reduceLinearize = .leaf p := rfl
@[simp] theorem XADD.reduceLinearize_node {m : ℕ} (t : XTest m 1) (hi lo : XADD m 1) :
    (XADD.node t hi lo).reduceLinearize =
      XADD.linearizeNode t hi.reduceLinearize lo.reduceLinearize := rfl
@[simp] theorem XADD.eval_reduceLinearize {m : ℕ} (F : XADD m 1) (hb : Fin m → Bool)
    (x : Fin 1 → ℝ) : F.reduceLinearize.eval hb x = F.eval hb x := by
  induction F with | leaf _ => rfl | node t _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- `XADD.reduceLinearize` always yields a reduced XADD. -/
theorem XADD.isReduced_reduceLinearize {m : ℕ} (F : XADD m 1) : F.reduceLinearize.IsReduced := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ => cases t <;> [exact isReduced_mkNode _ ih₁ ih₂;
      exact isReduced_linearizeQuadTest _ _ ih₁ ih₂; exact isReduced_linearizeQuadTest _ _ ih₁ ih₂;
      exact isReduced_linearizeQuadTest _ _ ih₁ ih₂]
/-- `XADD.reduceLinearize` converts every quadratic univariate XADD into a linear XADD. -/
theorem XADD.isLinear_reduceLinearize {m : ℕ} {F : XADD m 1}
    (hF : F.AllTestsSatisfy XTest.IsQuadraticOrBool) : F.reduceLinearize.IsLinear := by
  induction F with
  | leaf _ => simp
  | node t _ _ ih₁ ih₂ =>
    cases t <;> [exact allTestsSatisfy_mkNode trivial (ih₁ hF.2.1) (ih₂ hF.2.2);
      exact isLinear_linearizeQuadTest _ hF.1 (ih₁ hF.2.1) (ih₂ hF.2.2);
      exact isLinear_linearizeQuadTest _ hF.1 (ih₁ hF.2.1) (ih₂ hF.2.2);
      exact isLinear_linearizeQuadTest _ hF.1 (ih₁ hF.2.1) (ih₂ hF.2.2)]

end

end Papers.arxiv_2511_02093
