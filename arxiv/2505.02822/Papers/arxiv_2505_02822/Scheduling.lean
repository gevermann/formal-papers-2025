module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.HyperplaneArrangement.BraidGraph
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scheduling Problems, Braid Faces, and Polynomiality

Formalization of Section 3 of Breuer and Klivans,
*The Arboricity Polynomial* (`arXiv:2505.02822`), under standard Lean axioms.

A scheduling problem on `n` items is a Boolean formula over atomic inequalities `x_i ≤ x_j`, and
a `k`-schedule is an assignment `Fin n → Fin k` satisfying the formula. Truth depends only on the
relative coordinate ordering, so a scheduling problem evaluates constantly on every face of the
real braid arrangement `HyperplaneArrangement.braidArrangement n`, which corresponds bijectively to
ordered set partitions of `Fin n`. Stratifying `k`-schedules by image size yields the binomial
`f`-basis representation of the scheduling polynomial `schedulingPoly S ∈ ℚ[X]` of degree at most
`n`.

## Main declarations

- `Papers.arxiv_2505_02822.SchedulingProblem`: Boolean formulas over atomic inequalities
  `x_i ≤ x_j` with derived constructors `lt`, `eq`, `ne`, `listAnd`, `finsetAnd`, `finsetAllEq`.
- `Papers.arxiv_2505_02822.SchedulingProblem.eval`,
  `Papers.arxiv_2505_02822.SchedulingProblem.evalFin`,
  `Papers.arxiv_2505_02822.SchedulingProblem.evalSurj`,
  `Papers.arxiv_2505_02822.schedulingCount`: real, finite `k`-schedule, and ordered-partition
  evaluations and counting function, with computable `Decidable` instances on finite domains.
- `Papers.arxiv_2505_02822.exFiveSchedule`: the five-item scheduling problem example together
  with concrete `3`-schedule and `8`-schedule verifications.
- `Papers.arxiv_2505_02822.SchedulingProblem.eval_iff_of_signVector_braidArrangement_eq`,
  `Papers.arxiv_2505_02822.SchedulingProblem.evalFace`,
  `Papers.arxiv_2505_02822.SchedulingProblem.evalFace_iff_evalSurj`,
  `Papers.arxiv_2505_02822.braidConeFourOneTwoThree`: invariance on braid sign strata, face
  evaluation, equivalence with surjection evaluation, and the `4|1|23` cone closure example.
- `Papers.arxiv_2505_02822.coloringSchedule`,
  `Papers.arxiv_2505_02822.coloringScheduleEquivColoring`,
  `Papers.arxiv_2505_02822.schedulingCount_coloringSchedule`,
  `Papers.arxiv_2505_02822.graphicalArrangement`,
  `Papers.arxiv_2505_02822.graphicalZonotope`,
  `Papers.arxiv_2505_02822.eval_coloringSchedule_tfae`: proper graph colorings as scheduling
  problems, graphical hyperplane subarrangements of the braid arrangement, and exposed vertices of
  graphical zonotopes.
- `Papers.arxiv_2505_02822.fCoeff`, `Papers.arxiv_2505_02822.schedulingPoly`,
  `Papers.arxiv_2505_02822.eval_schedulingPoly_natCast`,
  `Papers.arxiv_2505_02822.natDegree_schedulingPoly_le`,
  `Papers.arxiv_2505_02822.schedulingPoly_eq_Icc_of_pos`: the `f`-basis theorem for scheduling
  polynomials, along with `schedulingPoly_top` and the `n = 0` boundary case.

## Source correspondence

Source file: `Arborarxiv.tex` (Section 3):

- Definition 3.1: `SchedulingProblem`, `SchedulingProblem.eval`, `SchedulingProblem.evalFin`,
  `schedulingCount`.
- Example 3.2: `exFiveSchedule` and concrete `3`-schedule / `8`-schedule evaluations.
- Braid arrangement & ordered set partitions: `SchedulingProblem.eval_iff_of_lt_iff`,
  `SchedulingProblem.eval_iff_of_signVector_braidArrangement_eq`, `SchedulingProblem.evalFace`,
  `SchedulingProblem.evalFace_iff_forall`, `SchedulingProblem.evalFace_iff_evalSurj`,
  `braidConeFourOneTwoThree`, `faceDim_braidConeFourOneTwoThree`,
  `braidConeFourOneTwoThree_subset_closures`, `eval_eq_of_four_item_order`.
- Example 3.4: `coloringSchedule`, `coloringScheduleEquivColoring`,
  `schedulingCount_coloringSchedule`, `graphicalArrangement`,
  `graphicalArrangement_top_signVector_eq_iff`, `graphicalZonotope`,
  `eval_coloringSchedule_tfae`, `schedulingPoly_coloringSchedule_complete_two`.
- Theorem 3.3: `fCoeff`, `fCoeff_eq_card_surj`,
  `schedulingPoly`, `schedulingCount_eq_sum_fCoeff_mul_choose`, `eval_schedulingPoly_natCast`,
  `natDegree_schedulingPoly_le`, `schedulingPoly_eq_Icc_of_pos`.

## Formalization Notes

- In `Arborarxiv.tex` (`arXiv:2505.02822`), Section 3, Example 3.2
  (line 389), the tuple `(2, 3, 2, 2, 1)` is listed among the `3`-schedules not satisfying
  `S = (x_3 ≤ x_4) ∧ (x_5 ≤ x_1) ∧ (x_4 ≤ x_3)`. In fact `x_3 = 2 = x_4` and `x_5 = 1 ≤ 2 = x_1`,
  so `(2, 3, 2, 2, 1)` (0-based `![1, 2, 1, 1, 0] : Fin 5 → Fin 3`) satisfies `S`, as verified in
  `exFiveSchedule_evalFin_two_three_two_two_one`. The other three listed tuples fail `S`.
-/

@[expose] public section

open scoped Finset Polynomial Topology

namespace Papers.arxiv_2505_02822

/-! ### Scheduling problems and `k`-schedules -/

/-- A scheduling problem on `n` items, represented as a Boolean formula over atomic inequalities
`x i ≤ x j` for `i, j : Fin n`. -/
inductive SchedulingProblem (n : ℕ) : Type
  | top
  | bot
  | le (i j : Fin n)
  | neg (S : SchedulingProblem n)
  | and (S₁ S₂ : SchedulingProblem n)
  | or (S₁ S₂ : SchedulingProblem n)
  deriving DecidableEq

namespace SchedulingProblem

/-- Strict inequality constraint `x i < x j`, encoded as `(x i ≤ x j) ∧ ¬(x j ≤ x i)`. -/
def lt {n : ℕ} (i j : Fin n) : SchedulingProblem n :=
  .and (.le i j) (.neg (.le j i))

lemma lt_def {n : ℕ} (i j : Fin n) :
    lt i j = .and (.le i j) (.neg (.le j i)) := rfl

/-- Equality constraint `x i = x j`, encoded as `(x i ≤ x j) ∧ (x j ≤ x i)`. -/
def eq {n : ℕ} (i j : Fin n) : SchedulingProblem n :=
  .and (.le i j) (.le j i)

lemma eq_def {n : ℕ} (i j : Fin n) :
    eq i j = .and (.le i j) (.le j i) := rfl

/-- Disequality constraint `x i ≠ x j`, encoded as `¬(x i = x j)`. -/
def ne {n : ℕ} (i j : Fin n) : SchedulingProblem n :=
  .neg (eq i j)

lemma ne_def {n : ℕ} (i j : Fin n) :
    ne i j = .neg (eq i j) := rfl

/-- Finite conjunction of a list of scheduling problems on `n` items. -/
def listAnd {n : ℕ} : List (SchedulingProblem n) → SchedulingProblem n
  | [] => .top
  | S :: L => .and S (listAnd L)

@[simp, grind =]
lemma listAnd_nil {n : ℕ} : listAnd ([] : List (SchedulingProblem n)) = .top := rfl

@[simp, grind =]
lemma listAnd_cons {n : ℕ} (S : SchedulingProblem n) (L : List (SchedulingProblem n)) :
    listAnd (S :: L) = .and S (listAnd L) := rfl

/-- Conjunction of a family of scheduling problems indexed by a finite set `s`. -/
noncomputable def finsetAnd {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SchedulingProblem n) : SchedulingProblem n :=
  listAnd (s.toList.map f)

lemma finsetAnd_def {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SchedulingProblem n) :
    finsetAnd s f = listAnd (s.toList.map f) := rfl

/-- Formula expressing that all coordinates indexed by `s : Finset (Fin n)` are pairwise equal. -/
noncomputable def finsetAllEq {n : ℕ} (s : Finset (Fin n)) : SchedulingProblem n :=
  finsetAnd s fun i ↦ finsetAnd s fun j ↦ eq i j

lemma finsetAllEq_def {n : ℕ} (s : Finset (Fin n)) :
    finsetAllEq s = finsetAnd s fun i ↦ finsetAnd s fun j ↦ eq i j := rfl

/-- Evaluation of a scheduling problem `S` at a real vector `ω : Fin n → ℝ`. -/
def eval {n : ℕ} : SchedulingProblem n → (Fin n → ℝ) → Prop
  | .top, _ => True
  | .bot, _ => False
  | .le i j, ω => ω i ≤ ω j
  | .neg S, ω => ¬ S.eval ω
  | .and S₁ S₂, ω => S₁.eval ω ∧ S₂.eval ω
  | .or S₁ S₂, ω => S₁.eval ω ∨ S₂.eval ω

lemma eval_def {n : ℕ} (S : SchedulingProblem n) (ω : Fin n → ℝ) :
    S.eval ω = match S with
      | .top => True
      | .bot => False
      | .le i j => ω i ≤ ω j
      | .neg S => ¬ S.eval ω
      | .and S₁ S₂ => S₁.eval ω ∧ S₂.eval ω
      | .or S₁ S₂ => S₁.eval ω ∨ S₂.eval ω := by
  cases S <;> rfl

@[simp, grind =]
theorem eval_top {n : ℕ} (ω : Fin n → ℝ) : (top : SchedulingProblem n).eval ω ↔ True := Iff.rfl

@[simp, grind =]
theorem eval_bot {n : ℕ} (ω : Fin n → ℝ) : (bot : SchedulingProblem n).eval ω ↔ False := Iff.rfl

@[simp, grind =]
theorem eval_le {n : ℕ} (i j : Fin n) (ω : Fin n → ℝ) :
    (le i j).eval ω ↔ ω i ≤ ω j := Iff.rfl

@[simp, grind =]
theorem eval_neg {n : ℕ} (S : SchedulingProblem n) (ω : Fin n → ℝ) :
    (neg S).eval ω ↔ ¬ S.eval ω := Iff.rfl

@[simp, grind =]
theorem eval_and {n : ℕ} (S₁ S₂ : SchedulingProblem n) (ω : Fin n → ℝ) :
    (and S₁ S₂).eval ω ↔ S₁.eval ω ∧ S₂.eval ω := Iff.rfl

@[simp, grind =]
theorem eval_or {n : ℕ} (S₁ S₂ : SchedulingProblem n) (ω : Fin n → ℝ) :
    (or S₁ S₂).eval ω ↔ S₁.eval ω ∨ S₂.eval ω := Iff.rfl

@[simp, grind =]
theorem eval_lt {n : ℕ} (i j : Fin n) (ω : Fin n → ℝ) :
    (lt i j).eval ω ↔ ω i < ω j := by
  rw [lt_def, eval_and, eval_le, eval_neg, eval_le, lt_iff_le_not_ge]

@[simp, grind =]
theorem eval_eq {n : ℕ} (i j : Fin n) (ω : Fin n → ℝ) :
    (eq i j).eval ω ↔ ω i = ω j := by
  simp [eq_def, le_antisymm_iff]

@[simp, grind =]
theorem eval_ne {n : ℕ} (i j : Fin n) (ω : Fin n → ℝ) :
    (ne i j).eval ω ↔ ω i ≠ ω j := by
  simp [ne_def]

@[simp, grind =]
theorem eval_listAnd {n : ℕ} (L : List (SchedulingProblem n)) (ω : Fin n → ℝ) :
    (listAnd L).eval ω ↔ ∀ S ∈ L, S.eval ω := by
  induction L with
  | nil => simp
  | cons S L ih => simp [ih]

@[simp, grind =]
theorem eval_finsetAnd {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SchedulingProblem n)
    (ω : Fin n → ℝ) :
    (finsetAnd s f).eval ω ↔ ∀ a ∈ s, (f a).eval ω := by
  simp [finsetAnd_def]

@[simp, grind =]
theorem eval_finsetAllEq {n : ℕ} (s : Finset (Fin n)) (ω : Fin n → ℝ) :
    (finsetAllEq s).eval ω ↔ ∀ i ∈ s, ∀ j ∈ s, ω i = ω j := by
  simp [finsetAllEq_def]

/-- Evaluation of a scheduling problem `S` at a `k`-schedule `ω : Fin n → Fin k`. -/
def evalFin {n k : ℕ} (S : SchedulingProblem n) (ω : Fin n → Fin k) : Prop :=
  S.eval (fun i ↦ (ω i : ℝ))

lemma evalFin_def {n k : ℕ} (S : SchedulingProblem n) (ω : Fin n → Fin k) :
    S.evalFin ω = S.eval (fun i ↦ (ω i : ℝ)) := rfl

/-- Boolean evaluator for scheduling problems on finite schedules `Fin n → Fin k`. -/
def evalFinBool {n k : ℕ} : SchedulingProblem n → (Fin n → Fin k) → Bool
  | .top, _ => true
  | .bot, _ => false
  | .le i j, ω => decide (ω i ≤ ω j)
  | .neg S, ω => !(S.evalFinBool ω)
  | .and S₁ S₂, ω => S₁.evalFinBool ω && S₂.evalFinBool ω
  | .or S₁ S₂, ω => S₁.evalFinBool ω || S₂.evalFinBool ω

lemma evalFinBool_eq_true_iff {n k : ℕ} (S : SchedulingProblem n) (ω : Fin n → Fin k) :
    S.evalFinBool ω = true ↔ S.evalFin ω := by
  induction S with
  | top => simp [evalFinBool, evalFin_def]
  | bot => simp [evalFinBool, evalFin_def]
  | le i j =>
    rw [evalFinBool, evalFin_def, eval_le, decide_eq_true_eq]
    exact (Nat.cast_le.trans Fin.val_fin_le).symm
  | neg S ih =>
    rw [evalFinBool, evalFin_def, eval_neg, ← evalFin_def, ← ih]
    cases S.evalFinBool ω <;> simp
  | and S₁ S₂ ih₁ ih₂ =>
    rw [evalFinBool, evalFin_def, eval_and, ← evalFin_def, ← evalFin_def, ← ih₁, ← ih₂]
    simp
  | or S₁ S₂ ih₁ ih₂ =>
    rw [evalFinBool, evalFin_def, eval_or, ← evalFin_def, ← evalFin_def, ← ih₁, ← ih₂]
    simp

/-- Computable decidability of `S.evalFin ω` for any `k`-schedule `ω : Fin n → Fin k`. -/
instance instDecidableEvalFin {n k : ℕ} (S : SchedulingProblem n) (ω : Fin n → Fin k) :
    Decidable (S.evalFin ω) :=
  decidable_of_iff (S.evalFinBool ω = true) (S.evalFinBool_eq_true_iff ω)

@[simp, grind =]
theorem evalFin_top {n k : ℕ} (ω : Fin n → Fin k) :
    (top : SchedulingProblem n).evalFin ω ↔ True := Iff.rfl

@[simp, grind =]
theorem evalFin_bot {n k : ℕ} (ω : Fin n → Fin k) :
    (bot : SchedulingProblem n).evalFin ω ↔ False := Iff.rfl

@[simp, grind =]
theorem evalFin_le {n k : ℕ} (i j : Fin n) (ω : Fin n → Fin k) :
    (le i j).evalFin ω ↔ ω i ≤ ω j := by
  rw [evalFin_def, eval_le]
  exact Nat.cast_le.trans Fin.val_fin_le

@[simp, grind =]
theorem evalFin_neg {n k : ℕ} (S : SchedulingProblem n) (ω : Fin n → Fin k) :
    (neg S).evalFin ω ↔ ¬ S.evalFin ω := Iff.rfl

@[simp, grind =]
theorem evalFin_and {n k : ℕ} (S₁ S₂ : SchedulingProblem n) (ω : Fin n → Fin k) :
    (and S₁ S₂).evalFin ω ↔ S₁.evalFin ω ∧ S₂.evalFin ω := Iff.rfl

@[simp, grind =]
theorem evalFin_or {n k : ℕ} (S₁ S₂ : SchedulingProblem n) (ω : Fin n → Fin k) :
    (or S₁ S₂).evalFin ω ↔ S₁.evalFin ω ∨ S₂.evalFin ω := Iff.rfl

@[simp, grind =]
theorem evalFin_lt {n k : ℕ} (i j : Fin n) (ω : Fin n → Fin k) :
    (lt i j).evalFin ω ↔ ω i < ω j := by
  rw [lt_def, evalFin_and, evalFin_le, evalFin_neg, evalFin_le, lt_iff_le_not_ge]

@[simp, grind =]
theorem evalFin_eq {n k : ℕ} (i j : Fin n) (ω : Fin n → Fin k) :
    (eq i j).evalFin ω ↔ ω i = ω j := by
  simp [eq_def, le_antisymm_iff]

@[simp, grind =]
theorem evalFin_ne {n k : ℕ} (i j : Fin n) (ω : Fin n → Fin k) :
    (ne i j).evalFin ω ↔ ω i ≠ ω j := by
  simp [ne_def]

@[simp, grind =]
theorem evalFin_listAnd {n k : ℕ} (L : List (SchedulingProblem n)) (ω : Fin n → Fin k) :
    (listAnd L).evalFin ω ↔ ∀ S ∈ L, S.evalFin ω := by
  simp [evalFin_def]

@[simp, grind =]
theorem evalFin_finsetAnd {n k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SchedulingProblem n)
    (ω : Fin n → Fin k) :
    (finsetAnd s f).evalFin ω ↔ ∀ a ∈ s, (f a).evalFin ω := by
  simp [evalFin_def]

@[simp, grind =]
theorem evalFin_finsetAllEq {n k : ℕ} (s : Finset (Fin n)) (ω : Fin n → Fin k) :
    (finsetAllEq s).evalFin ω ↔ ∀ i ∈ s, ∀ j ∈ s, ω i = ω j := by
  simp [finsetAllEq_def]

/-- Evaluation of a scheduling problem `S` at a function `f : Fin n → Fin m` representing an
ordered set partition of `Fin n` into `m` blocks. -/
def evalSurj {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m) : Prop :=
  S.eval (fun i ↦ (f i : ℝ))

lemma evalSurj_def {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m) :
    S.evalSurj f = S.eval (fun i ↦ (f i : ℝ)) := rfl

lemma evalSurj_eq_evalFin {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m) :
    S.evalSurj f = S.evalFin f := rfl

/-- Computable decidability of `S.evalSurj f`. -/
instance instDecidableEvalSurj {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m) :
    Decidable (S.evalSurj f) :=
  inferInstanceAs (Decidable (S.evalFin f))

@[simp, grind =]
theorem evalSurj_top {n m : ℕ} (f : Fin n → Fin m) :
    (top : SchedulingProblem n).evalSurj f ↔ True := Iff.rfl

@[simp, grind =]
theorem evalSurj_bot {n m : ℕ} (f : Fin n → Fin m) :
    (bot : SchedulingProblem n).evalSurj f ↔ False := Iff.rfl

@[simp, grind =]
theorem evalSurj_le {n m : ℕ} (i j : Fin n) (f : Fin n → Fin m) :
    (le i j).evalSurj f ↔ f i ≤ f j :=
  evalFin_le i j f

@[simp, grind =]
theorem evalSurj_neg {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m) :
    (neg S).evalSurj f ↔ ¬ S.evalSurj f := Iff.rfl

@[simp, grind =]
theorem evalSurj_and {n m : ℕ} (S₁ S₂ : SchedulingProblem n) (f : Fin n → Fin m) :
    (and S₁ S₂).evalSurj f ↔ S₁.evalSurj f ∧ S₂.evalSurj f := Iff.rfl

@[simp, grind =]
theorem evalSurj_or {n m : ℕ} (S₁ S₂ : SchedulingProblem n) (f : Fin n → Fin m) :
    (or S₁ S₂).evalSurj f ↔ S₁.evalSurj f ∨ S₂.evalSurj f := Iff.rfl

@[simp, grind =]
theorem evalSurj_lt {n m : ℕ} (i j : Fin n) (f : Fin n → Fin m) :
    (lt i j).evalSurj f ↔ f i < f j :=
  evalFin_lt i j f

@[simp, grind =]
theorem evalSurj_eq {n m : ℕ} (i j : Fin n) (f : Fin n → Fin m) :
    (eq i j).evalSurj f ↔ f i = f j :=
  evalFin_eq i j f

@[simp, grind =]
theorem evalSurj_ne {n m : ℕ} (i j : Fin n) (f : Fin n → Fin m) :
    (ne i j).evalSurj f ↔ f i ≠ f j :=
  evalFin_ne i j f

@[simp, grind =]
theorem evalSurj_listAnd {n m : ℕ} (L : List (SchedulingProblem n)) (f : Fin n → Fin m) :
    (listAnd L).evalSurj f ↔ ∀ S ∈ L, S.evalSurj f :=
  evalFin_listAnd L f

@[simp, grind =]
theorem evalSurj_finsetAnd {n m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SchedulingProblem n)
    (f : Fin n → Fin m) :
    (finsetAnd s g).evalSurj f ↔ ∀ a ∈ s, (g a).evalSurj f :=
  evalFin_finsetAnd s g f

@[simp, grind =]
theorem evalSurj_finsetAllEq {n m : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin m) :
    (finsetAllEq s).evalSurj f ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j :=
  evalFin_finsetAllEq s f

end SchedulingProblem

/-- The number of `k`-schedules solving a scheduling problem `S` on `n` items. -/
def schedulingCount {n : ℕ} (S : SchedulingProblem n) (k : ℕ) : ℕ :=
  Fintype.card {ω : Fin n → Fin k // S.evalFin ω}

lemma schedulingCount_def {n : ℕ} (S : SchedulingProblem n) (k : ℕ) :
    schedulingCount S k = Fintype.card {ω : Fin n → Fin k // S.evalFin ω} := rfl

@[simp, grind =]
theorem schedulingCount_top (n k : ℕ) :
    schedulingCount (.top : SchedulingProblem n) k = k ^ n := by
  simp [schedulingCount_def]

@[simp, grind =]
theorem schedulingCount_bot (n k : ℕ) :
    schedulingCount (.bot : SchedulingProblem n) k = 0 := by
  simp [schedulingCount_def]

theorem schedulingCount_zero_of_pos {n : ℕ} (S : SchedulingProblem n) (hn : 0 < n) :
    schedulingCount S 0 = 0 := by
  rw [schedulingCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ω ↦ Fin.elim0 (ω.1 ⟨0, hn⟩)⟩

/-! ### Five-item scheduling example -/

/-- The five-item scheduling problem `(x_3 ≤ x_4) ∧ (x_5 ≤ x_1) ∧ (x_4 ≤ x_3)` in 0-based
indexing. -/
def exFiveSchedule : SchedulingProblem 5 :=
  (SchedulingProblem.le 2 3).and
    ((SchedulingProblem.le 4 0).and (SchedulingProblem.le 3 2))

lemma exFiveSchedule_def :
    exFiveSchedule = (SchedulingProblem.le 2 3).and
      ((SchedulingProblem.le 4 0).and (SchedulingProblem.le 3 2)) := rfl

theorem exFiveSchedule_evalFin_iff (k : ℕ) (ω : Fin 5 → Fin k) :
    exFiveSchedule.evalFin ω ↔ ω 2 = ω 3 ∧ ω 4 ≤ ω 0 := by
  simp only [exFiveSchedule_def, SchedulingProblem.evalFin_and, SchedulingProblem.evalFin_le]
  exact ⟨fun ⟨h23, h40, h32⟩ ↦ ⟨le_antisymm h23 h32, h40⟩,
    fun ⟨h23, h40⟩ ↦ ⟨h23.le, h40, h23.ge⟩⟩

/-- Positive `3`-schedule witnesses for `exFiveSchedule` (0-indexed shifts of
`(1, 3, 2, 2, 1)`, `(3, 1, 3, 3, 2)`, `(1, 1, 1, 1, 1)`, and `(2, 1, 2, 2, 1)`). -/
theorem exFiveSchedule_evalFin_three_pos :
    exFiveSchedule.evalFin (![0, 2, 1, 1, 0] : Fin 5 → Fin 3) ∧
    exFiveSchedule.evalFin (![2, 0, 2, 2, 1] : Fin 5 → Fin 3) ∧
    exFiveSchedule.evalFin (![0, 0, 0, 0, 0] : Fin 5 → Fin 3) ∧
    exFiveSchedule.evalFin (![1, 0, 1, 1, 0] : Fin 5 → Fin 3) := by
  decide

/-- The `3`-tuple `(2, 3, 2, 2, 1)` (0-based `![1, 2, 1, 1, 0]`) actually satisfies
`exFiveSchedule`, since `x_3 = 2 = x_4` and `x_5 = 1 ≤ 2 = x_1`. -/
theorem exFiveSchedule_evalFin_two_three_two_two_one :
    exFiveSchedule.evalFin (![1, 2, 1, 1, 0] : Fin 5 → Fin 3) := by
  decide

/-- Negative `3`-schedule witnesses for `exFiveSchedule`, covering the three invalid tuples
`(3, 2, 2, 3, 2)`, `(1, 2, 3, 2, 3)`, and `(1, 1, 2, 1, 1)` as well as a tuple violating
`x_5 ≤ x_1` (`![0, 2, 1, 1, 1]`). -/
theorem exFiveSchedule_evalFin_three_neg :
    ¬ exFiveSchedule.evalFin (![2, 1, 1, 2, 1] : Fin 5 → Fin 3) ∧
    ¬ exFiveSchedule.evalFin (![0, 1, 2, 1, 2] : Fin 5 → Fin 3) ∧
    ¬ exFiveSchedule.evalFin (![0, 0, 1, 0, 0] : Fin 5 → Fin 3) ∧
    ¬ exFiveSchedule.evalFin (![0, 2, 1, 1, 1] : Fin 5 → Fin 3) := by
  decide

/-- Positive `8`-schedule witnesses for `exFiveSchedule` (0-indexed shifts of
`(8, 2, 6, 6, 8)`, `(7, 1, 1, 1, 5)`, `(7, 1, 1, 1, 6)`, and `(4, 8, 6, 6, 3)`). -/
theorem exFiveSchedule_evalFin_eight_pos :
    exFiveSchedule.evalFin (![7, 1, 5, 5, 7] : Fin 5 → Fin 8) ∧
    exFiveSchedule.evalFin (![6, 0, 0, 0, 4] : Fin 5 → Fin 8) ∧
    exFiveSchedule.evalFin (![6, 0, 0, 0, 5] : Fin 5 → Fin 8) ∧
    exFiveSchedule.evalFin (![3, 7, 5, 5, 2] : Fin 5 → Fin 8) := by
  decide

/-! ### Braid arrangement and ordered set partitions -/

namespace SchedulingProblem

/-- Evaluation of a scheduling problem depends only on the strict pairwise ordering of
coordinates. -/
theorem eval_iff_of_lt_iff {n : ℕ} (S : SchedulingProblem n) {x y : Fin n → ℝ}
    (h : ∀ i j : Fin n, x i < x j ↔ y i < y j) :
    S.eval x ↔ S.eval y := by
  induction S with
  | top => simp
  | bot => simp
  | le i j => simp only [eval_le, ← not_lt, h j i]
  | neg S ih => simp [ih]
  | and S₁ S₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | or S₁ S₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Postcomposing a coordinate assignment with a strictly monotone map `Fin m → ℝ` preserves
scheduling-problem satisfaction. -/
theorem eval_comp_strictMono {n m : ℕ} (S : SchedulingProblem n) (f : Fin n → Fin m)
    {w : Fin m → ℝ} (hw : StrictMono w) :
    S.eval (fun i ↦ w (f i)) ↔ S.evalSurj f := by
  refine S.eval_iff_of_lt_iff fun i j ↦ ?_
  simp [hw.lt_iff_lt, Nat.cast_lt, Fin.val_fin_lt]

/-- Two points with the same sign vector in the real braid arrangement `braidArrangement n` satisfy
the exact same scheduling problems on `n` items. -/
theorem eval_iff_of_signVector_braidArrangement_eq {n : ℕ} (S : SchedulingProblem n)
    {x y : Fin n → ℝ}
    (h : HyperplaneArrangement.signVector (HyperplaneArrangement.braidArrangement n) x =
      HyperplaneArrangement.signVector (HyperplaneArrangement.braidArrangement n) y) :
    S.eval x ↔ S.eval y :=
  S.eval_iff_of_lt_iff ((HyperplaneArrangement.signVector_braidArrangement_eq_iff n x y).mp h)

/-- A scheduling problem evaluates identically at any two points of the same braid-arrangement
face. -/
theorem eval_iff_of_mem_face {n : ℕ} (S : SchedulingProblem n)
    {F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)}
    {x y : Fin n → ℝ} (hx : x ∈ F.1) (hy : y ∈ F.1) :
    S.eval x ↔ S.eval y :=
  S.eval_iff_of_signVector_braidArrangement_eq
    ((HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hy))

/-- A scheduling problem `S` holds on a braid-arrangement face `F` if it holds at some
(equivalently, every) point of `F`. -/
def evalFace {n : ℕ} (S : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) : Prop :=
  ∃ x ∈ F.1, S.eval x

lemma evalFace_def {n : ℕ} (S : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    S.evalFace F = ∃ x ∈ F.1, S.eval x := rfl

/-- A scheduling problem holds on a braid-arrangement face `F` if and only if it holds at every
point of `F`. -/
theorem evalFace_iff_forall {n : ℕ} (S : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    S.evalFace F ↔ ∀ x ∈ F.1, S.eval x := by
  refine ⟨fun ⟨x₀, hx₀, hS⟩ x hx ↦ (S.eval_iff_of_mem_face hx₀ hx).mp hS, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := F.2.1
  exact ⟨x, hx, h x hx⟩

@[simp, grind =]
theorem evalFace_faceAt_iff {n : ℕ} (S : SchedulingProblem n) (x : Fin n → ℝ) :
    S.evalFace (HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement n) x) ↔
      S.eval x := by
  rw [evalFace_iff_forall]
  refine ⟨fun h ↦ h x (HyperplaneArrangement.self_mem_faceOfPoint _ x), fun hx y hy ↦ ?_⟩
  exact (S.eval_iff_of_mem_face (HyperplaneArrangement.self_mem_faceOfPoint _ x) hy).mp hx

@[simp, grind =]
theorem evalFace_top {n : ℕ}
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    (top : SchedulingProblem n).evalFace F ↔ True := by
  obtain ⟨x, hx⟩ := F.2.1
  exact iff_true_intro ⟨x, hx, trivial⟩

@[simp, grind =]
theorem evalFace_bot {n : ℕ}
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    (bot : SchedulingProblem n).evalFace F ↔ False := by
  simp [evalFace_def]

@[simp, grind =]
theorem evalFace_neg {n : ℕ} (S : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    (neg S).evalFace F ↔ ¬ S.evalFace F := by
  obtain ⟨x, hx⟩ := F.2.1
  have hS : S.evalFace F ↔ S.eval x :=
    ⟨fun h ↦ (S.evalFace_iff_forall F).mp h x hx, fun h ↦ ⟨x, hx, h⟩⟩
  have hn : (neg S).evalFace F ↔ (neg S).eval x :=
    ⟨fun h ↦ ((neg S).evalFace_iff_forall F).mp h x hx, fun h ↦ ⟨x, hx, h⟩⟩
  rw [hn, hS, eval_neg]

@[simp, grind =]
theorem evalFace_and {n : ℕ} (S₁ S₂ : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    (and S₁ S₂).evalFace F ↔ S₁.evalFace F ∧ S₂.evalFace F := by
  obtain ⟨x, hx⟩ := F.2.1
  simp only [evalFace_iff_forall, eval_and]
  exact ⟨fun h ↦ ⟨fun y hy ↦ (h y hy).1, fun y hy ↦ (h y hy).2⟩,
    fun ⟨h₁, h₂⟩ y hy ↦ ⟨h₁ y hy, h₂ y hy⟩⟩

@[simp, grind =]
theorem evalFace_or {n : ℕ} (S₁ S₂ : SchedulingProblem n)
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    (or S₁ S₂).evalFace F ↔ S₁.evalFace F ∨ S₂.evalFace F := by
  obtain ⟨x, hx⟩ := F.2.1
  simp only [evalFace_iff_forall, eval_or]
  exact ⟨fun h ↦ (h x hx).imp (fun h₁ y hy ↦ (S₁.eval_iff_of_mem_face hx hy).mp h₁)
    (fun h₂ y hy ↦ (S₂.eval_iff_of_mem_face hx hy).mp h₂),
    fun h y hy ↦ h.imp (fun h₁ ↦ h₁ y hy) (fun h₂ ↦ h₂ y hy)⟩

/-- A scheduling problem holds on an `i`-dimensional face `F` of the braid arrangement if and
only if it holds on the corresponding ordered set partition (surjection `Fin n → Fin i`). -/
theorem evalFace_iff_evalSurj {n i : ℕ} (S : SchedulingProblem n)
    (F : HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.braidArrangement n) i) :
    S.evalFace F.1 ↔
      S.evalSurj (HyperplaneArrangement.braidFaceOfDimEquivSurjection n i F).1 := by
  obtain ⟨x, hx⟩ := F.1.2.1
  rw [S.evalFace_iff_forall F.1]
  have hlt : ∀ a b : Fin n,
      x a < x b ↔
        ((HyperplaneArrangement.braidFaceOfDimEquivSurjection n i F).1 a : ℝ) <
          ((HyperplaneArrangement.braidFaceOfDimEquivSurjection n i F).1 b : ℝ) := by
    intro a b
    simpa [Nat.cast_lt, Fin.val_fin_lt] using
      (HyperplaneArrangement.braidFaceOfDimEquivSurjection_lt_iff F hx a b).symm
  refine ⟨fun h ↦ (S.eval_iff_of_lt_iff hlt).mp (h x hx), fun h y hy ↦ ?_⟩
  exact (S.eval_iff_of_mem_face hx hy).mp ((S.eval_iff_of_lt_iff hlt).mpr h)

end SchedulingProblem

/-- Relative-order invariance illustrated on the four-item cone `x_4 < x_1 < x_2 = x_3`:
`![4, 5, 5, 2]` and `![2, 3, 3, 1]` and every `x : Fin 4 → ℝ` satisfying `x 3 < x 0 < x 1 = x 2`
satisfy the exact same scheduling problems. -/
theorem eval_eq_of_four_item_order (S : SchedulingProblem 4) {x : Fin 4 → ℝ}
    (hx : x 3 < x 0 ∧ x 0 < x 1 ∧ x 1 = x 2) :
    (S.eval ![4, 5, 5, 2] ↔ S.eval x) ∧ (S.eval ![2, 3, 3, 1] ↔ S.eval x) := by
  have h1 : ∀ i j : Fin 4, (![4, 5, 5, 2] : Fin 4 → ℝ) i < ![4, 5, 5, 2] j ↔ x i < x j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;> linarith [hx.1, hx.2.1, hx.2.2]
  have h2 : ∀ i j : Fin 4, (![2, 3, 3, 1] : Fin 4 → ℝ) i < ![2, 3, 3, 1] j ↔ x i < x j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;> linarith [hx.1, hx.2.1, hx.2.2]
  exact ⟨S.eval_iff_of_lt_iff h1, S.eval_iff_of_lt_iff h2⟩

/-- The `3`-dimensional cone `4|1|23` (`x_4 < x_1 < x_2 = x_3`) of the braid arrangement in
`ℝ^4`. -/
noncomputable def braidConeFourOneTwoThree :
    HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement 4) :=
  HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4) ![1, 2, 2, 0]

private lemma braidConeFourOneTwoThree_mem_iff (x : Fin 4 → ℝ) :
    x ∈ braidConeFourOneTwoThree.1 ↔ x 3 < x 0 ∧ x 0 < x 1 ∧ x 1 = x 2 := by
  rw [braidConeFourOneTwoThree, HyperplaneArrangement.coe_faceAt,
    HyperplaneArrangement.mem_faceOfPoint_iff,
    HyperplaneArrangement.signVector_braidArrangement_eq_iff]
  constructor
  · intro h
    have h30 := (h 3 0).mpr (by norm_num)
    have h01 := (h 0 1).mpr (by norm_num)
    have h12 : ¬ x 1 < x 2 := mt (h 1 2).mp (by norm_num)
    have h21 : ¬ x 2 < x 1 := mt (h 2 1).mp (by norm_num)
    exact ⟨h30, h01, le_antisymm (not_lt.mp h21) (not_lt.mp h12)⟩
  · intro ⟨h30, h01, h12⟩ i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;> linarith

private lemma tendsto_add_smul_nhdsGT {n : ℕ} (x v : Fin n → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro i
  have hcont : Continuous (fun t : ℝ ↦ x i + t * v i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have h0 : Filter.Tendsto (fun t : ℝ ↦ x i + t * v i) (𝓝 (0 : ℝ)) (𝓝 (x i + 0 * v i)) :=
    hcont.continuousAt.tendsto
  rw [zero_mul, add_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- The cone `4|1|23` has affine dimension `3`. -/
theorem faceDim_braidConeFourOneTwoThree :
    HyperplaneArrangement.faceDim braidConeFourOneTwoThree.1 = 3 := by
  let f : Fin 4 → Fin 3 := ![1, 2, 2, 0]
  have hf : Function.Surjective f := fun j ↦ by
    fin_cases j
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have heq : braidConeFourOneTwoThree.1 =
      HyperplaneArrangement.faceOfPoint (HyperplaneArrangement.braidArrangement 4)
        (fun i ↦ (f i : ℝ)) := by
    rw [braidConeFourOneTwoThree, HyperplaneArrangement.coe_faceAt,
      HyperplaneArrangement.faceOfPoint_eq_iff,
      HyperplaneArrangement.signVector_braidArrangement_eq_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  rw [heq]
  exact HyperplaneArrangement.faceDim_faceOfPoint_braidArrangement_surj hf

/-- The `3`-dimensional cone `4|1|23` lies in the closure of both `4`-dimensional chambers
`4|1|2|3` and `4|1|3|2`. -/
theorem braidConeFourOneTwoThree_subset_closures :
    let F₁ := HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4) ![1, 2, 3, 0]
    let F₂ := HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4) ![1, 3, 2, 0]
    HyperplaneArrangement.faceDim F₁.1 = 4 ∧
      HyperplaneArrangement.faceDim F₂.1 = 4 ∧
      braidConeFourOneTwoThree.1 ⊆ closure F₁.1 ∧
      braidConeFourOneTwoThree.1 ⊆ closure F₂.1 := by
  let f₁ : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  let f₂ : Fin 4 → Fin 4 := ![1, 3, 2, 0]
  have hf₁ : Function.Surjective f₁ := fun j ↦ by
    fin_cases j
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hf₂ : Function.Surjective f₂ := fun j ↦ by
    fin_cases j
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  have hdim₁ :
      HyperplaneArrangement.faceDim
        (HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4)
          ![1, 2, 3, 0]).1 = 4 := by
    have heq :
        (HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4)
          ![1, 2, 3, 0]).1 =
          HyperplaneArrangement.faceOfPoint (HyperplaneArrangement.braidArrangement 4)
            (fun i ↦ (f₁ i : ℝ)) := by
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.faceOfPoint_eq_iff,
        HyperplaneArrangement.signVector_braidArrangement_eq_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f₁]
    rw [heq]
    exact HyperplaneArrangement.faceDim_faceOfPoint_braidArrangement_surj hf₁
  have hdim₂ :
      HyperplaneArrangement.faceDim
        (HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4)
          ![1, 3, 2, 0]).1 = 4 := by
    have heq :
        (HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement 4)
          ![1, 3, 2, 0]).1 =
          HyperplaneArrangement.faceOfPoint (HyperplaneArrangement.braidArrangement 4)
            (fun i ↦ (f₂ i : ℝ)) := by
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.faceOfPoint_eq_iff,
        HyperplaneArrangement.signVector_braidArrangement_eq_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f₂]
    rw [heq]
    exact HyperplaneArrangement.faceDim_faceOfPoint_braidArrangement_surj hf₂
  refine ⟨hdim₁, hdim₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h30, h01, h12⟩ := (braidConeFourOneTwoThree_mem_iff x).mp hx
    refine mem_closure_of_tendsto (tendsto_add_smul_nhdsGT x ![0, 0, 1, 0]) ?_
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    change t > 0 at ht
    rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      HyperplaneArrangement.signVector_braidArrangement_eq_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;> linarith
  · obtain ⟨h30, h01, h12⟩ := (braidConeFourOneTwoThree_mem_iff x).mp hx
    refine mem_closure_of_tendsto (tendsto_add_smul_nhdsGT x ![0, 1, 0, 0]) ?_
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    change t > 0 at ht
    rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      HyperplaneArrangement.signVector_braidArrangement_eq_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;> linarith

/-! ### Graph coloring as scheduling -/

/-- The scheduling problem encoding proper vertex colorings of a simple graph `G` on `Fin n`,
formed as the conjunction of `x i ≠ x j` over all adjacent vertex pairs `(i, j)`. -/
def coloringSchedule {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SchedulingProblem n :=
  SchedulingProblem.listAnd ((List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun j ↦ decide (G.Adj i j))).map fun j ↦ .ne i j)

lemma coloringSchedule_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    coloringSchedule G = SchedulingProblem.listAnd ((List.finRange n).flatMap fun i ↦
      ((List.finRange n).filter (fun j ↦ decide (G.Adj i j))).map fun j ↦ .ne i j) := rfl

@[simp, grind =]
theorem eval_coloringSchedule {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ω : Fin n → ℝ) :
    (coloringSchedule G).eval ω ↔ ∀ i j : Fin n, G.Adj i j → ω i ≠ ω j := by
  simp only [coloringSchedule_def, SchedulingProblem.eval_listAnd, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h i j hij ↦ (SchedulingProblem.eval_ne i j ω).mp (h (.ne i j) ⟨i, j, hij, rfl⟩),
    fun h S ⟨i, j, hij, hS⟩ ↦ hS ▸ (SchedulingProblem.eval_ne i j ω).mpr (h i j hij)⟩

@[simp, grind =]
theorem evalFin_coloringSchedule {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ω : Fin n → Fin k) :
    (coloringSchedule G).evalFin ω ↔ ∀ i j : Fin n, G.Adj i j → ω i ≠ ω j := by
  rw [SchedulingProblem.evalFin_def, eval_coloringSchedule]
  refine forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ?_
  exact Nat.cast_injective.ne_iff.trans Fin.val_injective.ne_iff

/-- Canonical equivalence between `k`-schedules solving `coloringSchedule G` and proper
`k`-colorings of `G`. -/
def coloringScheduleEquivColoring {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    {ω : Fin n → Fin k // (coloringSchedule G).evalFin ω} ≃ G.Coloring (Fin k) where
  toFun ω := SimpleGraph.Coloring.mk ω.1 fun hadj ↦
    (evalFin_coloringSchedule G ω.1).mp ω.2 _ _ hadj
  invFun C := ⟨C, (evalFin_coloringSchedule G C).mpr fun _ _ hadj ↦ C.valid hadj⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := DFunLike.coe_injective rfl

/-- The number of `k`-schedules solving `coloringSchedule G` equals the number of proper
`k`-colorings of `G`. -/
theorem schedulingCount_coloringSchedule {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    schedulingCount (coloringSchedule G) k = Fintype.card (G.Coloring (Fin k)) := by
  classical
  rw [schedulingCount_def]
  exact Fintype.card_congr (coloringScheduleEquivColoring G)

/-- The graphical hyperplane arrangement of a simple graph `G` on `Fin n`, as the restriction of
`HyperplaneArrangement.braidArrangement n` to the directed edges `G.directedEdges`. -/
noncomputable def graphicalArrangement {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.directedEdges → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun e ↦ HyperplaneArrangement.braidArrangement n
    ⟨e.1, (SimpleGraph.mem_directedEdges_iff.mp e.2).1⟩

lemma graphicalArrangement_def {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.directedEdges) :
    graphicalArrangement G e =
      HyperplaneArrangement.braidArrangement n
        ⟨e.1, (SimpleGraph.mem_directedEdges_iff.mp e.2).1⟩ :=
  rfl

@[simp, grind =]
theorem eval_graphicalArrangement {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.directedEdges)
    (x : Fin n → ℝ) :
    HyperplaneArrangement.eval (graphicalArrangement G e) x = x e.1.1 - x e.1.2 :=
  HyperplaneArrangement.eval_braidArrangement n
    ⟨e.1, (SimpleGraph.mem_directedEdges_iff.mp e.2).1⟩ x

/-- Every face of the braid arrangement `braidArrangement n` refines a unique face of the
graphical hyperplane arrangement `graphicalArrangement G`. -/
noncomputable def braidFaceToGraphicalFace {n : ℕ} (G : SimpleGraph (Fin n))
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    HyperplaneArrangement.Face (graphicalArrangement G) :=
  HyperplaneArrangement.coarsenFace (HyperplaneArrangement.braidArrangement n)
    (fun e : G.directedEdges ↦ ⟨e.1, (SimpleGraph.mem_directedEdges_iff.mp e.2).1⟩) F

theorem subset_braidFaceToGraphicalFace {n : ℕ} (G : SimpleGraph (Fin n))
    (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n)) :
    F.1 ⊆ (braidFaceToGraphicalFace G F).1 :=
  HyperplaneArrangement.subset_coarsenFace _ _ F

/-- The graphical arrangement of the complete graph `⊤ : SimpleGraph (Fin n)` induces the exact
same sign-vector equivalence relation on `Fin n → ℝ` as `braidArrangement n`. -/
theorem graphicalArrangement_top_signVector_eq_iff {n : ℕ} (x y : Fin n → ℝ) :
    HyperplaneArrangement.signVector (graphicalArrangement (⊤ : SimpleGraph (Fin n))) x =
        HyperplaneArrangement.signVector (graphicalArrangement (⊤ : SimpleGraph (Fin n))) y ↔
      HyperplaneArrangement.signVector (HyperplaneArrangement.braidArrangement n) x =
        HyperplaneArrangement.signVector (HyperplaneArrangement.braidArrangement n) y := by
  constructor
  · intro h
    ext p
    have hp : p.1 ∈ (⊤ : SimpleGraph (Fin n)).directedEdges :=
      SimpleGraph.mem_directedEdges_iff.mpr ⟨p.2, p.2.ne⟩
    have h1 := congrFun h ⟨p.1, hp⟩
    simpa [HyperplaneArrangement.signVector_apply, graphicalArrangement_def] using h1
  · intro h
    ext e
    have he := congrFun h ⟨e.1, (SimpleGraph.mem_directedEdges_iff.mp e.2).1⟩
    simpa [HyperplaneArrangement.signVector_apply, graphicalArrangement_def] using he

/-- Edge-difference generator vectors `e_i - e_j` in `Fin n → ℝ` for directed edges `(i, j)`. -/
def edgeDifferenceVec {n : ℕ} (p : Fin n × Fin n) : Fin n → ℝ :=
  Pi.single p.1 (1 : ℝ) - Pi.single p.2 (1 : ℝ)

lemma edgeDifferenceVec_def {n : ℕ} (p : Fin n × Fin n) :
    edgeDifferenceVec p = Pi.single p.1 (1 : ℝ) - Pi.single p.2 (1 : ℝ) := rfl

lemma edgeDifferenceVec_ne_zero {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2) :
    edgeDifferenceVec p ≠ 0 := by
  intro h
  have h0 := congrFun h p.1
  simp [edgeDifferenceVec_def, hp.ne'] at h0

/-- The graphical zonotope `Z_G ⊆ ℝ^n` associated to a simple graph `G` on `Fin n`, generated by
the edge-difference vectors `e_i - e_j` over `G.directedEdges`. -/
noncomputable def graphicalZonotope {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  Convex.zonotope G.directedEdges edgeDifferenceVec

lemma graphicalZonotope_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphicalZonotope G = Convex.zonotope G.directedEdges edgeDifferenceVec := rfl

/-- Standard Euclidean linear functional `v ↦ ∑ i, x i * v i` dual to `x : Fin n → ℝ`. -/
noncomputable def coordDual {n : ℕ} (x : Fin n → ℝ) : Module.Dual ℝ (Fin n → ℝ) :=
  ∑ i : Fin n, x i • LinearMap.proj i

@[simp, grind =]
lemma coordDual_apply {n : ℕ} (x v : Fin n → ℝ) :
    coordDual x v = ∑ i : Fin n, x i * v i := by
  simp [coordDual, LinearMap.sum_apply, smul_eq_mul]

lemma coordDual_edgeDifferenceVec {n : ℕ} (x : Fin n → ℝ) (p : Fin n × Fin n) :
    coordDual x (edgeDifferenceVec p) = x p.1 - x p.2 := by
  rw [edgeDifferenceVec_def, map_sub, coordDual_apply, coordDual_apply]
  have hsum (a : Fin n) : ∑ i : Fin n, x i * (Pi.single a (1 : ℝ) : Fin n → ℝ) i = x a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hsum p.1, hsum p.2]

/-- Four-way equivalence for real vertex assignments `x : Fin n → ℝ`: `x` satisfies
`coloringSchedule G` if and only if it lies off every hyperplane of `graphicalArrangement G`,
equivalently no edge generator is orthogonal to `x`, equivalently the face of
`graphicalZonotope G` maximizing `coordDual x` is a singleton vertex (so `x` lies in the interior
of a maximal normal cone). -/
theorem eval_coloringSchedule_tfae {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    List.TFAE
      [(coloringSchedule G).eval x,
        ∀ e : G.directedEdges, HyperplaneArrangement.eval (graphicalArrangement G e) x ≠ 0,
        Convex.zonotopeZeroIndices G.directedEdges edgeDifferenceVec (coordDual x) = ∅,
        (Convex.zonotopeMaxFace G.directedEdges edgeDifferenceVec (coordDual x)).Subsingleton] := by
  tfae_have 1 → 2 := fun h ⟨p, hp⟩ ↦ by
    rw [eval_coloringSchedule] at h
    rw [eval_graphicalArrangement]
    exact sub_ne_zero.mpr (h p.1 p.2 (SimpleGraph.mem_directedEdges_iff.mp hp).2)
  tfae_have 2 → 3 := fun h ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Convex.mem_zonotopeZeroIndices_iff, coordDual_edgeDifferenceVec] at hp
    exact h ⟨p, hp.1⟩ (by simpa [eval_graphicalArrangement] using hp.2)
  tfae_have 3 → 4 := fun h ↦ by
    rw [Convex.zonotopeMaxFace_eq_translate, h, Convex.zonotope_empty, Set.image_singleton]
    exact Set.subsingleton_singleton
  tfae_have 4 → 1 := fun h ↦ by
    rw [eval_coloringSchedule]
    intro i j hij hEq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hp : (i, j) ∈ G.directedEdges := SimpleGraph.mem_directedEdges_iff.mpr ⟨hlt, hij⟩
      have h0 : (i, j) ∈
          Convex.zonotopeZeroIndices G.directedEdges edgeDifferenceVec (coordDual x) :=
        Convex.mem_zonotopeZeroIndices_iff.mpr
          ⟨hp, by rw [coordDual_edgeDifferenceVec, sub_eq_zero]; exact hEq⟩
      let posSum := ∑ q ∈ Convex.zonotopePosIndices G.directedEdges edgeDifferenceVec
        (coordDual x), edgeDifferenceVec q
      have hm1 : 0 + posSum ∈
          Convex.zonotopeMaxFace G.directedEdges edgeDifferenceVec (coordDual x) := by
        rw [Convex.zonotopeMaxFace_eq_translate]
        exact ⟨0, Convex.zero_mem_zonotope _ _, rfl⟩
      have hm2 : edgeDifferenceVec (i, j) + posSum ∈
          Convex.zonotopeMaxFace G.directedEdges edgeDifferenceVec (coordDual x) := by
        rw [Convex.zonotopeMaxFace_eq_translate]
        exact ⟨edgeDifferenceVec (i, j), Convex.apply_mem_zonotope h0, rfl⟩
      have heq0 : edgeDifferenceVec (i, j) + posSum = 0 + posSum := h hm2 hm1
      exact edgeDifferenceVec_ne_zero hlt (add_right_cancel heq0)
    · exact G.loopless.irrefl i hij
    · have hp : (j, i) ∈ G.directedEdges :=
        SimpleGraph.mem_directedEdges_iff.mpr ⟨hgt, hij.symm⟩
      have h0 : (j, i) ∈
          Convex.zonotopeZeroIndices G.directedEdges edgeDifferenceVec (coordDual x) :=
        Convex.mem_zonotopeZeroIndices_iff.mpr
          ⟨hp, by rw [coordDual_edgeDifferenceVec, sub_eq_zero]; exact hEq.symm⟩
      let posSum := ∑ q ∈ Convex.zonotopePosIndices G.directedEdges edgeDifferenceVec
        (coordDual x), edgeDifferenceVec q
      have hm1 : 0 + posSum ∈
          Convex.zonotopeMaxFace G.directedEdges edgeDifferenceVec (coordDual x) := by
        rw [Convex.zonotopeMaxFace_eq_translate]
        exact ⟨0, Convex.zero_mem_zonotope _ _, rfl⟩
      have hm2 : edgeDifferenceVec (j, i) + posSum ∈
          Convex.zonotopeMaxFace G.directedEdges edgeDifferenceVec (coordDual x) := by
        rw [Convex.zonotopeMaxFace_eq_translate]
        exact ⟨edgeDifferenceVec (j, i), Convex.apply_mem_zonotope h0, rfl⟩
      have heq0 : edgeDifferenceVec (j, i) + posSum = 0 + posSum := h hm2 hm1
      exact edgeDifferenceVec_ne_zero hgt (add_right_cancel heq0)
  tfae_finish

/-- The real solution set `{x : Fin n → ℝ | S.eval x}` of a scheduling problem `S` decomposes as
the union of all faces of the braid arrangement `braidArrangement n` on which `S` holds. -/
theorem SchedulingProblem.setOf_eval_eq_iUnion_braidFace {n : ℕ} (S : SchedulingProblem n) :
    {x : Fin n → ℝ | S.eval x} =
      ⋃ (F : HyperplaneArrangement.Face (HyperplaneArrangement.braidArrangement n))
        (_ : S.evalFace F), F.1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨fun hS ↦ ⟨HyperplaneArrangement.faceAt (HyperplaneArrangement.braidArrangement n) x,
    (S.evalFace_faceAt_iff x).mpr hS, HyperplaneArrangement.self_mem_faceOfPoint _ x⟩, ?_⟩
  rintro ⟨F, hSF, hxF⟩
  exact (S.evalFace_iff_forall F).mp hSF x hxF

/-! ### The `f`-basis theorem and polynomiality of `schedulingCount` -/

/-- The `i`-th `f`-vector coefficient of a scheduling problem `S` on `n` items, counting the
`i`-dimensional faces of `HyperplaneArrangement.braidArrangement n` on which `S` holds. -/
noncomputable def fCoeff {n : ℕ} (S : SchedulingProblem n) (i : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {F : HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.braidArrangement n) i //
      S.evalFace F.1}

lemma fCoeff_def {n : ℕ} (S : SchedulingProblem n) (i : ℕ)
    [inst : Fintype
      {F : HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.braidArrangement n) i //
        S.evalFace F.1}] :
    fCoeff S i = Fintype.card
      {F : HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.braidArrangement n) i //
        S.evalFace F.1} := by
  classical
  have hinst : inst = Subtype.fintype _ := Subsingleton.elim _ _
  subst hinst
  exact Fintype.card_congr (Equiv.refl _)

/-- Canonical bijection between `i`-dimensional braid faces satisfying `S` and surjections
`Fin n → Fin i` (ordered set partitions into `i` nonempty blocks) satisfying `S`. -/
noncomputable def faceOfDimEvalEquivSurjection {n : ℕ} (S : SchedulingProblem n) (i : ℕ) :
    {F : HyperplaneArrangement.FaceOfDim (HyperplaneArrangement.braidArrangement n) i //
        S.evalFace F.1} ≃
      {f : Fin n → Fin i // Function.Surjective f ∧ S.evalSurj f} where
  toFun F :=
    ⟨(HyperplaneArrangement.braidFaceOfDimEquivSurjection n i F.1).1,
      (HyperplaneArrangement.braidFaceOfDimEquivSurjection n i F.1).2,
      (S.evalFace_iff_evalSurj F.1).mp F.2⟩
  invFun f :=
    ⟨(HyperplaneArrangement.braidFaceOfDimEquivSurjection n i).symm ⟨f.1, f.2.1⟩,
      (S.evalFace_iff_evalSurj _).mpr (by simpa using f.2.2)⟩
  left_inv F := by
    apply Subtype.ext
    exact (HyperplaneArrangement.braidFaceOfDimEquivSurjection n i).symm_apply_apply F.1
  right_inv f := by
    have h :=
      (HyperplaneArrangement.braidFaceOfDimEquivSurjection n i).apply_symm_apply ⟨f.1, f.2.1⟩
    exact Subtype.ext (congrArg (fun g : {g : Fin n → Fin i // Function.Surjective g} ↦ g.1) h)

/-- Combinatorial interpretation of `fCoeff S i` as the number of ordered set partitions of
`Fin n` into `i` nonempty blocks on which `S` holds. -/
theorem fCoeff_eq_card_surj {n : ℕ} (S : SchedulingProblem n) (i : ℕ) :
    fCoeff S i =
      Fintype.card {f : Fin n → Fin i // Function.Surjective f ∧ S.evalSurj f} := by
  classical
  rw [fCoeff_def]
  exact Fintype.card_congr (faceOfDimEvalEquivSurjection S i)

theorem fCoeff_zero_of_pos {n : ℕ} (S : SchedulingProblem n) (hn : 0 < n) :
    fCoeff S 0 = 0 := by
  rw [fCoeff_eq_card_surj, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ Fin.elim0 (f.1 ⟨0, hn⟩)⟩

theorem fCoeff_eq_zero_of_lt {n i : ℕ} (S : SchedulingProblem n) (h : n < i) :
    fCoeff S i = 0 := by
  rw [fCoeff_eq_card_surj, Fintype.card_eq_zero_iff]
  refine ⟨fun f ↦ ?_⟩
  have hle := Fintype.card_le_of_surjective f.1 f.2.1
  simp only [Fintype.card_fin] at hle
  omega

@[simp, grind =]
theorem fCoeff_top (n i : ℕ) :
    fCoeff (.top : SchedulingProblem n) i = i.factorial * Nat.stirlingSecond n i := by
  classical
  rw [fCoeff_eq_card_surj]
  have heq : {f : Fin n → Fin i // Function.Surjective f ∧
      (SchedulingProblem.top : SchedulingProblem n).evalSurj f} ≃
      {f : Fin n → Fin i // Function.Surjective f} :=
    { toFun := fun f ↦ ⟨f.1, f.2.1⟩
      invFun := fun f ↦ ⟨f.1, f.2, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_surjective, Fintype.card_fin, Fintype.card_fin]

@[simp, grind =]
theorem fCoeff_bot (n i : ℕ) :
    fCoeff (.bot : SchedulingProblem n) i = 0 := by
  rw [fCoeff_eq_card_surj, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ f.2.2⟩

theorem fCoeff_le_card_braidFace {n : ℕ} (S : SchedulingProblem n) (i : ℕ) :
    fCoeff S i ≤ i.factorial * Nat.stirlingSecond n i := by
  classical
  rw [fCoeff_eq_card_surj, ← fCoeff_top n i, fCoeff_eq_card_surj]
  refine Fintype.card_le_of_injective (fun f ↦ ⟨f.1, f.2.1, trivial⟩) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- Canonical equivalence between strictly increasing maps `Fin i → Fin k` and `i`-element
subsets of `Fin k`. -/
def strictMonoEquivFinsetCard (i k : ℕ) :
    {e : Fin i → Fin k // StrictMono e} ≃ {s : Finset (Fin k) // s.card = i} where
  toFun e := ⟨Finset.univ.image e.1, by
    rw [Finset.card_image_of_injective _ e.2.injective, Finset.card_fin]⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv e := Subtype.ext (Finset.orderEmbOfFin_unique
    (by rw [Finset.card_image_of_injective _ e.2.injective, Finset.card_fin])
    (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) e.2).symm
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2)

/-- Number of strictly increasing maps `Fin i → Fin k` equals `k.choose i`. -/
lemma card_strictMono (i k : ℕ) :
    Fintype.card {e : Fin i → Fin k // StrictMono e} = k.choose i := by
  classical
  rw [Fintype.card_congr (strictMonoEquivFinsetCard i k)]
  have heq : {s : Finset (Fin k) // s.card = i} ≃
      ((Finset.univ : Finset (Fin k)).powersetCard i) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s.1, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def scheduleEquivSigmaSurj {n : ℕ} (S : SchedulingProblem n) (k : ℕ) :
    (Σ i : Fin (n + 1),
      {f : Fin n → Fin i.1 // Function.Surjective f ∧ S.evalSurj f} ×
        {e : Fin i.1 → Fin k // StrictMono e}) ≃
      {ω : Fin n → Fin k // S.evalFin ω} := by
  refine Equiv.ofBijective (fun ⟨_, f, e⟩ ↦ ⟨e.1 ∘ f.1, ?_⟩) ⟨?_, ?_⟩
  · have hstrict : StrictMono (fun j : Fin _ ↦ (e.1 j : ℝ)) := fun a b hab ↦
      Nat.cast_lt.mpr (Fin.val_fin_lt.mpr (e.2 hab))
    rw [SchedulingProblem.evalFin_def]
    exact (S.eval_comp_strictMono f.1 hstrict).mpr f.2.2
  · rintro ⟨i₁, ⟨f₁, hf₁, hSf₁⟩, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨f₂, hf₂, hSf₂⟩, ⟨e₂, he₂⟩⟩ hEq
    have hcomp : e₁ ∘ f₁ = e₂ ∘ f₂ := congrArg Subtype.val hEq
    have himg : Finset.univ.image e₁ = Finset.univ.image e₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        obtain ⟨a, rfl⟩ := hf₁ j
        exact ⟨f₂ a, (congrFun hcomp a).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨a, rfl⟩ := hf₂ j
        exact ⟨f₁ a, congrFun hcomp a⟩
    have hi : i₁ = i₂ := Fin.ext <| by
      calc (i₁ : ℕ) = (Finset.univ.image e₁).card := by
            rw [Finset.card_image_of_injective _ he₁.injective, Finset.card_fin]
        _ = (Finset.univ.image e₂).card := by rw [himg]
        _ = (i₂ : ℕ) := by
            rw [Finset.card_image_of_injective _ he₂.injective, Finset.card_fin]
    cases hi
    have hcard : (Finset.univ.image e₂).card = i₁.1 := by
      rw [Finset.card_image_of_injective _ he₂.injective, Finset.card_fin]
    have he_eq : e₁ = e₂ :=
      (Finset.orderEmbOfFin_unique hcard
        (fun j ↦ himg ▸ Finset.mem_image_of_mem e₁ (Finset.mem_univ j)) he₁).trans
      (Finset.orderEmbOfFin_unique hcard
        (fun j ↦ Finset.mem_image_of_mem e₂ (Finset.mem_univ j)) he₂).symm
    cases he_eq
    have hf_eq : f₁ = f₂ := funext fun a ↦ he₁.injective (congrFun hcomp a)
    cases hf_eq
    rfl
  · rintro ⟨ω, hω⟩
    let s := Finset.univ.image ω
    have hs_le : s.card ≤ n := by
      simpa [s] using Finset.card_image_le.trans_eq (Finset.card_fin n)
    let i : Fin (n + 1) := ⟨s.card, Nat.lt_succ_of_le hs_le⟩
    let iso := s.orderIsoOfFin (rfl : s.card = i.1)
    let e := s.orderEmbOfFin (rfl : s.card = i.1)
    let f : Fin n → Fin i.1 := fun a ↦
      iso.symm ⟨ω a, Finset.mem_image_of_mem ω (Finset.mem_univ a)⟩
    have hef : ∀ a : Fin n, e (f a) = ω a := fun a ↦ by
      change (iso (iso.symm ⟨ω a, _⟩)).1 = ω a
      rw [iso.apply_symm_apply]
    have hf_surj : Function.Surjective f := fun j ↦ by
      have hj_mem : e j ∈ s := s.orderEmbOfFin_mem rfl j
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hj_mem
      exact ⟨a, e.injective ((hef a).trans ha)⟩
    have hstrict : StrictMono (fun j : Fin i.1 ↦ (e j : ℝ)) := fun a b hab ↦
      Nat.cast_lt.mpr (Fin.val_fin_lt.mpr (e.strictMono hab))
    have hSf : S.evalSurj f := by
      rw [SchedulingProblem.evalFin_def] at hω
      rw [← S.eval_comp_strictMono f hstrict]
      simpa only [hef] using hω
    exact ⟨⟨i, ⟨f, hf_surj, hSf⟩, ⟨⇑e, e.strictMono⟩⟩, Subtype.ext (funext hef)⟩

/-- Combinatorial `f`-basis identity on natural numbers: the number of `k`-schedules of `S`
equals `∑ i ∈ Finset.range (n + 1), fCoeff S i * k.choose i`. -/
theorem schedulingCount_eq_sum_fCoeff_mul_choose {n : ℕ} (S : SchedulingProblem n) (k : ℕ) :
    schedulingCount S k = ∑ i ∈ Finset.range (n + 1), fCoeff S i * k.choose i := by
  classical
  rw [schedulingCount_def, ← Fintype.card_congr (scheduleEquivSigmaSurj S k), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← fCoeff_eq_card_surj, card_strictMono]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ fCoeff S i * k.choose i) (n + 1)

/-- For `0 < n`, the `i = 0` term vanishes and `schedulingCount S k` is the sum over `1 ≤ i ≤ n`
of `fCoeff S i * k.choose i`. -/
theorem schedulingCount_eq_sum_Icc_fCoeff_mul_choose_of_pos {n : ℕ} (S : SchedulingProblem n)
    (hn : 0 < n) (k : ℕ) :
    schedulingCount S k = ∑ i ∈ Finset.Icc 1 n, fCoeff S i * k.choose i := by
  rw [schedulingCount_eq_sum_fCoeff_mul_choose]
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have herase : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase _ _ h0, herase, fCoeff_zero_of_pos S hn, zero_mul, zero_add]

/-- The scheduling polynomial `χ_S ∈ ℚ[X]` of a scheduling problem `S` on `n` items, expressed in
the binomial `f`-basis `∑ i ∈ Finset.range (n + 1), fCoeff S i • ((i!)⁻¹ • descPochhammer ℚ i)`.
-/
noncomputable def schedulingPoly {n : ℕ} (S : SchedulingProblem n) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    (fCoeff S i : ℚ) • ((i.factorial : ℚ)⁻¹ • descPochhammer ℚ i)

lemma schedulingPoly_def {n : ℕ} (S : SchedulingProblem n) :
    schedulingPoly S = ∑ i ∈ Finset.range (n + 1),
      (fCoeff S i : ℚ) • ((i.factorial : ℚ)⁻¹ • descPochhammer ℚ i) := rfl

/-- Evaluating the scheduling polynomial `schedulingPoly S` at any `k : ℕ` yields
`schedulingCount S k`. -/
theorem eval_schedulingPoly_natCast {n : ℕ} (S : SchedulingProblem n) (k : ℕ) :
    (schedulingPoly S).eval (k : ℚ) = (schedulingCount S k : ℚ) := by
  rw [schedulingPoly_def, Polynomial.eval_finsetSum, schedulingCount_eq_sum_fCoeff_mul_choose]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul,
    Nat.cast_choose_eq_descPochhammer_div ℚ k i, div_eq_inv_mul]

/-- The scheduling polynomial of a scheduling problem on `n` items has degree at most `n`. -/
theorem natDegree_schedulingPoly_le {n : ℕ} (S : SchedulingProblem n) :
    (schedulingPoly S).natDegree ≤ n := by
  rw [schedulingPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ((Polynomial.natDegree_smul_le _ _).trans
    (Polynomial.natDegree_smul_le _ _)).trans
    ((descPochhammer_natDegree ℚ i).le.trans hi_le)

/-- For `0 < n`, the `i = 0` summand of `schedulingPoly S` vanishes, giving the `1 ≤ i ≤ n`
`f`-basis expansion. -/
theorem schedulingPoly_eq_Icc_of_pos {n : ℕ} (S : SchedulingProblem n) (hn : 0 < n) :
    schedulingPoly S = ∑ i ∈ Finset.Icc 1 n,
      (fCoeff S i : ℚ) • ((i.factorial : ℚ)⁻¹ • descPochhammer ℚ i) := by
  rw [schedulingPoly_def]
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have herase : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase _ _ h0, herase, fCoeff_zero_of_pos S hn, Nat.cast_zero, zero_smul,
    zero_add]

/-- Boundary case `n = 0`: the trivial problem `.top` on zero items satisfies `fCoeff .top 0 = 1`
and `schedulingPoly .top = 1`, whereas the `Finset.Icc 1 0` sum is `0`. -/
theorem schedulingPoly_top_zero :
    fCoeff (.top : SchedulingProblem 0) 0 = 1 ∧
      schedulingPoly (.top : SchedulingProblem 0) = 1 ∧
      (∑ i ∈ Finset.Icc 1 0,
        (fCoeff (.top : SchedulingProblem 0) i : ℚ) •
          ((i.factorial : ℚ)⁻¹ • descPochhammer ℚ i)) = 0 := by
  refine ⟨by simp, ?_, by simp⟩
  simp [schedulingPoly_def]

/-- The scheduling polynomial of the unconstrained problem `.top` on `n` items is `X ^ n`. -/
@[simp, grind =]
theorem schedulingPoly_top (n : ℕ) :
    schedulingPoly (.top : SchedulingProblem n) = (Polynomial.X : ℚ[X]) ^ n := by
  rw [schedulingPoly_def, X_pow_eq_sum_stirlingSecond_descPochhammer ℚ n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfac : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [fCoeff_top, Nat.cast_mul, smul_smul, mul_right_comm, mul_inv_cancel₀ hfac, one_mul]

/-- The scheduling polynomial of the unsatisfiable problem `.bot` on `n` items is `0`. -/
@[simp, grind =]
theorem schedulingPoly_bot (n : ℕ) :
    schedulingPoly (.bot : SchedulingProblem n) = 0 := by
  simp [schedulingPoly_def]

/-- Uniqueness of the scheduling polynomial: any polynomial in `ℚ[X]` agreeing with
`schedulingCount S k` at all natural numbers `k` equals `schedulingPoly S`. -/
theorem schedulingPoly_eq_of_eval_natCast {n : ℕ} (S : SchedulingProblem n) (p : ℚ[X])
    (hp : ∀ k : ℕ, p.eval (k : ℚ) = (schedulingCount S k : ℚ)) :
    p = schedulingPoly S := by
  by_contra hne
  have hsub : p - schedulingPoly S ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ k : ℕ, (k : ℚ) ∈ (p - schedulingPoly S).roots := fun k ↦
    (Polynomial.mem_roots hsub).mpr (by simp [hp k, eval_schedulingPoly_natCast])
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℚ)) := Nat.cast_injective
  let S₀ : Finset ℚ := (Finset.range ((p - schedulingPoly S).roots.card + 1)).image Nat.cast
  have hsub_roots : S₀ ⊆ (p - schedulingPoly S).roots.toFinset := fun q hq ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    exact Multiset.mem_toFinset.mpr (hroots k)
  have hcard : S₀.card ≤ (p - schedulingPoly S).roots.card :=
    (Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  omega

/-- Evaluation of `schedulingPoly (coloringSchedule G)` at `k : ℕ` gives the number of proper
`k`-colorings of `G`. -/
theorem eval_schedulingPoly_coloringSchedule {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    (schedulingPoly (coloringSchedule G)).eval (k : ℚ) =
      (Fintype.card (G.Coloring (Fin k)) : ℚ) := by
  rw [eval_schedulingPoly_natCast, schedulingCount_coloringSchedule]

/-- Concrete benchmark for graph-coloring scheduling: on `⊤ : SimpleGraph (Fin 2)` (a single
edge), `schedulingPoly (coloringSchedule ⊤) = X * (X - 1)`. -/
theorem schedulingPoly_coloringSchedule_complete_two :
    schedulingPoly (coloringSchedule (⊤ : SimpleGraph (Fin 2))) =
      Polynomial.X * (Polynomial.X - 1) := by
  symm
  refine schedulingPoly_eq_of_eval_natCast _ _ fun k ↦ ?_
  rw [schedulingCount_coloringSchedule]
  have heq : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin k) ≃
      {p : Fin k × Fin k // p.1 ≠ p.2} :=
    { toFun := fun C ↦ ⟨(C 0, C 1), C.valid (by decide)⟩
      invFun := fun p ↦ SimpleGraph.Coloring.mk ![p.1.1, p.1.2] fun {u v} huv ↦ by
        fin_cases u <;> fin_cases v
        · exact (huv rfl).elim
        · exact p.2
        · exact p.2.symm
        · exact (huv rfl).elim
      left_inv := fun C ↦ DFunLike.coe_injective <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Subtype.ext rfl }
  classical
  have hdiag : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
    have hde : {p : Fin k × Fin k // p.1 = p.2} ≃ Fin k :=
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl hab)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hde, Fintype.card_fin]
  have hcard : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
    rw [Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p.1 = p.2), Fintype.card_prod,
      Fintype.card_fin, hdiag]
    conv_lhs => rhs; rw [← mul_one k]
    rw [← Nat.mul_sub_left_distrib]
  rw [Fintype.card_congr heq, hcard]
  cases k with
  | zero => simp
  | succ m =>
    push_cast
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    ring

end Papers.arxiv_2505_02822

end
