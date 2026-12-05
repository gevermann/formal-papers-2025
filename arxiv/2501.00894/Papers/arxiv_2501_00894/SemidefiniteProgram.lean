module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Zhang, Peng Ding, "A stronger
   Sylvester's criterion for positive semidefinite matrices", arXiv:2501.00894 (v1),
   https://arxiv.org/abs/2501.00894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00894.InnerSaturated

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Application 2: Nonlinear Semidefinite Programming

This module formalizes Section 4 of Mingrui Zhang and Peng Ding, *"A stronger Sylvester's
criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2501_00894.NonlinearSDP`, `Papers.arxiv_2501_00894.NonlinearSDP.Feasible`,
  `Papers.arxiv_2501_00894.NonlinearSDP.feasibleSet`,
  `Papers.arxiv_2501_00894.IsElementwisePSD`,
  `Papers.arxiv_2501_00894.NonlinearSDP.elementwiseFeasibleSet`,
  `Papers.arxiv_2501_00894.nlSdp_feasibleSet_eq_elementwise`: general nonlinear semidefinite
  programming formulation and equivalence between the PSD constraint and the `m * (m + 1) / 2`
  inner-saturated consecutive minor conditions.
* `Papers.arxiv_2501_00894.isFin4PSDCase1`, `Papers.arxiv_2501_00894.isFin4PSDCase2`,
  `Papers.arxiv_2501_00894.isFin4PSDCase3`, `Papers.arxiv_2501_00894.isFin4PSDCase4`,
  `Papers.arxiv_2501_00894.isFin4PSDCase5`, `Papers.arxiv_2501_00894.isFin4PSDCase2Literal`,
  `Papers.arxiv_2501_00894.sec4Case2Counterexample`,
  `Papers.arxiv_2501_00894.posSemidef_fin4_iff_fiveCases`,
  `Papers.arxiv_2501_00894.nlSdp_fin4_sInf_eq_min_fiveCases`: five-case `4 × 4` PSD partition,
  refutation of the literal Case 2 condition from line 467, repaired `4 × 4` PSD equivalence, and
  five-subproblem SDP decomposition.
* `Papers.arxiv_2501_00894.example4Obj`, `Papers.arxiv_2501_00894.example4LiftDiag`,
  `Papers.arxiv_2501_00894.example4_sSup_orig_eq_diagOne`,
  `Papers.arxiv_2501_00894.example4_diagOne_posSemidef_iff`,
  `Papers.arxiv_2501_00894.example4_sSup_diagOne_eq_max_subproblems`: Example 4 diagonal lifting,
  unit-diagonal elementwise PSD characterization, and two-subproblem supremum split.

## Source correspondence

* `sylvester.tex` (`arXiv:2501.00894v1`):
  - Section 4, lines 455–462 -> `NonlinearSDP`, `NonlinearSDP.Feasible`,
    `NonlinearSDP.feasibleSet`, `IsElementwisePSD`, `NonlinearSDP.elementwiseFeasibleSet`,
    `nlSdp_feasibleSet_eq_elementwise`
  - Section 4, lines 464–472 -> `isFin4PSDCase1`, `isFin4PSDCase2`, `isFin4PSDCase3`,
    `isFin4PSDCase4`, `isFin4PSDCase5`, `isFin4PSDCase2Literal`, `sec4Case2Counterexample`,
    `posSemidef_fin4_iff_fiveCases`, `nlSdp_fin4_sInf_eq_min_fiveCases`
  - Example 4, lines 474–512 -> `example4Obj`, `example4LiftDiag`,
    `example4_sSup_orig_eq_diagOne`, `example4_diagOne_posSemidef_iff`,
    `example4_sSup_diagOne_eq_max_subproblems`

## Formalization Notes

* `sylvester.tex`, line 467 (second bullet of the `m = 4` PSD
  decomposition): the paper states Case 2 as `X_{1,1}, X_{4,4} ≥ 0`, `X_{2,2}, X_{3,3} > 0`,
  `det(X_{2:3,2:3}) = 0`, `det(X_{1:3,1:3}) ≥ 0`, `det(X_{2:4,2:4}) ≥ 0`,
  `det(X_{1,2,4},{1,2,4}) ≥ 0`, omitting `det(X_{1:2,1:2}) ≥ 0` and `det(X_{3:4,3:4}) ≥ 0`.
  The symmetric rank-2 matrix `sec4Case2Counterexample` (`!![1, 2, 2, 1; 2, 1, 1, 2; 2, 1, 1, 2;
  1, 2, 2, 1]`) satisfies `isFin4PSDCase2Literal` while having `det(X_{1:2,1:2}) = -3 < 0` and
  failing positive semidefiniteness. Adding `0 ≤ (consecutiveSubmatrix X 0 1 _).det` and
  `0 ≤ (consecutiveSubmatrix X 2 3 _).det` restores equivalence with `X.PosSemidef`.
-/

public section

open scoped Finset Matrix BigOperators

namespace Papers.arxiv_2501_00894

/-! ### 1. Nonlinear semidefinite program formulation and elementwise reparameterization -/

/-- A nonlinear semidefinite program over symmetric `m × m` real matrices with objective `f`,
`p` inequality constraints `g(X) ≥ 0`, and `q` equality constraints `h(X) = 0`. -/
@[ext]
structure NonlinearSDP (m p q : ℕ) where
  /-- Objective function `f(X)` to be minimized. -/
  objective : Matrix (Fin m) (Fin m) ℝ → ℝ
  /-- Vector of `p` inequality constraint functions `g_i(X) ≥ 0`. -/
  ineqConstr : Matrix (Fin m) (Fin m) ℝ → Fin p → ℝ
  /-- Vector of `q` equality constraint functions `h_j(X) = 0`. -/
  eqConstr : Matrix (Fin m) (Fin m) ℝ → Fin q → ℝ

/-- Feasibility predicate `X.IsSymm ∧ X.PosSemidef ∧ g(X) ≥ 0 ∧ h(X) = 0` for a nonlinear SDP `P`.
-/
def NonlinearSDP.Feasible {m p q : ℕ} (P : NonlinearSDP m p q)
    (X : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  X.IsSymm ∧ X.PosSemidef ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)

/-- Definitional unfolding of `NonlinearSDP.Feasible`. -/
theorem NonlinearSDP.feasible_def {m p q : ℕ} (P : NonlinearSDP m p q)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    P.Feasible X =
      (X.IsSymm ∧ X.PosSemidef ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)) := by
  rfl

/-- Feasible set `{X | P.Feasible X}` of a nonlinear semidefinite program `P`. -/
def NonlinearSDP.feasibleSet {m p q : ℕ} (P : NonlinearSDP m p q) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  {X | P.Feasible X}

/-- Definitional unfolding of `NonlinearSDP.feasibleSet`. -/
theorem NonlinearSDP.feasibleSet_def {m p q : ℕ} (P : NonlinearSDP m p q) :
    P.feasibleSet = {X | P.Feasible X} := by rfl

/-- Membership characterization for `NonlinearSDP.feasibleSet`. -/
@[simp, grind =]
theorem NonlinearSDP.mem_feasibleSet {m p q : ℕ} (P : NonlinearSDP m p q)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    X ∈ P.feasibleSet ↔ P.Feasible X := by rfl

/-- Elementwise reparameterization of positive semidefiniteness via the `m * (m + 1) / 2`
consecutive principal submatrices `X_{a:b, a:b}` (`a ≤ b`), requiring each to possess an
inner-saturated principal submatrix with nonnegative determinant. -/
def IsElementwisePSD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (a b : Fin m) (hab : a ≤ b), ∃ I,
    IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I ∧
    0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det

/-- Definitional unfolding of `IsElementwisePSD`. -/
theorem isElementwisePSD_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    IsElementwisePSD X =
      ∀ (a b : Fin m) (hab : a ≤ b), ∃ I,
        IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I ∧
        0 ≤ (principalSubmatrix (consecutiveSubmatrix X a b hab) I).det := by rfl

/-- Elementwise-reparameterized feasible set of a nonlinear SDP `P`, replacing `X.PosSemidef` with
`IsElementwisePSD X`. -/
def NonlinearSDP.elementwiseFeasibleSet {m p q : ℕ} (P : NonlinearSDP m p q) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  {X | X.IsSymm ∧ IsElementwisePSD X ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)}

/-- Definitional unfolding of `NonlinearSDP.elementwiseFeasibleSet`. -/
theorem NonlinearSDP.elementwiseFeasibleSet_def {m p q : ℕ} (P : NonlinearSDP m p q) :
    P.elementwiseFeasibleSet =
      {X | X.IsSymm ∧ IsElementwisePSD X ∧
        (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)} := by rfl

/-- Membership characterization for `NonlinearSDP.elementwiseFeasibleSet`. -/
@[simp, grind =]
theorem NonlinearSDP.mem_elementwiseFeasibleSet {m p q : ℕ} (P : NonlinearSDP m p q)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    X ∈ P.elementwiseFeasibleSet ↔
      X.IsSymm ∧ IsElementwisePSD X ∧
        (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0) := by rfl

/-- Equivalence of `P.feasibleSet` and `P.elementwiseFeasibleSet` for any nonlinear semidefinite
program `P`, preserving both `sInf` and `sSup` objective values. -/
theorem nlSdp_feasibleSet_eq_elementwise {m p q : ℕ} (P : NonlinearSDP m p q) :
    P.feasibleSet = P.elementwiseFeasibleSet ∧
      sInf (P.objective '' P.feasibleSet) = sInf (P.objective '' P.elementwiseFeasibleSet) ∧
      sSup (P.objective '' P.feasibleSet) = sSup (P.objective '' P.elementwiseFeasibleSet) := by
  have hset : P.feasibleSet = P.elementwiseFeasibleSet := by
    ext X
    simp only [NonlinearSDP.mem_feasibleSet, NonlinearSDP.feasible_def,
      NonlinearSDP.mem_elementwiseFeasibleSet, isElementwisePSD_def]
    refine ⟨fun ⟨hX, hpsd, hg, hh⟩ ↦
      ⟨hX, (posSemidef_iff_exists_innerSaturated_det_nonneg hX).mp hpsd, hg, hh⟩,
      fun ⟨hX, hel, hg, hh⟩ ↦
      ⟨hX, (posSemidef_iff_exists_innerSaturated_det_nonneg hX).mpr hel, hg, hh⟩⟩
  exact ⟨hset, by rw [hset], by rw [hset]⟩

/-! ### 2. Five-case `4 × 4` PSD partition and line 467 discrepancy -/

/-- Case 1 of the `4 × 4` PSD partition: `X 1 1 > 0`, `X 2 2 > 0`, `det X_{1:2, 1:2} > 0`, and
nonnegativity of the `3 × 3` consecutive minors and `X.det`. -/
def isFin4PSDCase1 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
    0 < (consecutiveSubmatrix X 1 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
    0 ≤ X.det

/-- Definitional unfolding of `isFin4PSDCase1`. -/
theorem isFin4PSDCase1_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase1 X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
        0 < (consecutiveSubmatrix X 1 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ X.det) := by rfl

/-- Repaired Case 2 of the `4 × 4` PSD partition: `X 1 1 > 0`, `X 2 2 > 0`,
`det X_{1:2, 1:2} = 0`, nonnegativity of `det X_{0:1, 0:1}` and `det X_{2:3, 2:3}`, and
nonnegativity of the `3 × 3` consecutive and `{0, 1, 3}` principal minors. -/
def isFin4PSDCase2 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
    (consecutiveSubmatrix X 1 2 (by decide)).det = 0 ∧
    0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
    0 ≤ (principalSubmatrix X {0, 1, 3}).det

/-- Definitional unfolding of `isFin4PSDCase2`. -/
theorem isFin4PSDCase2_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase2 X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
        (consecutiveSubmatrix X 1 2 (by decide)).det = 0 ∧
        0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {0, 1, 3}).det) := by rfl

/-- Literal Case 2 statement from `sylvester.tex` line 467, omitting `0 ≤ det X_{0:1, 0:1}` and
`0 ≤ det X_{2:3, 2:3}`. -/
def isFin4PSDCase2Literal (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
    (consecutiveSubmatrix X 1 2 (by decide)).det = 0 ∧
    0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
    0 ≤ (principalSubmatrix X {0, 1, 3}).det

/-- Definitional unfolding of `isFin4PSDCase2Literal`. -/
theorem isFin4PSDCase2Literal_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase2Literal X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧ 0 < X 2 2 ∧
        (consecutiveSubmatrix X 1 2 (by decide)).det = 0 ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {0, 1, 3}).det) := by rfl

/-- Case 3 of the `4 × 4` PSD partition: `X 1 1 > 0` and row/column `2` identically zero. -/
def isFin4PSDCase3 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧
    0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det ∧
    0 ≤ (principalSubmatrix X {1, 3}).det ∧
    0 ≤ (principalSubmatrix X {0, 1, 3}).det ∧
    X 2 2 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 3 = 0

/-- Definitional unfolding of `isFin4PSDCase3`. -/
theorem isFin4PSDCase3_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase3 X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 1 1 ∧
        0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {1, 3}).det ∧
        0 ≤ (principalSubmatrix X {0, 1, 3}).det ∧
        X 2 2 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 3 = 0) := by rfl

/-- Case 4 of the `4 × 4` PSD partition: `X 2 2 > 0` and row/column `1` identically zero. -/
def isFin4PSDCase4 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 2 2 ∧
    0 ≤ (principalSubmatrix X {0, 2}).det ∧
    0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det ∧
    0 ≤ (principalSubmatrix X {0, 2, 3}).det ∧
    X 1 1 = 0 ∧ X 0 1 = 0 ∧ X 1 2 = 0 ∧ X 1 3 = 0

/-- Definitional unfolding of `isFin4PSDCase4`. -/
theorem isFin4PSDCase4_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase4 X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 < X 2 2 ∧
        0 ≤ (principalSubmatrix X {0, 2}).det ∧
        0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {0, 2, 3}).det ∧
        X 1 1 = 0 ∧ X 0 1 = 0 ∧ X 1 2 = 0 ∧ X 1 3 = 0) := by rfl

/-- Case 5 of the `4 × 4` PSD partition: interior rows/columns `1` and `2` identically zero. -/
def isFin4PSDCase5 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 ≤ (principalSubmatrix X {0, 3}).det ∧
    X 1 1 = 0 ∧ X 2 2 = 0 ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 1 3 = 0 ∧ X 2 3 = 0

/-- Definitional unfolding of `isFin4PSDCase5`. -/
theorem isFin4PSDCase5_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    isFin4PSDCase5 X =
      (0 ≤ X 0 0 ∧ 0 ≤ X 3 3 ∧ 0 ≤ (principalSubmatrix X {0, 3}).det ∧
        X 1 1 = 0 ∧ X 2 2 = 0 ∧
        X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 1 3 = 0 ∧ X 2 3 = 0) := by rfl

private theorem det_principalSubmatrix_of_strictMono {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (I : Finset (Fin m)) (f : Fin k → Fin m) (hcard : #I = k) (hmem : ∀ x, f x ∈ I)
    (hmono : StrictMono f) : (principalSubmatrix X I).det = (X.submatrix f f).det := by
  have hf := Finset.orderEmbOfFin_unique hcard hmem hmono
  rw [principalSubmatrix_def, ← Matrix.det_submatrix_equiv_self (finCongr hcard)]
  congr 1; ext i j
  have hi := congrFun hf (finCongr hcard i); have hj := congrFun hf (finCongr hcard j)
  simp only [Finset.orderEmbOfFin_apply] at hi hj
  exact congrArg₂ X hi.symm hj.symm

private theorem det_consecutiveSubmatrix_fin4_pair (X : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 4) (hab : a ≤ b) (hlen : b.val - a.val + 1 = 2) :
    (consecutiveSubmatrix X a b hab).det = X a a * X b b - X a b * X b a := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr hlen).symm (consecutiveSubmatrix X a b hab),
    Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, consecutiveSubmatrix_apply]
  have h0 : ((finCongr hlen).symm 0).val = 0 := rfl
  have h1 : ((finCongr hlen).symm 1).val = 1 := rfl
  simp only [h0, h1]
  have ha : (⟨a.val + 0, by have := Fin.le_def.mp hab; omega⟩ : Fin 4) = a :=
    Fin.ext rfl
  have hb : (⟨a.val + 1, by have := Fin.le_def.mp hab; omega⟩ : Fin 4) = b :=
    Fin.ext (by dsimp; omega)
  rw [ha, hb]

private theorem det_principalSubmatrix_fin4_pair (X : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 4) (hab : a < b) :
    (principalSubmatrix X {a, b}).det = X a a * X b b - X a b * X b a := by
  rw [det_principalSubmatrix_of_strictMono X {a, b} ![a, b] (Finset.card_pair hab.ne)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), Matrix.det_fin_two]
  simp

private theorem det_principalSubmatrix_fin4_triple (X : Matrix (Fin 4) (Fin 4) ℝ)
    (a b c : Fin 4) (hab : a < b) (hbc : b < c) :
    (principalSubmatrix X {a, b, c}).det =
      X a a * X b b * X c c - X a a * X b c * X c b - X a b * X b a * X c c +
        X a b * X b c * X c a + X a c * X b a * X c b - X a c * X b b * X c a := by
  have hcard : #({a, b, c} : Finset (Fin 4)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, (hab.trans hbc).ne]
  rw [det_principalSubmatrix_of_strictMono X {a, b, c} ![a, b, c] hcard
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hab.trans hbc]),
    Matrix.det_fin_three]
  simp

private theorem det_consecutiveSubmatrix_fin4_02 (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (consecutiveSubmatrix X 0 2 (by decide)).det = (principalSubmatrix X {0, 1, 2}).det := by
  rw [det_consecutiveSubmatrix_eq_principalMinor_Icc, ← det_principalSubmatrix]
  have hIcc : Finset.Icc (0 : Fin 4) 2 = {0, 1, 2} := by decide
  rw [hIcc]

private theorem det_consecutiveSubmatrix_fin4_13 (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (consecutiveSubmatrix X 1 3 (by decide)).det = (principalSubmatrix X {1, 2, 3}).det := by
  rw [det_consecutiveSubmatrix_eq_principalMinor_Icc, ← det_principalSubmatrix]
  have hIcc : Finset.Icc (1 : Fin 4) 3 = {1, 2, 3} := by decide
  rw [hIcc]

/-- Symmetric `4 × 4` rank-2 counterexample refuting the literal Case 2 condition on line 467 of
`sylvester.tex`. -/
def sec4Case2Counterexample : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2, 2, 1; 2, 1, 1, 2; 2, 1, 1, 2; 1, 2, 2, 1]

/-- Definitional unfolding of `sec4Case2Counterexample`. -/
theorem sec4Case2Counterexample_def :
    sec4Case2Counterexample = !![1, 2, 2, 1; 2, 1, 1, 2; 2, 1, 1, 2; 1, 2, 2, 1] := by rfl

/-- `sec4Case2Counterexample` is symmetric. -/
theorem isSymm_sec4Case2Counterexample : sec4Case2Counterexample.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `sec4Case2Counterexample` satisfies the literal Case 2 condition from line 467. -/
theorem isFin4PSDCase2Literal_sec4Case2Counterexample :
    isFin4PSDCase2Literal sec4Case2Counterexample := by
  rw [isFin4PSDCase2Literal_def,
    det_consecutiveSubmatrix_fin4_pair sec4Case2Counterexample 1 2 (by decide) rfl,
    det_consecutiveSubmatrix_fin4_02,
    det_principalSubmatrix_fin4_triple sec4Case2Counterexample 0 1 2 (by decide) (by decide),
    det_consecutiveSubmatrix_fin4_13,
    det_principalSubmatrix_fin4_triple sec4Case2Counterexample 1 2 3 (by decide) (by decide),
    det_principalSubmatrix_fin4_triple sec4Case2Counterexample 0 1 3 (by decide) (by decide)]
  norm_num [sec4Case2Counterexample]

/-- `sec4Case2Counterexample` is not positive semidefinite because its leading `2 × 2` minor is
`-3 < 0`. -/
theorem not_posSemidef_sec4Case2Counterexample : ¬ sec4Case2Counterexample.PosSemidef := by
  intro hpsd
  have hnonneg := (posSemidef_consecutiveSubmatrix hpsd 0 1 (by decide)).det_nonneg
  rw [det_consecutiveSubmatrix_fin4_pair sec4Case2Counterexample 0 1 (by decide) rfl] at hnonneg
  norm_num [sec4Case2Counterexample] at hnonneg

private theorem posSemidef_fin2_of_diag_det {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (h0 : 0 ≤ S 0 0) (h1 : 0 ≤ S 1 1) (hdet : 0 ≤ S.det) : S.PosSemidef := by
  rw [sylvester_posSemidef_iff hS]; intro I hne
  by_cases ha : (0 : Fin 2) ∈ I <;> by_cases hb : (1 : Fin 2) ∈ I
  · have hI : I = Finset.univ := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]; exact hdet
  · have hI : I = {0} := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, det_principalSubmatrix_singleton]; exact h0
  · have hI : I = {1} := by ext x; fin_cases x <;> simp [ha, hb]
    rw [hI, det_principalSubmatrix_singleton]; exact h1
  · obtain ⟨x, _⟩ := hne; fin_cases x <;> contradiction

private theorem posSemidef_fin3_of_consecutive_and_middle_pos {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (h0 : 0 ≤ Y 0 0) (h1 : 0 < Y 1 1) (h2 : 0 ≤ Y 2 2)
    (h01 : 0 ≤ Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) (h12 : 0 ≤ Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1)
    (hdet : 0 ≤ Y.det) : Y.PosSemidef := by
  refine posSemidef_of_consecutive_and_interior_posDef (by omega) hY ?_ ?_ ?_ hdet
  · refine posSemidef_fin2_of_diag_det (isSymm_upperLeftSubmatrix hY)
      (by simpa [upperLeftSubmatrix_apply] using h0)
      (by simpa [upperLeftSubmatrix_apply] using h1.le) ?_
    rw [Matrix.det_fin_two]; simpa [upperLeftSubmatrix_apply] using h01
  · refine posSemidef_fin2_of_diag_det (isSymm_lowerRightSubmatrix hY)
      (by simpa [lowerRightSubmatrix_apply] using h1.le)
      (by simpa [lowerRightSubmatrix_apply] using h2) ?_
    rw [Matrix.det_fin_two]; simpa [lowerRightSubmatrix_apply] using h12
  · rw [posDef_iff_isSymm_and_dotProduct_pos]
    refine ⟨isSymm_interiorSubmatrix hY, fun c hc ↦ ?_⟩
    have hc0 : c 0 ≠ 0 := fun h ↦ hc (funext fun i ↦ by
      have hi0 : i = 0 := Fin.ext (by omega)
      exact hi0 ▸ h)
    change 0 < ∑ x : Fin 1, c x * ∑ y : Fin 1, interiorSubmatrix Y x y * c y
    simp only [Fin.sum_univ_one, interiorSubmatrix_apply]
    have h11_eq : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := rfl
    rw [h11_eq]
    nlinarith [mul_self_pos.mpr hc0]

private theorem posSemidef_fin3_of_right_pos_and_det {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (h0 : 0 ≤ Y 0 0) (h1 : 0 < Y 1 1) (h2 : 0 ≤ Y 2 2)
    (h12 : 0 < Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) (hdet : 0 ≤ Y.det) : Y.PosSemidef := by
  refine posSemidef_fin3_of_consecutive_and_middle_pos hY h0 h1 h2 ?_ h12.le hdet
  have hs01 : Y 1 0 = Y 0 1 := hY.apply 0 1
  have hs02 : Y 2 0 = Y 0 2 := hY.apply 0 2
  have hs12 : Y 2 1 = Y 1 2 := hY.apply 1 2
  have hid : Y.det * Y 1 1 =
      (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) -
        (Y 0 2 * Y 1 1 - Y 0 1 * Y 1 2) ^ 2 := by
    rw [Matrix.det_fin_three, hs01, hs02, hs12]; ring
  have hprod : 0 ≤ (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) := by
    nlinarith [mul_nonneg hdet h1.le, sq_nonneg (Y 0 2 * Y 1 1 - Y 0 1 * Y 1 2)]
  nlinarith

private theorem posSemidef_fin3_of_left_pos_and_det {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (h0 : 0 ≤ Y 0 0) (h1 : 0 < Y 1 1) (h2 : 0 ≤ Y 2 2)
    (h01 : 0 < Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) (hdet : 0 ≤ Y.det) : Y.PosSemidef := by
  refine posSemidef_fin3_of_consecutive_and_middle_pos hY h0 h1 h2 h01.le ?_ hdet
  have hs01 : Y 1 0 = Y 0 1 := hY.apply 0 1
  have hs02 : Y 2 0 = Y 0 2 := hY.apply 0 2
  have hs12 : Y 2 1 = Y 1 2 := hY.apply 1 2
  have hid : Y.det * Y 1 1 =
      (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) -
        (Y 0 2 * Y 1 1 - Y 0 1 * Y 1 2) ^ 2 := by
    rw [Matrix.det_fin_three, hs01, hs02, hs12]; ring
  have hprod : 0 ≤ (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) := by
    nlinarith [mul_nonneg hdet h1.le, sq_nonneg (Y 0 2 * Y 1 1 - Y 0 1 * Y 1 2)]
  nlinarith

private theorem posSemidef_fin4_of_zero_row_col_three {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm) (d : Fin 4) (hd : ∀ j, X d j = 0) (f : Fin 3 → Fin 4)
    (hcov : ∀ i : Fin 4, i = d ∨ ∃ r : Fin 3, f r = i)
    (hinj : Function.Injective f) (hsub : (X.submatrix f f).PosSemidef) : X.PosSemidef := by
  rw [posSemidef_iff_isSymm_and_dotProduct_nonneg]
  refine ⟨hX, fun v ↦ ?_⟩
  have hqd := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hsub).2 (v ∘ f)
  have heq : v ⬝ᵥ X *ᵥ v = (v ∘ f) ⬝ᵥ (X.submatrix f f) *ᵥ (v ∘ f) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    simp_rw [Finset.mul_sum]
    have hrow : ∀ i : Fin 4, ∑ j : Fin 4, v i * (X i j * v j) =
        ∑ s : Fin 3, v i * (X i (f s) * v (f s)) := fun i ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
        Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      intro j _ hj_not
      rcases hcov j with rfl | ⟨s, rfl⟩
      · have hzero : X i j = 0 := by rw [hX.apply j i]; exact hd i
        rw [hzero, zero_mul, mul_zero]
      · exact False.elim (hj_not (Finset.mem_image_of_mem f (Finset.mem_univ s)))
    simp_rw [hrow]; rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    intro i _ hi_not
    rcases hcov i with rfl | ⟨r, rfl⟩
    · rw [hd (f s), zero_mul, mul_zero]
    · exact False.elim (hi_not (Finset.mem_image_of_mem f (Finset.mem_univ r)))
  rw [heq]; exact hqd

private theorem posSemidef_fin4_of_zero_row_col_two {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm) (hd₁ : ∀ j, X 1 j = 0) (hd₂ : ∀ j, X 2 j = 0)
    (hsub : (X.submatrix ![0, 3] ![0, 3]).PosSemidef) : X.PosSemidef := by
  rw [posSemidef_iff_isSymm_and_dotProduct_nonneg]
  refine ⟨hX, fun v ↦ ?_⟩
  have hqd := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hsub).2 (v ∘ ![0, 3])
  have heq : v ⬝ᵥ X *ᵥ v = (v ∘ ![0, 3]) ⬝ᵥ (X.submatrix ![0, 3] ![0, 3]) *ᵥ (v ∘ ![0, 3]) := by
    have hc1 : ∀ i : Fin 4, X i 1 = 0 := fun i ↦ by rw [hX.apply 1 i]; exact hd₁ i
    have hc2 : ∀ i : Fin 4, X i 2 = 0 := fun i ↦ by rw [hX.apply 2 i]; exact hd₂ i
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd₁, hd₂, hc1, hc2]
    ring
  rw [heq]; exact hqd

private theorem posSemidef_fin4_of_case1 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm)
    (hc : isFin4PSDCase1 X) : X.PosSemidef := by
  obtain ⟨h00, h33, h11, h22, h12, h02, h13, hdet⟩ := hc
  rw [det_consecutiveSubmatrix_fin4_pair X 1 2 (by decide) rfl] at h12
  rw [det_consecutiveSubmatrix_fin4_02] at h02
  rw [det_consecutiveSubmatrix_fin4_13] at h13
  have h02' : 0 ≤ (upperLeftSubmatrix X).det := by
    rw [det_principalSubmatrix_of_strictMono X {0, 1, 2} ![0, 1, 2] (by decide)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)] at h02
    have heq : X.submatrix ![0, 1, 2] ![0, 1, 2] = upperLeftSubmatrix X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperLeftSubmatrix_apply]
    exact heq ▸ h02
  have h13' : 0 ≤ (lowerRightSubmatrix X).det := by
    rw [det_principalSubmatrix_of_strictMono X {1, 2, 3} ![1, 2, 3] (by decide)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)] at h13
    have heq : X.submatrix ![1, 2, 3] ![1, 2, 3] = lowerRightSubmatrix X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lowerRightSubmatrix_apply]
    exact heq ▸ h13
  refine posSemidef_of_consecutive_and_interior_posDef (by omega) hX ?_ ?_ ?_ hdet
  · refine posSemidef_fin3_of_right_pos_and_det (isSymm_upperLeftSubmatrix hX) ?_ ?_ ?_ ?_ h02'
    · rw [upperLeftSubmatrix_apply]; exact h00
    · rw [upperLeftSubmatrix_apply]; exact h11
    · rw [upperLeftSubmatrix_apply]; exact h22.le
    · simp only [upperLeftSubmatrix_apply]; exact h12
  · refine posSemidef_fin3_of_left_pos_and_det (isSymm_lowerRightSubmatrix hX) ?_ ?_ ?_ ?_ h13'
    · rw [lowerRightSubmatrix_apply]; exact h11.le
    · rw [lowerRightSubmatrix_apply]; exact h22
    · rw [lowerRightSubmatrix_apply]; exact h33
    · simp only [lowerRightSubmatrix_apply]; exact h12
  · rw [posDef_iff_isSymm_and_dotProduct_pos]
    refine ⟨isSymm_interiorSubmatrix hX, fun c hc ↦ ?_⟩
    have hpsdA : (interiorSubmatrix X).PosSemidef := by
      refine posSemidef_fin2_of_diag_det (isSymm_interiorSubmatrix hX)
        (by simpa [interiorSubmatrix_apply] using h11.le)
        (by simpa [interiorSubmatrix_apply] using h22.le) ?_
      rw [Matrix.det_fin_two]; simpa [interiorSubmatrix_apply] using h12.le
    have huA : IsUnit (interiorSubmatrix X) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      exact IsUnit.mk0 _ (by simpa [interiorSubmatrix_apply] using h12.ne')
    exact (posDef_iff_isSymm_and_dotProduct_pos.mp (hpsdA.posDef_iff_isUnit.mpr huA)).2 c hc

private theorem posSemidef_fin4_of_case2 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm)
    (hc : isFin4PSDCase2 X) : X.PosSemidef := by
  obtain ⟨h00, h33, h11, h22, h12, h01, h23, h02, h13, h013⟩ := hc
  rw [posSemidef_iff_exists_innerSaturated_det_nonneg hX]
  intro a b hab
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
  rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; revert hab; decide)
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one,
      consecutiveSubmatrix_apply]
    exact h00
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
    exact h01
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [isInnerSaturatedIndexSet_fin3_iff (consecutiveSubmatrix X 0 2 hab)]
      have hne : consecutiveSubmatrix X 0 2 hab 1 1 ≠ 0 := by
        rw [consecutiveSubmatrix_apply]; exact h11.ne'
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
    · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
      exact h02
  · have hcs : consecutiveSubmatrix X 0 3 hab = X := by
      ext i j; simp [consecutiveSubmatrix_apply]
    rw [hcs]
    refine ⟨{0, 1, 3}, ?_, h013⟩
    rw [isInnerSaturatedIndexSet_def]
    have hborder : borderIndices (3 - 0 + 1) ∪ {1} = {0, 1, 3} := by
      ext i; simp only [Finset.mem_union, mem_borderIndices, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases i <;> decide
    refine ⟨{1}, ?_, hborder.symm⟩
    rw [isInnerColBasis_of_three_le (by omega)]
    have hinner : innerIndices ((3 : Fin 4).val - (0 : Fin 4).val + 1) = {1, 2} := by
      ext i; rw [mem_innerIndices]; fin_cases i <;> decide
    refine ⟨by rw [hinner]; decide, ?_, fun k hk ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hg1 := congrFun hg ⟨1, by rw [hinner]; decide⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.univ_unique, Finset.sum_singleton] at hg1
      intro x; rw [Subsingleton.elim x ⟨1, by decide⟩]
      exact (mul_eq_zero.mp hg1).resolve_right h11.ne'
    · rw [Submodule.mem_span_range_iff_exists_fun ℝ]
      rw [hinner] at hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · refine ⟨fun _ ↦ 1, ?_⟩; ext ⟨i, hi⟩; simp [Finset.univ_unique]
      · rw [Finset.mem_singleton.mp hk2]
        refine ⟨fun _ ↦ X 1 2 / X 1 1, ?_⟩
        ext ⟨i, hi⟩
        rw [hinner] at hi
        have hdef :
            (default : ↥({1} : Finset (Fin ((3 : Fin 4).val - (0 : Fin 4).val + 1)))).val = 1 :=
          rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_unique,
          Finset.sum_singleton, hdef]
        rcases Finset.mem_insert.mp hi with rfl | hi2
        · field_simp [h11.ne']
        · rw [Finset.mem_singleton.mp hi2]
          rw [det_consecutiveSubmatrix_fin4_pair X 1 2 (by decide) rfl, hX.apply 1 2] at h12
          have hcross : X 1 1 * X 2 2 = X 1 2 * X 1 2 := sub_eq_zero.mp h12
          field_simp [h11.ne']; rw [hX.apply 1 2]; linarith
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one,
      consecutiveSubmatrix_apply]
    exact h11.le
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
    exact h12.ge
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [isInnerSaturatedIndexSet_fin3_iff (consecutiveSubmatrix X 1 3 hab)]
      have hne : consecutiveSubmatrix X 1 3 hab 1 1 ≠ 0 := by
        rw [consecutiveSubmatrix_apply]; exact h22.ne'
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
    · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
      exact h13
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one,
      consecutiveSubmatrix_apply]
    exact h22.le
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
    exact h23
  · refine ⟨Finset.univ, by simp, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one,
      consecutiveSubmatrix_apply]
    exact h33

private theorem posSemidef_fin4_of_case3 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm)
    (hc : isFin4PSDCase3 X) : X.PosSemidef := by
  obtain ⟨h00, h33, h11, h01, h13, h013, h22, h02, h12, h23⟩ := hc
  rw [det_consecutiveSubmatrix_fin4_pair X 0 1 (by decide) rfl] at h01
  rw [det_principalSubmatrix_fin4_pair X 1 3 (by decide)] at h13
  rw [det_principalSubmatrix_of_strictMono X {0, 1, 3} ![0, 1, 3] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)] at h013
  have hd2 : ∀ j, X 2 j = 0 := fun j ↦ by
    fin_cases j
    · change X 2 0 = 0; rw [hX.apply 0 2]; exact h02
    · change X 2 1 = 0; rw [hX.apply 1 2]; exact h12
    · exact h22
    · exact h23
  refine posSemidef_fin4_of_zero_row_col_three hX 2 hd2 ![0, 1, 3]
    (fun i ↦ by fin_cases i <;>
      [exact Or.inr ⟨0, rfl⟩; exact Or.inr ⟨1, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨2, rfl⟩])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all) ?_
  exact posSemidef_fin3_of_consecutive_and_middle_pos (hX.submatrix _) h00 h11 h33 h01 h13 h013

private theorem posSemidef_fin4_of_case4 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm)
    (hc : isFin4PSDCase4 X) : X.PosSemidef := by
  obtain ⟨h00, h33, h22, h02, h23, h023, h11, h01, h12, h13⟩ := hc
  rw [det_principalSubmatrix_fin4_pair X 0 2 (by decide)] at h02
  rw [det_consecutiveSubmatrix_fin4_pair X 2 3 (by decide) rfl] at h23
  rw [det_principalSubmatrix_of_strictMono X {0, 2, 3} ![0, 2, 3] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)] at h023
  have hd1 : ∀ j, X 1 j = 0 := fun j ↦ by
    fin_cases j
    · change X 1 0 = 0; rw [hX.apply 0 1]; exact h01
    · exact h11
    · exact h12
    · exact h13
  refine posSemidef_fin4_of_zero_row_col_three hX 1 hd1 ![0, 2, 3]
    (fun i ↦ by fin_cases i <;>
      [exact Or.inr ⟨0, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨1, rfl⟩; exact Or.inr ⟨2, rfl⟩])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all) ?_
  exact posSemidef_fin3_of_consecutive_and_middle_pos (hX.submatrix _) h00 h22 h33 h02 h23 h023

private theorem posSemidef_fin4_of_case5 {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm)
    (hc : isFin4PSDCase5 X) : X.PosSemidef := by
  obtain ⟨h00, h33, h03, h11, h22, h01, h02, h12, h13, h23⟩ := hc
  rw [det_principalSubmatrix_of_strictMono X {0, 3} ![0, 3] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)] at h03
  have hd1 : ∀ j, X 1 j = 0 := fun j ↦ by
    fin_cases j
    · change X 1 0 = 0; rw [hX.apply 0 1]; exact h01
    · exact h11
    · exact h12
    · exact h13
  have hd2 : ∀ j, X 2 j = 0 := fun j ↦ by
    fin_cases j
    · change X 2 0 = 0; rw [hX.apply 0 2]; exact h02
    · change X 2 1 = 0; rw [hX.apply 1 2]; exact h12
    · exact h22
    · exact h23
  exact posSemidef_fin4_of_zero_row_col_two hX hd1 hd2
    (posSemidef_fin2_of_diag_det (hX.submatrix _) h00 h33 h03)

private theorem entry_eq_zero_of_posSemidef_diag_zero {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : X.PosSemidef) {i : Fin m} (hi : X i i = 0) (j : Fin m) : X i j = 0 := by
  have hX := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  by_cases hij : i = j
  · subst hij; exact hi
  · have hminor : 0 ≤ (principalSubmatrix X {i, j}).det :=
      (posSemidef_principalSubmatrix hpsd {i, j}).det_nonneg
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [det_principalSubmatrix_of_strictMono X {i, j} ![i, j] (Finset.card_pair hlt.ne)
        (fun x ↦ by fin_cases x <;> simp)
        (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all), Matrix.det_fin_two]
        at hminor
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hi,
        zero_mul, zero_sub, hX.apply i j] at hminor
      nlinarith [sq_nonneg (X i j)]
    · rw [det_principalSubmatrix_of_strictMono X {i, j} ![j, i] (Finset.card_pair hgt.ne')
        (fun x ↦ by fin_cases x <;> simp)
        (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all), Matrix.det_fin_two]
        at hminor
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hi,
        mul_zero, zero_sub, hX.apply i j] at hminor
      nlinarith [sq_nonneg (X i j)]

/-- **Five-case `4 × 4` PSD characterization**: a symmetric `4 × 4` real matrix `X` is positive
semidefinite if and only if it belongs to one of the five cases `isFin4PSDCase1` through
`isFin4PSDCase5`. -/
theorem posSemidef_fin4_iff_fiveCases {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm) :
    X.PosSemidef ↔
      isFin4PSDCase1 X ∨ isFin4PSDCase2 X ∨ isFin4PSDCase3 X ∨
        isFin4PSDCase4 X ∨ isFin4PSDCase5 X := by
  refine ⟨fun hpsd ↦ ?_, fun hcases ↦ ?_⟩
  · have h00 : 0 ≤ X 0 0 := hpsd.diag_nonneg
    have h11 : 0 ≤ X 1 1 := hpsd.diag_nonneg
    have h22 : 0 ≤ X 2 2 := hpsd.diag_nonneg
    have h33 : 0 ≤ X 3 3 := hpsd.diag_nonneg
    have h01 : 0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det :=
      (posSemidef_consecutiveSubmatrix hpsd 0 1 (by decide)).det_nonneg
    have h12 : 0 ≤ (consecutiveSubmatrix X 1 2 (by decide)).det :=
      (posSemidef_consecutiveSubmatrix hpsd 1 2 (by decide)).det_nonneg
    have h23 : 0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det :=
      (posSemidef_consecutiveSubmatrix hpsd 2 3 (by decide)).det_nonneg
    have h02 : 0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det :=
      (posSemidef_consecutiveSubmatrix hpsd 0 2 (by decide)).det_nonneg
    have h13 : 0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det :=
      (posSemidef_consecutiveSubmatrix hpsd 1 3 (by decide)).det_nonneg
    have hp02 : 0 ≤ (principalSubmatrix X {0, 2}).det :=
      (posSemidef_principalSubmatrix hpsd {0, 2}).det_nonneg
    have hp13 : 0 ≤ (principalSubmatrix X {1, 3}).det :=
      (posSemidef_principalSubmatrix hpsd {1, 3}).det_nonneg
    have hp03 : 0 ≤ (principalSubmatrix X {0, 3}).det :=
      (posSemidef_principalSubmatrix hpsd {0, 3}).det_nonneg
    have hp013 : 0 ≤ (principalSubmatrix X {0, 1, 3}).det :=
      (posSemidef_principalSubmatrix hpsd {0, 1, 3}).det_nonneg
    have hp023 : 0 ≤ (principalSubmatrix X {0, 2, 3}).det :=
      (posSemidef_principalSubmatrix hpsd {0, 2, 3}).det_nonneg
    have hdet : 0 ≤ X.det := hpsd.det_nonneg
    rcases eq_or_lt_of_le h11 with h11_zero | h11_pos
    · have h11_eq : X 1 1 = 0 := h11_zero.symm
      have h10 : X 0 1 = 0 := by
        rw [hX.apply 1 0]; exact entry_eq_zero_of_posSemidef_diag_zero hpsd h11_eq 0
      have h12_e : X 1 2 = 0 := entry_eq_zero_of_posSemidef_diag_zero hpsd h11_eq 2
      have h13_e : X 1 3 = 0 := entry_eq_zero_of_posSemidef_diag_zero hpsd h11_eq 3
      rcases eq_or_lt_of_le h22 with h22_zero | h22_pos
      · have h22_eq : X 2 2 = 0 := h22_zero.symm
        have h02_e : X 0 2 = 0 := by
          rw [hX.apply 2 0]; exact entry_eq_zero_of_posSemidef_diag_zero hpsd h22_eq 0
        have h23_e : X 2 3 = 0 := entry_eq_zero_of_posSemidef_diag_zero hpsd h22_eq 3
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h00, h33, hp03, h11_eq, h22_eq, h10, h02_e, h12_e, h13_e, h23_e⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h00, h33, h22_pos, hp02, h23, hp023, h11_eq, h10, h12_e, h13_e⟩)))
    · rcases eq_or_lt_of_le h22 with h22_zero | h22_pos
      · have h22_eq : X 2 2 = 0 := h22_zero.symm
        have h02_e : X 0 2 = 0 := by
          rw [hX.apply 2 0]; exact entry_eq_zero_of_posSemidef_diag_zero hpsd h22_eq 0
        have h12_e : X 1 2 = 0 := by
          rw [hX.apply 2 1]; exact entry_eq_zero_of_posSemidef_diag_zero hpsd h22_eq 1
        have h23_e : X 2 3 = 0 := entry_eq_zero_of_posSemidef_diag_zero hpsd h22_eq 3
        exact Or.inr (Or.inr (Or.inl
          ⟨h00, h33, h11_pos, h01, hp13, hp013, h22_eq, h02_e, h12_e, h23_e⟩))
      · rcases eq_or_lt_of_le h12 with h12_zero | h12_pos
        · exact Or.inr (Or.inl
            ⟨h00, h33, h11_pos, h22_pos, h12_zero.symm, h01, h23, h02, h13, hp013⟩)
        · exact Or.inl ⟨h00, h33, h11_pos, h22_pos, h12_pos, h02, h13, hdet⟩
  · rcases hcases with hc1 | hc2 | hc3 | hc4 | hc5
    · exact posSemidef_fin4_of_case1 hX hc1
    · exact posSemidef_fin4_of_case2 hX hc2
    · exact posSemidef_fin4_of_case3 hX hc3
    · exact posSemidef_fin4_of_case4 hX hc4
    · exact posSemidef_fin4_of_case5 hX hc5

/-- Feasible set of a `4 × 4` nonlinear semidefinite program `P` restricted to a PSD case predicate.
-/
def NonlinearSDP.caseFeasibleSet {p q : ℕ} (P : NonlinearSDP 4 p q)
    (casePred : Matrix (Fin 4) (Fin 4) ℝ → Prop) : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {X | X.IsSymm ∧ casePred X ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)}

/-- Definitional unfolding of `NonlinearSDP.caseFeasibleSet`. -/
theorem NonlinearSDP.caseFeasibleSet_def {p q : ℕ} (P : NonlinearSDP 4 p q)
    (casePred : Matrix (Fin 4) (Fin 4) ℝ → Prop) :
    P.caseFeasibleSet casePred =
      {X | X.IsSymm ∧ casePred X ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0)} := by
  rfl

/-- Membership characterization for `NonlinearSDP.caseFeasibleSet`. -/
@[simp, grind =]
theorem NonlinearSDP.mem_caseFeasibleSet {p q : ℕ} (P : NonlinearSDP 4 p q)
    (casePred : Matrix (Fin 4) (Fin 4) ℝ → Prop) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    X ∈ P.caseFeasibleSet casePred ↔
      X.IsSymm ∧ casePred X ∧ (∀ i, 0 ≤ P.ineqConstr X i) ∧ (∀ j, P.eqConstr X j = 0) := by rfl

/-- Decomposition of the `4 × 4` nonlinear SDP feasible set into the union of the five case
feasible sets, and equality of the infimum objective value with the minimum of the five case
infima whenever all five case feasible sets are nonempty and the objective is bounded below. -/
theorem nlSdp_fin4_sInf_eq_min_fiveCases {p q : ℕ} (P : NonlinearSDP 4 p q)
    (hbdd : BddBelow (P.objective '' P.feasibleSet))
    (hne1 : (P.caseFeasibleSet isFin4PSDCase1).Nonempty)
    (hne2 : (P.caseFeasibleSet isFin4PSDCase2).Nonempty)
    (hne3 : (P.caseFeasibleSet isFin4PSDCase3).Nonempty)
    (hne4 : (P.caseFeasibleSet isFin4PSDCase4).Nonempty)
    (hne5 : (P.caseFeasibleSet isFin4PSDCase5).Nonempty) :
    P.feasibleSet =
      P.caseFeasibleSet isFin4PSDCase1 ∪
        (P.caseFeasibleSet isFin4PSDCase2 ∪
          (P.caseFeasibleSet isFin4PSDCase3 ∪
            (P.caseFeasibleSet isFin4PSDCase4 ∪ P.caseFeasibleSet isFin4PSDCase5))) ∧
    sInf (P.objective '' P.feasibleSet) =
      min (sInf (P.objective '' P.caseFeasibleSet isFin4PSDCase1))
        (min (sInf (P.objective '' P.caseFeasibleSet isFin4PSDCase2))
          (min (sInf (P.objective '' P.caseFeasibleSet isFin4PSDCase3))
            (min (sInf (P.objective '' P.caseFeasibleSet isFin4PSDCase4))
              (sInf (P.objective '' P.caseFeasibleSet isFin4PSDCase5))))) := by
  have hunion : P.feasibleSet =
      P.caseFeasibleSet isFin4PSDCase1 ∪
        (P.caseFeasibleSet isFin4PSDCase2 ∪
          (P.caseFeasibleSet isFin4PSDCase3 ∪
            (P.caseFeasibleSet isFin4PSDCase4 ∪ P.caseFeasibleSet isFin4PSDCase5))) := by
    ext X
    simp only [NonlinearSDP.mem_feasibleSet, NonlinearSDP.feasible_def, Set.mem_union,
      NonlinearSDP.mem_caseFeasibleSet]
    refine ⟨fun ⟨hX, hpsd, hg, hh⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (posSemidef_fin4_iff_fiveCases hX).mp hpsd with c1 | c2 | c3 | c4 | c5
      · exact Or.inl ⟨hX, c1, hg, hh⟩
      · exact Or.inr (Or.inl ⟨hX, c2, hg, hh⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hX, c3, hg, hh⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX, c4, hg, hh⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX, c5, hg, hh⟩)))
    · rcases h with ⟨hX, c1, hg, hh⟩ | ⟨hX, c2, hg, hh⟩ | ⟨hX, c3, hg, hh⟩ |
        ⟨hX, c4, hg, hh⟩ | ⟨hX, c5, hg, hh⟩
      · exact ⟨hX, (posSemidef_fin4_iff_fiveCases hX).mpr (Or.inl c1), hg, hh⟩
      · exact ⟨hX, (posSemidef_fin4_iff_fiveCases hX).mpr (Or.inr (Or.inl c2)), hg, hh⟩
      · exact ⟨hX, (posSemidef_fin4_iff_fiveCases hX).mpr (Or.inr (Or.inr (Or.inl c3))), hg, hh⟩
      · exact ⟨hX, (posSemidef_fin4_iff_fiveCases hX).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl c4)))), hg, hh⟩
      · exact ⟨hX, (posSemidef_fin4_iff_fiveCases hX).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr c5)))), hg, hh⟩
  refine ⟨hunion, ?_⟩
  have hbdd_sub : ∀ c, P.caseFeasibleSet c ⊆ P.feasibleSet →
      BddBelow (P.objective '' P.caseFeasibleSet c) := fun c hsub ↦
    hbdd.mono (Set.image_mono hsub)
  have hsub1 : P.caseFeasibleSet isFin4PSDCase1 ⊆ P.feasibleSet := by
    rw [hunion]; exact Set.subset_union_left
  have hsub2345 :
      P.caseFeasibleSet isFin4PSDCase2 ∪
        (P.caseFeasibleSet isFin4PSDCase3 ∪
          (P.caseFeasibleSet isFin4PSDCase4 ∪ P.caseFeasibleSet isFin4PSDCase5)) ⊆
        P.feasibleSet := by
    rw [hunion]; exact Set.subset_union_right
  have hsub2 : P.caseFeasibleSet isFin4PSDCase2 ⊆ P.feasibleSet :=
    Set.subset_union_left.trans hsub2345
  have hsub345 :
      P.caseFeasibleSet isFin4PSDCase3 ∪
        (P.caseFeasibleSet isFin4PSDCase4 ∪ P.caseFeasibleSet isFin4PSDCase5) ⊆
        P.feasibleSet :=
    Set.subset_union_right.trans hsub2345
  have hsub3 : P.caseFeasibleSet isFin4PSDCase3 ⊆ P.feasibleSet :=
    Set.subset_union_left.trans hsub345
  have hsub45 :
      P.caseFeasibleSet isFin4PSDCase4 ∪ P.caseFeasibleSet isFin4PSDCase5 ⊆ P.feasibleSet :=
    Set.subset_union_right.trans hsub345
  have hsub4 : P.caseFeasibleSet isFin4PSDCase4 ⊆ P.feasibleSet :=
    Set.subset_union_left.trans hsub45
  have hsub5 : P.caseFeasibleSet isFin4PSDCase5 ⊆ P.feasibleSet :=
    Set.subset_union_right.trans hsub45
  rw [hunion]
  rw [Set.image_union, csInf_union (hbdd_sub _ hsub1) (Set.Nonempty.image _ hne1)
    (hbdd.mono (Set.image_mono hsub2345)) (Set.Nonempty.image _ (hne2.mono Set.subset_union_left))]
  rw [Set.image_union, csInf_union (hbdd_sub _ hsub2) (Set.Nonempty.image _ hne2)
    (hbdd.mono (Set.image_mono hsub345)) (Set.Nonempty.image _ (hne3.mono Set.subset_union_left))]
  rw [Set.image_union, csInf_union (hbdd_sub _ hsub3) (Set.Nonempty.image _ hne3)
    (hbdd.mono (Set.image_mono hsub45)) (Set.Nonempty.image _ (hne4.mono Set.subset_union_left))]
  rw [Set.image_union, csInf_union (hbdd_sub _ hsub4) (Set.Nonempty.image _ hne4)
    (hbdd_sub _ hsub5) (Set.Nonempty.image _ hne5)]

/-! ### 3. Example 4: diagonal lifting and two-subproblem decomposition -/

/-- Objective function `X_{0,0}^2 + X_{1,1}^2 + X_{2,2}^2 + X_{3,3}^2 - X_{0,1} X_{1,2} X_{2,3} -
X_{0,2} X_{1,3} + X_{0,3}` of Example 4. -/
def example4Obj (X : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (X 0 0) ^ 2 + (X 1 1) ^ 2 + (X 2 2) ^ 2 + (X 3 3) ^ 2 -
    X 0 1 * X 1 2 * X 2 3 - X 0 2 * X 1 3 + X 0 3

/-- Definitional unfolding of `example4Obj`. -/
theorem example4Obj_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    example4Obj X =
      (X 0 0) ^ 2 + (X 1 1) ^ 2 + (X 2 2) ^ 2 + (X 3 3) ^ 2 -
        X 0 1 * X 1 2 * X 2 3 - X 0 2 * X 1 3 + X 0 3 := by rfl

/-- On unit-diagonal matrices, `example4Obj` simplifies to
`4 - X 0 1 * X 1 2 * X 2 3 - X 0 2 * X 1 3 + X 0 3`. -/
theorem example4Obj_of_diag_one {X : Matrix (Fin 4) (Fin 4) ℝ} (hdiag : ∀ i, X i i = 1) :
    example4Obj X = 4 - X 0 1 * X 1 2 * X 2 3 - X 0 2 * X 1 3 + X 0 3 := by
  rw [example4Obj_def, hdiag 0, hdiag 1, hdiag 2, hdiag 3]; ring

/-- Diagonal lifting `X + diag(1 - X_{i,i})` replacing every diagonal entry of `X` by `1` while
preserving all off-diagonal entries. -/
def example4LiftDiag (X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  X + Matrix.diagonal fun i ↦ 1 - X i i

/-- Definitional unfolding of `example4LiftDiag`. -/
theorem example4LiftDiag_def (X : Matrix (Fin 4) (Fin 4) ℝ) :
    example4LiftDiag X = X + Matrix.diagonal fun i ↦ 1 - X i i := by rfl

/-- Entrywise evaluation of `example4LiftDiag`. -/
@[simp, grind =]
theorem example4LiftDiag_apply (X : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    example4LiftDiag X i j = if i = j then 1 else X i j := by
  rw [example4LiftDiag_def, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; ring
  · simp

/-- `example4LiftDiag` preserves symmetry. -/
theorem isSymm_example4LiftDiag {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm) :
    (example4LiftDiag X).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, example4LiftDiag_apply, eq_comm]
  split_ifs
  · rfl
  · exact hX.apply j i

/-- When `X` is PSD and `X i i ≤ 1` for all `i`, `example4LiftDiag X` is PSD. -/
theorem posSemidef_example4LiftDiag {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ i, X i i ≤ 1) : (example4LiftDiag X).PosSemidef := by
  rw [example4LiftDiag_def]
  exact hX.add (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hdiag i))

/-- When `0 ≤ X i i ≤ 1` for all `i`, `example4LiftDiag` does not decrease `example4Obj`. -/
theorem example4Obj_le_example4LiftDiag {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i, 0 ≤ X i i ∧ X i i ≤ 1) :
    example4Obj X ≤ example4Obj (example4LiftDiag X) := by
  have hsq : ∀ i : Fin 4, (X i i) ^ 2 ≤ 1 := fun i ↦ by
    nlinarith [(hdiag i).1, (hdiag i).2]
  simp only [example4Obj_def, example4LiftDiag_apply, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 3 by decide]
  linarith [hsq 0, hsq 1, hsq 2, hsq 3]

/-- Original feasible set of Example 4: symmetric PSD `4 × 4` matrices with `0 ≤ X i i ≤ 1`. -/
def example4OrigSet : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {X | X.IsSymm ∧ X.PosSemidef ∧ ∀ i, 0 ≤ X i i ∧ X i i ≤ 1}

/-- Definitional unfolding of `example4OrigSet`. -/
theorem example4OrigSet_def :
    example4OrigSet = {X | X.IsSymm ∧ X.PosSemidef ∧ ∀ i, 0 ≤ X i i ∧ X i i ≤ 1} := by rfl

/-- Membership characterization for `example4OrigSet`. -/
@[simp, grind =]
theorem mem_example4OrigSet (X : Matrix (Fin 4) (Fin 4) ℝ) :
    X ∈ example4OrigSet ↔ X.IsSymm ∧ X.PosSemidef ∧ ∀ i, 0 ≤ X i i ∧ X i i ≤ 1 := by rfl

/-- Reduced feasible set of Example 4 with unit diagonal `∀ i, X i i = 1`. -/
def example4DiagOneSet : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {X | X.IsSymm ∧ X.PosSemidef ∧ ∀ i, X i i = 1}

/-- Definitional unfolding of `example4DiagOneSet`. -/
theorem example4DiagOneSet_def :
    example4DiagOneSet = {X | X.IsSymm ∧ X.PosSemidef ∧ ∀ i, X i i = 1} := by rfl

/-- Membership characterization for `example4DiagOneSet`. -/
@[simp, grind =]
theorem mem_example4DiagOneSet (X : Matrix (Fin 4) (Fin 4) ℝ) :
    X ∈ example4DiagOneSet ↔ X.IsSymm ∧ X.PosSemidef ∧ ∀ i, X i i = 1 := by rfl

private theorem bddAbove_example4Obj_origSet : BddAbove (example4Obj '' example4OrigSet) := by
  refine ⟨7, ?_⟩
  rintro _ ⟨X, ⟨hX, hpsd, hdiag⟩, rfl⟩
  have habs : ∀ i j : Fin 4, |X i j| ≤ 1 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [abs_of_nonneg (hdiag i).1]; exact (hdiag i).2
    · have hminor : 0 ≤ (principalSubmatrix X {i, j}).det :=
        (posSemidef_principalSubmatrix hpsd {i, j}).det_nonneg
      have hprod : X i i * X j j ≤ 1 * 1 :=
        mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 zero_le_one
      have hsq : (X i j) ^ 2 ≤ 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [det_principalSubmatrix_fin4_pair X i j hlt] at hminor
          have hsym : X j i = X i j := hX.apply i j
          rw [hsym] at hminor
          nlinarith
        · rw [Finset.pair_comm, det_principalSubmatrix_fin4_pair X j i hgt] at hminor
          have hsym : X j i = X i j := hX.apply i j
          rw [hsym, mul_comm (X j j) (X i i)] at hminor
          nlinarith
      have hsq1 : X i j ^ 2 ≤ 1 ^ 2 := by simpa only [one_pow] using hsq
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq1 zero_le_one)
  have h0123 : |X 0 1 * X 1 2 * X 2 3| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h1 : |X 0 1| * |X 1 2| ≤ 1 * 1 :=
      mul_le_mul (habs 0 1) (habs 1 2) (abs_nonneg _) zero_le_one
    have h2 : |X 0 1| * |X 1 2| * |X 2 3| ≤ 1 * 1 :=
      mul_le_mul (h1.trans_eq (one_mul 1)) (habs 2 3) (abs_nonneg _) zero_le_one
    linarith
  have h0213 : |X 0 2 * X 1 3| ≤ 1 := by
    rw [abs_mul]
    have h1 : |X 0 2| * |X 1 3| ≤ 1 * 1 :=
      mul_le_mul (habs 0 2) (habs 1 3) (abs_nonneg _) zero_le_one
    linarith
  have hsq : ∀ i : Fin 4, (X i i) ^ 2 ≤ 1 := fun i ↦ by nlinarith [(hdiag i).1, (hdiag i).2]
  rw [example4Obj_def]
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, (abs_le.mp h0123).1, (abs_le.mp h0213).1,
    (abs_le.mp (habs 0 3)).2]

private theorem one_mem_example4DiagOneSet :
    (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ example4DiagOneSet := by
  rw [mem_example4DiagOneSet]
  refine ⟨Matrix.isSymm_one, Matrix.PosSemidef.one, fun i ↦ by simp⟩

/-- Reduction of the Example 4 supremum over `0 ≤ X i i ≤ 1` to the unit-diagonal problem
`∀ i, X i i = 1`. -/
theorem example4_sSup_orig_eq_diagOne :
    sSup (example4Obj '' example4OrigSet) = sSup (example4Obj '' example4DiagOneSet) := by
  have hsub : example4DiagOneSet ⊆ example4OrigSet := fun X hX ↦ by
    rw [mem_example4DiagOneSet] at hX
    rw [mem_example4OrigSet]
    exact ⟨hX.1, hX.2.1, fun i ↦ by rw [hX.2.2 i]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hbdd_diag : BddAbove (example4Obj '' example4DiagOneSet) :=
    bddAbove_example4Obj_origSet.mono (Set.image_mono hsub)
  have hne_diag : (example4DiagOneSet).Nonempty := ⟨1, one_mem_example4DiagOneSet⟩
  refine le_antisymm ?_ (csSup_le_csSup bddAbove_example4Obj_origSet
    (Set.Nonempty.image _ hne_diag) (Set.image_mono hsub))
  refine csSup_le (Set.Nonempty.image _ (hne_diag.mono hsub)) ?_
  rintro _ ⟨X, hX, rfl⟩
  rw [mem_example4OrigSet] at hX
  have hlift_mem : example4LiftDiag X ∈ example4DiagOneSet := by
    rw [mem_example4DiagOneSet]
    exact ⟨isSymm_example4LiftDiag hX.1,
      posSemidef_example4LiftDiag hX.2.1 (fun i ↦ (hX.2.2 i).2),
      fun i ↦ by simp⟩
  exact (example4Obj_le_example4LiftDiag hX.2.2).trans
    (le_csSup hbdd_diag ⟨example4LiftDiag X, hlift_mem, rfl⟩)

/-- **Unit-diagonal elementwise PSD characterization (Example 4)**: for a symmetric `4 × 4`
matrix `X` with `∀ i, X i i = 1`, `X` is PSD if and only if `X 0 1, X 1 2, X 2 3 ∈ [-1, 1]`,
`det X_{0:2, 0:2} ≥ 0`, `det X_{1:3, 1:3} ≥ 0`, `det X ≥ 0` when `|X 1 2| ≠ 1`, and
`det X_{{0,1,3}, {0,1,3}} ≥ 0` when `|X 1 2| = 1`. -/
theorem example4_diagOne_posSemidef_iff {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm) (hdiag : ∀ i, X i i = 1) :
    X.PosSemidef ↔
      (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
      (-1 ≤ X 1 2 ∧ X 1 2 ≤ 1) ∧
      (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
      0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
      0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
      (|X 1 2| ≠ 1 → 0 ≤ X.det) ∧
      (|X 1 2| = 1 → 0 ≤ (principalSubmatrix X {0, 1, 3}).det) := by
  have hpair_iff : ∀ (a b : Fin 4) (hab : a ≤ b), b.val - a.val + 1 = 2 →
      (0 ≤ (consecutiveSubmatrix X a b hab).det ↔ -1 ≤ X a b ∧ X a b ≤ 1) :=
    fun a b hab hlen ↦ by
      have hsym : X b a = X a b := hX.apply a b
      rw [det_consecutiveSubmatrix_fin4_pair X a b hab hlen, hdiag a, hdiag b, hsym]
      constructor
      · intro h; constructor <;> nlinarith
      · rintro ⟨hl, hu⟩; nlinarith
  have h12_pos_iff : (-1 ≤ X 1 2 ∧ X 1 2 ≤ 1) →
      (0 < (consecutiveSubmatrix X 1 2 (by decide)).det ↔ |X 1 2| ≠ 1) := fun hb ↦ by
    have hsym : X 2 1 = X 1 2 := hX.apply 1 2
    rw [det_consecutiveSubmatrix_fin4_pair X 1 2 (by decide) rfl, hdiag 1, hdiag 2, hsym]
    constructor
    · intro h heq
      rcases abs_eq zero_le_one |>.mp heq with h1 | hm1 <;> nlinarith
    · intro hne
      have h1 : X 1 2 ≠ 1 := fun h ↦ hne (by rw [h, abs_one])
      have hm1 : X 1 2 ≠ -1 := fun h ↦ hne (by rw [h, abs_neg, abs_one])
      have hlt1 : X 1 2 < 1 := lt_of_le_of_ne hb.2 h1
      have hgt1 : -1 < X 1 2 := lt_of_le_of_ne hb.1 (Ne.symm hm1)
      nlinarith
  have h12_zero_iff : (consecutiveSubmatrix X 1 2 (by decide)).det = 0 ↔ |X 1 2| = 1 := by
    have hsym : X 2 1 = X 1 2 := hX.apply 1 2
    rw [det_consecutiveSubmatrix_fin4_pair X 1 2 (by decide) rfl, hdiag 1, hdiag 2, hsym]
    constructor
    · intro h
      have hsq : (X 1 2) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [h1, abs_one]
      · rw [hm1, abs_neg, abs_one]
    · intro heq
      rcases abs_eq zero_le_one |>.mp heq with h1 | hm1 <;> nlinarith
  rw [posSemidef_fin4_iff_fiveCases hX]
  refine ⟨fun hcases ↦ ?_, fun hel ↦ ?_⟩
  · have hpsd : X.PosSemidef := (posSemidef_fin4_iff_fiveCases hX).mpr hcases
    have h01 := (hpair_iff 0 1 (by decide) rfl).mp
      (posSemidef_consecutiveSubmatrix hpsd 0 1 (by decide)).det_nonneg
    have h12 := (hpair_iff 1 2 (by decide) rfl).mp
      (posSemidef_consecutiveSubmatrix hpsd 1 2 (by decide)).det_nonneg
    have h23 := (hpair_iff 2 3 (by decide) rfl).mp
      (posSemidef_consecutiveSubmatrix hpsd 2 3 (by decide)).det_nonneg
    exact ⟨h01, h12, h23,
      (posSemidef_consecutiveSubmatrix hpsd 0 2 (by decide)).det_nonneg,
      (posSemidef_consecutiveSubmatrix hpsd 1 3 (by decide)).det_nonneg,
      fun _ ↦ hpsd.det_nonneg,
      fun _ ↦ (posSemidef_principalSubmatrix hpsd {0, 1, 3}).det_nonneg⟩
  · obtain ⟨h01, h12, h23, h02, h13, hdet_ne, h013_eq⟩ := hel
    by_cases habs : |X 1 2| = 1
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, (h12_zero_iff).mpr habs,
        (hpair_iff 0 1 (by decide) rfl).mpr h01,
        (hpair_iff 2 3 (by decide) rfl).mpr h23, h02, h13, h013_eq habs⟩)
      · rw [hdiag 0]; exact zero_le_one
      · rw [hdiag 3]; exact zero_le_one
      · rw [hdiag 1]; exact zero_lt_one
      · rw [hdiag 2]; exact zero_lt_one
    · refine Or.inl ⟨?_, ?_, ?_, ?_, (h12_pos_iff h12).mpr habs, h02, h13, hdet_ne habs⟩
      · rw [hdiag 0]; exact zero_le_one
      · rw [hdiag 3]; exact zero_le_one
      · rw [hdiag 1]; exact zero_lt_one
      · rw [hdiag 2]; exact zero_lt_one

/-- First subproblem feasible set of Example 4 (`-1 < X 1 2 < 1` and `0 ≤ X.det`). -/
def example4Subproblem1Set : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {X | X.IsSymm ∧ (∀ i, X i i = 1) ∧
    (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
    (-1 < X 1 2 ∧ X 1 2 < 1) ∧
    (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
    0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
    0 ≤ X.det}

/-- Definitional unfolding of `example4Subproblem1Set`. -/
theorem example4Subproblem1Set_def :
    example4Subproblem1Set =
      {X | X.IsSymm ∧ (∀ i, X i i = 1) ∧
        (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
        (-1 < X 1 2 ∧ X 1 2 < 1) ∧
        (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ X.det} := by rfl

/-- Membership characterization for `example4Subproblem1Set`. -/
@[simp, grind =]
theorem mem_example4Subproblem1Set (X : Matrix (Fin 4) (Fin 4) ℝ) :
    X ∈ example4Subproblem1Set ↔
      X.IsSymm ∧ (∀ i, X i i = 1) ∧
        (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
        (-1 < X 1 2 ∧ X 1 2 < 1) ∧
        (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ X.det := by rfl

/-- Second subproblem feasible set of Example 4 (`|X 1 2| = 1` and
`0 ≤ (principalSubmatrix X {0, 1, 3}).det`). -/
def example4Subproblem2Set : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {X | X.IsSymm ∧ (∀ i, X i i = 1) ∧
    (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
    |X 1 2| = 1 ∧
    (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
    0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
    0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
    0 ≤ (principalSubmatrix X {0, 1, 3}).det}

/-- Definitional unfolding of `example4Subproblem2Set`. -/
theorem example4Subproblem2Set_def :
    example4Subproblem2Set =
      {X | X.IsSymm ∧ (∀ i, X i i = 1) ∧
        (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
        |X 1 2| = 1 ∧
        (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {0, 1, 3}).det} := by rfl

/-- Membership characterization for `example4Subproblem2Set`. -/
@[simp, grind =]
theorem mem_example4Subproblem2Set (X : Matrix (Fin 4) (Fin 4) ℝ) :
    X ∈ example4Subproblem2Set ↔
      X.IsSymm ∧ (∀ i, X i i = 1) ∧
        (-1 ≤ X 0 1 ∧ X 0 1 ≤ 1) ∧
        |X 1 2| = 1 ∧
        (-1 ≤ X 2 3 ∧ X 2 3 ≤ 1) ∧
        0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
        0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det ∧
        0 ≤ (principalSubmatrix X {0, 1, 3}).det := by rfl

private theorem one_mem_example4Subproblem1Set :
    (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ example4Subproblem1Set := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ example4DiagOneSet := one_mem_example4DiagOneSet
  rw [mem_example4DiagOneSet, example4_diagOne_posSemidef_iff h1.1 h1.2.2] at h1
  rw [mem_example4Subproblem1Set]
  refine ⟨h1.1, h1.2.2, h1.2.1.1, ?_, h1.2.1.2.2.1, h1.2.1.2.2.2.1, h1.2.1.2.2.2.2.1,
    h1.2.1.2.2.2.2.2.1 (by norm_num)⟩
  norm_num

private theorem allOnes_mem_example4Subproblem2Set :
    (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℝ)) ∈ example4Subproblem2Set := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_symm : J.IsSymm := by ext i j; rfl
  have hJ_psd : J.PosSemidef := by
    rw [posSemidef_iff_isSymm_and_dotProduct_nonneg]
    refine ⟨hJ_symm, fun v ↦ ?_⟩
    have hsum : v ⬝ᵥ J *ᵥ v = (∑ i : Fin 4, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, Fin.sum_univ_four]
      ring
    rw [hsum]; exact sq_nonneg _
  have hJ_diag : ∀ i, J i i = 1 := fun _ ↦ rfl
  have hJ_el := (example4_diagOne_posSemidef_iff hJ_symm hJ_diag).mp hJ_psd
  have hJ12 : |J 1 2| = 1 := by simp [J]
  rw [mem_example4Subproblem2Set]
  refine ⟨hJ_symm, hJ_diag, hJ_el.1, hJ12, hJ_el.2.2.1, hJ_el.2.2.2.1, hJ_el.2.2.2.2.1,
    hJ_el.2.2.2.2.2.2 hJ12⟩

/-- **Two-subproblem supremum decomposition (Example 4)**: splitting `|X 1 2| ≠ 1` versus
`|X 1 2| = 1` partitions `example4DiagOneSet` into `example4Subproblem1Set` and
`example4Subproblem2Set` and equates the supremum objective value to the maximum of the two
subproblem suprema. -/
theorem example4_sSup_diagOne_eq_max_subproblems :
    example4DiagOneSet = example4Subproblem1Set ∪ example4Subproblem2Set ∧
      sSup (example4Obj '' example4DiagOneSet) =
        max (sSup (example4Obj '' example4Subproblem1Set))
          (sSup (example4Obj '' example4Subproblem2Set)) := by
  have hunion : example4DiagOneSet = example4Subproblem1Set ∪ example4Subproblem2Set := by
    ext X
    simp only [mem_example4DiagOneSet, Set.mem_union, mem_example4Subproblem1Set,
      mem_example4Subproblem2Set]
    refine ⟨fun ⟨hX, hpsd, hdiag⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h01, h12, h23, h02, h13, hdet_ne, h013_eq⟩ :=
        (example4_diagOne_posSemidef_iff hX hdiag).mp hpsd
      by_cases habs : |X 1 2| = 1
      · exact Or.inr ⟨hX, hdiag, h01, habs, h23, h02, h13, h013_eq habs⟩
      · have hopen : -1 < X 1 2 ∧ X 1 2 < 1 := by
          refine ⟨lt_of_le_of_ne h12.1 fun h ↦ habs (by rw [← h, abs_neg, abs_one]),
            lt_of_le_of_ne h12.2 fun h ↦ habs (by rw [h, abs_one])⟩
        exact Or.inl ⟨hX, hdiag, h01, hopen, h23, h02, h13, hdet_ne habs⟩
    · rcases h with ⟨hX, hdiag, h01, hopen, h23, h02, h13, hdet⟩ |
        ⟨hX, hdiag, h01, habs, h23, h02, h13, h013⟩
      · have hne : |X 1 2| ≠ 1 := fun heq ↦ by
          rcases abs_eq zero_le_one |>.mp heq with h1 | hm1 <;> linarith [hopen.1, hopen.2]
        refine ⟨hX, (example4_diagOne_posSemidef_iff hX hdiag).mpr
          ⟨h01, ⟨hopen.1.le, hopen.2.le⟩, h23, h02, h13, fun _ ↦ hdet, fun h ↦ absurd h hne⟩,
          hdiag⟩
      · have hclosed : -1 ≤ X 1 2 ∧ X 1 2 ≤ 1 := by
          rcases abs_eq zero_le_one |>.mp habs with h1 | hm1 <;> constructor <;> linarith
        refine ⟨hX, (example4_diagOne_posSemidef_iff hX hdiag).mpr
          ⟨h01, hclosed, h23, h02, h13, fun h ↦ absurd habs h, fun _ ↦ h013⟩,
          hdiag⟩
  have hsub_orig : example4DiagOneSet ⊆ example4OrigSet := fun X hX ↦ by
    rw [mem_example4DiagOneSet] at hX
    rw [mem_example4OrigSet]
    exact ⟨hX.1, hX.2.1, fun i ↦ by rw [hX.2.2 i]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hsub1 : example4Subproblem1Set ⊆ example4OrigSet :=
    (hunion ▸ Set.subset_union_left).trans hsub_orig
  have hsub2 : example4Subproblem2Set ⊆ example4OrigSet :=
    (hunion ▸ Set.subset_union_right).trans hsub_orig
  have hne1 : example4Subproblem1Set.Nonempty := ⟨1, one_mem_example4Subproblem1Set⟩
  have hne2 : example4Subproblem2Set.Nonempty :=
    ⟨Matrix.of fun _ _ ↦ 1, allOnes_mem_example4Subproblem2Set⟩
  refine ⟨hunion, ?_⟩
  rw [hunion, Set.image_union]
  exact csSup_union (bddAbove_example4Obj_origSet.mono (Set.image_mono hsub1))
    (Set.Nonempty.image _ hne1)
    (bddAbove_example4Obj_origSet.mono (Set.image_mono hsub2))
    (Set.Nonempty.image _ hne2)

end Papers.arxiv_2501_00894
