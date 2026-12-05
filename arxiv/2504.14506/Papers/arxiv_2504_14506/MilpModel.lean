module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni and Derek H. Smith,
   "On Solving the Set Covering Problem with Conflicts on Sets", arXiv:2504.14506 (v1),
   https://arxiv.org/abs/2504.14506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2504_14506.Problem

/-!
# Mixed-Integer Linear Programming Model and Polyhedral Relaxation for SCP-CS

Formalization of the compact mixed-integer linear programming (MILP) formulation, combinatorial
exactness and optimal-solution bijection, Fortet conjunction linearization, bilinear/quadratic
binary equivalence, continuous LP relaxation, rational polyhedrality, and half-integral integrality
gap for the Set Covering Problem with Conflicts on Sets (SCP-CS) from Roberto Montemanni and
Derek H. Smith, *On Solving the Set Covering Problem with Conflicts on Sets*, `arXiv:2504.14506v1`.

## Main declarations

- **Symmetric pair liftings and binary selection indicators**:
  `Papers.arxiv_2504_14506.pairSum`, `Papers.arxiv_2504_14506.pairProd`,
  `Papers.arxiv_2504_14506.isBinary_pairProd`, `Papers.arxiv_2504_14506.coverIndicator`,
  `Papers.arxiv_2504_14506.selectedIndices`,
  `Papers.arxiv_2504_14506.selectedIndices_coverIndicator`,
  `Papers.arxiv_2504_14506.coverIndicator_selectedIndices`.
- **Compact MILP model (`(1)`–`(5)`) and combinatorial exactness**:
  `Papers.arxiv_2504_14506.ConflictSetCover.coveringIndices`,
  `Papers.arxiv_2504_14506.ConflictSetCover.milpObj`,
  `Papers.arxiv_2504_14506.ConflictSetCover.SatisfiesCoverIneq`,
  `Papers.arxiv_2504_14506.ConflictSetCover.SatisfiesConflictIneq`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpFeasible`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpOptimal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.conflictIndicator`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isSetCover_iff_isMilpFeasible_indicator`,
  `Papers.arxiv_2504_14506.ConflictSetCover.milpObj_indicator_eq_totalCost`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpFeasible.isSetCover_selectedIndices`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpFeasible.totalCost_selectedIndices_le_milpObj`,
  `ConflictSetCover.IsMilpFeasible.totalCost_selectedIndices_eq_milpObj_iff`,
  `Papers.arxiv_2504_14506.ConflictSetCover.exists_isMilpFeasible_iff_hasCover`,
  `Papers.arxiv_2504_14506.ConflictSetCover.exists_isMilpOptimal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpOptimal.milpObj_eq_optTotalCost`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isMilpOptimal_iff`.
- **Fortet conjunction linearization and bilinear/quadratic (`BLP`/`QBP`) equivalence**:
  `Papers.arxiv_2504_14506.ConflictSetCover.IsMilpOptimal.isConjLinearized`,
  `Papers.arxiv_2504_14506.exists_isMilpFeasible_ne_pairProd_fig1Instance`,
  `Papers.arxiv_2504_14506.ConflictSetCover.quadObj`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsQuadFeasible`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsQuadOptimal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isQuadOptimal_iff_isMilpOptimal_pairProd`,
  `Papers.arxiv_2504_14506.ConflictSetCover.quadObj_eq_optTotalCost_of_isQuadOptimal`.
- **Continuous LP relaxation, rational polyhedrality, and half-integral integrality gap**:
  `Papers.arxiv_2504_14506.ConflictSetCover.IsLPFeasible`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsLPOptimal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.lpOptVal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.lpPolytope`,
  `Papers.arxiv_2504_14506.ConflictSetCover.milpFeasibleSet`,
  `Papers.arxiv_2504_14506.ConflictSetCover.convex_lpPolytope`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isClosed_lpPolytope`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isCompact_lpPolytope`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isRationalPolyhedron_lpPolytope`,
  `Papers.arxiv_2504_14506.ConflictSetCover.milpFeasibleSet_eq_lpPolytope_inter_intPoints`,
  `Papers.arxiv_2504_14506.ConflictSetCover.convexHull_milpFeasibleSet_eq_integerHull`,
  `Papers.arxiv_2504_14506.ConflictSetCover.optimalLPY`,
  `Papers.arxiv_2504_14506.ConflictSetCover.exists_isLPOptimal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.IsLPOptimal.isValidLowerBound`,
  `Papers.arxiv_2504_14506.ConflictSetCover.isValidLowerBound_lpOptVal`,
  `Papers.arxiv_2504_14506.ConflictSetCover.lpOptVal_le_optTotalCost`,
  `Papers.arxiv_2504_14506.ConflictSetCover.lpOptVal_le_of_le`,
  `Papers.arxiv_2504_14506.ConflictSetCover.lpOptVal_le_half_sum_cost_of_two_covered`,
  `Papers.arxiv_2504_14506.trianglePenaltyInstance`,
  `Papers.arxiv_2504_14506.lpOptVal_trianglePenaltyInstance`,
  `Papers.arxiv_2504_14506.optTotalCost_trianglePenaltyInstance`.

## Source correspondence

- **Section III** (Equations (1)–(5)): compact MILP objective (`milpObj`, Equation (1)),
  element-covering constraints (`SatisfiesCoverIneq`, Equation (2)), conflict-activation
  constraints (`SatisfiesConflictIneq`, Equation (3)), binary variable domains (`IsMilpFeasible`,
  Equations (4)–(5)), exact equivalence with combinatorial SCP-CS
  (`isSetCover_iff_isMilpFeasible_indicator`, `milpObj_indicator_eq_totalCost`,
  `IsMilpOptimal.milpObj_eq_optTotalCost`, `isMilpOptimal_iff`), Fortet linearization at optimality
  (`IsMilpOptimal.isConjLinearized`), and continuous LP relaxation (`IsLPFeasible`, `lpOptVal`,
  `lpPolytope`, `isRationalPolyhedron_lpPolytope`, `milpFeasibleSet_eq_lpPolytope_inter_intPoints`,
  `trianglePenaltyInstance`).
- **Section IV-B** (`BLP` / `QBP` / `CP-SAT` solver models): bilinear/quadratic binary model
  (`quadObj`, `IsQuadFeasible`, `IsQuadOptimal`) and its exact optimal equivalence with the
  linearized MILP (`isQuadOptimal_iff_isMilpOptimal_pairProd`,
  `quadObj_eq_optTotalCost_of_isQuadOptimal`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14506

open Optimization

/-! ### 1. Symmetric pair lifting on `Sym2 N` and binary selection indicators -/

section PairLiftings

variable {N : Type*}

/-- Symmetric coordinate sum $x_i + x_j$ lifted to unordered pairs `e : Sym2 N`. -/
noncomputable def pairSum (x : N → ℝ) (e : Sym2 N) : ℝ :=
  Sym2.lift ⟨fun i j ↦ x i + x j, fun i j ↦ add_comm (x i) (x j)⟩ e
theorem pairSum_def (x : N → ℝ) (e : Sym2 N) :
    pairSum x e = Sym2.lift ⟨fun i j ↦ x i + x j, fun i j ↦ add_comm (x i) (x j)⟩ e := rfl
@[simp, grind =] theorem pairSum_mk (x : N → ℝ) (i j : N) : pairSum x s(i, j) = x i + x j := rfl
@[simp] theorem pairSum_zero (e : Sym2 N) : pairSum (0 : N → ℝ) e = 0 := by
  induction e using Sym2.ind with | _ i j => simp
@[simp] theorem pairSum_const (c : ℝ) (e : Sym2 N) : pairSum (fun _ : N ↦ c) e = 2 * c := by
  induction e using Sym2.ind with | _ i j => rw [pairSum_mk]; ring

/-- Linearity of `pairSum` with respect to vector addition. -/
theorem pairSum_add (x₁ x₂ : N → ℝ) (e : Sym2 N) :
    pairSum (x₁ + x₂) e = pairSum x₁ e + pairSum x₂ e := by
  induction e using Sym2.ind with | _ i j => simp only [pairSum_mk, Pi.add_apply]; ring

/-- Linearity of `pairSum` with respect to scalar multiplication. -/
theorem pairSum_smul (c : ℝ) (x : N → ℝ) (e : Sym2 N) :
    pairSum (c • x) e = c * pairSum x e := by
  induction e using Sym2.ind with
  | _ i j => simp only [pairSum_mk, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinatewise monotonicity of `pairSum`. -/
theorem pairSum_mono {x₁ x₂ : N → ℝ} (h : x₁ ≤ x₂) (e : Sym2 N) :
    pairSum x₁ e ≤ pairSum x₂ e := by
  induction e using Sym2.ind with
  | _ i j => rw [pairSum_mk, pairSum_mk]; exact add_le_add (h i) (h j)

/-- Nonnegativity of `pairSum` on nonnegative coordinate vectors. -/
theorem pairSum_nonneg {x : N → ℝ} (hx : ∀ j : N, 0 ≤ x j) (e : Sym2 N) :
    0 ≤ pairSum x e := by
  induction e using Sym2.ind with | _ i j => rw [pairSum_mk]; exact add_nonneg (hx i) (hx j)

/-- Upper bound `pairSum x e ≤ 2` when all coordinates satisfy `x j ≤ 1`. -/
theorem pairSum_le_two {x : N → ℝ} (hx : ∀ j : N, x j ≤ 1) (e : Sym2 N) :
    pairSum x e ≤ 2 := by
  induction e using Sym2.ind with
  | _ i j => have hi := hx i; have hj := hx j; rw [pairSum_mk]; linarith

/-- Continuity of `x ↦ pairSum x e` in the product topology on `N → ℝ`. -/
theorem continuous_pairSum (e : Sym2 N) : Continuous (fun x : N → ℝ ↦ pairSum x e) := by
  induction e using Sym2.ind with
  | _ i j =>
    exact Continuous.add (f := fun x : N → ℝ ↦ x i) (g := fun x : N → ℝ ↦ x j)
      (continuous_apply i) (continuous_apply j)

/-- Symmetric coordinate product $x_i x_j$ lifted to unordered pairs `e : Sym2 N`. -/
noncomputable def pairProd (x : N → ℝ) (e : Sym2 N) : ℝ :=
  Sym2.lift ⟨fun i j ↦ x i * x j, fun i j ↦ mul_comm (x i) (x j)⟩ e
theorem pairProd_def (x : N → ℝ) (e : Sym2 N) :
    pairProd x e = Sym2.lift ⟨fun i j ↦ x i * x j, fun i j ↦ mul_comm (x i) (x j)⟩ e := rfl
@[simp, grind =] theorem pairProd_mk (x : N → ℝ) (i j : N) : pairProd x s(i, j) = x i * x j := rfl
@[simp] theorem pairProd_zero (e : Sym2 N) : pairProd (0 : N → ℝ) e = 0 := by
  induction e using Sym2.ind with | _ i j => simp
@[simp] theorem pairProd_one (e : Sym2 N) : pairProd (fun _ : N ↦ (1 : ℝ)) e = 1 := by
  induction e using Sym2.ind with | _ i j => simp

/-- Closure of `IsBinary` under `pairProd`: if every coordinate of `x` is binary, then
`pairProd x e` is binary for every unordered pair `e`. -/
theorem isBinary_pairProd {x : N → ℝ} (hx : ∀ j : N, IsBinary (x j)) (e : Sym2 N) :
    IsBinary (pairProd x e) := by
  induction e using Sym2.ind with | _ i j => rw [pairProd_mk]; exact (hx i).mul (hx j)

/-- McCormick lower inequality `pairSum x e - 1 ≤ pairProd x e` on `[0, 1]^N`. -/
theorem pairSum_sub_one_le_pairProd {x : N → ℝ} (hx : ∀ j : N, x j ∈ Set.Icc (0 : ℝ) 1)
    (e : Sym2 N) : pairSum x e - 1 ≤ pairProd x e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hmul := mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2)
    rw [pairSum_mk, pairProd_mk]; linarith

/-- For binary coordinates `x`, `pairProd x e = 1` if and only if `x a = 1` for both endpoints of
`e`. -/
theorem pairProd_eq_one_iff {x : N → ℝ} (hx : ∀ j : N, IsBinary (x j)) {e : Sym2 N} :
    pairProd x e = 1 ↔ ∀ a ∈ e, x a = 1 := by
  induction e using Sym2.ind with | _ i j => simp [(hx i).mul_eq_one_iff (hx j)]

/-- Continuity of `x ↦ pairProd x e` in the product topology on `N → ℝ`. -/
theorem continuous_pairProd (e : Sym2 N) : Continuous (fun x : N → ℝ ↦ pairProd x e) := by
  induction e using Sym2.ind with
  | _ i j =>
    exact Continuous.mul (f := fun x : N → ℝ ↦ x i) (g := fun x : N → ℝ ↦ x j)
      (continuous_apply i) (continuous_apply j)

/-- Binary characteristic vector $\mathbf{1}_J : N \to \mathbb{R}$ of a finite index selection
`J : Finset N`, taking value `1` on `j ∈ J` and `0` otherwise. -/
noncomputable def coverIndicator (J : Finset N) (j : N) : ℝ := by
  classical exact if j ∈ J then 1 else 0
/-- `coverIndicator J j = 1` when `j ∈ J`. -/
theorem coverIndicator_of_mem {J : Finset N} {j : N} (hj : j ∈ J) : coverIndicator J j = 1 := by
  classical simp [coverIndicator, hj]
/-- `coverIndicator J j = 0` when `j ∉ J`. -/
theorem coverIndicator_of_notMem {J : Finset N} {j : N} (hj : j ∉ J) : coverIndicator J j = 0 := by
  classical simp [coverIndicator, hj]
@[simp, grind =] theorem coverIndicator_eq_one_iff {J : Finset N} {j : N} :
    coverIndicator J j = 1 ↔ j ∈ J := by classical simp [coverIndicator]
@[simp, grind =] theorem coverIndicator_eq_zero_iff {J : Finset N} {j : N} :
    coverIndicator J j = 0 ↔ j ∉ J := by classical simp [coverIndicator]
@[simp] theorem coverIndicator_empty (j : N) : coverIndicator (∅ : Finset N) j = 0 :=
  coverIndicator_of_notMem (Finset.notMem_empty j)

/-- Every coordinate of `coverIndicator J` is binary. -/
theorem isBinary_coverIndicator (J : Finset N) (j : N) : IsBinary (coverIndicator J j) := by
  classical simpa [coverIndicator] using isBinary_ite (j ∈ J)

/-- Finite subset of indices `{j : N | x j = 1}` selected at value `1` by `x : N → ℝ`. -/
noncomputable def selectedIndices [Fintype N] (x : N → ℝ) : Finset N := by
  classical exact Finset.univ.filter fun j ↦ x j = 1
@[simp, grind =] theorem mem_selectedIndices_iff [Fintype N] {x : N → ℝ} {j : N} :
    j ∈ selectedIndices x ↔ x j = 1 := by classical simp [selectedIndices]
@[simp] theorem selectedIndices_coverIndicator [Fintype N] (J : Finset N) :
    selectedIndices (coverIndicator J) = J := by ext j; simp

/-- Every binary vector `x : N → ℝ` equals the indicator of `selectedIndices x`. -/
theorem coverIndicator_selectedIndices [Fintype N] {x : N → ℝ}
    (hx : ∀ j : N, IsBinary (x j)) : coverIndicator (selectedIndices x) = x := by
  ext j; rcases hx j with hj | hj
  · rw [hj, coverIndicator_eq_zero_iff, mem_selectedIndices_iff, hj]; exact zero_ne_one
  · rw [hj, coverIndicator_eq_one_iff, mem_selectedIndices_iff, hj]

end PairLiftings

/-! ### 2. Compact MILP model (`(1)`–`(5)`) and combinatorial exactness -/

namespace ConflictSetCover

section MilpFormulation

variable {U N : Type*} [Fintype N]

/-- Finite set of subset indices `{j : N | k ∈ P.subset j}` covering element `k : U`. -/
noncomputable def coveringIndices (P : ConflictSetCover U N) (k : U) : Finset N := by
  classical exact Finset.univ.filter fun j ↦ k ∈ P.subset j
@[simp, grind =] theorem mem_coveringIndices_iff {P : ConflictSetCover U N} {k : U} {j : N} :
    j ∈ P.coveringIndices k ↔ k ∈ P.subset j := by classical simp [coveringIndices]

/-- Instances with the same subset family have identical `coveringIndices`. -/
theorem coveringIndices_congr {P₁ P₂ : ConflictSetCover U N} (hs : P₁.subset = P₂.subset)
    (k : U) : P₁.coveringIndices k = P₂.coveringIndices k := by ext j; simp [hs]

/-- Linear objective function $\sum_{j \in N} c_j x_j + \sum_{\{i,j\} \in D} d_{ij} y_{ij}$ of the
compact SCP-CS MILP model. -/
noncomputable def milpObj (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : ℝ :=
  (∑ j : N, (P.cost j : ℝ) * x j) + ∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * y e
theorem milpObj_def (P : ConflictSetCover U N) (x : N → ℝ) (y : P.activeConflicts → ℝ) :
    P.milpObj x y = (∑ j : N, (P.cost j : ℝ) * x j) +
      ∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * y e := rfl
@[simp] theorem milpObj_zero (P : ConflictSetCover U N) : P.milpObj 0 0 = 0 := by simp [milpObj_def]

/-- Element-covering linear inequalities $\sum_{j \in N : k \in S_j} x_j \ge 1$ for all
$k \in U$. -/
def SatisfiesCoverIneq (P : ConflictSetCover U N) (x : N → ℝ) : Prop :=
  ∀ k : U, 1 ≤ ∑ j ∈ P.coveringIndices k, x j
theorem satisfiesCoverIneq_def (P : ConflictSetCover U N) (x : N → ℝ) :
    P.SatisfiesCoverIneq x = ∀ k : U, 1 ≤ ∑ j ∈ P.coveringIndices k, x j := rfl
@[simp, grind =] theorem satisfiesCoverIneq_iff {P : ConflictSetCover U N} {x : N → ℝ} :
    P.SatisfiesCoverIneq x ↔ ∀ k : U, 1 ≤ ∑ j ∈ P.coveringIndices k, x j := Iff.rfl

/-- Pairwise conflict-activation linear inequalities $x_i + x_j - 1 \le y_{ij}$ for all active
conflicts $\{i, j\} \in D$. -/
def SatisfiesConflictIneq (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : Prop :=
  ∀ e : P.activeConflicts, pairSum x e.1 - 1 ≤ y e
theorem satisfiesConflictIneq_def (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) :
    P.SatisfiesConflictIneq x y = ∀ e : P.activeConflicts, pairSum x e.1 - 1 ≤ y e := rfl
@[simp, grind =] theorem satisfiesConflictIneq_iff {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.SatisfiesConflictIneq x y ↔ ∀ e : P.activeConflicts, pairSum x e.1 - 1 ≤ y e := Iff.rfl

/-- Feasibility of `(x, y)` in the compact binary MILP formulation of SCP-CS: element-covering
inequalities, conflict-activation inequalities, and binary integrality on `x` and `y`. -/
def IsMilpFeasible (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : Prop :=
  P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
    (∀ j : N, IsBinary (x j)) ∧ (∀ e : P.activeConflicts, IsBinary (y e))
theorem isMilpFeasible_def (P : ConflictSetCover U N) (x : N → ℝ) (y : P.activeConflicts → ℝ) :
    P.IsMilpFeasible x y = (P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
      (∀ j : N, IsBinary (x j)) ∧ (∀ e : P.activeConflicts, IsBinary (y e))) := rfl
@[simp, grind =] theorem isMilpFeasible_iff {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.IsMilpFeasible x y ↔ P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
      (∀ j : N, IsBinary (x j)) ∧ (∀ e : P.activeConflicts, IsBinary (y e)) := Iff.rfl

/-- Optimality of `(x, y)` for the compact binary MILP formulation of SCP-CS. -/
def IsMilpOptimal (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : Prop :=
  P.IsMilpFeasible x y ∧ ∀ x' y', P.IsMilpFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y'
theorem isMilpOptimal_def (P : ConflictSetCover U N) (x : N → ℝ) (y : P.activeConflicts → ℝ) :
    P.IsMilpOptimal x y = (P.IsMilpFeasible x y ∧
      ∀ x' y', P.IsMilpFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y') := rfl
@[simp, grind =] theorem isMilpOptimal_iff_forall_le {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.IsMilpOptimal x y ↔ P.IsMilpFeasible x y ∧
      ∀ x' y', P.IsMilpFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y' := Iff.rfl

/-- Every MILP-optimal solution is MILP-feasible. -/
theorem IsMilpOptimal.isMilpFeasible {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpOptimal x y) : P.IsMilpFeasible x y := h.1

/-- Canonical active-conflict indicator vector $y_e = \mathbf{1}_J(i)\mathbf{1}_J(j)$ associated
with a subset selection `J : Finset N`. -/
noncomputable def conflictIndicator (P : ConflictSetCover U N) (J : Finset N)
    (e : P.activeConflicts) : ℝ :=
  pairProd (coverIndicator J) e.1
theorem conflictIndicator_def (P : ConflictSetCover U N) (J : Finset N) (e : P.activeConflicts) :
    P.conflictIndicator J e = pairProd (coverIndicator J) e.1 := rfl
@[simp, grind =] theorem conflictIndicator_apply (P : ConflictSetCover U N) (J : Finset N)
    (e : P.activeConflicts) : P.conflictIndicator J e = pairProd (coverIndicator J) e.1 := rfl

/-- Every coordinate of `P.conflictIndicator J` is binary. -/
theorem isBinary_conflictIndicator (P : ConflictSetCover U N) (J : Finset N)
    (e : P.activeConflicts) : IsBinary (P.conflictIndicator J e) :=
  isBinary_pairProd (isBinary_coverIndicator J) e.1

private lemma sum_cost_coverIndicator (P : ConflictSetCover U N) (J : Finset N) :
    (∑ j : N, (P.cost j : ℝ) * coverIndicator J j) = (P.coverCost J : ℝ) := by
  classical
  have hsplit : (∑ j : N, (P.cost j : ℝ) * coverIndicator J j) =
      ∑ j ∈ Finset.univ.filter (· ∈ J), (P.cost j : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ J
    · simp [coverIndicator_of_mem hj, hj]
    · simp [coverIndicator_of_notMem hj, hj]
  have hfilter : (Finset.univ : Finset N).filter (· ∈ J) = J := by ext j; simp
  rw [hsplit, hfilter, coverCost_def, Nat.cast_sum]

private lemma sum_conflictCost_conflictIndicator (P : ConflictSetCover U N) (J : Finset N) :
    (∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * P.conflictIndicator J e) =
      (P.conflictPenalty J : ℝ) := by
  classical
  rw [conflictPenalty_eq_sum_activeConflicts, Nat.cast_sum, Finset.univ_eq_attach]
  have hsub : P.selectedActiveConflicts J = P.activeConflicts.filter (fun e ↦ ∀ a ∈ e, a ∈ J) := by
    ext e; simp
  rw [hsub, Finset.sum_filter,
    ← Finset.sum_attach (s := P.activeConflicts)
      (f := fun e ↦ if ∀ a ∈ e, a ∈ J then (P.conflictCost e : ℝ) else 0)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hall
  · have hp : pairProd (coverIndicator J) e.1 = 1 :=
      (pairProd_eq_one_iff (isBinary_coverIndicator J)).mpr fun a ha ↦
        coverIndicator_of_mem (hall a ha)
    rw [conflictIndicator_apply, hp, mul_one]
  · have hne : pairProd (coverIndicator J) e.1 ≠ 1 := fun h1 ↦
      hall fun a ha ↦
        coverIndicator_eq_one_iff.mp ((pairProd_eq_one_iff (isBinary_coverIndicator J)).mp h1 a ha)
    have hp := (isBinary_pairProd (isBinary_coverIndicator J) e.1).eq_zero_of_ne_one hne
    rw [conflictIndicator_apply, hp, mul_zero]

/-- Evaluating `P.milpObj` on the indicator pair of any selection `J` recovers `(P.totalCost J : ℝ)`
exactly. -/
theorem milpObj_indicator_eq_totalCost (P : ConflictSetCover U N) (J : Finset N) :
    P.milpObj (coverIndicator J) (P.conflictIndicator J) = (P.totalCost J : ℝ) := by
  rw [milpObj_def, sum_cost_coverIndicator, sum_conflictCost_conflictIndicator,
    totalCost_def, Nat.cast_add]

/-- A subset selection `J` is a set cover for `P` if and only if its indicator pair
`(coverIndicator J, P.conflictIndicator J)` is MILP-feasible. -/
theorem isSetCover_iff_isMilpFeasible_indicator {P : ConflictSetCover U N} {J : Finset N} :
    P.IsSetCover J ↔ P.IsMilpFeasible (coverIndicator J) (P.conflictIndicator J) := by
  constructor
  · intro hcov
    refine ⟨fun k ↦ ?_, fun e ↦ ?_, isBinary_coverIndicator J, P.isBinary_conflictIndicator J⟩
    · obtain ⟨j₀, hj₀J, hk₀⟩ := hcov k
      calc
        (1 : ℝ) = coverIndicator J j₀ := (coverIndicator_of_mem hj₀J).symm
        _ ≤ ∑ j ∈ P.coveringIndices k, coverIndicator J j :=
          Finset.single_le_sum (fun j _ ↦ (isBinary_coverIndicator J j).nonneg)
            (mem_coveringIndices_iff.mpr hk₀)
    · exact pairSum_sub_one_le_pairProd (fun j ↦ (isBinary_coverIndicator J j).mem_Icc) e.1
  · rintro ⟨hcov, -, -, -⟩ k
    by_contra hnone; push Not at hnone
    have hzero : (∑ j ∈ P.coveringIndices k, coverIndicator J j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        coverIndicator_of_notMem fun hjJ ↦ hnone j hjJ (mem_coveringIndices_iff.mp hj)
    have hge := hcov k; linarith

/-- For any MILP-feasible solution `(x, y)`, the support `selectedIndices x` is a valid set cover
for `P`. -/
theorem IsMilpFeasible.isSetCover_selectedIndices {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) :
    P.IsSetCover (selectedIndices x) := by
  rcases h with ⟨hcov, -, hx, -⟩
  intro k; by_contra hnone; push Not at hnone
  have hzero : (∑ j ∈ P.coveringIndices k, x j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hx j).eq_zero_of_ne_one fun hx1 ↦
      hnone j (mem_selectedIndices_iff.mpr hx1) (mem_coveringIndices_iff.mp hj)
  have hge := hcov k; linarith

/-- For any MILP-feasible solution `(x, y)`, `pairProd x e.1 ≤ y e` holds on every active conflict
`e : P.activeConflicts`. -/
theorem IsMilpFeasible.pairProd_le {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) (e : P.activeConflicts) :
    pairProd x e.1 ≤ y e := by
  rcases h with ⟨-, hconf, hx, hy⟩
  rcases isBinary_pairProd hx e.1 with hp0 | hp1
  · rw [hp0]; exact (hy e).nonneg
  · rw [hp1]
    have hall := (pairProd_eq_one_iff hx).mp hp1
    have hsum : pairSum x e.1 = 2 := by
      rcases e with ⟨⟨i, j⟩, _⟩
      rw [pairSum_mk, hall i (Sym2.mem_mk_left i j), hall j (Sym2.mem_mk_right i j)]; norm_num
    have hge := hconf e; linarith

/-- For any MILP-feasible `(x, y)`, the combinatorial total cost of `selectedIndices x` does not
exceed `P.milpObj x y`. -/
theorem IsMilpFeasible.totalCost_selectedIndices_le_milpObj {P : ConflictSetCover U N}
    {x : N → ℝ} {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) :
    (P.totalCost (selectedIndices x) : ℝ) ≤ P.milpObj x y := by
  have hx_eq := coverIndicator_selectedIndices h.2.2.1
  rw [← P.milpObj_indicator_eq_totalCost (selectedIndices x), milpObj_def, milpObj_def, hx_eq]
  refine add_le_add le_rfl (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [conflictIndicator_apply, hx_eq]
  exact mul_le_mul_of_nonneg_left (h.pairProd_le e) (Nat.cast_nonneg _)

/-- Every MILP-feasible solution yields `P.milpObj x y` as a valid primal upper bound on `P`. -/
theorem IsMilpFeasible.isValidUpperBound {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) :
    P.IsValidUpperBound (P.milpObj x y) :=
  ⟨selectedIndices x, h.isSetCover_selectedIndices, h.totalCost_selectedIndices_le_milpObj⟩

/-- Because every active conflict in `P.activeConflicts` has strictly positive `conflictCost`, a
MILP-feasible solution `(x, y)` achieves `(P.totalCost (selectedIndices x) : ℝ) = P.milpObj x y` if
and only if `y e = pairProd x e.1` for all `e : P.activeConflicts`. -/
theorem IsMilpFeasible.totalCost_selectedIndices_eq_milpObj_iff {P : ConflictSetCover U N}
    {x : N → ℝ} {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) :
    (P.totalCost (selectedIndices x) : ℝ) = P.milpObj x y ↔
      ∀ e : P.activeConflicts, y e = pairProd x e.1 := by
  have hx_eq := coverIndicator_selectedIndices h.2.2.1
  rw [← P.milpObj_indicator_eq_totalCost (selectedIndices x), milpObj_def, milpObj_def, hx_eq,
    add_left_cancel_iff]
  have hle : ∀ e ∈ (Finset.univ : Finset P.activeConflicts),
      (P.conflictCost e.1 : ℝ) * P.conflictIndicator (selectedIndices x) e ≤
        (P.conflictCost e.1 : ℝ) * y e := fun e _ ↦ by
    rw [conflictIndicator_apply, hx_eq]
    exact mul_le_mul_of_nonneg_left (h.pairProd_le e) (Nat.cast_nonneg _)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine forall_congr' fun e ↦ ⟨fun heq ↦ ?_, fun heq _ ↦ by
    rw [conflictIndicator_apply, hx_eq, heq]⟩
  have hpos : (0 : ℝ) < (P.conflictCost e.1 : ℝ) :=
    Nat.cast_pos.mpr (conflictCost_pos_of_mem_activeConflicts e.2)
  have hmul := heq (Finset.mem_univ e)
  rw [conflictIndicator_apply, hx_eq] at hmul
  exact (mul_right_inj' (ne_of_gt hpos)).mp hmul.symm

/-- The compact MILP formulation is feasible if and only if `P` admits a set cover. -/
theorem exists_isMilpFeasible_iff_hasCover {P : ConflictSetCover U N} :
    (∃ x y, P.IsMilpFeasible x y) ↔ P.HasCover :=
  ⟨fun ⟨_, _, hx⟩ ↦ hx.isSetCover_selectedIndices.hasCover,
    fun ⟨J, hJ⟩ ↦ ⟨coverIndicator J, P.conflictIndicator J,
      isSetCover_iff_isMilpFeasible_indicator.mp hJ⟩⟩

/-- Every feasible SCP-CS instance admits an optimal MILP solution. -/
theorem exists_isMilpOptimal {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ x y, P.IsMilpOptimal x y := by
  obtain ⟨J, hopt⟩ := exists_isOptimalCover h
  refine ⟨coverIndicator J, P.conflictIndicator J,
    isSetCover_iff_isMilpFeasible_indicator.mp hopt.isSetCover, fun x' y' hfeas' ↦ ?_⟩
  rw [milpObj_indicator_eq_totalCost]
  exact (Nat.cast_le.mpr (hopt.totalCost_le hfeas'.isSetCover_selectedIndices)).trans
    hfeas'.totalCost_selectedIndices_le_milpObj

/-- Every optimal MILP solution achieves objective value `(P.optTotalCost : ℝ)`. -/
theorem IsMilpOptimal.milpObj_eq_optTotalCost {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpOptimal x y) :
    P.milpObj x y = (P.optTotalCost : ℝ) := by
  have hcov := h.1.isSetCover_selectedIndices
  obtain ⟨J, hJ, hJ_eq⟩ := exists_isSetCover_totalCost_eq_optTotalCost hcov.hasCover
  refine le_antisymm ?_ ((Nat.cast_le.mpr (optTotalCost_le_totalCost hcov)).trans
    h.1.totalCost_selectedIndices_le_milpObj)
  calc
    P.milpObj x y ≤ P.milpObj (coverIndicator J) (P.conflictIndicator J) :=
      h.2 _ _ (isSetCover_iff_isMilpFeasible_indicator.mp hJ)
    _ = (P.optTotalCost : ℝ) := by rw [milpObj_indicator_eq_totalCost, hJ_eq]

/-- Exact characterization of MILP-optimal solutions: `(x, y)` is MILP-optimal if and only if
`selectedIndices x` is an optimal set cover, `x` is binary, and `y e = pairProd x e.1` for every
active conflict `e`. -/
theorem isMilpOptimal_iff {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.IsMilpOptimal x y ↔
      P.IsOptimalCover (selectedIndices x) ∧
        (∀ j : N, IsBinary (x j)) ∧ ∀ e : P.activeConflicts, y e = pairProd x e.1 := by
  constructor
  · intro hopt
    have hcov := hopt.1.isSetCover_selectedIndices
    have hobj := hopt.milpObj_eq_optTotalCost
    have hle₁ : (P.optTotalCost : ℝ) ≤ (P.totalCost (selectedIndices x) : ℝ) :=
      Nat.cast_le.mpr (optTotalCost_le_totalCost hcov)
    have hle₂ := hopt.1.totalCost_selectedIndices_le_milpObj
    have htot_eq : (P.totalCost (selectedIndices x) : ℝ) = P.milpObj x y := by linarith
    have htot_nat : P.totalCost (selectedIndices x) = P.optTotalCost := by
      exact_mod_cast htot_eq.trans hobj
    exact ⟨isOptimalCover_iff_totalCost_eq_optTotalCost.mpr ⟨hcov, htot_nat⟩,
      hopt.1.2.2.1, hopt.1.totalCost_selectedIndices_eq_milpObj_iff.mp htot_eq⟩
  · rintro ⟨hopt_cov, hx, hy_eq⟩
    have hx_ind := coverIndicator_selectedIndices hx
    have hy_ind : P.conflictIndicator (selectedIndices x) = y := by
      ext e; rw [conflictIndicator_apply, hx_ind, hy_eq e]
    have hfeas : P.IsMilpFeasible x y := by
      rw [← hx_ind, ← hy_ind]
      exact isSetCover_iff_isMilpFeasible_indicator.mp hopt_cov.isSetCover
    refine ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
    rw [← hfeas.totalCost_selectedIndices_eq_milpObj_iff.mpr hy_eq]
    exact (Nat.cast_le.mpr (hopt_cov.totalCost_le hfeas'.isSetCover_selectedIndices)).trans
      hfeas'.totalCost_selectedIndices_le_milpObj

end MilpFormulation

/-! ### 3. Fortet conjunction linearization and bilinear/quadratic (`BLP`/`QBP`) equivalence -/

section FortetAndQuadratic

variable {U N : Type*} [Fintype N]

/-- At any MILP-optimal solution `(x, y)` and any active conflict `s(i, j) ∈ P.activeConflicts`,
the two-inequality Fortet conjunction linearization `IsConjLinearized (x i) (x j) (y ⟨s(i, j), h⟩)`
holds automatically, even though the MILP model omits the upper inequalities `y ≤ x_i, x_j`. -/
theorem IsMilpOptimal.isConjLinearized {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (hopt : P.IsMilpOptimal x y) {i j : N}
    (h : s(i, j) ∈ P.activeConflicts) :
    IsConjLinearized (x i) (x j) (y ⟨s(i, j), h⟩) := by
  obtain ⟨-, hx, hy_eq⟩ := isMilpOptimal_iff.mp hopt
  exact (isConjLinearized_iff_eq_mul (hx i) (hx j) (hopt.1.2.2.2 ⟨s(i, j), h⟩)).mpr
    ((hy_eq ⟨s(i, j), h⟩).trans (pairProd_mk x i j))

/-- Objective function $\sum_{j \in N} c_j x_j + \sum_{\{i,j\} \in D} d_{ij} x_i x_j$ of the
bilinear/quadratic binary formulation (`BLP`/`QBP`) of SCP-CS. -/
noncomputable def quadObj (P : ConflictSetCover U N) (x : N → ℝ) : ℝ :=
  (∑ j : N, (P.cost j : ℝ) * x j) +
    ∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * pairProd x e.1
theorem quadObj_def (P : ConflictSetCover U N) (x : N → ℝ) :
    P.quadObj x = (∑ j : N, (P.cost j : ℝ) * x j) +
      ∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * pairProd x e.1 := rfl

/-- `P.quadObj x` equals `P.milpObj x` evaluated at `e ↦ pairProd x e.1`. -/
theorem quadObj_eq_milpObj_pairProd (P : ConflictSetCover U N) (x : N → ℝ) :
    P.quadObj x = P.milpObj x (fun e ↦ pairProd x e.1) := rfl

/-- Feasibility of `x : N → ℝ` in the quadratic binary SCP-CS model (`BLP`/`QBP`): element-covering
inequalities and binary integrality. -/
def IsQuadFeasible (P : ConflictSetCover U N) (x : N → ℝ) : Prop :=
  P.SatisfiesCoverIneq x ∧ ∀ j : N, IsBinary (x j)
theorem isQuadFeasible_def (P : ConflictSetCover U N) (x : N → ℝ) :
    P.IsQuadFeasible x = (P.SatisfiesCoverIneq x ∧ ∀ j : N, IsBinary (x j)) := rfl
@[simp, grind =] theorem isQuadFeasible_iff {P : ConflictSetCover U N} {x : N → ℝ} :
    P.IsQuadFeasible x ↔ P.SatisfiesCoverIneq x ∧ ∀ j : N, IsBinary (x j) := Iff.rfl

/-- `x` is quadratic-feasible if and only if `(x, fun e ↦ pairProd x e.1)` is MILP-feasible. -/
theorem isQuadFeasible_iff_isMilpFeasible_pairProd {P : ConflictSetCover U N} {x : N → ℝ} :
    P.IsQuadFeasible x ↔ P.IsMilpFeasible x (fun e ↦ pairProd x e.1) :=
  ⟨fun ⟨hcov, hx⟩ ↦ ⟨hcov, fun e ↦ pairSum_sub_one_le_pairProd (fun j ↦ (hx j).mem_Icc) e.1,
      hx, fun e ↦ isBinary_pairProd hx e.1⟩,
    fun ⟨hcov, _, hx, _⟩ ↦ ⟨hcov, hx⟩⟩

/-- Optimality of `x : N → ℝ` in the bilinear/quadratic binary SCP-CS model (`BLP`/`QBP`). -/
def IsQuadOptimal (P : ConflictSetCover U N) (x : N → ℝ) : Prop :=
  P.IsQuadFeasible x ∧ ∀ x', P.IsQuadFeasible x' → P.quadObj x ≤ P.quadObj x'
theorem isQuadOptimal_def (P : ConflictSetCover U N) (x : N → ℝ) :
    P.IsQuadOptimal x =
      (P.IsQuadFeasible x ∧ ∀ x', P.IsQuadFeasible x' → P.quadObj x ≤ P.quadObj x') := rfl
@[simp, grind =] theorem isQuadOptimal_iff {P : ConflictSetCover U N} {x : N → ℝ} :
    P.IsQuadOptimal x ↔
      P.IsQuadFeasible x ∧ ∀ x', P.IsQuadFeasible x' → P.quadObj x ≤ P.quadObj x' := Iff.rfl

/-- Exact equivalence between optimal solutions of the bilinear/quadratic binary model (`BLP`/`QBP`)
and optimal solutions of the compact linearized MILP at `y e = pairProd x e.1`. -/
theorem isQuadOptimal_iff_isMilpOptimal_pairProd {P : ConflictSetCover U N} {x : N → ℝ} :
    P.IsQuadOptimal x ↔ P.IsMilpOptimal x (fun e ↦ pairProd x e.1) := by
  constructor
  · rintro ⟨hfeas, hle⟩
    refine ⟨isQuadFeasible_iff_isMilpFeasible_pairProd.mp hfeas, fun x' y' hfeas' ↦ ?_⟩
    have hq' : P.IsQuadFeasible x' := ⟨hfeas'.1, hfeas'.2.2.1⟩
    have hmf' := isQuadFeasible_iff_isMilpFeasible_pairProd.mp hq'
    calc
      P.milpObj x (fun e ↦ pairProd x e.1) ≤ P.quadObj x' := hle x' hq'
      _ = (P.totalCost (selectedIndices x') : ℝ) :=
        (hmf'.totalCost_selectedIndices_eq_milpObj_iff.mpr fun _ ↦ rfl).symm
      _ ≤ P.milpObj x' y' := hfeas'.totalCost_selectedIndices_le_milpObj
  · rintro ⟨hmfeas, hle⟩
    exact ⟨isQuadFeasible_iff_isMilpFeasible_pairProd.mpr hmfeas, fun x' hq' ↦
      hle x' _ (isQuadFeasible_iff_isMilpFeasible_pairProd.mp hq')⟩

/-- Every optimal solution of the bilinear/quadratic binary model achieves objective value
`(P.optTotalCost : ℝ)`. -/
theorem quadObj_eq_optTotalCost_of_isQuadOptimal {P : ConflictSetCover U N} {x : N → ℝ}
    (hopt : P.IsQuadOptimal x) : P.quadObj x = (P.optTotalCost : ℝ) :=
  (isQuadOptimal_iff_isMilpOptimal_pairProd.mp hopt).milpObj_eq_optTotalCost

end FortetAndQuadratic

/-! ### 4. Continuous LP relaxation, rational polyhedrality, and half-integral integrality gap -/

section LPRelaxation

variable {U N : Type*} [Fintype N]

/-- Feasibility of `(x, y)` in the continuous LP relaxation of the compact SCP-CS MILP model,
replacing binary constraints with unit-interval bounds `[0, 1]`. -/
def IsLPFeasible (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : Prop :=
  P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
    (∀ j : N, x j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ e : P.activeConflicts, y e ∈ Set.Icc (0 : ℝ) 1)
theorem isLPFeasible_def (P : ConflictSetCover U N) (x : N → ℝ) (y : P.activeConflicts → ℝ) :
    P.IsLPFeasible x y = (P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
      (∀ j : N, x j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : P.activeConflicts, y e ∈ Set.Icc (0 : ℝ) 1)) := rfl
@[simp, grind =] theorem isLPFeasible_iff {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.IsLPFeasible x y ↔ P.SatisfiesCoverIneq x ∧ P.SatisfiesConflictIneq x y ∧
      (∀ j : N, x j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : P.activeConflicts, y e ∈ Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Every MILP-feasible solution is feasible for the continuous LP relaxation. -/
theorem IsMilpFeasible.isLPFeasible {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsMilpFeasible x y) : P.IsLPFeasible x y :=
  ⟨h.1, h.2.1, fun j ↦ (h.2.2.1 j).mem_Icc, fun e ↦ (h.2.2.2 e).mem_Icc⟩

/-- Optimality of `(x, y)` for the continuous LP relaxation of the compact SCP-CS MILP model. -/
def IsLPOptimal (P : ConflictSetCover U N) (x : N → ℝ)
    (y : P.activeConflicts → ℝ) : Prop :=
  P.IsLPFeasible x y ∧ ∀ x' y', P.IsLPFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y'
theorem isLPOptimal_def (P : ConflictSetCover U N) (x : N → ℝ) (y : P.activeConflicts → ℝ) :
    P.IsLPOptimal x y = (P.IsLPFeasible x y ∧
      ∀ x' y', P.IsLPFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y') := rfl
@[simp, grind =] theorem isLPOptimal_iff {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} :
    P.IsLPOptimal x y ↔ P.IsLPFeasible x y ∧
      ∀ x' y', P.IsLPFeasible x' y' → P.milpObj x y ≤ P.milpObj x' y' := Iff.rfl

/-- Optimal objective value of the continuous LP relaxation, defined as the infimum of `P.milpObj`
over all LP-feasible pairs `(x, y)`. -/
noncomputable def lpOptVal (P : ConflictSetCover U N) : ℝ :=
  sInf ((fun p : (N → ℝ) × (P.activeConflicts → ℝ) ↦ P.milpObj p.1 p.2) ''
    {p | P.IsLPFeasible p.1 p.2})
theorem lpOptVal_def (P : ConflictSetCover U N) :
    P.lpOptVal = sInf ((fun p : (N → ℝ) × (P.activeConflicts → ℝ) ↦ P.milpObj p.1 p.2) ''
      {p | P.IsLPFeasible p.1 p.2}) := rfl

/-- The LP relaxation polytope in the joint coordinate space `(N ⊕ P.activeConflicts) → ℝ`. -/
def lpPolytope (P : ConflictSetCover U N) : Set ((N ⊕ P.activeConflicts) → ℝ) :=
  {z | P.IsLPFeasible (z ∘ Sum.inl) (z ∘ Sum.inr)}
theorem lpPolytope_def (P : ConflictSetCover U N) :
    P.lpPolytope = {z | P.IsLPFeasible (z ∘ Sum.inl) (z ∘ Sum.inr)} := rfl
@[simp, grind =] theorem mem_lpPolytope_iff {P : ConflictSetCover U N}
    {z : (N ⊕ P.activeConflicts) → ℝ} :
    z ∈ P.lpPolytope ↔ P.IsLPFeasible (z ∘ Sum.inl) (z ∘ Sum.inr) := Iff.rfl

/-- The MILP feasible set in the joint coordinate space `(N ⊕ P.activeConflicts) → ℝ`. -/
def milpFeasibleSet (P : ConflictSetCover U N) : Set ((N ⊕ P.activeConflicts) → ℝ) :=
  {z | P.IsMilpFeasible (z ∘ Sum.inl) (z ∘ Sum.inr)}
theorem milpFeasibleSet_def (P : ConflictSetCover U N) :
    P.milpFeasibleSet = {z | P.IsMilpFeasible (z ∘ Sum.inl) (z ∘ Sum.inr)} := rfl
@[simp, grind =] theorem mem_milpFeasibleSet_iff {P : ConflictSetCover U N}
    {z : (N ⊕ P.activeConflicts) → ℝ} :
    z ∈ P.milpFeasibleSet ↔ P.IsMilpFeasible (z ∘ Sum.inl) (z ∘ Sum.inr) := Iff.rfl

/-- The LP relaxation feasible region `P.lpPolytope` is convex. -/
theorem convex_lpPolytope (P : ConflictSetCover U N) : Convex ℝ P.lpPolytope := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_lpPolytope_iff] at hz₁ hz₂ ⊢
  refine ⟨fun k ↦ ?_, fun e ↦ ?_, fun j ↦ (convex_Icc 0 1) (hz₁.2.2.1 j) (hz₂.2.2.1 j) ha hb hab,
    fun e ↦ (convex_Icc 0 1) (hz₁.2.2.2 e) (hz₂.2.2.2 e) ha hb hab⟩
  · change 1 ≤ ∑ j ∈ P.coveringIndices k, (a • z₁ + b • z₂) (Sum.inl j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (1 : ℝ) = a * 1 + b * 1 := by linarith
      _ ≤ a * (∑ j ∈ P.coveringIndices k, z₁ (Sum.inl j)) +
            b * (∑ j ∈ P.coveringIndices k, z₂ (Sum.inl j)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₁.1 k) ha)
          (mul_le_mul_of_nonneg_left (hz₂.1 k) hb)
  · have hcomp : ((a • z₁ + b • z₂) ∘ Sum.inl) = a • (z₁ ∘ Sum.inl) + b • (z₂ ∘ Sum.inl) := rfl
    change pairSum ((a • z₁ + b • z₂) ∘ Sum.inl) e.1 - 1 ≤ (a • z₁ + b • z₂) (Sum.inr e)
    rw [hcomp, pairSum_add, pairSum_smul, pairSum_smul]
    have ha₁ := mul_le_mul_of_nonneg_left (hz₁.2.1 e) ha
    have hb₂ := mul_le_mul_of_nonneg_left (hz₂.2.1 e) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at ha₁ hb₂ ⊢
    linarith

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i₀ s hi₀ ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert i₀ s, f i x) = fun x ↦ f i₀ x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert hi₀
    rw [hsum]
    exact Continuous.add (f := f i₀) (g := fun x ↦ ∑ i ∈ s, f i x)
      (hf i₀ (Finset.mem_insert_self i₀ s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The LP relaxation feasible region `P.lpPolytope` is closed in the product topology. -/
theorem isClosed_lpPolytope (P : ConflictSetCover U N) : IsClosed P.lpPolytope := by
  have heq : P.lpPolytope =
      (⋂ k : U, {z | 1 ≤ ∑ j ∈ P.coveringIndices k, z (Sum.inl j)}) ∩
        (⋂ e : P.activeConflicts, {z | pairSum (z ∘ Sum.inl) e.1 - 1 ≤ z (Sum.inr e)}) ∩
        (⋂ w : N ⊕ P.activeConflicts, {z | z w ∈ Set.Icc (0 : ℝ) 1}) := by
    ext z; simp [IsLPFeasible, SatisfiesCoverIneq, SatisfiesConflictIneq, Sum.forall, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun k ↦ isClosed_le continuous_const
      (continuous_sum_finset _ fun j _ ↦ continuous_apply (Sum.inl j))).inter
    (isClosed_iInter fun e ↦ ?_)).inter
    (isClosed_iInter fun w ↦ isClosed_Icc.preimage (continuous_apply w))
  have hc : Continuous (fun z : (N ⊕ P.activeConflicts) → ℝ ↦ z ∘ Sum.inl) :=
    continuous_pi fun j ↦ continuous_apply (Sum.inl j)
  exact isClosed_le (((continuous_pairSum e.1).comp hc).sub continuous_const)
    (continuous_apply (Sum.inr e))

/-- The LP relaxation feasible region `P.lpPolytope` is compact. -/
theorem isCompact_lpPolytope (P : ConflictSetCover U N) : IsCompact P.lpPolytope :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    P.isClosed_lpPolytope fun _ hz w _ ↦ Sum.casesOn w hz.2.2.1 hz.2.2.2

/-- Over a finite universe `U` and finite index set `N`, `P.lpPolytope` is a rational polyhedron
with respect to the standard integer lattice `Pi.isIntegralLatticeInt (N ⊕ P.activeConflicts)`. -/
theorem isRationalPolyhedron_lpPolytope [Finite U] (P : ConflictSetCover U N) :
    TauCeti.IsRationalPolyhedron
      (Pi.isIntegralLatticeInt (N ⊕ P.activeConflicts)) P.lpPolytope := by
  classical
  let A : Matrix (U ⊕ P.activeConflicts) (N ⊕ P.activeConflicts) ℤ := Matrix.of fun r v ↦
    match r, v with
    | Sum.inl k, Sum.inl j => if j ∈ P.coveringIndices k then -1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr e, Sum.inl j => if j ∈ e.1 then 1 else 0
    | Sum.inr e, Sum.inr e' => if e' = e then -1 else 0
  let b : U ⊕ P.activeConflicts → ℤ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  convert (isRationalPolyhedron_int_halfspacePolyhedron A b).inter
    (isRationalPolyhedron_pi_Icc_int (fun _ ↦ 0) (fun _ ↦ 1)) using 1
  ext z
  rw [mem_lpPolytope_iff, isLPFeasible_iff, Set.mem_inter_iff,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall]
  have hcov :
      (∀ k : U, Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) z (Sum.inl k) ≤ (b (Sum.inl k) : ℝ)) ↔
        P.SatisfiesCoverIneq (z ∘ Sum.inl) := by
    rw [satisfiesCoverIneq_iff]
    refine forall_congr' fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, A, b,
      Matrix.of_apply, Sum.elim_inl, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Int.cast_neg, Int.cast_one]
    have hfilt : (Finset.univ : Finset N).filter (· ∈ P.coveringIndices k) =
        P.coveringIndices k := by ext j; simp
    have hite :
        (∑ j : N, ((if j ∈ P.coveringIndices k then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inl j)) =
          -∑ j : N, if j ∈ P.coveringIndices k then z (Sum.inl j) else 0 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
    rw [hite, ← Finset.sum_filter, hfilt]
    simp only [Function.comp_apply]; constructor <;> intro h <;> linarith
  have hconf :
      (∀ e : P.activeConflicts,
        Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) z (Sum.inr e) ≤ (b (Sum.inr e) : ℝ)) ↔
        P.SatisfiesConflictIneq (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    rw [satisfiesConflictIneq_iff]
    refine forall_congr' fun e ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, A, b,
      Matrix.of_apply, Sum.elim_inr, Int.cast_one]
    have hnotdiag := not_isDiag_of_mem_activeConflicts e.2
    have hpair :
        (∑ j : N, ((if j ∈ e.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inl j)) =
          pairSum (z ∘ Sum.inl) e.1 := by
      rcases e with ⟨e₁, _⟩
      induction e₁ using Sym2.ind with
      | _ i₁ i₂ =>
        have hne : i₁ ≠ i₂ := Sym2.mk_isDiag_iff.not.mp hnotdiag
        have hfilt' : (Finset.univ : Finset N).filter (· ∈ s(i₁, i₂)) = {i₁, i₂} := by ext; simp
        have hsum_filt :
            (∑ j : N, ((if j ∈ s(i₁, i₂) then (1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inl j)) =
              ∑ j ∈ (Finset.univ : Finset N).filter (· ∈ s(i₁, i₂)), z (Sum.inl j) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
        rw [hsum_filt, hfilt', Finset.sum_pair hne, pairSum_mk]; rfl
    have hy_term :
        (∑ e' : P.activeConflicts,
          ((if e' = e then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr e')) = -z (Sum.inr e) := by
      have hite :
          (∑ e' : P.activeConflicts,
            ((if e' = e then (-1 : ℤ) else 0 : ℤ) : ℝ) * z (Sum.inr e')) =
            ∑ e' : P.activeConflicts, if e' = e then -z (Sum.inr e') else 0 := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
      rw [hite]; simp
    rw [hpair, hy_term]; simp only [Function.comp_apply]; constructor <;> intro h <;> linarith
  have hbox :
      z ∈ Set.Icc (fun _ : N ⊕ P.activeConflicts ↦ ((0 : ℤ) : ℝ))
          (fun _ : N ⊕ P.activeConflicts ↦ ((1 : ℤ) : ℝ)) ↔
        (∀ j : N, z (Sum.inl j) ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ e : P.activeConflicts, z (Sum.inr e) ∈ Set.Icc (0 : ℝ) 1) := by
    simp only [Set.mem_Icc, Pi.le_def, Sum.forall, Int.cast_zero, Int.cast_one, forall_and]; tauto
  rw [hcov, hconf, hbox, and_assoc]
  rfl

private lemma isBinary_iff_mem_Icc_and_exists_int {r : ℝ} :
    IsBinary r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ z : ℤ, (z : ℝ) = r := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, 0, Int.cast_zero⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, 1, Int.cast_one⟩
  · rintro ⟨⟨h0, h1⟩, z, rfl⟩
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast h1
    have hor : z = 0 ∨ z = 1 := by omega
    rcases hor with rfl | rfl <;> simp

/-- The MILP feasible set equals the intersection of `P.lpPolytope` with the integer lattice points
`intPoints (N ⊕ P.activeConflicts)`. -/
theorem milpFeasibleSet_eq_lpPolytope_inter_intPoints (P : ConflictSetCover U N) :
    P.milpFeasibleSet = P.lpPolytope ∩ intPoints (N ⊕ P.activeConflicts) := by
  ext z
  simp only [mem_milpFeasibleSet_iff, Set.mem_inter_iff, mem_lpPolytope_iff, isMilpFeasible_iff,
    isLPFeasible_iff, mem_intPoints_iff, Sum.forall, isBinary_iff_mem_Icc_and_exists_int,
    Function.comp_apply, forall_and]
  tauto

/-- The convex hull of `P.milpFeasibleSet` coincides with the integer hull of `P.lpPolytope`. -/
theorem convexHull_milpFeasibleSet_eq_integerHull (P : ConflictSetCover U N) :
    convexHull ℝ P.milpFeasibleSet = integerHull P.lpPolytope := by
  rw [milpFeasibleSet_eq_lpPolytope_inter_intPoints, integerHull_def]

/-- Closed-form optimal $y$-projection $\max(x_i + x_j - 1, 0)$ in the continuous LP relaxation for
a given subset-variable vector `x : N → ℝ`. -/
noncomputable def optimalLPY (P : ConflictSetCover U N) (x : N → ℝ)
    (e : P.activeConflicts) : ℝ :=
  max (pairSum x e.1 - 1) 0

theorem optimalLPY_def (P : ConflictSetCover U N) (x : N → ℝ) (e : P.activeConflicts) :
    P.optimalLPY x e = max (pairSum x e.1 - 1) 0 := rfl

@[simp, grind =] theorem optimalLPY_apply (P : ConflictSetCover U N) (x : N → ℝ)
    (e : P.activeConflicts) : P.optimalLPY x e = max (pairSum x e.1 - 1) 0 := rfl

/-- Any `x ∈ [0, 1]^N` satisfying the covering inequalities pairs with `P.optimalLPY x` to form an
LP-feasible solution. -/
theorem isLPFeasible_optimalLPY {P : ConflictSetCover U N} {x : N → ℝ}
    (hcov : P.SatisfiesCoverIneq x) (hx : ∀ j : N, x j ∈ Set.Icc (0 : ℝ) 1) :
    P.IsLPFeasible x (P.optimalLPY x) := by
  refine ⟨hcov, fun _ ↦ le_max_left _ _, hx, fun e ↦ ⟨le_max_right _ _, max_le ?_ zero_le_one⟩⟩
  have h2 := pairSum_le_two (fun j ↦ (hx j).2) e.1; linarith

/-- Projecting `y` down to `P.optimalLPY x` never increases `P.milpObj` over LP-feasible pairs. -/
theorem milpObj_optimalLPY_le {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsLPFeasible x y) :
    P.milpObj x (P.optimalLPY x) ≤ P.milpObj x y := by
  rw [milpObj_def, milpObj_def]
  exact add_le_add le_rfl (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (max_le (h.2.1 e) (h.2.2.2 e).1) (Nat.cast_nonneg _))

/-- Every LP-feasible pair has nonnegative MILP objective value. -/
theorem IsLPFeasible.milpObj_nonneg {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsLPFeasible x y) : 0 ≤ P.milpObj x y := by
  rw [milpObj_def]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (h.2.2.1 j).1)
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (h.2.2.2 e).1)

/-- The optimal LP value `P.lpOptVal` is bounded above by `P.milpObj x y` for every LP-feasible pair
`(x, y)`. -/
theorem lpOptVal_le_milpObj {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsLPFeasible x y) :
    P.lpOptVal ≤ P.milpObj x y := by
  rw [lpOptVal_def]
  exact csInf_le ⟨0, by rintro _ ⟨⟨_, _⟩, h', rfl⟩; exact h'.milpObj_nonneg⟩ ⟨(x, y), h, rfl⟩

/-- Every feasible SCP-CS instance attains its continuous LP relaxation optimum on some LP-feasible
pair `(x, y)`. -/
theorem exists_isLPOptimal {P : ConflictSetCover U N} (h : P.HasCover) :
    ∃ x y, P.IsLPOptimal x y := by
  obtain ⟨J, hJ⟩ := h
  let z₀ : (N ⊕ P.activeConflicts) → ℝ := Sum.elim (coverIndicator J) (P.conflictIndicator J)
  have hz₀ : z₀ ∈ P.lpPolytope :=
    (isSetCover_iff_isMilpFeasible_indicator.mp hJ).isLPFeasible
  have hcont : Continuous (fun z : (N ⊕ P.activeConflicts) → ℝ ↦
      P.milpObj (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    Continuous.add
      (f := fun z : (N ⊕ P.activeConflicts) → ℝ ↦ ∑ j : N, (P.cost j : ℝ) * z (Sum.inl j))
      (g := fun z : (N ⊕ P.activeConflicts) → ℝ ↦
        ∑ e : P.activeConflicts, (P.conflictCost e.1 : ℝ) * z (Sum.inr e))
      (continuous_sum_finset _ fun j _ ↦ continuous_const.mul (continuous_apply (Sum.inl j)))
      (continuous_sum_finset _ fun e _ ↦ continuous_const.mul (continuous_apply (Sum.inr e)))
  obtain ⟨z, hz, hmin⟩ := P.isCompact_lpPolytope.exists_isMinOn ⟨z₀, hz₀⟩ hcont.continuousOn
  exact ⟨z ∘ Sum.inl, z ∘ Sum.inr, hz, fun x' y' hfeas' ↦
    @hmin (Sum.elim x' y') hfeas'⟩

/-- Every LP-optimal solution `(x, y)` achieves objective value `P.lpOptVal`. -/
theorem IsLPOptimal.milpObj_eq_lpOptVal {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsLPOptimal x y) :
    P.milpObj x y = P.lpOptVal := by
  refine le_antisymm ?_ (lpOptVal_le_milpObj h.1)
  rw [lpOptVal_def]
  exact le_csInf ⟨P.milpObj x y, ⟨(x, y), h.1, rfl⟩⟩
    (by rintro _ ⟨⟨x', y'⟩, h', rfl⟩; exact h.2 x' y' h')

/-- Every LP-optimal solution `(x, y)` yields `P.milpObj x y` as a valid lower bound on `P`. -/
theorem IsLPOptimal.isValidLowerBound {P : ConflictSetCover U N} {x : N → ℝ}
    {y : P.activeConflicts → ℝ} (h : P.IsLPOptimal x y) :
    P.IsValidLowerBound (P.milpObj x y) := fun J hJ ↦ by
  rw [← P.milpObj_indicator_eq_totalCost J]
  exact h.2 _ _ (isSetCover_iff_isMilpFeasible_indicator.mp hJ).isLPFeasible

/-- For any feasible SCP-CS instance, `P.lpOptVal` is a valid lower bound on all set covers. -/
theorem isValidLowerBound_lpOptVal {P : ConflictSetCover U N} (h : P.HasCover) :
    P.IsValidLowerBound P.lpOptVal := by
  obtain ⟨x, y, hopt⟩ := exists_isLPOptimal h
  exact hopt.milpObj_eq_lpOptVal ▸ hopt.isValidLowerBound

/-- Weak LP-to-IP duality: for any feasible SCP-CS instance, `P.lpOptVal ≤ P.optTotalCost`. -/
theorem lpOptVal_le_optTotalCost {P : ConflictSetCover U N} (h : P.HasCover) :
    P.lpOptVal ≤ (P.optTotalCost : ℝ) :=
  (isValidLowerBound_lpOptVal h).le_optTotalCost h

/-- Monotonicity of `lpOptVal` under pointwise domination of subset costs and off-diagonal conflict
costs on instances sharing the same subset family. -/
theorem lpOptVal_le_of_le {P₁ P₂ : ConflictSetCover U N} (h₁ : P₁.HasCover)
    (hs : P₁.subset = P₂.subset) (hc : P₁.cost ≤ P₂.cost)
    (hd : ∀ e, ¬ e.IsDiag → P₁.conflictCost e ≤ P₂.conflictCost e) :
    P₁.lpOptVal ≤ P₂.lpOptVal := by
  have h₂ : P₂.HasCover := let ⟨J, hJ⟩ := h₁; ((isSetCover_congr hs).mp hJ).hasCover
  obtain ⟨x, y₂, hopt₂⟩ := exists_isLPOptimal h₂
  have hsub : P₁.activeConflicts ⊆ P₂.activeConflicts := fun e he ↦ by
    rw [mem_activeConflicts_iff] at he ⊢
    exact ⟨he.1, lt_of_lt_of_le he.2 (hd e he.1)⟩
  let y₁ : P₁.activeConflicts → ℝ := fun e ↦ y₂ ⟨e.1, hsub e.2⟩
  have hfeas₁ : P₁.IsLPFeasible x y₁ :=
    ⟨fun k ↦ by rw [coveringIndices_congr hs k]; exact hopt₂.1.1 k,
      fun e ↦ hopt₂.1.2.1 ⟨e.1, hsub e.2⟩, hopt₂.1.2.2.1, fun e ↦ hopt₂.1.2.2.2 ⟨e.1, hsub e.2⟩⟩
  calc
    P₁.lpOptVal ≤ P₁.milpObj x y₁ := lpOptVal_le_milpObj hfeas₁
    _ ≤ P₂.milpObj x y₂ := by
      rw [milpObj_def, milpObj_def]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc j)) (hopt₂.1.2.2.1 j).1) ?_
      let emb : P₁.activeConflicts ↪ P₂.activeConflicts :=
        ⟨fun e ↦ ⟨e.1, hsub e.2⟩, fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq)⟩
      calc
        (∑ e : P₁.activeConflicts, (P₁.conflictCost e.1 : ℝ) * y₁ e)
          ≤ ∑ e : P₁.activeConflicts, (P₂.conflictCost e.1 : ℝ) * y₂ (emb e) :=
            Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (hd e.1 (not_isDiag_of_mem_activeConflicts e.2)))
              (hopt₂.1.2.2.2 (emb e)).1
        _ = ∑ e ∈ Finset.univ.map emb, (P₂.conflictCost e.1 : ℝ) * y₂ e := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ e : P₂.activeConflicts, (P₂.conflictCost e.1 : ℝ) * y₂ e :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (hopt₂.1.2.2.2 e).1
    _ = P₂.lpOptVal := hopt₂.milpObj_eq_lpOptVal

/-- If every universe element belongs to at least two candidate subsets, then `P` admits a set
cover. -/
theorem hasCover_of_two_covered {P : ConflictSetCover U N}
    (h2 : ∀ k : U, 2 ≤ (P.coveringIndices k).card) : P.HasCover := by
  refine hasCover_iff_isSetCover_univ.mpr fun k ↦ ?_
  have hk := h2 k
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (P.coveringIndices k).card)
  exact ⟨j, Finset.mem_univ j, mem_coveringIndices_iff.mp hj⟩

/-- Half-integral conflict annihilation: when every element `k : U` is covered by at least two
candidate subsets, setting `x ≡ 1 / 2` and `y ≡ 0` is LP-feasible and yields
`P.lpOptVal ≤ (∑ j : N, P.cost j) / 2`, completely independent of the conflict costs. -/
theorem lpOptVal_le_half_sum_cost_of_two_covered {P : ConflictSetCover U N}
    (h2 : ∀ k : U, 2 ≤ (P.coveringIndices k).card) :
    P.IsLPFeasible (fun _ ↦ (1 / 2 : ℝ)) 0 ∧
      P.lpOptVal ≤ (∑ j : N, (P.cost j : ℝ)) / 2 := by
  have hfeas : P.IsLPFeasible (fun _ ↦ (1 / 2 : ℝ)) 0 := by
    refine ⟨fun k ↦ ?_, fun e ↦ ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    · have hk : (2 : ℝ) ≤ ((P.coveringIndices k).card : ℝ) := by exact_mod_cast h2 k
      have hsum : (∑ _ ∈ P.coveringIndices k, (1 / 2 : ℝ)) =
          ((P.coveringIndices k).card : ℝ) * (1 / 2) := by simp [nsmul_eq_mul]
      rw [hsum]; linarith
    · rw [pairSum_const]; norm_num
  refine ⟨hfeas, (lpOptVal_le_milpObj hfeas).trans ?_⟩
  rw [milpObj_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
  linarith

end LPRelaxation

end ConflictSetCover

/-! ### 5. Non-optimal slack witness and parametric triangle integrality-gap family -/

/-- Non-optimal MILP-feasible slack witness on `fig1Instance 1 1`: because the compact MILP omits
the upper Fortet inequalities $y_{ij} \le x_i, x_j$, there exist feasible `(x, y)` and an active
conflict `e` with `y e = 1` and `pairProd x e.1 = 0`. -/
theorem exists_isMilpFeasible_ne_pairProd_fig1Instance :
    ∃ (x : Fin 6 → ℝ) (y : (fig1Instance 1 1).activeConflicts → ℝ)
      (e : (fig1Instance 1 1).activeConflicts),
      (fig1Instance 1 1).IsMilpFeasible x y ∧ y e = 1 ∧ pairProd x e.1 = 0 := by
  have he₀_mem : s((0 : Fin 6), (1 : Fin 6)) ∈ (fig1Instance 1 1).activeConflicts := by
    rw [ConflictSetCover.mk_mem_activeConflicts_iff]
    refine ⟨by decide, ?_⟩
    change 0 < (if (s((0 : Fin 6), (1 : Fin 6))).IsDiag then 0 else
      1 * pairInterCard fig1Subset s(0, 1))
    decide
  let x : Fin 6 → ℝ := coverIndicator fig1OptSelection
  let y : (fig1Instance 1 1).activeConflicts → ℝ := fun _ ↦ 1
  have hfeas₀ :=
    ConflictSetCover.isSetCover_iff_isMilpFeasible_indicator.mp (isSetCover_fig1OptSelection 1 1)
  have hfeas : (fig1Instance 1 1).IsMilpFeasible x y := by
    refine ⟨hfeas₀.1, fun e ↦ ?_, hfeas₀.2.2.1, fun _ ↦ isBinary_one⟩
    have h2 := pairSum_le_two (fun j ↦ (hfeas₀.2.2.1 j).le_one) e.1
    change pairSum x e.1 - 1 ≤ 1; linarith
  have hx1 : x 1 = 0 := coverIndicator_of_notMem (by decide : (1 : Fin 6) ∉ fig1OptSelection)
  exact ⟨x, y, ⟨s(0, 1), he₀_mem⟩, hfeas, rfl, by simp [pairProd_mk, hx1]⟩

/-- Parametric three-element, three-subset triangle SCP-CS instance (`0 ↦ {0, 1}`, `1 ↦ {1, 2}`,
`2 ↦ {0, 2}`) with unit subset costs and uniform off-diagonal conflict penalty `γ : ℕ`. -/
def trianglePenaltyInstance (γ : ℕ) : ConflictSetCover (Fin 3) (Fin 3) where
  subset
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  cost := fun _ ↦ 1
  conflictCost := fun e ↦ if e.IsDiag then 0 else γ

private lemma coveringIndices_trianglePenaltyInstance (γ : ℕ) :
    (trianglePenaltyInstance γ).coveringIndices 0 = {0, 2} ∧
      (trianglePenaltyInstance γ).coveringIndices 1 = {0, 1} ∧
      (trianglePenaltyInstance γ).coveringIndices 2 = {1, 2} := by
  refine ⟨?_, ?_, ?_⟩ <;> { ext j; fin_cases j <;> simp [trianglePenaltyInstance] }

private lemma two_le_card_coveringIndices_trianglePenaltyInstance (γ : ℕ) (k : Fin 3) :
    2 ≤ ((trianglePenaltyInstance γ).coveringIndices k).card := by
  obtain ⟨h0, h1, h2⟩ := coveringIndices_trianglePenaltyInstance γ
  match k with
  | 0 => rw [h0]; decide
  | 1 => rw [h1]; decide
  | 2 => rw [h2]; decide

/-- For every conflict penalty `γ : ℕ`, the continuous LP relaxation of `trianglePenaltyInstance γ`
has optimal value `3 / 2`, achieved at `x ≡ 1 / 2` and `y ≡ 0`. -/
@[simp] theorem lpOptVal_trianglePenaltyInstance (γ : ℕ) :
    (trianglePenaltyInstance γ).lpOptVal = 3 / 2 := by
  have h2 := two_le_card_coveringIndices_trianglePenaltyInstance γ
  have hle : (trianglePenaltyInstance γ).lpOptVal ≤ 3 / 2 := by
    simpa [trianglePenaltyInstance] using
      (ConflictSetCover.lpOptVal_le_half_sum_cost_of_two_covered h2).2
  obtain ⟨x, y, hopt⟩ :=
    ConflictSetCover.exists_isLPOptimal (ConflictSetCover.hasCover_of_two_covered h2)
  obtain ⟨hi0, hi1, hi2⟩ := coveringIndices_trianglePenaltyInstance γ
  refine le_antisymm hle ?_
  rw [← hopt.milpObj_eq_lpOptVal, ConflictSetCover.milpObj_def]
  have hc0 : 1 ≤ x 0 + x 2 := by
    have h := hopt.1.1 0; rwa [hi0, Finset.sum_pair (by decide)] at h
  have hc1 : 1 ≤ x 0 + x 1 := by
    have h := hopt.1.1 1; rwa [hi1, Finset.sum_pair (by decide)] at h
  have hc2 : 1 ≤ x 1 + x 2 := by
    have h := hopt.1.1 2; rwa [hi2, Finset.sum_pair (by decide)] at h
  have hx_sum : (∑ j : Fin 3, ((trianglePenaltyInstance γ).cost j : ℝ) * x j) =
      x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]; simp [trianglePenaltyInstance]
  have hy_nonneg :
      0 ≤ ∑ e : (trianglePenaltyInstance γ).activeConflicts,
        ((trianglePenaltyInstance γ).conflictCost e.1 : ℝ) * y e :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (hopt.1.2.2.2 e).1
  rw [hx_sum]; linarith

private lemma isSetCover_pair_trianglePenaltyInstance (γ : ℕ) :
    (trianglePenaltyInstance γ).IsSetCover ({0, 1} : Finset (Fin 3)) := by
  change ∀ k : Fin 3, ∃ j ∈ ({0, 1} : Finset (Fin 3)), k ∈ (trianglePenaltyInstance 0).subset j
  decide

private lemma not_isSetCover_card_le_one_trianglePenaltyInstance (γ : ℕ) :
    ∀ J : Finset (Fin 3), J.card ≤ 1 → ¬ (trianglePenaltyInstance γ).IsSetCover J := by
  change ∀ J : Finset (Fin 3), J.card ≤ 1 →
    ¬ ∀ k : Fin 3, ∃ j ∈ J, k ∈ (trianglePenaltyInstance 0).subset j
  decide

/-- For every conflict penalty `γ : ℕ`, the integer optimal total cost of
`trianglePenaltyInstance γ` equals `2 + γ`, exhibiting an arbitrarily large integrality gap
`(2 + γ) / (3 / 2)` relative to its constant LP value `3 / 2`. -/
@[simp] theorem optTotalCost_trianglePenaltyInstance (γ : ℕ) :
    (trianglePenaltyInstance γ).optTotalCost = 2 + γ := by
  have htot₀ : (trianglePenaltyInstance γ).totalCost ({0, 1} : Finset (Fin 3)) = 2 + γ := by
    rw [ConflictSetCover.totalCost_def, ConflictSetCover.conflictPenalty_pair _ (by decide),
      ConflictSetCover.coverCost_def, Finset.sum_pair (by decide)]
    simp [trianglePenaltyInstance]
  have hopt₀ : (trianglePenaltyInstance γ).IsOptimalCover ({0, 1} : Finset (Fin 3)) := by
    refine ⟨isSetCover_pair_trianglePenaltyInstance γ, fun J hJ ↦ ?_⟩
    have hcard : 2 ≤ J.card := by
      by_contra hlt
      exact not_isSetCover_card_le_one_trianglePenaltyInstance γ J (by omega) hJ
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ J :=
      Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
    have hpen : γ ≤ (trianglePenaltyInstance γ).conflictPenalty J := by
      calc
        γ = (trianglePenaltyInstance γ).conflictPenalty ({i, j} : Finset (Fin 3)) := by
            rw [ConflictSetCover.conflictPenalty_pair _ hij]; simp [trianglePenaltyInstance, hij]
        _ ≤ (trianglePenaltyInstance γ).conflictPenalty J :=
            (trianglePenaltyInstance γ).conflictPenalty_mono hsub
    have hcov_cost : 2 ≤ (trianglePenaltyInstance γ).coverCost J := by
      simpa [ConflictSetCover.coverCost_def, trianglePenaltyInstance] using hcard
    rw [htot₀, ConflictSetCover.totalCost_def]; omega
  exact hopt₀.totalCost_eq_optTotalCost.symm.trans htot₀

end Papers.arxiv_2504_14506
