module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Dahye Han, Yang Wang,
   "Extreme Strong Branching for QCQPs", arXiv:2510.20650 (v1), https://arxiv.org/abs/2510.20650v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2510_20650.Algorithm
public import Papers.arxiv_2510_20650.QCQP

/-!
# Concrete QCQP Verifications, Trajectory Analysis, and Counterexamples

This module formalizes under standard Lean axioms concrete convex-geometric verifications,
re-convexification contrast theorems, compiled-source discrepancy counterexamples, and a
multi-variable indefinite bipartite bilinear non-vacuity witness for Santanu S. Dey, Dahye Han,
and Yang Wang, *"Extreme Strong Branching for QCQPs"* (`arXiv:2510.20650v1`):

1. **Naive half-space splitting versus re-convexified spatial relaxations**: Proves that without
   re-convexifying child relaxations (`R_k ∩ leftHalfspace i α` and `R_k ∩ rightHalfspace i α`),
   `min (objL ... α) (objR ... α) = minVal (linearObj c) R_k`, forcing at least one child to yield
   zero dual-bound improvement over a finite parent bound `objp` and clamping one factor of the
   product branching score to `ε`, in contrast to rebuilt McCormick child relaxations where both
   children strictly improve simultaneously.
2. **Projected McCormick relaxations for linear-objective QCQPs (`QCQP.mccormickProjSet`)**:
   Projects `P.mccormickLiftedSet lb ub` onto the decision space `Fin n → ℝ`, establishing
   convexity, compactness, relaxation validity on branched half-spaces, and exact optimal-value
   agreement with `P.mccormickMinVal lb ub` whenever `P.Q0 = 0`.
3. **Exact McCormick verification of the Figure 1 binary-search trajectory (`fig1QCQP`)**:
   Constructs an explicit quadratically constrained instance on `[0, 1] × [-7, 0]` whose rebuilt
   McCormick LP relaxations reproduce all four left iterations (`1/2, 1/4, 3/8, 5/16`), all four
   right iterations (`1/2, 3/4, 5/8, 9/16`), tightened coordinate interval `[1/4, 5/8]`, candidate
   sets `B_L = {5/16, 3/8, 1/2}` and `B_R = {1/2, 9/16}`, opposite-side cache-miss sets
   `B_L \ B_R = {5/16, 3/8}` and `B_R \ B_L = {9/16}`, and unique maximum-score selection
   `(some 0, 1/2, 14)`.
4. **Genuine-carrier counterexamples for both compiled-source discrepancies**:
   * *Section 2.1 right-child notation discrepancy*: On `fig1QCQP`, all left-child McCormick
     relaxations over `Set.Icc 0 1` are nonempty and compact, yet the left-branch objective is not
     monotonically non-decreasing (`not_monotoneOn_fig1_left_mccormick`), whereas the right-branch
     objective is monotone (`monotone_fig1_right_mccormick`).
   * *Algorithm 1 transposed bound-argument discrepancy*: Running `extremeStrongBranchingLiteral`
     on `fig1QCQP` produces inverted bounds `lbTight 0 = 5/8 > 1/4 = ubTight 0`, an empty variable
     box `boxSet outLit.lbTight outLit.ubTight = ∅`, and cuts off the unique global minimizer
     `fig1Opt`, whereas `extremeStrongBranching` preserves `fig1Opt` in the tightened feasible set.
5. **Indefinite multi-variable bipartite bilinear witness (`bbpWitnessQCQP`)**: Constructs a
   two-variable bipartite bilinear QCQP with an indefinite quadratic objective matrix
   (`¬ PosSemidef` for both `Q0` and `-Q0`), active bilinear objective and constraint matrices,
   strict root McCormick relaxation gap, strict bilateral midpoint dual-bound gains, strict
   optimality-gap reduction, and simultaneous satisfaction of all hypotheses of
   `extremeStrongBranching_unpruned_complete`.

## Main declarations

* `Papers.arxiv_2510_20650.min_objL_objR_inter_eq_parent`,
  `Papers.arxiv_2510_20650.branchingScore_inter_clamped_of_minVal_eq_coe`: naive half-space
  splitting identity and single-sided score clamping without re-convexification.
* `Papers.arxiv_2510_20650.QCQP.mccormickProjSet`,
  `Papers.arxiv_2510_20650.minVal_mccormickProjSet_eq`: projected decision-space McCormick
  relaxation for linear-objective QCQPs.
* `Papers.arxiv_2510_20650.fig1QCQP`,
  `Papers.arxiv_2510_20650.fig1_variable0_trajectory`,
  `Papers.arxiv_2510_20650.fig1_extremeStrongBranching_complete`: exact McCormick realization of
  the four-step bidirectional binary-search trajectory, cache-miss sets, and winning selection.
* `Papers.arxiv_2510_20650.not_monotoneOn_fig1_left_mccormick`,
  `Papers.arxiv_2510_20650.fig1_literal_bounds_inverted_and_cuts_off_minimizer`: compiling
  genuine-carrier counterexamples for the two compiled-source discrepancies.
* `Papers.arxiv_2510_20650.bbpWitnessQCQP`,
  `Papers.arxiv_2510_20650.bbpWitnessQCQP_indefinite_and_bipartite`,
  `Papers.arxiv_2510_20650.bbpWitnessQCQP_bilateral_gain_and_gap_reduction`,
  `Papers.arxiv_2510_20650.bbpWitnessQCQP_extremeStrongBranching_nonvacuous`: indefinite
  two-variable bipartite bilinear QCQP benchmark and joint non-vacuity verification.

## Source correspondence

* Section 2 preamble & Section 2.3 (`main_arxiv.tex`,
  lines 108–110, 199–206): `min_objL_objR_inter_eq_parent`,
  `objL_inter_eq_parent_or_objR_inter_eq_parent`,
  `branchingScore_inter_clamped_of_minVal_eq_coe`.
* Section 2.1–2.3 & Figure 1 (`\label{section:binary_search}`,
  lines 114–316): `QCQP.mccormickProjSet`, `fig1QCQP`, `fig1_minObjVal_and_unique_minimizer`,
  `fig1_variable0_trajectory`, `fig1_opposite_side_cache_misses`,
  `fig1_extremeStrongBranching_complete`.
* Section 3 & Section 4 (`\label{eq:general_qcqp}`, lines 320–375): `bbpWitnessQCQP`,
  `bbpWitnessQCQP_indefinite_and_bipartite`,
  `bbpWitnessQCQP_bilateral_gain_and_gap_reduction`,
  `bbpWitnessQCQP_extremeStrongBranching_nonvacuous`.

## Formalization Notes

* Section 2.1 (`\label{section:binary_search}`, `main_arxiv.tex` line 122) writes `R_k(x_i ≤ α)` in
  place of `R_k(x_i ≥ α)` in the display defining `obj_R(α)` just before asserting that `obj_R(α)`
  is monotonically non-decreasing; `not_monotoneOn_fig1_left_mccormick` witnesses on the nonempty
  compact McCormick relaxations of `fig1QCQP` that the `x_i ≤ α` child value strictly decreases
  between `α = 1/4` and `α = 1/2`, whereas `monotone_fig1_right_mccormick` confirms monotonicity of
  the `x_i ≥ α` child value.
* Algorithm 1 (`\label{algo:extreme_branch}`, `main_arxiv.tex` lines 143 and 145) passes
  `\overline{ub}_i` to the left (`≤`) search and `\overline{lb}_i` to the right (`≥`) search;
  `fig1_literal_bounds_inverted_and_cuts_off_minimizer` shows on `fig1QCQP` that this literal
  wiring yields `lbTight 0 = 5/8 > 1/4 = ubTight 0`, collapsing `boxSet` to `∅` and excluding the
  unique global minimizer `fig1Opt`, whereas the repaired `extremeStrongBranching` retains
  `fig1Opt` inside `[1/4, 5/8] × [-7, -35/16]`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20650

/-! ### Naive half-space splitting versus re-convexified child relaxations -/

/-- Without re-convexifying child relaxations, intersecting a single parent relaxation `R_k` with
`leftHalfspace i α` and `rightHalfspace i α` preserves the parent optimal value as the minimum of
the two child values. -/
theorem min_objL_objR_inter_eq_parent {n : ℕ} (R_k : Set (Fin n → ℝ)) (i : Fin n)
    (c : Fin n → ℝ) (α : ℝ) :
    min (objL (fun β ↦ R_k ∩ leftHalfspace i β) c α)
        (objR (fun β ↦ R_k ∩ rightHalfspace i β) c α) =
      minVal (linearObj c) R_k := by
  rw [objL_apply, objR_apply, ← minVal_split_branch]

/-- Under naive half-space intersection of a fixed relaxation `R_k`, at least one of the two child
subproblems achieves the exact same optimal value as the parent relaxation `R_k`. -/
theorem objL_inter_eq_parent_or_objR_inter_eq_parent {n : ℕ} (R_k : Set (Fin n → ℝ)) (i : Fin n)
    (c : Fin n → ℝ) (α : ℝ) :
    objL (fun β ↦ R_k ∩ leftHalfspace i β) c α = minVal (linearObj c) R_k ∨
      objR (fun β ↦ R_k ∩ rightHalfspace i β) c α = minVal (linearObj c) R_k := by
  have hMin := min_objL_objR_inter_eq_parent R_k i c α
  rcases min_choice
      (objL (fun β ↦ R_k ∩ leftHalfspace i β) c α)
      (objR (fun β ↦ R_k ∩ rightHalfspace i β) c α) with hL | hR
  · exact Or.inl (hL.symm.trans hMin)
  · exact Or.inr (hR.symm.trans hMin)

/-- When `minVal (linearObj c) R_k = (objp : EReal)`, `0 < ε`, and both naive half-space children
have finite optimal values `vL` and `vR`, at least one child achieves zero bound gain (`vL = objp`
or `vR = objp`), clamping one factor of `branchingScoreReal` to the floor `ε`. -/
theorem branchingScore_inter_clamped_of_minVal_eq_coe {n : ℕ} {R_k : Set (Fin n → ℝ)}
    {i : Fin n} {c : Fin n → ℝ} {α objp ε vL vR : ℝ} (hε : 0 < ε)
    (hParent : minVal (linearObj c) R_k = (objp : EReal))
    (hL : objL (fun β ↦ R_k ∩ leftHalfspace i β) c α = (vL : EReal))
    (hR : objR (fun β ↦ R_k ∩ rightHalfspace i β) c α = (vR : EReal)) :
    (vL = objp ∧ branchingScoreReal objp ε vL vR = ε * max (vR - objp) ε) ∨
      (vR = objp ∧ branchingScoreReal objp ε vL vR = max (vL - objp) ε * ε) := by
  rcases objL_inter_eq_parent_or_objR_inter_eq_parent R_k i c α with hEqL | hEqR
  · left
    have hvL : vL = objp := EReal.coe_injective (hL.symm.trans (hEqL.trans hParent))
    refine ⟨hvL, ?_⟩
    rw [branchingScoreReal_def, hvL, sub_self, max_eq_right hε.le]
  · right
    have hvR : vR = objp := EReal.coe_injective (hR.symm.trans (hEqR.trans hParent))
    refine ⟨hvR, ?_⟩
    rw [branchingScoreReal_def, hvR, sub_self, max_eq_right hε.le]

/-! ### Projected decision-space McCormick relaxations for linear-objective QCQPs -/

/-- Decision-space projection `Prod.fst '' P.mccormickLiftedSet lb ub` of the lifted McCormick LP
polyhedron onto `Fin n → ℝ`. -/
def QCQP.mccormickProjSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Prod.fst '' P.mccormickLiftedSet lb ub

/-- Unfolding equation for `QCQP.mccormickProjSet`. -/
theorem QCQP.mccormickProjSet_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.mccormickProjSet lb ub = Prod.fst '' P.mccormickLiftedSet lb ub :=
  rfl

/-- Membership characterization for `P.mccormickProjSet lb ub`. -/
@[simp, grind =]
theorem mem_mccormickProjSet_iff {n m : ℕ} {P : QCQP n m} {lb ub x : Fin n → ℝ} :
    x ∈ P.mccormickProjSet lb ub ↔ ∃ W, (x, W) ∈ P.mccormickLiftedSet lb ub := by
  rw [QCQP.mccormickProjSet_def]
  simp

/-- Convexity of the projected McCormick polyhedron `P.mccormickProjSet lb ub`. -/
theorem convex_mccormickProjSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Convex ℝ (P.mccormickProjSet lb ub) :=
  (convex_mccormickLiftedSet P lb ub).linear_image (LinearMap.fst ℝ (Fin n → ℝ) _)

/-- Compactness of the projected McCormick polyhedron `P.mccormickProjSet lb ub`. -/
theorem isCompact_mccormickProjSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    IsCompact (P.mccormickProjSet lb ub) :=
  (isCompact_mccormickLiftedSet P lb ub).image continuous_fst

/-- Every QCQP-feasible vector `x ∈ P.feasibleSet lb ub` belongs to `P.mccormickProjSet lb ub`. -/
theorem feasibleSet_subset_mccormickProjSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.feasibleSet lb ub ⊆ P.mccormickProjSet lb ub :=
  fun _ hx ↦ mem_mccormickProjSet_iff.mpr ⟨outerProd _, mem_mccormickLiftedSet_outerProd hx⟩

/-- Left-branch relaxation inclusion for `QCQP.mccormickProjSet`. -/
theorem feasibleSet_inter_leftHalfspace_subset_mccormickProjSet {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    P.feasibleSet lb ub ∩ leftHalfspace i α ⊆
      P.mccormickProjSet lb (branchUpperBound ub i α) := by
  rw [feasibleSet_inter_leftHalfspace_eq]
  exact feasibleSet_subset_mccormickProjSet P lb (branchUpperBound ub i α)

/-- Right-branch relaxation inclusion for `QCQP.mccormickProjSet`. -/
theorem feasibleSet_inter_rightHalfspace_subset_mccormickProjSet {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    P.feasibleSet lb ub ∩ rightHalfspace i α ⊆
      P.mccormickProjSet (branchLowerBound lb i α) ub := by
  rw [feasibleSet_inter_rightHalfspace_eq]
  exact feasibleSet_subset_mccormickProjSet P (branchLowerBound lb i α) ub

/-- When a QCQP has a purely linear objective (`P.Q0 = 0`), minimizing `linearObj P.p0` over
`P.mccormickProjSet lb ub` equals the lifted McCormick LP optimal value
`P.mccormickMinVal lb ub`. -/
theorem minVal_mccormickProjSet_eq {n m : ℕ} (P : QCQP n m) (hQ0 : P.Q0 = 0)
    (lb ub : Fin n → ℝ) :
    minVal (linearObj P.p0) (P.mccormickProjSet lb ub) = P.mccormickMinVal lb ub := by
  rw [QCQP.mccormickProjSet_def, minVal_image, QCQP.mccormickMinVal_def]
  refine minVal_congr fun xw _ ↦ ?_
  rw [Function.comp_apply, linearObj_def, QCQP.mccormickObj_def, linQuadFun_def, hQ0]
  simp

/-! ### Exact McCormick verification of the bidirectional binary-search trajectory -/

/-- Two-variable quadratically constrained instance minimizing `x 1` subject to
`16 * (x 0) ^ 2 - 14 * x 0 - x 1 ≤ 0`, realizing the four-iteration left and right binary-search
pruning and candidate-generation trajectory on `x 0 ∈ [0, 1]`. -/
def fig1QCQP : QCQP 2 1 where
  Q0 := 0
  p0 := fun i ↦ if i = 1 then 1 else 0
  Q := fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 16 else 0
  p := fun _ i ↦ if i = 0 then -14 else -1
  r := fun _ ↦ 0

/-- Initial lower-bound vector `(0, -7)` for `fig1QCQP`. -/
def fig1Lb : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -7

/-- Initial upper-bound vector `(1, 0)` for `fig1QCQP`. -/
def fig1Ub : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

/-- Tree incumbent upper bound `-21 / 8` for `fig1QCQP`. -/
noncomputable def fig1ObjUb : ℝ := -21 / 8

/-- Root McCormick LP optimal value `-7` for `fig1QCQP` on `[fig1Lb, fig1Ub]`. -/
def fig1Objp : ℝ := -7

/-- Positive stability floor `1 / 100` for product branching scores on `fig1QCQP`. -/
noncomputable def fig1Eps : ℝ := 1 / 100

/-- Unique global minimizer `(7 / 16, -49 / 16)` of `fig1QCQP` on `[fig1Lb, fig1Ub]`. -/
noncomputable def fig1Opt : Fin 2 → ℝ := fun i ↦ if i = 0 then 7 / 16 else -49 / 16

/-- Feasible incumbent `(3 / 8, -3)` certifying `fig1QCQP.obj fig1Inc ≤ fig1ObjUb`. -/
noncomputable def fig1Inc : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 8 else -3

/-- Rebuilt left-child McCormick relaxations `fig1QCQP.mccormickProjSet` for each coordinate `i`
and threshold `α`. -/
def fig1LeftRelax (i : Fin 2) (α : ℝ) : Set (Fin 2 → ℝ) :=
  fig1QCQP.mccormickProjSet fig1Lb (branchUpperBound fig1Ub i α)

/-- Rebuilt right-child McCormick relaxations `fig1QCQP.mccormickProjSet` for each coordinate `i`
and threshold `α`. -/
def fig1RightRelax (i : Fin 2) (α : ℝ) : Set (Fin 2 → ℝ) :=
  fig1QCQP.mccormickProjSet (branchLowerBound fig1Lb i α) fig1Ub

/-- Unfolding equation for `fig1LeftRelax`. -/
theorem fig1LeftRelax_def (i : Fin 2) (α : ℝ) :
    fig1LeftRelax i α = fig1QCQP.mccormickProjSet fig1Lb (branchUpperBound fig1Ub i α) := rfl

/-- Unfolding equation for `fig1RightRelax`. -/
theorem fig1RightRelax_def (i : Fin 2) (α : ℝ) :
    fig1RightRelax i α = fig1QCQP.mccormickProjSet (branchLowerBound fig1Lb i α) fig1Ub := rfl

private def updateW00 (x : Fin 2 → ℝ) (w00 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then w00 else x i * x j

private theorem inMcCormickEnvelope_updateW00 {lb ub x : Fin 2 → ℝ} {w00 : ℝ}
    (hx : x ∈ boxSet lb ub)
    (h1 : 0 ≤ w00 - lb 0 * x 0 - lb 0 * x 0 + lb 0 * lb 0)
    (h2 : w00 - ub 0 * x 0 - lb 0 * x 0 + lb 0 * ub 0 ≤ 0)
    (h4 : 0 ≤ w00 - ub 0 * x 0 - ub 0 * x 0 + ub 0 * ub 0) :
    InMcCormickEnvelope lb ub x (updateW00 x w00) := by
  rw [inMcCormickEnvelope_iff]
  intro i j
  by_cases hij : i = 0 ∧ j = 0
  · rcases hij with ⟨rfl, rfl⟩
    simp only [updateW00, Matrix.of_apply, and_self, ↓reduceIte]
    exact ⟨h1, h2, by linarith, h4⟩
  · have hout := (inMcCormickEnvelope_iff.mp (inMcCormickEnvelope_outerProd hx)) i j
    simp only [outerProd_apply] at hout
    simpa only [updateW00, Matrix.of_apply, hij, ↓reduceIte] using hout

private theorem fig1_obj_eq (x : Fin 2 → ℝ) : fig1QCQP.obj x = x 1 := by
  rw [QCQP.obj_def, quadFun_eq_sum]
  simp [dotProduct, fig1QCQP]

private theorem fig1_linearObj_eq (x : Fin 2 → ℝ) : linearObj fig1QCQP.p0 x = x 1 := by
  rw [linearObj_def]
  simp [dotProduct, fig1QCQP]

private theorem fig1_mccormickObj_eq (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    fig1QCQP.mccormickObj (x, W) = x 1 := by
  rw [QCQP.mccormickObj_def, linQuadFun_def]
  simp [dotProduct, fig1QCQP]

private theorem fig1_linQuadFun_con0 (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    linQuadFun (fig1QCQP.Q 0) (fig1QCQP.p 0) x W = 16 * W 0 0 - 14 * x 0 - x 1 := by
  rw [linQuadFun_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, dotProduct, fig1QCQP]
  ring

private theorem fig1_constraintVal_eq (x : Fin 2 → ℝ) :
    fig1QCQP.constraintVal 0 x = 16 * x 0 ^ 2 - 14 * x 0 - x 1 := by
  rw [QCQP.constraintVal_def, ← linQuadFun_outerProd, fig1_linQuadFun_con0, outerProd_apply]
  ring

/-- `fig1Opt` is the unique global minimizer of `fig1QCQP` on `[fig1Lb, fig1Ub]`, attaining exact
optimal value `-49 / 16`, while `fig1Inc` is a feasible incumbent below `fig1ObjUb = -21 / 8`. -/
theorem fig1_minObjVal_and_unique_minimizer :
    fig1Opt ∈ fig1QCQP.feasibleSet fig1Lb fig1Ub ∧
    IsMinOn fig1QCQP.obj (fig1QCQP.feasibleSet fig1Lb fig1Ub) fig1Opt ∧
    (∀ x ∈ fig1QCQP.feasibleSet fig1Lb fig1Ub, fig1QCQP.obj x ≤ fig1QCQP.obj fig1Opt →
      x = fig1Opt) ∧
    fig1QCQP.minObjVal fig1Lb fig1Ub = ((-49 / 16 : ℝ) : EReal) ∧
    fig1Inc ∈ fig1QCQP.feasibleSet fig1Lb fig1Ub ∧
    fig1QCQP.obj fig1Inc ≤ fig1ObjUb := by
  have hOptMem : fig1Opt ∈ fig1QCQP.feasibleSet fig1Lb fig1Ub := by
    rw [mem_feasibleSet_iff, mem_boxSet_iff]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp [fig1Opt, fig1Lb, fig1Ub] <;> norm_num
    · rw [Subsingleton.elim k 0, fig1_constraintVal_eq]
      simp [fig1Opt, fig1QCQP]
      norm_num
  have hMin : IsMinOn fig1QCQP.obj (fig1QCQP.feasibleSet fig1Lb fig1Ub) fig1Opt := by
    intro x hx
    change fig1QCQP.obj fig1Opt ≤ fig1QCQP.obj x
    rw [mem_feasibleSet_iff] at hx
    have hcon := hx.2 0
    rw [fig1_constraintVal_eq] at hcon
    change 16 * x 0 ^ 2 - 14 * x 0 - x 1 ≤ 0 at hcon
    rw [fig1_obj_eq, fig1_obj_eq]
    simp only [fig1Opt, one_ne_zero, ↓reduceIte]
    nlinarith [sq_nonneg (4 * x 0 - 7 / 4)]
  refine ⟨hOptMem, hMin, fun x hx hle ↦ ?_, ?_, ?_, ?_⟩
  · rw [mem_feasibleSet_iff] at hx
    have hcon := hx.2 0
    rw [fig1_constraintVal_eq] at hcon
    change 16 * x 0 ^ 2 - 14 * x 0 - x 1 ≤ 0 at hcon
    rw [fig1_obj_eq, fig1_obj_eq] at hle
    simp only [fig1Opt, one_ne_zero, ↓reduceIte] at hle
    have hsq : (4 * x 0 - 7 / 4) ^ 2 ≤ 0 := by nlinarith
    have hx0 : x 0 = 7 / 16 := by nlinarith [sq_nonneg (4 * x 0 - 7 / 4)]
    have hx1 : x 1 = -49 / 16 := by rw [hx0] at hcon; linarith
    ext i
    fin_cases i
    · simpa [fig1Opt] using hx0
    · simpa [fig1Opt] using hx1
  · rw [QCQP.minObjVal_def, minVal_eq_coe_of_isMinOn hOptMem hMin, fig1_obj_eq]
    simp [fig1Opt]
  · rw [mem_feasibleSet_iff, mem_boxSet_iff]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp [fig1Inc, fig1Lb, fig1Ub] <;> norm_num
    · rw [Subsingleton.elim k 0, fig1_constraintVal_eq]
      simp [fig1Inc, fig1QCQP]
      norm_num
  · rw [fig1_obj_eq]
    simp [fig1Inc, fig1ObjUb]
    norm_num

private theorem fig1_left_val_of_ge {α : ℝ} (hlo : 7 / 16 ≤ α) (hhi : α ≤ 1) :
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 α) = ((-7 * α : ℝ) : EReal) := by
  rw [fig1LeftRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hub0 : branchUpperBound fig1Ub 0 α 0 = α := by
    rw [branchUpperBound_same]; simp [fig1Ub, min_eq_right hhi]
  have hub1 : branchUpperBound fig1Ub 0 α 1 = 0 := by
    rw [branchUpperBound_ne fig1Ub (by decide) α]; simp [fig1Ub]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then α / 2 else -7 * α
    have hbox : xw ∈ boxSet fig1Lb (branchUpperBound fig1Ub 0 α) := by
      rw [mem_boxSet_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, fig1Lb, ↓reduceIte, hub0, xw]
        exact ⟨by linarith, by linarith⟩
      · simp only [Fin.mk_one, fig1Lb, one_ne_zero, ↓reduceIte, hub1, xw]
        exact ⟨by linarith, by linarith⟩
    have hW : InMcCormickEnvelope fig1Lb (branchUpperBound fig1Ub 0 α) xw (updateW00 xw 0) :=
      inMcCormickEnvelope_updateW00 hbox
        (by simp [fig1Lb])
        (by simp only [fig1Lb, ↓reduceIte, hub0, xw]; nlinarith)
        (by simp only [hub0, xw, ↓reduceIte]; linarith)
    have hmem : (xw, updateW00 xw 0) ∈
        fig1QCQP.mccormickLiftedSet fig1Lb (branchUpperBound fig1Ub 0 α) := by
      rw [mem_mccormickLiftedSet_iff]
      refine ⟨hbox, hW, fun k ↦ ?_⟩
      rw [Subsingleton.elim k 0, fig1_linQuadFun_con0]
      simp only [updateW00, Matrix.of_apply, and_self, ↓reduceIte, xw, one_ne_zero, fig1QCQP]
      linarith
    calc
      fig1QCQP.mccormickMinVal fig1Lb (branchUpperBound fig1Ub 0 α)
          ≤ (fig1QCQP.mccormickObj (xw, updateW00 xw 0) : EReal) := by
            rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
      _ = ((-7 * α : ℝ) : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    obtain ⟨_, hW, hcon⟩ := hmem
    obtain ⟨h1, _, _, h4⟩ := (inMcCormickEnvelope_iff.mp hW) 0 0
    simp only [fig1Lb, ↓reduceIte, hub0] at h1 h4
    have hc := hcon 0
    rw [fig1_linQuadFun_con0] at hc
    change 16 * W 0 0 - 14 * x 0 - x 1 ≤ 0 at hc
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    rcases le_total (x 0) (α / 2) with hxle | hxge
    · linarith
    · nlinarith

private theorem fig1_left_val_of_le {α : ℝ} (hlo : 0 ≤ α) (hhi : α ≤ 7 / 16) :
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 α) =
      ((16 * α ^ 2 - 14 * α : ℝ) : EReal) := by
  rw [fig1LeftRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hub0 : branchUpperBound fig1Ub 0 α 0 = α := by
    rw [branchUpperBound_same]
    simp [fig1Ub, min_eq_right (hhi.trans (by norm_num : (7 / 16 : ℝ) ≤ 1))]
  have hub1 : branchUpperBound fig1Ub 0 α 1 = 0 := by
    rw [branchUpperBound_ne fig1Ub (by decide) α]; simp [fig1Ub]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then α else 16 * α ^ 2 - 14 * α
    have hfeas : xw ∈ fig1QCQP.feasibleSet fig1Lb (branchUpperBound fig1Ub 0 α) := by
      rw [mem_feasibleSet_iff, mem_boxSet_iff]
      refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, fig1Lb, ↓reduceIte, hub0, xw]
          exact ⟨hlo, le_rfl⟩
        · simp only [Fin.mk_one, fig1Lb, one_ne_zero, ↓reduceIte, hub1, xw]
          exact ⟨by nlinarith [sq_nonneg (4 * α - 7 / 4)], by nlinarith⟩
      · rw [Subsingleton.elim k 0, fig1_constraintVal_eq]
        simp only [xw, ↓reduceIte, one_ne_zero, fig1QCQP]
        linarith
    calc
      fig1QCQP.mccormickMinVal fig1Lb (branchUpperBound fig1Ub 0 α)
          ≤ (fig1QCQP.mccormickObj (xw, outerProd xw) : EReal) := by
            rw [QCQP.mccormickMinVal_def]
            exact minVal_le_of_mem (mem_mccormickLiftedSet_outerProd hfeas)
      _ = ((16 * α ^ 2 - 14 * α : ℝ) : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    obtain ⟨hbox, hW, hcon⟩ := hmem
    have hx0 : x 0 ≤ α := hub0 ▸ ((mem_boxSet_iff.mp hbox) 0).2
    obtain ⟨_, _, _, h4⟩ := (inMcCormickEnvelope_iff.mp hW) 0 0
    simp only [hub0] at h4
    have hc := hcon 0
    rw [fig1_linQuadFun_con0] at hc
    change 16 * W 0 0 - 14 * x 0 - x 1 ≤ 0 at hc
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    nlinarith

private theorem fig1_right_val_of_ge {α : ℝ} (hlo : 7 / 16 ≤ α) (hhi : α ≤ 7 / 8) :
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 α) =
      ((16 * α ^ 2 - 14 * α : ℝ) : EReal) := by
  rw [fig1RightRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hlb0 : branchLowerBound fig1Lb 0 α 0 = α := by
    rw [branchLowerBound_same]
    simp [fig1Lb, max_eq_right ((by norm_num : (0 : ℝ) ≤ 7 / 16).trans hlo)]
  have hlb1 : branchLowerBound fig1Lb 0 α 1 = -7 := by
    rw [branchLowerBound_ne fig1Lb (by decide) α]; simp [fig1Lb]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then α else 16 * α ^ 2 - 14 * α
    have hfeas : xw ∈ fig1QCQP.feasibleSet (branchLowerBound fig1Lb 0 α) fig1Ub := by
      rw [mem_feasibleSet_iff, mem_boxSet_iff]
      refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, hlb0, fig1Ub, ↓reduceIte, xw]
          exact ⟨le_rfl, hhi.trans (by norm_num)⟩
        · simp only [Fin.mk_one, hlb1, fig1Ub, one_ne_zero, ↓reduceIte, xw]
          exact ⟨by nlinarith [sq_nonneg (4 * α - 7 / 4)], by nlinarith⟩
      · rw [Subsingleton.elim k 0, fig1_constraintVal_eq]
        simp only [xw, ↓reduceIte, one_ne_zero, fig1QCQP]
        linarith
    calc
      fig1QCQP.mccormickMinVal (branchLowerBound fig1Lb 0 α) fig1Ub
          ≤ (fig1QCQP.mccormickObj (xw, outerProd xw) : EReal) := by
            rw [QCQP.mccormickMinVal_def]
            exact minVal_le_of_mem (mem_mccormickLiftedSet_outerProd hfeas)
      _ = ((16 * α ^ 2 - 14 * α : ℝ) : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    obtain ⟨hbox, hW, hcon⟩ := hmem
    have hx0 : α ≤ x 0 := hlb0 ▸ ((mem_boxSet_iff.mp hbox) 0).1
    obtain ⟨h1, _, _, _⟩ := (inMcCormickEnvelope_iff.mp hW) 0 0
    simp only [hlb0] at h1
    have hc := hcon 0
    rw [fig1_linQuadFun_con0] at hc
    change 16 * W 0 0 - 14 * x 0 - x 1 ≤ 0 at hc
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    nlinarith

private theorem fig1_right_val_of_le {α : ℝ} (hlo : 0 ≤ α) (hhi : α ≤ 7 / 16) :
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 α) = ((9 * α - 7 : ℝ) : EReal) := by
  rw [fig1RightRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hlb0 : branchLowerBound fig1Lb 0 α 0 = α := by
    rw [branchLowerBound_same]; simp [fig1Lb, max_eq_right hlo]
  have hlb1 : branchLowerBound fig1Lb 0 α 1 = -7 := by
    rw [branchLowerBound_ne fig1Lb (by decide) α]; simp [fig1Lb]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then (α + 1) / 2 else 9 * α - 7
    have hbox : xw ∈ boxSet (branchLowerBound fig1Lb 0 α) fig1Ub := by
      rw [mem_boxSet_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, hlb0, fig1Ub, ↓reduceIte, xw]
        exact ⟨by linarith, by linarith⟩
      · simp only [Fin.mk_one, hlb1, fig1Ub, one_ne_zero, ↓reduceIte, xw]
        exact ⟨by linarith, by linarith⟩
    have hW : InMcCormickEnvelope (branchLowerBound fig1Lb 0 α) fig1Ub xw (updateW00 xw α) :=
      inMcCormickEnvelope_updateW00 hbox
        (by simp only [hlb0, xw, ↓reduceIte]; ring_nf; linarith)
        (by simp only [hlb0, fig1Ub, xw, ↓reduceIte]; nlinarith [sq_nonneg (1 - α)])
        (by simp only [fig1Ub, xw, ↓reduceIte]; ring_nf; linarith)
    have hmem : (xw, updateW00 xw α) ∈
        fig1QCQP.mccormickLiftedSet (branchLowerBound fig1Lb 0 α) fig1Ub := by
      rw [mem_mccormickLiftedSet_iff]
      refine ⟨hbox, hW, fun k ↦ ?_⟩
      rw [Subsingleton.elim k 0, fig1_linQuadFun_con0]
      simp only [updateW00, Matrix.of_apply, and_self, ↓reduceIte, xw, one_ne_zero, fig1QCQP]
      linarith
    calc
      fig1QCQP.mccormickMinVal (branchLowerBound fig1Lb 0 α) fig1Ub
          ≤ (fig1QCQP.mccormickObj (xw, updateW00 xw α) : EReal) := by
            rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
      _ = ((9 * α - 7 : ℝ) : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    obtain ⟨_, hW, hcon⟩ := hmem
    obtain ⟨h1, _, _, h4⟩ := (inMcCormickEnvelope_iff.mp hW) 0 0
    simp only [hlb0, fig1Ub, ↓reduceIte] at h1 h4
    have hc := hcon 0
    rw [fig1_linQuadFun_con0] at hc
    change 16 * W 0 0 - 14 * x 0 - x 1 ≤ 0 at hc
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    rcases le_total (x 0) ((α + 1) / 2) with hxle | hxge
    · nlinarith
    · linarith

private theorem fig1_coord1_left_val {α : ℝ} (hlo : -7 ≤ α) :
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 1 α) = ((-7 : ℝ) : EReal) := by
  rw [fig1LeftRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hub0 : branchUpperBound fig1Ub 1 α 0 = 1 := by
    rw [branchUpperBound_ne fig1Ub (by decide) α]; simp [fig1Ub]
  have hub1 : branchUpperBound fig1Ub 1 α 1 = min 0 α := by
    rw [branchUpperBound_same]; simp [fig1Ub]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else -7
    have hbox : xw ∈ boxSet fig1Lb (branchUpperBound fig1Ub 1 α) := by
      rw [mem_boxSet_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, fig1Lb, ↓reduceIte, hub0, xw]
        norm_num
      · simp only [Fin.mk_one, fig1Lb, one_ne_zero, ↓reduceIte, hub1, xw]
        exact ⟨le_rfl, le_min (by norm_num) hlo⟩
    have hW : InMcCormickEnvelope fig1Lb (branchUpperBound fig1Ub 1 α) xw (updateW00 xw 0) :=
      inMcCormickEnvelope_updateW00 hbox
        (by simp [fig1Lb])
        (by simp [fig1Lb, hub0, xw])
        (by simp only [hub0, xw, ↓reduceIte]; norm_num)
    have hmem : (xw, updateW00 xw 0) ∈
        fig1QCQP.mccormickLiftedSet fig1Lb (branchUpperBound fig1Ub 1 α) := by
      rw [mem_mccormickLiftedSet_iff]
      refine ⟨hbox, hW, fun k ↦ ?_⟩
      rw [Subsingleton.elim k 0, fig1_linQuadFun_con0]
      simp only [updateW00, Matrix.of_apply, and_self, ↓reduceIte, xw, one_ne_zero, fig1QCQP]
      norm_num
    calc
      fig1QCQP.mccormickMinVal fig1Lb (branchUpperBound fig1Ub 1 α)
          ≤ (fig1QCQP.mccormickObj (xw, updateW00 xw 0) : EReal) := by
            rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
      _ = ((-7 : ℝ) : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    have hx1 : -7 ≤ x 1 := by simpa [fig1Lb] using ((mem_boxSet_iff.mp hmem.1) 1).1
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    exact hx1

private theorem fig1_coord1_right_val {α : ℝ} (hlo : -7 ≤ α) (hhi : α ≤ 0) :
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 1 α) = (α : EReal) := by
  rw [fig1RightRelax_def, minVal_mccormickProjSet_eq fig1QCQP rfl]
  have hlb0 : branchLowerBound fig1Lb 1 α 0 = 0 := by
    rw [branchLowerBound_ne fig1Lb (by decide) α]; simp [fig1Lb]
  have hlb1 : branchLowerBound fig1Lb 1 α 1 = α := by
    rw [branchLowerBound_same]; simp [fig1Lb, max_eq_right hlo]
  apply le_antisymm
  · let xw : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else α
    have hbox : xw ∈ boxSet (branchLowerBound fig1Lb 1 α) fig1Ub := by
      rw [mem_boxSet_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, hlb0, fig1Ub, ↓reduceIte, xw]
        norm_num
      · simp only [Fin.mk_one, hlb1, fig1Ub, one_ne_zero, ↓reduceIte, xw]
        exact ⟨le_rfl, hhi⟩
    have hW : InMcCormickEnvelope (branchLowerBound fig1Lb 1 α) fig1Ub xw (updateW00 xw 0) :=
      inMcCormickEnvelope_updateW00 hbox
        (by simp [hlb0])
        (by simp [hlb0, fig1Ub, xw])
        (by simp only [fig1Ub, xw, ↓reduceIte]; norm_num)
    have hmem : (xw, updateW00 xw 0) ∈
        fig1QCQP.mccormickLiftedSet (branchLowerBound fig1Lb 1 α) fig1Ub := by
      rw [mem_mccormickLiftedSet_iff]
      refine ⟨hbox, hW, fun k ↦ ?_⟩
      rw [Subsingleton.elim k 0, fig1_linQuadFun_con0]
      simp only [updateW00, Matrix.of_apply, and_self, ↓reduceIte, xw, one_ne_zero, fig1QCQP]
      linarith
    calc
      fig1QCQP.mccormickMinVal (branchLowerBound fig1Lb 1 α) fig1Ub
          ≤ (fig1QCQP.mccormickObj (xw, updateW00 xw 0) : EReal) := by
            rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
      _ = (α : EReal) := by rw [fig1_mccormickObj_eq]; simp [xw]
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hmem
    rw [mem_mccormickLiftedSet_iff] at hmem
    have hx1 : α ≤ x 1 := hlb1 ▸ ((mem_boxSet_iff.mp hmem.1) 1).1
    rw [fig1_mccormickObj_eq, EReal.coe_le_coe_iff]
    exact hx1

/-- Root McCormick LP dual bound `fig1Objp = -7` of `fig1QCQP` on `[fig1Lb, fig1Ub]`, exhibiting a
strict relaxation gap below the true optimal value `-49 / 16`. -/
theorem fig1_root_mccormickMinVal :
    fig1QCQP.mccormickMinVal fig1Lb fig1Ub = ((fig1Objp : ℝ) : EReal) := by
  have hubEq : branchUpperBound fig1Ub 0 1 = fig1Ub := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, branchUpperBound_same]; simp [fig1Ub]
    · rw [Fin.mk_one, branchUpperBound_ne fig1Ub (by decide) 1]
  rw [← minVal_mccormickProjSet_eq fig1QCQP rfl, ← hubEq, ← fig1LeftRelax_def,
    fig1_left_val_of_ge (by norm_num) le_rfl]
  simp [fig1Objp]

private theorem step_fields_pruned {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb m : ℝ) (s : BinarySearchState) (hm : midpointVal s = m)
    (hPrune : (objUb : EReal) < minVal (linearObj c) (R_side m)) :
    (binarySearchStep R_side c objUb s).p1 = m ∧
    (binarySearchStep R_side c objUb s).p2 = s.p2 ∧
    (binarySearchStep R_side c objUb s).bBar = m ∧
    (binarySearchStep R_side c objUb s).candidates = s.candidates := by
  rw [binarySearchStep_of_pruned (hm ▸ hPrune), hm]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem step_fields_unpruned {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb m : ℝ) (s : BinarySearchState) (hm : midpointVal s = m)
    (hUnpruned : minVal (linearObj c) (R_side m) ≤ (objUb : EReal)) :
    (binarySearchStep R_side c objUb s).p1 = s.p1 ∧
    (binarySearchStep R_side c objUb s).p2 = m ∧
    (binarySearchStep R_side c objUb s).bBar = s.bBar ∧
    (binarySearchStep R_side c objUb s).candidates = insert m s.candidates := by
  rw [binarySearchStep_of_unpruned (hm ▸ hUnpruned), hm]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fig1_left0_vals :
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 (1 / 2)) = ((-7 / 2 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 (1 / 4)) = ((-5 / 2 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 (3 / 8)) = ((-3 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 (5 / 16)) = ((-45 / 16 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1LeftRelax 0 (9 / 16)) = ((-63 / 16 : ℝ) : EReal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fig1_left_val_of_ge (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_left_val_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_left_val_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_left_val_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_left_val_of_ge (by norm_num) (by norm_num)]; norm_num

private theorem fig1_right0_vals :
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (1 / 2)) = ((-3 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (3 / 4)) = ((-3 / 2 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (5 / 8)) = ((-5 / 2 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (9 / 16)) = ((-45 / 16 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (5 / 16)) = ((-67 / 16 : ℝ) : EReal) ∧
    minVal (linearObj fig1QCQP.p0) (fig1RightRelax 0 (3 / 8)) = ((-29 / 8 : ℝ) : EReal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fig1_right_val_of_ge (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_right_val_of_ge (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_right_val_of_ge (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_right_val_of_ge (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_right_val_of_le (by norm_num) (by norm_num)]; norm_num
  · rw [fig1_right_val_of_le (by norm_num) (by norm_num)]; norm_num

private theorem fig1_left_iter4_any_bBar (b₀ : ℝ) :
    let s := binarySearchIter (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb 4
      ⟨0, 1, b₀, ∅, fun _ ↦ none⟩
    s.p1 = 1 / 4 ∧ s.p2 = 5 / 16 ∧ s.bBar = 1 / 4 ∧
      s.candidates = ({5 / 16, 3 / 8, 1 / 2} : Finset ℝ) := by
  obtain ⟨v12, v14, v38, v516, _⟩ := fig1_left0_vals
  set s0 : BinarySearchState := ⟨0, 1, b₀, ∅, fun _ ↦ none⟩
  set s1 := binarySearchStep (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb s0
  have h1 := step_fields_unpruned (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb (1 / 2) s0
    (by rw [midpointVal_mk]; norm_num)
    (by rw [v12]; change ((-7 / 2 : ℝ) : EReal) ≤ ((-21 / 8 : ℝ) : EReal); norm_cast)
  set s2 := binarySearchStep (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb s1
  have h2 := step_fields_pruned (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb (1 / 4) s1
    (by rw [midpointVal_def, h1.1, h1.2.1]; change (0 + (1 / 2 : ℝ)) / 2 = 1 / 4; norm_num)
    (by rw [v14]; change ((-21 / 8 : ℝ) : EReal) < ((-5 / 2 : ℝ) : EReal); norm_cast)
  set s3 := binarySearchStep (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb s2
  have h3 := step_fields_unpruned (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb (3 / 8) s2
    (by rw [midpointVal_def, h2.1, h2.2.1, h1.2.1]; norm_num)
    (by rw [v38]; change ((-3 : ℝ) : EReal) ≤ ((-21 / 8 : ℝ) : EReal); norm_cast)
  set s4 := binarySearchStep (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb s3
  have h4 := step_fields_unpruned (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb (5 / 16) s3
    (by rw [midpointVal_def, h3.1, h2.1, h3.2.1]; norm_num)
    (by rw [v516]; change ((-45 / 16 : ℝ) : EReal) ≤ ((-21 / 8 : ℝ) : EReal); norm_cast)
  change s4.p1 = 1 / 4 ∧ s4.p2 = 5 / 16 ∧ s4.bBar = 1 / 4 ∧
    s4.candidates = {5 / 16, 3 / 8, 1 / 2}
  refine ⟨h4.1.trans (h3.1.trans h2.1), h4.2.1, h4.2.2.1.trans (h3.2.2.1.trans h2.2.2.1), ?_⟩
  rw [h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2]
  rfl

private theorem fig1_right_iter4_any_bBar (b₀ : ℝ) :
    let s := binarySearchIter (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb 4
      ⟨1, 0, b₀, ∅, fun _ ↦ none⟩
    s.p1 = 5 / 8 ∧ s.p2 = 9 / 16 ∧ s.bBar = 5 / 8 ∧
      s.candidates = ({1 / 2, 9 / 16} : Finset ℝ) := by
  obtain ⟨v12, v34, v58, v916, _, _⟩ := fig1_right0_vals
  set r0 : BinarySearchState := ⟨1, 0, b₀, ∅, fun _ ↦ none⟩
  set r1 := binarySearchStep (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb r0
  have h1 := step_fields_unpruned (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb (1 / 2) r0
    (by rw [midpointVal_mk]; norm_num)
    (by rw [v12]; change ((-3 : ℝ) : EReal) ≤ ((-21 / 8 : ℝ) : EReal); norm_cast)
  set r2 := binarySearchStep (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb r1
  have h2 := step_fields_pruned (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb (3 / 4) r1
    (by rw [midpointVal_def, h1.1, h1.2.1]; change (1 + (1 / 2 : ℝ)) / 2 = 3 / 4; norm_num)
    (by rw [v34]; change ((-21 / 8 : ℝ) : EReal) < ((-3 / 2 : ℝ) : EReal); norm_cast)
  set r3 := binarySearchStep (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb r2
  have h3 := step_fields_pruned (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb (5 / 8) r2
    (by rw [midpointVal_def, h2.1, h2.2.1, h1.2.1]; norm_num)
    (by rw [v58]; change ((-21 / 8 : ℝ) : EReal) < ((-5 / 2 : ℝ) : EReal); norm_cast)
  set r4 := binarySearchStep (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb r3
  have h4 := step_fields_unpruned (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb (9 / 16) r3
    (by rw [midpointVal_def, h3.1, h3.2.1, h2.2.1, h1.2.1]; norm_num)
    (by rw [v916]; change ((-45 / 16 : ℝ) : EReal) ≤ ((-21 / 8 : ℝ) : EReal); norm_cast)
  change r4.p1 = 5 / 8 ∧ r4.p2 = 9 / 16 ∧ r4.bBar = 5 / 8 ∧
    r4.candidates = {1 / 2, 9 / 16}
  refine ⟨h4.1.trans h3.1, h4.2.1, h4.2.2.1.trans h3.2.2.1, ?_⟩
  rw [h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2]
  ext α
  simp only [r0, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
  exact or_comm

/-- Four-iteration directional binary search on coordinate `0` of `fig1QCQP` tightens `[0, 1]` to
`[1 / 4, 5 / 8]` and generates left candidate set `{5 / 16, 3 / 8, 1 / 2}`, right candidate set
`{1 / 2, 9 / 16}`, and combined candidate set `{5 / 16, 3 / 8, 1 / 2, 9 / 16}`. -/
theorem fig1_variable0_trajectory :
    let res := runVariableSearch fig1LeftRelax fig1RightRelax fig1QCQP.p0 fig1ObjUb 4
      fig1Lb fig1Ub 0
    res.lbTight = 1 / 4 ∧
    res.ubTight = 5 / 8 ∧
    res.leftState.candidates = ({5 / 16, 3 / 8, 1 / 2} : Finset ℝ) ∧
    res.rightState.candidates = ({1 / 2, 9 / 16} : Finset ℝ) ∧
    res.candidatePoints = ({5 / 16, 3 / 8, 1 / 2, 9 / 16} : Finset ℝ) := by
  intro res
  have hL : res.leftState =
      binarySearchIter (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb 4 ⟨0, 1, 0, ∅, fun _ ↦ none⟩ := by
    rw [runVariableSearch_leftState, initLeftState_def]; simp [fig1Lb, fig1Ub]
  have hR : res.rightState =
      binarySearchIter (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb 4 ⟨1, 0, 1, ∅, fun _ ↦ none⟩ := by
    rw [runVariableSearch_rightState, initRightState_def]; simp [fig1Lb, fig1Ub]
  have hLf := fig1_left_iter4_any_bBar 0
  have hRf := fig1_right_iter4_any_bBar 1
  have hCandL : res.leftState.candidates = {5 / 16, 3 / 8, 1 / 2} := hL ▸ hLf.2.2.2
  have hCandR : res.rightState.candidates = {1 / 2, 9 / 16} := hR ▸ hRf.2.2.2
  refine ⟨?_, ?_, hCandL, hCandR, ?_⟩
  · rw [runVariableSearch_lbTight]
    change res.leftState.bBar = 1 / 4
    exact hL ▸ hLf.2.2.1
  · rw [runVariableSearch_ubTight]
    change res.rightState.bBar = 5 / 8
    exact hR ▸ hRf.2.2.1
  · rw [VariableSearchResult.candidatePoints_def, hCandL, hCandR]
    ext α
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Opposite-side cache misses and midpoint cache reuse on coordinate `0` of `fig1QCQP`:
`5 / 16` and `3 / 8` require right-child solves (`rightState.cache α = none`), `9 / 16` requires a
left-child solve (`leftState.cache (9 / 16) = none`), and `1 / 2` is cached in both dictionaries. -/
theorem fig1_opposite_side_cache_misses :
    let res := runVariableSearch fig1LeftRelax fig1RightRelax fig1QCQP.p0 fig1ObjUb 4
      fig1Lb fig1Ub 0
    res.leftState.candidates \ res.rightState.candidates = ({5 / 16, 3 / 8} : Finset ℝ) ∧
    res.rightState.candidates \ res.leftState.candidates = ({9 / 16} : Finset ℝ) ∧
    res.leftState.candidates ∩ res.rightState.candidates = ({1 / 2} : Finset ℝ) ∧
    res.leftState.cache (9 / 16) = none ∧
    res.rightState.cache (5 / 16) = none ∧
    res.rightState.cache (3 / 8) = none ∧
    res.leftState.cache (1 / 2) = some ((-7 / 2 : ℝ) : EReal) ∧
    res.rightState.cache (1 / 2) = some ((-3 : ℝ) : EReal) := by
  intro res
  obtain ⟨_, _, hCandL, hCandR, _⟩ := fig1_variable0_trajectory
  have hDomL := (binarySearchIter_cache_sound (fig1LeftRelax 0) fig1QCQP.p0 fig1ObjUb 4
    (initLeftState_candidates (fig1Lb 0) (fig1Ub 0))
    (initLeftState_cache (fig1Lb 0) (fig1Ub 0))).2
  have hDomR := (binarySearchIter_cache_sound (fig1RightRelax 0) fig1QCQP.p0 fig1ObjUb 4
    (initRightState_candidates (fig1Lb 0) (fig1Ub 0))
    (initRightState_cache (fig1Lb 0) (fig1Ub 0))).2
  have hHitL := (binarySearchIter_mem_candidates_cache_eq (fig1LeftRelax 0) fig1QCQP.p0
    fig1ObjUb 4 (initLeftState_candidates (fig1Lb 0) (fig1Ub 0))
    (initLeftState_cache (fig1Lb 0) (fig1Ub 0))
    (α := 1 / 2) (by rw [← runVariableSearch_leftState, hCandL]; simp)).1
  have hHitR := (binarySearchIter_mem_candidates_cache_eq (fig1RightRelax 0) fig1QCQP.p0
    fig1ObjUb 4 (initRightState_candidates (fig1Lb 0) (fig1Ub 0))
    (initRightState_cache (fig1Lb 0) (fig1Ub 0))
    (α := 1 / 2) (by rw [← runVariableSearch_rightState, hCandR]; simp)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCandL, hCandR]
    ext α; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Or.inl rfl) hnot
    · rintro (rfl | rfl) <;> refine ⟨by simp, ?_⟩ <;> norm_num
  · rw [hCandL, hCandR]
    ext α; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · exact absurd (Or.inr (Or.inr rfl)) hnot
      · rfl
    · rintro rfl; refine ⟨Or.inr rfl, ?_⟩; norm_num
  · rw [hCandL, hCandR]
    ext α; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · rfl
      · norm_num at *
    · rintro rfl; simp
  · rw [runVariableSearch_leftState, ← Option.not_isSome_iff_eq_none, ← hDomL,
      ← runVariableSearch_leftState, hCandL]
    norm_num
  · rw [runVariableSearch_rightState, ← Option.not_isSome_iff_eq_none, ← hDomR,
      ← runVariableSearch_rightState, hCandR]
    norm_num
  · rw [runVariableSearch_rightState, ← Option.not_isSome_iff_eq_none, ← hDomR,
      ← runVariableSearch_rightState, hCandR]
    norm_num
  · rw [runVariableSearch_leftState, hHitL, fig1_left0_vals.1]
  · rw [runVariableSearch_rightState, hHitR, fig1_right0_vals.1]

/-- Complete node-level verification of `extremeStrongBranching` on `fig1QCQP`: coordinate `0` is
tightened to `[1 / 4, 5 / 8]`, and candidate `(some 0, 1 / 2)` wins uniquely across all variables
and explored thresholds with exact product score `14`. -/
theorem fig1_extremeStrongBranching_complete :
    let out := extremeStrongBranching fig1LeftRelax fig1RightRelax fig1QCQP.p0
      fig1ObjUb fig1Objp fig1Eps 4 fig1Lb fig1Ub
    out.lbTight 0 = 1 / 4 ∧
    out.ubTight 0 = 5 / 8 ∧
    out.selection = ⟨some 0, 1 / 2, (14 : EReal)⟩ ∧
    fig1Opt ∈ fig1QCQP.feasibleSet out.lbTight out.ubTight := by
  intro out
  obtain ⟨hlb0, hub0, _, _, hCand0⟩ := fig1_variable0_trajectory
  obtain ⟨hOptFeas, hOptMin, _, _, hIncFeas, hIncUb⟩ := fig1_minObjVal_and_unique_minimizer
  have hRelaxL : ∀ i α,
      fig1QCQP.feasibleSet fig1Lb fig1Ub ∩ leftHalfspace i α ⊆ fig1LeftRelax i α :=
    fun i α ↦ feasibleSet_inter_leftHalfspace_subset_mccormickProjSet fig1QCQP fig1Lb fig1Ub i α
  have hRelaxR : ∀ i α,
      fig1QCQP.feasibleSet fig1Lb fig1Ub ∩ rightHalfspace i α ⊆ fig1RightRelax i α :=
    fun i α ↦ feasibleSet_inter_rightHalfspace_subset_mccormickProjSet fig1QCQP fig1Lb fig1Ub i α
  have hOptUb : linearObj fig1QCQP.p0 fig1Opt ≤ fig1ObjUb := by
    rw [fig1_linearObj_eq, ← fig1_obj_eq fig1Opt]
    exact (hOptMin hIncFeas).trans hIncUb
  have hSound := extremeStrongBranching_bounds_sound (objUb := fig1ObjUb) fig1Objp fig1Eps 4
    hRelaxL hRelaxR hOptFeas (mem_boxSet_iff.mp hOptFeas.1) hOptUb
  have hCandNonempty : ∃ i,
      (runVariableSearch fig1LeftRelax fig1RightRelax fig1QCQP.p0 fig1ObjUb 4
        fig1Lb fig1Ub i).candidatePoints.Nonempty :=
    ⟨0, 1 / 2, by rw [hCand0]; simp⟩
  have hε : 0 < fig1Eps := by rw [fig1Eps]; norm_num
  obtain ⟨iStar, hVar, hAlphaMem, hScoreEq, _, hDom⟩ :=
    extremeStrongBranching_score_maximal fig1LeftRelax fig1RightRelax fig1QCQP.p0
      fig1ObjUb fig1Objp 4 fig1Lb fig1Ub hε hCandNonempty
  change out.selection.varIdx = some iStar at hVar
  change out.selection.alpha ∈
    (runVariableSearch fig1LeftRelax fig1RightRelax fig1QCQP.p0 fig1ObjUb 4
      fig1Lb fig1Ub iStar).candidatePoints at hAlphaMem
  change out.selection.score = branchingScore fig1Objp fig1Eps
    (objL (fig1LeftRelax iStar) fig1QCQP.p0 out.selection.alpha)
    (objR (fig1RightRelax iStar) fig1QCQP.p0 out.selection.alpha) at hScoreEq
  have h14 : ((14 : ℝ) : EReal) = (14 : EReal) := by norm_cast
  have hScore12 : branchingScore fig1Objp fig1Eps
      (objL (fig1LeftRelax 0) fig1QCQP.p0 (1 / 2))
      (objR (fig1RightRelax 0) fig1QCQP.p0 (1 / 2)) = ((14 : ℝ) : EReal) := by
    rw [objL_apply, objR_apply, fig1_left0_vals.1, fig1_right0_vals.1, branchingScore_coe]
    congr 1
    rw [branchingScoreReal_def, fig1Objp, fig1Eps]
    norm_num
  have hGe14 : ((14 : ℝ) : EReal) ≤ out.selection.score :=
    hScore12 ▸ hDom 0 (1 / 2) (by rw [hCand0]; simp)
  have hiStar : iStar = 0 := by
    fin_cases iStar
    · rfl
    · exfalso
      simp only [Fin.mk_one] at hAlphaMem hScoreEq
      have hIcc := runVariableSearch_candidates_mem_Icc fig1LeftRelax fig1RightRelax fig1QCQP.p0
        fig1ObjUb 4 (i := 1) (by simp [fig1Lb, fig1Ub]) out.selection.alpha hAlphaMem
      simp only [Set.mem_Icc, fig1Lb, fig1Ub, one_ne_zero, ↓reduceIte] at hIcc
      have hSc1 : out.selection.score < ((14 : ℝ) : EReal) := by
        rw [hScoreEq, objL_apply, objR_apply, fig1_coord1_left_val hIcc.1,
          fig1_coord1_right_val hIcc.1 hIcc.2, branchingScore_coe, EReal.coe_lt_coe_iff,
          branchingScoreReal_def, fig1Objp, fig1Eps]
        have hmax1 : max ((-7 : ℝ) - -7) (1 / 100) = 1 / 100 := by norm_num
        have hmax2 : max (out.selection.alpha - -7) (1 / 100) ≤ 7 :=
          max_le (by linarith [hIcc.2]) (by norm_num)
        rw [hmax1]
        linarith
      exact hSc1.not_ge hGe14
  subst hiStar
  rw [hCand0] at hAlphaMem
  have hAlphaEq : out.selection.alpha = 1 / 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAlphaMem
    rcases hAlphaMem with hα | hα | hα | hα
    · exfalso
      have hlt : out.selection.score < ((14 : ℝ) : EReal) := by
        rw [hScoreEq, hα, objL_apply, objR_apply, fig1_left0_vals.2.2.2.1,
          fig1_right0_vals.2.2.2.2.1, branchingScore_coe, EReal.coe_lt_coe_iff,
          branchingScoreReal_def, fig1Objp, fig1Eps]
        norm_num
      exact hlt.not_ge hGe14
    · exfalso
      have hlt : out.selection.score < ((14 : ℝ) : EReal) := by
        rw [hScoreEq, hα, objL_apply, objR_apply, fig1_left0_vals.2.2.1,
          fig1_right0_vals.2.2.2.2.2, branchingScore_coe, EReal.coe_lt_coe_iff,
          branchingScoreReal_def, fig1Objp, fig1Eps]
        norm_num
      exact hlt.not_ge hGe14
    · exact hα
    · exfalso
      have hlt : out.selection.score < ((14 : ℝ) : EReal) := by
        rw [hScoreEq, hα, objL_apply, objR_apply, fig1_left0_vals.2.2.2.2,
          fig1_right0_vals.2.2.2.1, branchingScore_coe, EReal.coe_lt_coe_iff,
          branchingScoreReal_def, fig1Objp, fig1Eps]
        norm_num
      exact hlt.not_ge hGe14
  have hScoreFinal : out.selection.score = (14 : EReal) := by
    rw [hScoreEq, hAlphaEq, hScore12, h14]
  refine ⟨by rw [extremeStrongBranching_lbTight, hlb0],
    by rw [extremeStrongBranching_ubTight, hub0],
    BranchSelection.ext hVar hAlphaEq hScoreFinal, ?_⟩
  rw [mem_feasibleSet_iff, mem_boxSet_iff]
  exact ⟨fun i ↦ (hSound i).1, hOptFeas.2⟩

/-! ### Genuine-carrier counterexamples for compiled-source discrepancies -/

/-- Genuine-carrier counterexample on `fig1QCQP` showing that although every left-child McCormick
relaxation on `Set.Icc 0 1` is nonempty, convex, and compact, the left-branch (`x 0 ≤ α`) objective
is not monotonically non-decreasing (`objL (1 / 4) = -5 / 2 > -7 / 2 = objL (1 / 2)`). -/
theorem not_monotoneOn_fig1_left_mccormick :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (fig1LeftRelax 0 α).Nonempty) ∧
    (∀ α, Convex ℝ (fig1LeftRelax 0 α) ∧ IsCompact (fig1LeftRelax 0 α)) ∧
    ¬ MonotoneOn (objL (fig1LeftRelax 0) fig1QCQP.p0) (Set.Icc 0 1) := by
  refine ⟨fun α hα ↦ ?_, fun α ↦ ⟨convex_mccormickProjSet _ _ _, isCompact_mccormickProjSet _ _ _⟩,
    fun hmono ↦ ?_⟩
  · let x0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 0
    have hx0 : x0 ∈ fig1QCQP.feasibleSet fig1Lb (branchUpperBound fig1Ub 0 α) := by
      rw [mem_feasibleSet_iff, mem_boxSet_iff]
      refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i
        · rw [Fin.zero_eta, branchUpperBound_same]
          simp [x0, fig1Lb, fig1Ub, hα.1]
        · rw [Fin.mk_one, branchUpperBound_ne fig1Ub (by decide) α]
          simp [x0, fig1Lb, fig1Ub]
      · rw [Subsingleton.elim k 0, fig1_constraintVal_eq]
        simp [x0, fig1QCQP]
    exact ⟨x0, feasibleSet_subset_mccormickProjSet _ _ _ hx0⟩
  · have hle := hmono (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) (by norm_num)
    rw [objL_apply, objL_apply, fig1_left0_vals.2.1, fig1_left0_vals.1, EReal.coe_le_coe_iff] at hle
    norm_num at hle

/-- In contrast to `not_monotoneOn_fig1_left_mccormick`, the right-branch (`α ≤ x 0`) McCormick
objective of `fig1QCQP` is monotonically non-decreasing across all `α : ℝ`. -/
theorem monotone_fig1_right_mccormick :
    Monotone (objR (fig1RightRelax 0) fig1QCQP.p0) := by
  intro α₁ α₂ hα
  rw [objR_apply, objR_apply, fig1RightRelax_def, fig1RightRelax_def,
    minVal_mccormickProjSet_eq fig1QCQP rfl, minVal_mccormickProjSet_eq fig1QCQP rfl]
  exact monotone_mccormickRightVal fig1QCQP fig1Lb fig1Ub 0 hα

/-- Genuine-carrier counterexample on `fig1QCQP` for the transposed bound arguments of
`extremeStrongBranchingLiteral`: the literal wiring produces inverted coordinate bounds
`lbTight 0 = 5 / 8 > 1 / 4 = ubTight 0`, collapses the tightened variable box and feasible set to
`∅`, and cuts off the unique global minimizer `fig1Opt`, whereas `extremeStrongBranching` retains
`fig1Opt`. -/
theorem fig1_literal_bounds_inverted_and_cuts_off_minimizer :
    let outLit := extremeStrongBranchingLiteral fig1LeftRelax fig1RightRelax fig1QCQP.p0
      fig1ObjUb fig1Objp fig1Eps 4 fig1Lb fig1Ub
    let outRep := extremeStrongBranching fig1LeftRelax fig1RightRelax fig1QCQP.p0
      fig1ObjUb fig1Objp fig1Eps 4 fig1Lb fig1Ub
    outLit.lbTight 0 = 5 / 8 ∧
    outLit.ubTight 0 = 1 / 4 ∧
    outLit.ubTight 0 < outLit.lbTight 0 ∧
    boxSet outLit.lbTight outLit.ubTight = ∅ ∧
    fig1QCQP.feasibleSet outLit.lbTight outLit.ubTight = ∅ ∧
    fig1Opt ∉ boxSet outLit.lbTight outLit.ubTight ∧
    fig1Opt ∈ fig1QCQP.feasibleSet outRep.lbTight outRep.ubTight := by
  intro outLit outRep
  have hLitLb : outLit.lbTight 0 = 5 / 8 := by
    rw [extremeStrongBranchingLiteral_lbTight, runVariableSearchLiteral_lbTight,
      initRightStateLiteral_def]
    simpa [fig1Lb, fig1Ub] using (fig1_right_iter4_any_bBar 0).2.2.1
  have hLitUb : outLit.ubTight 0 = 1 / 4 := by
    rw [extremeStrongBranchingLiteral_ubTight, runVariableSearchLiteral_ubTight,
      initLeftStateLiteral_def]
    simpa [fig1Lb, fig1Ub] using (fig1_left_iter4_any_bBar 1).2.2.1
  have hInv : outLit.ubTight 0 < outLit.lbTight 0 := by rw [hLitLb, hLitUb]; norm_num
  have hBoxEmpty : boxSet outLit.lbTight outLit.ubTight = ∅ := boxSet_eq_empty_of_lt hInv
  have hFeasEmpty : fig1QCQP.feasibleSet outLit.lbTight outLit.ubTight = ∅ :=
    Set.eq_empty_of_subset (feasibleSet_subset_boxSet fig1QCQP _ _) hBoxEmpty
  refine ⟨hLitLb, hLitUb, hInv, hBoxEmpty, hFeasEmpty, ?_,
    fig1_extremeStrongBranching_complete.2.2.2⟩
  rw [hBoxEmpty]
  exact Set.notMem_empty fig1Opt

/-! ### Indefinite multi-variable bipartite bilinear QCQP non-vacuity witness -/

/-- Nonconvex two-variable bipartite bilinear QCQP with symmetric indefinite quadratic objective
matrix (`Q0 i j = -1 / 2` for `i ≠ j`), linear capacity constraint `x 0 + x 1 ≤ 2`, and bilinear
constraint `x 0 * x 1 ≤ 3`. -/
noncomputable def bbpWitnessQCQP : QCQP 2 2 where
  Q0 := Matrix.of fun i j ↦ if i ≠ j then -1 / 2 else 0
  p0 := 0
  Q := fun k ↦ if k = 0 then 0 else Matrix.of fun i j ↦ if i ≠ j then 1 / 2 else 0
  p := fun k ↦ if k = 0 then fun _ ↦ 1 else 0
  r := fun k ↦ if k = 0 then 2 else 3

/-- Lower-bound vector `(0, 0)` for `bbpWitnessQCQP`. -/
def bbpLb : Fin 2 → ℝ := 0

/-- Upper-bound vector `(2, 2)` for `bbpWitnessQCQP`. -/
def bbpUb : Fin 2 → ℝ := fun _ ↦ 2

/-- `bbpWitnessQCQP` is a genuine bipartite bilinear program under `i ↦ decide (i = 0)` with
non-zero off-diagonal bilinear coupling in both the objective and constraint `1`, and its symmetric
objective matrix `Q0` is strictly indefinite (neither `Q0` nor `-Q0` is positive semidefinite). -/
theorem bbpWitnessQCQP_indefinite_and_bipartite :
    bbpWitnessQCQP.IsBipartiteBilinear (fun i ↦ decide (i = 0)) ∧
    bbpWitnessQCQP.Q0 0 1 = -1 / 2 ∧
    bbpWitnessQCQP.Q 1 0 1 = 1 / 2 ∧
    ¬ bbpWitnessQCQP.Q0.PosSemidef ∧
    ¬ (-bbpWitnessQCQP.Q0).PosSemidef := by
  refine ⟨?_, by simp [bbpWitnessQCQP], by simp [bbpWitnessQCQP], fun hPos ↦ ?_, fun hNeg ↦ ?_⟩
  · rw [QCQP.isBipartiteBilinear_def]
    refine ⟨fun i j hp ↦ ?_, fun k i j hp ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [bbpWitnessQCQP]
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [bbpWitnessQCQP]
  · have hu := hPos.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, bbpWitnessQCQP,
      Matrix.of_apply, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, ↓reduceIte,
      one_ne_zero] at hu
    norm_num at hu
  · have hv := hNeg.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_two,
      bbpWitnessQCQP, Matrix.of_apply, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
      ↓reduceIte, one_ne_zero] at hv
    norm_num at hv

private theorem bbp_obj_eq (x : Fin 2 → ℝ) : bbpWitnessQCQP.obj x = -(x 0 * x 1) := by
  rw [QCQP.obj_def, quadFun_eq_sum, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, bbpWitnessQCQP]
  ring

private theorem bbp_mccormickObj_eq (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    bbpWitnessQCQP.mccormickObj (x, W) = -(W 0 1 + W 1 0) / 2 := by
  rw [QCQP.mccormickObj_def, linQuadFun_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, bbpWitnessQCQP]
  ring

private theorem bbp_con0_eq (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    linQuadFun (bbpWitnessQCQP.Q 0) (bbpWitnessQCQP.p 0) x W = x 0 + x 1 := by
  rw [linQuadFun_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, dotProduct, bbpWitnessQCQP]

private theorem bbp_con1_eq (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    linQuadFun (bbpWitnessQCQP.Q 1) (bbpWitnessQCQP.p 1) x W = (W 0 1 + W 1 0) / 2 := by
  rw [linQuadFun_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, bbpWitnessQCQP]
  ring

/-- On `[0, 2] × [0, 2]`, `bbpWitnessQCQP` has global minimum `-1`, root McCormick LP dual bound
`-2`, and exact midpoint child McCormick dual bounds `-4 / 3` on both branches, strictly improving
both child bounds over the root relaxation and strictly reducing `remainingOptimalityGap`. -/
theorem bbpWitnessQCQP_bilateral_gain_and_gap_reduction :
    bbpWitnessQCQP.minObjVal bbpLb bbpUb = ((-1 : ℝ) : EReal) ∧
    bbpWitnessQCQP.mccormickMinVal bbpLb bbpUb = ((-2 : ℝ) : EReal) ∧
    bbpWitnessQCQP.mccormickMinVal bbpLb (branchUpperBound bbpUb 0 1) =
      ((-4 / 3 : ℝ) : EReal) ∧
    bbpWitnessQCQP.mccormickMinVal (branchLowerBound bbpLb 0 1) bbpUb =
      ((-4 / 3 : ℝ) : EReal) ∧
    bbpWitnessQCQP.mccormickMinVal bbpLb bbpUb <
      bbpWitnessQCQP.mccormickMinVal bbpLb (branchUpperBound bbpUb 0 1) ∧
    bbpWitnessQCQP.mccormickMinVal bbpLb bbpUb <
      bbpWitnessQCQP.mccormickMinVal (branchLowerBound bbpLb 0 1) bbpUb ∧
    remainingOptimalityGap (-1) (-4 / 3) < remainingOptimalityGap (-1) (-2) := by
  have hMinObj : bbpWitnessQCQP.minObjVal bbpLb bbpUb = ((-1 : ℝ) : EReal) := by
    apply le_antisymm
    · let xStar : Fin 2 → ℝ := fun _ ↦ 1
      have hxStar : xStar ∈ bbpWitnessQCQP.feasibleSet bbpLb bbpUb := by
        rw [mem_feasibleSet_iff, mem_boxSet_iff]
        refine ⟨fun i ↦ by fin_cases i <;> simp [xStar, bbpLb, bbpUb], fun k ↦ ?_⟩
        fin_cases k
        · rw [Fin.zero_eta, QCQP.constraintVal_def, ← linQuadFun_outerProd, bbp_con0_eq]
          simp [xStar, bbpWitnessQCQP]; norm_num
        · rw [Fin.mk_one, QCQP.constraintVal_def, ← linQuadFun_outerProd, bbp_con1_eq]
          simp [xStar, bbpWitnessQCQP]
      calc
        bbpWitnessQCQP.minObjVal bbpLb bbpUb
            ≤ (bbpWitnessQCQP.obj xStar : EReal) := by
              rw [QCQP.minObjVal_def]; exact minVal_le_of_mem hxStar
        _ = ((-1 : ℝ) : EReal) := by rw [bbp_obj_eq]; simp [xStar]
    · rw [QCQP.minObjVal_def, le_minVal_iff]
      intro x hx
      rw [mem_feasibleSet_iff] at hx
      have hx0 : 0 ≤ x 0 := ((mem_boxSet_iff.mp hx.1) 0).1
      have hx1 : 0 ≤ x 1 := ((mem_boxSet_iff.mp hx.1) 1).1
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hx.2 0
        rw [QCQP.constraintVal_def, ← linQuadFun_outerProd, bbp_con0_eq] at hk
        simpa [bbpWitnessQCQP] using hk
      rw [bbp_obj_eq, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x 0 - x 1)]
  have hRoot : bbpWitnessQCQP.mccormickMinVal bbpLb bbpUb = ((-2 : ℝ) : EReal) := by
    apply le_antisymm
    · let x₀ : Fin 2 → ℝ := fun _ ↦ 1
      let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 2 else 1
      have hmem : (x₀, W₀) ∈ bbpWitnessQCQP.mccormickLiftedSet bbpLb bbpUb := by
        rw [mem_mccormickLiftedSet_iff, mem_boxSet_iff, inMcCormickEnvelope_iff]
        refine ⟨fun i ↦ by fin_cases i <;> simp [x₀, bbpLb, bbpUb],
          fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [x₀, W₀, bbpLb, bbpUb] <;> norm_num,
          fun k ↦ ?_⟩
        fin_cases k
        · rw [Fin.zero_eta, bbp_con0_eq]; simp [x₀, bbpWitnessQCQP]; norm_num
        · rw [Fin.mk_one, bbp_con1_eq]; simp [W₀, bbpWitnessQCQP]; norm_num
      calc
        bbpWitnessQCQP.mccormickMinVal bbpLb bbpUb
            ≤ (bbpWitnessQCQP.mccormickObj (x₀, W₀) : EReal) := by
              rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
        _ = ((-2 : ℝ) : EReal) := by rw [bbp_mccormickObj_eq]; simp [W₀]
    · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
      rintro ⟨x, W⟩ hmem
      rw [mem_mccormickLiftedSet_iff] at hmem
      obtain ⟨_, hW, hcon⟩ := hmem
      obtain ⟨_, h2a, h3a, _⟩ := (inMcCormickEnvelope_iff.mp hW) 0 1
      obtain ⟨_, h2b, h3b, _⟩ := (inMcCormickEnvelope_iff.mp hW) 1 0
      simp only [bbpLb, bbpUb, Pi.zero_apply] at h2a h3a h2b h3b
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hcon 0; rw [bbp_con0_eq] at hk; simpa [bbpWitnessQCQP] using hk
      rw [bbp_mccormickObj_eq, EReal.coe_le_coe_iff]
      linarith
  have hLeft :
      bbpWitnessQCQP.mccormickMinVal bbpLb (branchUpperBound bbpUb 0 1) =
        ((-4 / 3 : ℝ) : EReal) := by
    have hub0 : branchUpperBound bbpUb 0 1 0 = 1 := by
      rw [branchUpperBound_same]; simp [bbpUb]
    have hub1 : branchUpperBound bbpUb 0 1 1 = 2 := by
      rw [branchUpperBound_ne bbpUb (by decide) 1]; simp [bbpUb]
    apply le_antisymm
    · let xL : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 4 / 3
      let WL : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i ≠ j then 4 / 3 else xL i * xL j
      have hmem : (xL, WL) ∈
          bbpWitnessQCQP.mccormickLiftedSet bbpLb (branchUpperBound bbpUb 0 1) := by
        rw [mem_mccormickLiftedSet_iff, mem_boxSet_iff, inMcCormickEnvelope_iff]
        refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun k ↦ ?_⟩
        · fin_cases i
          · simp only [Fin.zero_eta, bbpLb, Pi.zero_apply, hub0, xL, ↓reduceIte]; norm_num
          · simp only [Fin.mk_one, bbpLb, Pi.zero_apply, hub1, xL, one_ne_zero, ↓reduceIte]
            norm_num
        · fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, WL, xL, Matrix.of_apply, bbpLb, Pi.zero_apply,
              hub0, hub1, ne_eq, zero_ne_one, one_ne_zero, not_true_eq_false, not_false_eq_true,
              ↓reduceIte] <;> norm_num
        · fin_cases k
          · rw [Fin.zero_eta, bbp_con0_eq]; simp [xL, bbpWitnessQCQP]; norm_num
          · rw [Fin.mk_one, bbp_con1_eq]; simp [WL, bbpWitnessQCQP]; norm_num
      calc
        bbpWitnessQCQP.mccormickMinVal bbpLb (branchUpperBound bbpUb 0 1)
            ≤ (bbpWitnessQCQP.mccormickObj (xL, WL) : EReal) := by
              rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
        _ = ((-4 / 3 : ℝ) : EReal) := by rw [bbp_mccormickObj_eq]; simp [WL]; norm_num
    · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
      rintro ⟨x, W⟩ hmem
      rw [mem_mccormickLiftedSet_iff] at hmem
      obtain ⟨_, hW, hcon⟩ := hmem
      obtain ⟨_, h2a, h3a, _⟩ := (inMcCormickEnvelope_iff.mp hW) 0 1
      obtain ⟨_, h2b, h3b, _⟩ := (inMcCormickEnvelope_iff.mp hW) 1 0
      simp only [bbpLb, Pi.zero_apply, hub0, hub1] at h2a h3a h2b h3b
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hcon 0; rw [bbp_con0_eq] at hk; simpa [bbpWitnessQCQP] using hk
      rw [bbp_mccormickObj_eq, EReal.coe_le_coe_iff]
      linarith
  have hRight :
      bbpWitnessQCQP.mccormickMinVal (branchLowerBound bbpLb 0 1) bbpUb =
        ((-4 / 3 : ℝ) : EReal) := by
    have hlb0 : branchLowerBound bbpLb 0 1 0 = 1 := by
      rw [branchLowerBound_same]; simp [bbpLb]
    have hlb1 : branchLowerBound bbpLb 0 1 1 = 0 := by
      rw [branchLowerBound_ne bbpLb (by decide) 1]; simp [bbpLb]
    apply le_antisymm
    · let xR : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 / 3 else 2 / 3
      let WR : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i ≠ j then 4 / 3 else xR i * xR j
      have hmem : (xR, WR) ∈
          bbpWitnessQCQP.mccormickLiftedSet (branchLowerBound bbpLb 0 1) bbpUb := by
        rw [mem_mccormickLiftedSet_iff, mem_boxSet_iff, inMcCormickEnvelope_iff]
        refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun k ↦ ?_⟩
        · fin_cases i
          · simp only [Fin.zero_eta, hlb0, bbpUb, xR, ↓reduceIte]; norm_num
          · simp only [Fin.mk_one, hlb1, bbpUb, xR, one_ne_zero, ↓reduceIte]; norm_num
        · fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, WR, xR, Matrix.of_apply, bbpUb, hlb0, hlb1,
              ne_eq, zero_ne_one, one_ne_zero, not_true_eq_false, not_false_eq_true,
              ↓reduceIte] <;> norm_num
        · fin_cases k
          · rw [Fin.zero_eta, bbp_con0_eq]; simp [xR, bbpWitnessQCQP]; norm_num
          · rw [Fin.mk_one, bbp_con1_eq]; simp [WR, bbpWitnessQCQP]; norm_num
      calc
        bbpWitnessQCQP.mccormickMinVal (branchLowerBound bbpLb 0 1) bbpUb
            ≤ (bbpWitnessQCQP.mccormickObj (xR, WR) : EReal) := by
              rw [QCQP.mccormickMinVal_def]; exact minVal_le_of_mem hmem
        _ = ((-4 / 3 : ℝ) : EReal) := by rw [bbp_mccormickObj_eq]; simp [WR]; norm_num
    · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
      rintro ⟨x, W⟩ hmem
      rw [mem_mccormickLiftedSet_iff] at hmem
      obtain ⟨_, hW, hcon⟩ := hmem
      obtain ⟨_, h2a, h3a, _⟩ := (inMcCormickEnvelope_iff.mp hW) 0 1
      obtain ⟨_, h2b, h3b, _⟩ := (inMcCormickEnvelope_iff.mp hW) 1 0
      simp only [bbpUb, hlb0, hlb1] at h2a h3a h2b h3b
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hcon 0; rw [bbp_con0_eq] at hk; simpa [bbpWitnessQCQP] using hk
      rw [bbp_mccormickObj_eq, EReal.coe_le_coe_iff]
      linarith
  refine ⟨hMinObj, hRoot, hLeft, hRight, ?_, ?_, ?_⟩
  · rw [hRoot, hLeft, EReal.coe_lt_coe_iff]; norm_num
  · rw [hRoot, hRight, EReal.coe_lt_coe_iff]; norm_num
  · exact remainingOptimalityGap_strictAnti_lb (by norm_num) (by norm_num) (by norm_num)

/-- Epigraph-lifted left-child McCormick relaxations for `bbpWitnessQCQP` in `Fin 3 → ℝ`. -/
noncomputable def bbpEpiLeftRelax : Fin 3 → ℝ → Set (Fin 3 → ℝ) :=
  Fin.lastCases
    (fun α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ leftHalfspace (Fin.last 2) α)
    (fun i α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb (branchUpperBound bbpUb i α))

/-- Unfolding equation for `bbpEpiLeftRelax`. -/
theorem bbpEpiLeftRelax_def :
    bbpEpiLeftRelax = Fin.lastCases
      (fun α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ leftHalfspace (Fin.last 2) α)
      (fun i α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb (branchUpperBound bbpUb i α)) := rfl

/-- Evaluation of `bbpEpiLeftRelax` on the epigraph coordinate `Fin.last 2`. -/
@[simp, grind =]
theorem bbpEpiLeftRelax_last (α : ℝ) :
    bbpEpiLeftRelax (Fin.last 2) α =
      bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ leftHalfspace (Fin.last 2) α := rfl

/-- Evaluation of `bbpEpiLeftRelax` on a decision coordinate `i.castSucc`. -/
@[simp, grind =]
theorem bbpEpiLeftRelax_castSucc (i : Fin 2) (α : ℝ) :
    bbpEpiLeftRelax i.castSucc α =
      bbpWitnessQCQP.mccormickEpigraphSet bbpLb (branchUpperBound bbpUb i α) := by
  simp [bbpEpiLeftRelax]

/-- Epigraph-lifted right-child McCormick relaxations for `bbpWitnessQCQP` in `Fin 3 → ℝ`. -/
noncomputable def bbpEpiRightRelax : Fin 3 → ℝ → Set (Fin 3 → ℝ) :=
  Fin.lastCases
    (fun α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ rightHalfspace (Fin.last 2) α)
    (fun i α ↦ bbpWitnessQCQP.mccormickEpigraphSet (branchLowerBound bbpLb i α) bbpUb)

/-- Unfolding equation for `bbpEpiRightRelax`. -/
theorem bbpEpiRightRelax_def :
    bbpEpiRightRelax = Fin.lastCases
      (fun α ↦ bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ rightHalfspace (Fin.last 2) α)
      (fun i α ↦ bbpWitnessQCQP.mccormickEpigraphSet (branchLowerBound bbpLb i α) bbpUb) := rfl

/-- Evaluation of `bbpEpiRightRelax` on the epigraph coordinate `Fin.last 2`. -/
@[simp, grind =]
theorem bbpEpiRightRelax_last (α : ℝ) :
    bbpEpiRightRelax (Fin.last 2) α =
      bbpWitnessQCQP.mccormickEpigraphSet bbpLb bbpUb ∩ rightHalfspace (Fin.last 2) α := rfl

/-- Evaluation of `bbpEpiRightRelax` on a decision coordinate `i.castSucc`. -/
@[simp, grind =]
theorem bbpEpiRightRelax_castSucc (i : Fin 2) (α : ℝ) :
    bbpEpiRightRelax i.castSucc α =
      bbpWitnessQCQP.mccormickEpigraphSet (branchLowerBound bbpLb i α) bbpUb := by
  simp [bbpEpiRightRelax]

/-- Joint intended-domain non-vacuity of `extremeStrongBranching_unpruned_complete` on the
epigraph-lifted indefinite bipartite bilinear program `bbpWitnessQCQP`, retaining the global
minimizer `(1, 1, -1)` inside the tightened box and selecting a positive-score branching pair. -/
theorem bbpWitnessQCQP_extremeStrongBranching_nonvacuous :
    let lbEpi : Fin 3 → ℝ := Fin.snoc bbpLb (-2)
    let ubEpi : Fin 3 → ℝ := Fin.snoc bbpUb 0
    let xtOpt : Fin 3 → ℝ := Fin.snoc (fun _ : Fin 2 ↦ (1 : ℝ)) (-1)
    let out := extremeStrongBranching bbpEpiLeftRelax bbpEpiRightRelax (epigraphCost 2)
      (-3 / 4) (-2) (1 / 100) 3 lbEpi ubEpi
    (∀ j, lbEpi j ≤ out.lbTight j ∧ out.lbTight j ≤ out.ubTight j ∧ out.ubTight j ≤ ubEpi j) ∧
    (∀ j, out.lbTight j ≤ xtOpt j ∧ xtOpt j ≤ out.ubTight j) ∧
    ∃ jStar : Fin 3,
      out.selection.varIdx = some jStar ∧
      out.selection.alpha ∈ Set.Icc (lbEpi jStar) (ubEpi jStar) ∧
      (0 : EReal) < out.selection.score := by
  intro lbEpi ubEpi xtOpt out
  let P_k := epigraphLift bbpWitnessQCQP.obj (bbpWitnessQCQP.feasibleSet bbpLb bbpUb)
  have hRelaxL : ∀ j α, P_k ∩ leftHalfspace j α ⊆ bbpEpiLeftRelax j α := by
    refine Fin.lastCases (fun α ↦ ?_) (fun i α ↦ ?_)
    · rw [bbpEpiLeftRelax_last]
      exact Set.inter_subset_inter_left _
        (epigraphLift_feasibleSet_subset_mccormickEpigraphSet bbpWitnessQCQP bbpLb bbpUb)
    · rw [bbpEpiLeftRelax_castSucc]
      exact epigraphLift_inter_leftHalfspace_subset_mccormickEpigraphSet bbpWitnessQCQP
        bbpLb bbpUb i α
  have hRelaxR : ∀ j α, P_k ∩ rightHalfspace j α ⊆ bbpEpiRightRelax j α := by
    refine Fin.lastCases (fun α ↦ ?_) (fun i α ↦ ?_)
    · rw [bbpEpiRightRelax_last]
      exact Set.inter_subset_inter_left _
        (epigraphLift_feasibleSet_subset_mccormickEpigraphSet bbpWitnessQCQP bbpLb bbpUb)
    · rw [bbpEpiRightRelax_castSucc]
      exact epigraphLift_inter_rightHalfspace_subset_mccormickEpigraphSet bbpWitnessQCQP
        bbpLb bbpUb i α
  have hOptMem : xtOpt ∈ P_k := by
    rw [mem_epigraphLift_iff]
    have hproj : xtOpt ∘ Fin.castSucc = (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; simp [xtOpt]
    rw [hproj]
    refine ⟨?_, ?_⟩
    · rw [mem_feasibleSet_iff, mem_boxSet_iff]
      refine ⟨fun i ↦ by fin_cases i <;> simp [bbpLb, bbpUb], fun k ↦ ?_⟩
      fin_cases k
      · rw [Fin.zero_eta, QCQP.constraintVal_def, ← linQuadFun_outerProd, bbp_con0_eq]
        simp [bbpWitnessQCQP]; norm_num
      · rw [Fin.mk_one, QCQP.constraintVal_def, ← linQuadFun_outerProd, bbp_con1_eq]
        simp [bbpWitnessQCQP]
    · rw [bbp_obj_eq]
      simp only [xtOpt, Fin.snoc_last]
      norm_num
  have hOptBox : ∀ j : Fin 3, lbEpi j ≤ xtOpt j ∧ xtOpt j ≤ ubEpi j := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simp only [lbEpi, ubEpi, xtOpt, Fin.snoc_last]; norm_num
    · simp only [lbEpi, ubEpi, xtOpt, Fin.snoc_castSucc]
      fin_cases i <;> simp [bbpLb, bbpUb]
  have hOptUb : linearObj (epigraphCost 2) xtOpt ≤ -3 / 4 := by
    rw [linearObj_epigraphCost]
    simp only [xtOpt, Fin.snoc_last]
    norm_num
  obtain ⟨hBoxOrder, hSound, jStar, hVar, _, hAlphaIcc, _, hScoreGe, _⟩ :=
    extremeStrongBranching_unpruned_complete (-2) (by decide : 0 < 3) (by decide : 1 ≤ 3)
      (by norm_num : (0 : ℝ) < 1 / 100) hRelaxL hRelaxR ⟨xtOpt, hOptMem, hOptBox, hOptUb⟩
  refine ⟨hBoxOrder, hSound xtOpt hOptMem hOptBox hOptUb, jStar, hVar, hAlphaIcc, ?_⟩
  exact (EReal.coe_pos.mpr (by norm_num)).trans_le hScoreGe

end Papers.arxiv_2510_20650
