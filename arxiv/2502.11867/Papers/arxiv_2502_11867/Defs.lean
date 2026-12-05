module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Neil Yorke-Smith, Tamas Keviczky,
   "On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified Uncertainty
   Set Representation and Mitigating Conservatism", arXiv:2502.11867,
   https://arxiv.org/abs/2502.11867. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Function

/-!
# Preliminaries: Two-Stage Linear Robust Optimization and Multi-Subset Uncertainty

Formalization of Section 2 (`sec:preliminary`) of Yun Li, Neil Yorke-Smith, and Tamas Keviczky,
*"On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified Uncertainty Set
Representation and Mitigating Conservatism"* (`arXiv:2502.11867`). All results are proved under
standard Lean axioms.

## Main declarations

- **Two-stage linear RO problem (`\eqref{eq:ro}`)**: `TwoStageLinearRO`,
  `TwoStageLinearRO.FirstStageFeasible`, `TwoStageLinearRO.recourseSet`,
  `TwoStageLinearRO.RelativelyCompleteRecourse`, `TwoStageLinearRO.RecourseDualFeasible`, and
  `TwoStageLinearRO.recourseVal`, together with their definitional and membership APIs.
- **Recourse LP strong duality, attainment, and joint convexity**:
  `TwoStageLinearRO.recourseVal_eq_dual_sSup`, `TwoStageLinearRO.exists_recourseDual_attained`,
  `TwoStageLinearRO.exists_recourseVal_attained`, `TwoStageLinearRO.recourseVal_convex_comb_le`,
  `TwoStageLinearRO.convexOn_recourseVal`, `TwoStageLinearRO.convexOn_recourseVal_right`,
  `TwoStageLinearRO.continuousOn_recourseVal_right`,
  `TwoStageLinearRO.recourseVal_le_sSup_of_mem_convexHull`, and
  `TwoStageLinearRO.exists_recourseVal_ge_of_mem_convexHull_finite`.
- **Multi-subset uncertainty set (`\eqref{eq:union_set}`) and worst-case objective**:
  `unionUncertaintySet`, `TwoStageLinearRO.worstCaseRecourse`, `TwoStageLinearRO.roObjective`,
  `TwoStageLinearRO.roOptVal`, `TwoStageLinearRO.worstCaseRecourse_eq_iSup_subsets`, and
  `TwoStageLinearRO.exists_worstCaseRecourse_attained_extremePoint`.

## Source correspondence

Corresponds to `main.tex`, `\section{Preliminaries}`
(`\label{sec:preliminary}`), equations `\eqref{eq:ro}`, `\eqref{eq:worst_obj}`, `\eqref{eq:1b}`,
`\eqref{eq:linear_cons}`, and `\eqref{eq:union_set}`.
-/

public section

namespace Papers.arxiv_2502_11867

open Matrix

/-! ### 1. Two-stage linear robust optimization formulation -/

section Formulation

/-- A two-stage mixed-integer linear robust optimization problem (`\eqref{eq:ro}`):
$$\min_{x} c^\top x + \max_{v \in \mathcal{V}} \min_{y} b^\top y \quad \text{s.t. } A x \le q,\
T x + W y + M v \le h,$$
where coordinates `i ∈ binIdx` of the first-stage decision vector `x : ιx → ℝ` are restricted
to `{0, 1}` while the remaining coordinates of `x` and all second-stage recourse coordinates
`y : ιy → ℝ` are continuous. -/
structure TwoStageLinearRO (ιx ιy ιv ιA ιH : Type*)
    [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH] where
  /-- First-stage linear objective cost vector `c`. -/
  c : ιx → ℝ
  /-- Second-stage recourse linear objective cost vector `b`. -/
  b : ιy → ℝ
  /-- First-stage constraint matrix `A`. -/
  A : Matrix ιA ιx ℝ
  /-- First-stage right-hand side vector `q`. -/
  q : ιA → ℝ
  /-- Subset of first-stage indices restricted to binary values `{0, 1}`. -/
  binIdx : Set ιx
  /-- Recourse technology matrix `T` multiplying the first-stage decision `x`. -/
  T : Matrix ιH ιx ℝ
  /-- Recourse matrix `W` multiplying the second-stage decision `y`. -/
  W : Matrix ιH ιy ℝ
  /-- Uncertainty matrix `M` multiplying the disturbance vector `v`. -/
  M : Matrix ιH ιv ℝ
  /-- Second-stage right-hand side vector `h`. -/
  h : ιH → ℝ
  /-- Uncertainty set `\mathcal{V} \subseteq \mathbb{R}^{\iota_v}`. -/
  V : Set (ιv → ℝ)

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- First-stage feasibility of `x : ιx → ℝ`: `A *ᵥ x ≤ q` (`\eqref{eq:1b}`) and `x i ∈ {0, 1}`
for every binary-constrained index `i ∈ P.binIdx`. -/
def FirstStageFeasible (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) : Prop :=
  x ∈ P.A.halfspacePolyhedron P.q ∧ ∀ i ∈ P.binIdx, Optimization.IsBinary (x i)

/-- Definitional equality for `TwoStageLinearRO.FirstStageFeasible`. -/
lemma firstStageFeasible_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    P.FirstStageFeasible x =
      (x ∈ P.A.halfspacePolyhedron P.q ∧ ∀ i ∈ P.binIdx, Optimization.IsBinary (x i)) := by
  simp only [FirstStageFeasible]

/-- Characterization of `TwoStageLinearRO.FirstStageFeasible` by linear inequalities and binary
integrality on `P.binIdx`. -/
@[simp, grind =]
lemma firstStageFeasible_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    P.FirstStageFeasible x ↔ P.A *ᵥ x ≤ P.q ∧ ∀ i ∈ P.binIdx, Optimization.IsBinary (x i) := by
  simp only [FirstStageFeasible, Matrix.mem_halfspacePolyhedron_iff]

/-- Second-stage recourse feasible polyhedron `{y : ιy → ℝ | W *ᵥ y ≤ h - T *ᵥ x - M *ᵥ v}` for
first-stage decision `x` and uncertainty realization `v`. -/
def recourseSet (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) : Set (ιy → ℝ) :=
  P.W.halfspacePolyhedron (P.h - P.T *ᵥ x - P.M *ᵥ v)

/-- Definitional equality for `TwoStageLinearRO.recourseSet`. -/
lemma recourseSet_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) :
    P.recourseSet x v = P.W.halfspacePolyhedron (P.h - P.T *ᵥ x - P.M *ᵥ v) := by
  simp only [recourseSet]

/-- Membership in `P.recourseSet x v` holds if and only if `W *ᵥ y ≤ h - T *ᵥ x - M *ᵥ v`. -/
@[simp, grind =]
lemma mem_recourseSet_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    {y : ιy → ℝ} :
    y ∈ P.recourseSet x v ↔ P.W *ᵥ y ≤ P.h - P.T *ᵥ x - P.M *ᵥ v := by
  simp only [recourseSet, Matrix.mem_halfspacePolyhedron_iff]

/-- Membership in `P.recourseSet x v` in the coupled form `\eqref{eq:linear_cons}`:
`T *ᵥ x + W *ᵥ y + M *ᵥ v ≤ h`. -/
lemma mem_recourseSet_iff_add_le (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    {y : ιy → ℝ} :
    y ∈ P.recourseSet x v ↔ P.T *ᵥ x + P.W *ᵥ y + P.M *ᵥ v ≤ P.h := by
  simp only [mem_recourseSet_iff, Pi.le_def, Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro hi <;> linarith

/-- Every second-stage recourse set `P.recourseSet x v` is convex. -/
theorem convex_recourseSet (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) :
    Convex ℝ (P.recourseSet x v) :=
  P.W.convex_halfspacePolyhedron _

/-- Every second-stage recourse set `P.recourseSet x v` is closed in `ιy → ℝ`. -/
theorem isClosed_recourseSet (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) :
    IsClosed (P.recourseSet x v) :=
  P.W.isClosed_halfspacePolyhedron _

/-- Relatively complete recourse assumption (Section 2): for every first-stage feasible `x` and
every uncertainty realization `v ∈ P.V`, the second-stage recourse set `P.recourseSet x v` is
nonempty. -/
def RelativelyCompleteRecourse (P : TwoStageLinearRO ιx ιy ιv ιA ιH) : Prop :=
  ∀ x, P.FirstStageFeasible x → ∀ v ∈ P.V, (P.recourseSet x v).Nonempty

/-- Definitional equality for `TwoStageLinearRO.RelativelyCompleteRecourse`. -/
lemma relativelyCompleteRecourse_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    P.RelativelyCompleteRecourse =
      (∀ x, P.FirstStageFeasible x → ∀ v ∈ P.V, (P.recourseSet x v).Nonempty) := by
  simp only [RelativelyCompleteRecourse]

/-- Characterization of `TwoStageLinearRO.RelativelyCompleteRecourse`. -/
@[simp, grind =]
lemma relativelyCompleteRecourse_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    P.RelativelyCompleteRecourse ↔
      ∀ x, P.FirstStageFeasible x → ∀ v ∈ P.V, (P.recourseSet x v).Nonempty := by
  simp only [RelativelyCompleteRecourse]

/-- Dual feasibility of the second-stage recourse linear program: there exists `lam : ιH → ℝ`
with `0 ≤ lam` and `Wᵀ *ᵥ lam = -b`. -/
def RecourseDualFeasible (P : TwoStageLinearRO ιx ιy ιv ιA ιH) : Prop :=
  ∃ lam : ιH → ℝ, 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b

/-- Definitional equality for `TwoStageLinearRO.RecourseDualFeasible`. -/
lemma recourseDualFeasible_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    P.RecourseDualFeasible = (∃ lam : ιH → ℝ, 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b) := by
  simp only [RecourseDualFeasible]

/-- Characterization of `TwoStageLinearRO.RecourseDualFeasible`. -/
@[simp, grind =]
lemma recourseDualFeasible_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    P.RecourseDualFeasible ↔ ∃ lam : ιH → ℝ, 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b := by
  simp only [RecourseDualFeasible]

/-- Optimal second-stage recourse value `\inf \{b^\top y \mid y \in P.recourseSet x v\}` for
first-stage decision `x` and uncertainty realization `v`. -/
noncomputable def recourseVal (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) : ℝ :=
  sInf ((fun y ↦ P.b ⬝ᵥ y) '' P.recourseSet x v)

/-- Definitional equality for `TwoStageLinearRO.recourseVal`. -/
lemma recourseVal_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ) :
    P.recourseVal x v = sInf ((fun y ↦ P.b ⬝ᵥ y) '' P.recourseSet x v) := by
  simp only [recourseVal]

end TwoStageLinearRO

end Formulation

/-! ### 2. Recourse LP strong duality, attainment, and joint convexity -/

section RecourseDuality

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (y : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (A *ᵥ y) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Weak duality for the second-stage recourse linear program: for any primal feasible
`y ∈ P.recourseSet x v` and dual feasible `lam ≥ 0` with `Wᵀ *ᵥ lam = -b`, we have
`-(lam ⬝ᵥ (h - T *ᵥ x - M *ᵥ v)) ≤ b ⬝ᵥ y`. -/
theorem weak_duality_recourse (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    {y : ιy → ℝ} {lam : ιH → ℝ} (hy : y ∈ P.recourseSet x v) (hlam_nonneg : 0 ≤ lam)
    (hlam_eq : P.Wᵀ *ᵥ lam = -P.b) :
    -(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) ≤ P.b ⬝ᵥ y := by
  have hy' : P.W *ᵥ y ≤ P.h - P.T *ᵥ x - P.M *ᵥ v := (P.mem_recourseSet_iff).mp hy
  have hle : (-P.b) ⬝ᵥ y ≤ lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v) := by
    rw [← hlam_eq, transpose_mulVec_dotProduct]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy' i) (hlam_nonneg i)
  rw [neg_dotProduct] at hle
  linarith

/-- Under dual feasibility `P.RecourseDualFeasible`, the set of primal recourse objective values
`{b ⬝ᵥ y | y ∈ P.recourseSet x v}` is bounded below. -/
theorem bddBelow_recourseObj (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (v : ιv → ℝ)
    (hdual : P.RecourseDualFeasible) :
    BddBelow ((fun y ↦ P.b ⬝ᵥ y) '' P.recourseSet x v) := by
  rcases hdual with ⟨lam, hlam_nonneg, hlam_eq⟩
  refine ⟨-(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact P.weak_duality_recourse hy hlam_nonneg hlam_eq

/-- Under primal feasibility `(P.recourseSet x v).Nonempty`, the set of dual recourse objective
values `{-(lam ⬝ᵥ (h - T *ᵥ x - M *ᵥ v)) | 0 ≤ lam ∧ Wᵀ *ᵥ lam = -b}` is bounded above. -/
theorem bddAbove_recourseDualObj (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    (hne : (P.recourseSet x v).Nonempty) :
    BddAbove ((fun lam ↦ -(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) ''
      {lam : ιH → ℝ | 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b}) := by
  rcases hne with ⟨y, hy⟩
  refine ⟨P.b ⬝ᵥ y, ?_⟩
  rintro _ ⟨lam, ⟨hlam_nonneg, hlam_eq⟩, rfl⟩
  exact P.weak_duality_recourse hy hlam_nonneg hlam_eq

/-- Every primal feasible `y ∈ P.recourseSet x v` upper-bounds `P.recourseVal x v` whenever the
recourse LP is dual feasible. -/
theorem recourseVal_le_dotProduct (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    {y : ιy → ℝ} (hdual : P.RecourseDualFeasible) (hy : y ∈ P.recourseSet x v) :
    P.recourseVal x v ≤ P.b ⬝ᵥ y :=
  csInf_le (P.bddBelow_recourseObj x v hdual) ⟨y, hy, rfl⟩

/-- Every dual feasible multiplier `lam` lower-bounds `P.recourseVal x v` whenever
`P.recourseSet x v` is nonempty. -/
theorem dual_le_recourseVal (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    {lam : ιH → ℝ} (hne : (P.recourseSet x v).Nonempty) (hlam_nonneg : 0 ≤ lam)
    (hlam_eq : P.Wᵀ *ᵥ lam = -P.b) :
    -(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) ≤ P.recourseVal x v := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact P.weak_duality_recourse hy hlam_nonneg hlam_eq

/-- Dual optimal attainment for the recourse LP: when `(P.recourseSet x v).Nonempty` and
`P.RecourseDualFeasible`, there exists `lam ≥ 0` with `Wᵀ *ᵥ lam = -b` attaining
`-(lam ⬝ᵥ (h - T *ᵥ x - M *ᵥ v)) = P.recourseVal x v`. -/
theorem exists_recourseDual_attained (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ}
    {v : ιv → ℝ} (hne : (P.recourseSet x v).Nonempty) (hdual : P.RecourseDualFeasible) :
    ∃ lam : ιH → ℝ, 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b ∧
      -(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) = P.recourseVal x v := by
  have hvalid : ∀ y : ιy → ℝ, P.W *ᵥ y ≤ P.h - P.T *ᵥ x - P.M *ᵥ v →
      (-P.b) ⬝ᵥ y ≤ -(P.recourseVal x v) := by
    intro y hy
    rw [neg_dotProduct, neg_le_neg_iff]
    exact P.recourseVal_le_dotProduct hdual hy
  obtain ⟨lam, hlam_nonneg, hlam_eq, hlam_val⟩ :=
    (P.W.farkas_affine hne (-P.b) (-(P.recourseVal x v))).mp hvalid
  refine ⟨lam, hlam_nonneg, hlam_eq, le_antisymm ?_ ?_⟩
  · exact P.dual_le_recourseVal hne hlam_nonneg hlam_eq
  · linarith

/-- **Strong duality for the second-stage recourse linear program**: when
`(P.recourseSet x v).Nonempty` and `P.RecourseDualFeasible`, the primal infimum `P.recourseVal x v`
equals the dual supremum over `{lam : ιH → ℝ | 0 ≤ lam ∧ Wᵀ *ᵥ lam = -b}`. -/
theorem recourseVal_eq_dual_sSup (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ} {v : ιv → ℝ}
    (hne : (P.recourseSet x v).Nonempty) (hdual : P.RecourseDualFeasible) :
    P.recourseVal x v =
      sSup ((fun lam ↦ -(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) ''
        {lam : ιH → ℝ | 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b}) := by
  obtain ⟨lam, hlam_nonneg, hlam_eq, hlam_val⟩ := P.exists_recourseDual_attained hne hdual
  refine le_antisymm ?_ ?_
  · rw [← hlam_val]
    exact le_csSup (P.bddAbove_recourseDualObj hne) ⟨lam, ⟨hlam_nonneg, hlam_eq⟩, rfl⟩
  · refine csSup_le ?_ ?_
    · exact ⟨-(lam ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)), lam, ⟨hlam_nonneg, hlam_eq⟩, rfl⟩
    · rintro _ ⟨μ, ⟨hμ_nonneg, hμ_eq⟩, rfl⟩
      exact P.dual_le_recourseVal hne hμ_nonneg hμ_eq

/-- **Primal optimal attainment for the second-stage recourse linear program**: when
`(P.recourseSet x v).Nonempty` and `P.RecourseDualFeasible`, there exists
`y ∈ P.recourseSet x v` with `b ⬝ᵥ y = P.recourseVal x v`. -/
theorem exists_recourseVal_attained (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ}
    {v : ιv → ℝ} (hne : (P.recourseSet x v).Nonempty) (hdual : P.RecourseDualFeasible) :
    ∃ y ∈ P.recourseSet x v, P.b ⬝ᵥ y = P.recourseVal x v := by
  let r : ιH → ℝ := P.h - P.T *ᵥ x - P.M *ᵥ v
  let α : ℝ := P.recourseVal x v
  let D : Matrix (ιH ⊕ Unit) ιy ℝ := Matrix.of fun i j ↦
    match i with
    | Sum.inl k => P.W k j
    | Sum.inr () => P.b j
  let d : ιH ⊕ Unit → ℝ := Sum.elim r (fun _ ↦ α)
  have hex : ∃ y : ιy → ℝ, D *ᵥ y ≤ d := by
    rw [D.exists_mulVec_le_iff_not_exists_dual d]
    rintro ⟨w, hw_nonneg, hDw, hwd⟩
    let μ : ιH → ℝ := fun k ↦ w (Sum.inl k)
    let t : ℝ := w (Sum.inr ())
    have hμ_nonneg : 0 ≤ μ := fun k ↦ hw_nonneg (Sum.inl k)
    have ht_nonneg : 0 ≤ t := hw_nonneg (Sum.inr ())
    have hWμ : P.Wᵀ *ᵥ μ = -(t • P.b) := by
      ext j
      have hj := congrFun hDw j
      simp only [D, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        of_apply, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      have hcomm : (∑ k : ιH, P.W k j * μ k) = ∑ k : ιH, μ k * P.W k j :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      linarith
    have hμr : μ ⬝ᵥ r + t * α < 0 := by
      simpa [μ, t, d, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique] using hwd
    rcases ht_nonneg.eq_or_lt with ht0 | ht_pos
    · obtain ⟨y₀, hy₀⟩ := hne
      have hy₀' : P.W *ᵥ y₀ ≤ r := (P.mem_recourseSet_iff).mp hy₀
      have hWμ0 : P.Wᵀ *ᵥ μ = 0 := by simpa [← ht0] using hWμ
      have hpair : (P.Wᵀ *ᵥ μ) ⬝ᵥ y₀ = μ ⬝ᵥ (P.W *ᵥ y₀) :=
        transpose_mulVec_dotProduct P.W μ y₀
      have hle : μ ⬝ᵥ (P.W *ᵥ y₀) ≤ μ ⬝ᵥ r :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy₀' k) (hμ_nonneg k)
      rw [hWμ0, zero_dotProduct] at hpair
      have h0 : μ ⬝ᵥ r < 0 := by simpa [← ht0] using hμr
      linarith
    · let lam : ιH → ℝ := t⁻¹ • μ
      have hlam_nonneg : 0 ≤ lam := fun k ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hμ_nonneg k)
      have hWlam : P.Wᵀ *ᵥ lam = -P.b := by
        rw [mulVec_smul, hWμ, smul_neg, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      have hweak : -(lam ⬝ᵥ r) ≤ α := P.dual_le_recourseVal hne hlam_nonneg hWlam
      have hlam_dot : lam ⬝ᵥ r = t⁻¹ * (μ ⬝ᵥ r) := by
        rw [smul_dotProduct, smul_eq_mul]
      have hrew : t * (lam ⬝ᵥ r + α) = μ ⬝ᵥ r + t * α := by
        rw [mul_add, hlam_dot, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      have hsum_nonneg : 0 ≤ lam ⬝ᵥ r + α := neg_le_iff_add_nonneg.mp (neg_le.mp hweak)
      have hmul_nonneg : 0 ≤ t * (lam ⬝ᵥ r + α) := mul_nonneg ht_pos.le hsum_nonneg
      linarith
  obtain ⟨y, hyD⟩ := hex
  have hy : y ∈ P.recourseSet x v := (P.mem_recourseSet_iff).mpr fun k ↦ by
    simpa [D, d, r, mulVec, dotProduct] using hyD (Sum.inl k)
  have hby : P.b ⬝ᵥ y ≤ α := by
    simpa [D, d, mulVec, dotProduct] using hyD (Sum.inr ())
  exact ⟨y, hy, le_antisymm hby (P.recourseVal_le_dotProduct hdual hy)⟩

/-- When `(P.recourseSet x v).Nonempty` and `¬ P.RecourseDualFeasible`, the recourse objective
`y ↦ P.b ⬝ᵥ y` is not bounded below on `P.recourseSet x v`, so `P.recourseVal x v = 0`. -/
private lemma recourseVal_eq_zero_of_not_dualFeasible (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {x : ιx → ℝ} {v : ιv → ℝ} (hne : (P.recourseSet x v).Nonempty)
    (hndual : ¬ P.RecourseDualFeasible) :
    P.recourseVal x v = 0 := by
  have hnot_bdd : ¬ BddBelow ((fun y ↦ P.b ⬝ᵥ y) '' P.recourseSet x v) := by
    rintro ⟨M, hM⟩
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀' : P.W *ᵥ y₀ ≤ P.h - P.T *ᵥ x - P.M *ᵥ v := (P.mem_recourseSet_iff).mp hy₀
    have hdir : ∃ d : ιy → ℝ, P.W *ᵥ d ≤ 0 ∧ P.b ⬝ᵥ d < 0 := by
      by_contra hall
      push Not at hall
      have hhom : ∀ d : ιy → ℝ, P.W *ᵥ d ≤ 0 → (-P.b) ⬝ᵥ d ≤ 0 := fun d hd ↦ by
        rw [neg_dotProduct]
        linarith [hall d hd]
      exact hndual ((P.W.farkas_homogeneous (-P.b)).mpr hhom)
    obtain ⟨d, hWd, hbd⟩ := hdir
    let t : ℝ := max 0 ((P.b ⬝ᵥ y₀ - M + 1) / (-(P.b ⬝ᵥ d)))
    have ht_nonneg : 0 ≤ t := le_max_left 0 _
    have hy_mem : y₀ + t • d ∈ P.recourseSet x v := (P.mem_recourseSet_iff).mpr fun k ↦ by
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (P.W *ᵥ y₀) k ≤ (P.h - P.T *ᵥ x - P.M *ᵥ v) k := hy₀' k
      have h2 : t * (P.W *ᵥ d) k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hWd k)
      linarith
    have hlow : M ≤ P.b ⬝ᵥ (y₀ + t • d) := hM ⟨y₀ + t • d, hy_mem, rfl⟩
    have hpos_bd : 0 < -(P.b ⬝ᵥ d) := by linarith
    have ht_ge : (P.b ⬝ᵥ y₀ - M + 1) / (-(P.b ⬝ᵥ d)) ≤ t := le_max_right 0 _
    have hmul : P.b ⬝ᵥ y₀ - M + 1 ≤ t * (-(P.b ⬝ᵥ d)) :=
      (div_le_iff₀ hpos_bd).mp ht_ge
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hlow
    linarith
  exact Real.sInf_of_not_bddBelow hnot_bdd

/-- Convex combinations of feasible `(x, v)` pairs preserve nonemptiness of `P.recourseSet x v`. -/
theorem recourseSet_convex_comb_nonempty (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {x₁ x₂ : ιx → ℝ} {v₁ v₂ : ιv → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hne₁ : (P.recourseSet x₁ v₁).Nonempty) (hne₂ : (P.recourseSet x₂ v₂).Nonempty) :
    (P.recourseSet (a • x₁ + b • x₂) (a • v₁ + b • v₂)).Nonempty := by
  obtain ⟨y₁, hy₁⟩ := hne₁
  obtain ⟨y₂, hy₂⟩ := hne₂
  have hy₁' := (P.mem_recourseSet_iff).mp hy₁
  have hy₂' := (P.mem_recourseSet_iff).mp hy₂
  refine ⟨a • y₁ + b • y₂, (P.mem_recourseSet_iff).mpr fun k ↦ ?_⟩
  have h1 : a * (P.W *ᵥ y₁) k ≤ a * (P.h - P.T *ᵥ x₁ - P.M *ᵥ v₁) k :=
    mul_le_mul_of_nonneg_left (hy₁' k) ha
  have h2 : b * (P.W *ᵥ y₂) k ≤ b * (P.h - P.T *ᵥ x₂ - P.M *ᵥ v₂) k :=
    mul_le_mul_of_nonneg_left (hy₂' k) hb
  have hh : P.h k = a * P.h k + b * P.h k := by
    calc P.h k = (a + b) * P.h k := by rw [hab, one_mul]
      _ = a * P.h k + b * P.h k := add_mul a b (P.h k)
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    at h1 h2 ⊢
  linarith

/-- **Joint convexity inequality for `P.recourseVal`**: for any feasible `(x₁, v₁)` and
`(x₂, v₂)` and convex weights `a, b ≥ 0` with `a + b = 1`, we have
`P.recourseVal (a • x₁ + b • x₂) (a • v₁ + b • v₂) ≤
  a * P.recourseVal x₁ v₁ + b * P.recourseVal x₂ v₂`. -/
theorem recourseVal_convex_comb_le (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {x₁ x₂ : ιx → ℝ} {v₁ v₂ : ιv → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hne₁ : (P.recourseSet x₁ v₁).Nonempty) (hne₂ : (P.recourseSet x₂ v₂).Nonempty) :
    P.recourseVal (a • x₁ + b • x₂) (a • v₁ + b • v₂) ≤
      a * P.recourseVal x₁ v₁ + b * P.recourseVal x₂ v₂ := by
  have hne_comb := P.recourseSet_convex_comb_nonempty ha hb hab hne₁ hne₂
  by_cases hdual : P.RecourseDualFeasible
  · obtain ⟨lam, hlam_nonneg, hlam_eq, hlam_val⟩ :=
      P.exists_recourseDual_attained hne_comb hdual
    have hw₁ := P.dual_le_recourseVal hne₁ hlam_nonneg hlam_eq
    have hw₂ := P.dual_le_recourseVal hne₂ hlam_nonneg hlam_eq
    have hlin :
        -(lam ⬝ᵥ (P.h - P.T *ᵥ (a • x₁ + b • x₂) - P.M *ᵥ (a • v₁ + b • v₂))) =
          a * -(lam ⬝ᵥ (P.h - P.T *ᵥ x₁ - P.M *ᵥ v₁)) +
            b * -(lam ⬝ᵥ (P.h - P.T *ᵥ x₂ - P.M *ᵥ v₂)) := by
      have hvec :
          P.h - P.T *ᵥ (a • x₁ + b • x₂) - P.M *ᵥ (a • v₁ + b • v₂) =
            a • (P.h - P.T *ᵥ x₁ - P.M *ᵥ v₁) + b • (P.h - P.T *ᵥ x₂ - P.M *ᵥ v₂) := by
        ext k
        have hhk : P.h k = a * P.h k + b * P.h k := by
          calc P.h k = (a + b) * P.h k := by rw [hab, one_mul]
            _ = a * P.h k + b * P.h k := add_mul a b (P.h k)
        simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hvec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [← hlam_val, hlin]
    nlinarith
  · rw [P.recourseVal_eq_zero_of_not_dualFeasible hne_comb hdual,
      P.recourseVal_eq_zero_of_not_dualFeasible hne₁ hdual,
      P.recourseVal_eq_zero_of_not_dualFeasible hne₂ hdual]
    ring_nf
    exact le_rfl

/-- Joint convexity of `(x, v) ↦ P.recourseVal x v` on the feasible domain
`{(x, v) | (P.recourseSet x v).Nonempty}`. -/
theorem convexOn_recourseVal (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    ConvexOn ℝ {p : (ιx → ℝ) × (ιv → ℝ) | (P.recourseSet p.1 p.2).Nonempty}
      (fun p ↦ P.recourseVal p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ a b ha hb hab
    exact P.recourseSet_convex_comb_nonempty ha hb hab h₁ h₂
  · rintro ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ a b ha hb hab
    simpa [smul_eq_mul] using P.recourseVal_convex_comb_le ha hb hab h₁ h₂

/-- Convexity of `v ↦ P.recourseVal x v` on `{v | (P.recourseSet x v).Nonempty}` for fixed
first-stage decision `x`. -/
theorem convexOn_recourseVal_right (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    ConvexOn ℝ {v : ιv → ℝ | (P.recourseSet x v).Nonempty} (fun v ↦ P.recourseVal x v) := by
  refine ⟨?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    simpa [hx] using P.recourseSet_convex_comb_nonempty ha hb hab hv₁ hv₂
  · intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    simpa [hx, smul_eq_mul] using P.recourseVal_convex_comb_le ha hb hab hv₁ hv₂

/-- If `v ∈ convexHull ℝ S` and every `u ∈ S` has `(P.recourseSet x u).Nonempty`, then
`P.recourseVal x v ≤ sSup ((fun u ↦ P.recourseVal x u) '' S)` whenever the image is bounded
above (for instance when `S` is finite). -/
theorem recourseVal_le_sSup_of_mem_convexHull (P : TwoStageLinearRO ιx ιy ιv ιA ιH) {x : ιx → ℝ}
    {S : Set (ιv → ℝ)} {v : ιv → ℝ} (hv : v ∈ convexHull ℝ S)
    (hS : ∀ u ∈ S, (P.recourseSet x u).Nonempty)
    (hbdd : BddAbove ((fun u ↦ P.recourseVal x u) '' S)) :
    P.recourseVal x v ≤ sSup ((fun u ↦ P.recourseVal x u) '' S) := by
  rw [mem_convexHull_iff_exists_fintype] at hv
  obtain ⟨ι, _, w, z, hw, hw1, hz, rfl⟩ := hv
  have hconv := (P.convexOn_recourseVal_right x).map_sum_le
    (t := Finset.univ) (w := w) (p := z) (fun i _ ↦ hw i) hw1 (fun i _ ↦ hS (z i) (hz i))
  calc P.recourseVal x (∑ i : ι, w i • z i)
      ≤ ∑ i : ι, w i • P.recourseVal x (z i) := hconv
    _ ≤ ∑ i : ι, w i * sSup ((fun u ↦ P.recourseVal x u) '' S) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨z i, hz i, rfl⟩) (hw i)
    _ = (∑ i : ι, w i) * sSup ((fun u ↦ P.recourseVal x u) '' S) :=
        (Finset.sum_mul Finset.univ w _).symm
    _ = sSup ((fun u ↦ P.recourseVal x u) '' S) := by rw [hw1, one_mul]

/-- If `S : Set (ιv → ℝ)` is finite, `v ∈ convexHull ℝ S`, and every `u ∈ S` has
`(P.recourseSet x u).Nonempty`, then there exists `u ∈ S` such that
`P.recourseVal x v ≤ P.recourseVal x u`. -/
theorem exists_recourseVal_ge_of_mem_convexHull_finite (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {x : ιx → ℝ} {S : Set (ιv → ℝ)} {v : ιv → ℝ} (hSfin : S.Finite)
    (hv : v ∈ convexHull ℝ S) (hS : ∀ u ∈ S, (P.recourseSet x u).Nonempty) :
    ∃ u ∈ S, P.recourseVal x v ≤ P.recourseVal x u := by
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hv
  have hfin_ne : hSfin.toFinset.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  obtain ⟨u₀, hu₀_fin, hu₀_max⟩ :=
    Finset.exists_max_image hSfin.toFinset (fun u ↦ P.recourseVal x u) hfin_ne
  have hu₀ : u₀ ∈ S := hSfin.mem_toFinset.mp hu₀_fin
  have hle_sup : P.recourseVal x v ≤ sSup ((fun u ↦ P.recourseVal x u) '' S) :=
    P.recourseVal_le_sSup_of_mem_convexHull hv hS (hSfin.image _).bddAbove
  have hsup_le : sSup ((fun u ↦ P.recourseVal x u) '' S) ≤ P.recourseVal x u₀ := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu₀_max u (hSfin.mem_toFinset.mpr hu)
  exact ⟨u₀, hu₀, hle_sup.trans hsup_le⟩

/-! ### 3. Extreme-point representation of the recourse dual polyhedron and continuity -/

/-- Dual feasible matrix `D` encoding `-lam ≤ 0`, `Wᵀ *ᵥ lam ≤ -b`, and `-Wᵀ *ᵥ lam ≤ b`. -/
private def recourseDualMatrix (P : TwoStageLinearRO ιx ιy ιv ιA ιH) [DecidableEq ιH] :
    Matrix ((ιH ⊕ ιy) ⊕ ιy) ιH ℝ :=
  Matrix.of fun i j ↦
    match i with
    | Sum.inl (Sum.inl k) => if k = j then -1 else 0
    | Sum.inl (Sum.inr r) => P.W j r
    | Sum.inr r => -P.W j r

/-- Dual feasible right-hand side vector `d` matching `recourseDualMatrix`. -/
private def recourseDualRhs (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    (ιH ⊕ ιy) ⊕ ιy → ℝ := fun i ↦
  match i with
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr r) => -P.b r
  | Sum.inr r => P.b r

/-- Dual feasible polyhedron `{lam : ιH → ℝ | 0 ≤ lam ∧ Wᵀ *ᵥ lam = -b}` written as a finite-row
half-space polyhedron in `ιH → ℝ`. -/
private def recourseDualPolyhedron (P : TwoStageLinearRO ιx ιy ιv ιA ιH) [DecidableEq ιH] :
    Set (ιH → ℝ) :=
  P.recourseDualMatrix.halfspacePolyhedron P.recourseDualRhs

private lemma mem_recourseDualPolyhedron_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    [DecidableEq ιH] {lam : ιH → ℝ} :
    lam ∈ P.recourseDualPolyhedron ↔ 0 ≤ lam ∧ P.Wᵀ *ᵥ lam = -P.b := by
  simp only [recourseDualPolyhedron, recourseDualMatrix, recourseDualRhs,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun k ↦ ?_, funext fun r ↦ ?_⟩
    · have hk := h1 k
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hk
      have hk0 : (0 : ℝ) ≤ lam k := by linarith
      exact hk0
    · have hr2 := h2 r
      have hr3 := h3 r
      simp only [neg_mul, Finset.sum_neg_distrib] at hr3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply]
      have hcomm : (∑ j : ιH, P.W j r * lam j) = ∑ j : ιH, lam j * P.W j r :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
  · rintro ⟨hnonneg, heq⟩
    refine ⟨⟨fun k ↦ ?_, fun r ↦ ?_⟩, fun r ↦ ?_⟩
    · simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hk : (0 : ℝ) ≤ lam k := hnonneg k
      linarith
    · have hr := congrFun heq r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply] at hr
      have hcomm : (∑ j : ιH, P.W j r * lam j) = ∑ j : ιH, lam j * P.W j r :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    · have hr := congrFun heq r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply] at hr
      have hcomm : (∑ j : ιH, P.W j r * lam j) = ∑ j : ιH, lam j * P.W j r :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith

private lemma finite_extremePoints_recourseDualPolyhedron (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    [DecidableEq ιH] :
    (Set.extremePoints ℝ P.recourseDualPolyhedron).Finite :=
  Matrix.finite_extremePoints_halfspacePolyhedron _ _

private lemma exists_nonzero_ker_of_not_extremePoint_recourseDual
    (P : TwoStageLinearRO ιx ιy ιv ιA ιH) [DecidableEq ιH] {lam : ιH → ℝ}
    (hlam : lam ∈ P.recourseDualPolyhedron)
    (hnot : lam ∉ Set.extremePoints ℝ P.recourseDualPolyhedron) :
    ∃ u : ιH → ℝ, u ≠ 0 ∧ P.Wᵀ *ᵥ u = 0 ∧ ∀ k : ιH, lam k = 0 → u k = 0 := by
  change lam ∈ P.recourseDualMatrix.halfspacePolyhedron P.recourseDualRhs at hlam
  change lam ∉ Set.extremePoints ℝ (P.recourseDualMatrix.halfspacePolyhedron P.recourseDualRhs)
    at hnot
  rw [P.recourseDualMatrix.mem_extremePoints_halfspacePolyhedron_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu_act, hu_ne⟩ := hnot hlam
  obtain ⟨_, hWlam⟩ := P.mem_recourseDualPolyhedron_iff.mp hlam
  refine ⟨u, hu_ne, ?_, ?_⟩
  · ext r
    have hact : (P.recourseDualMatrix *ᵥ lam) (Sum.inl (Sum.inr r)) =
        P.recourseDualRhs (Sum.inl (Sum.inr r)) := by
      have hr := congrFun hWlam r
      simp only [recourseDualMatrix, recourseDualRhs, mulVec, dotProduct, of_apply,
        transpose_apply, Pi.neg_apply] at hr ⊢
      have hcomm : (∑ j : ιH, P.W j r * lam j) = ∑ j : ιH, lam j * P.W j r :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have hu := hu_act (Sum.inl (Sum.inr r)) hact
    simp only [recourseDualMatrix, mulVec, dotProduct, of_apply, transpose_apply,
      Pi.zero_apply] at hu ⊢
    have hcomm : (∑ j : ιH, P.W j r * u j) = ∑ j : ιH, u j * P.W j r :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  · intro k hk
    have hact : (P.recourseDualMatrix *ᵥ lam) (Sum.inl (Sum.inl k)) =
        P.recourseDualRhs (Sum.inl (Sum.inl k)) := by
      simp [recourseDualMatrix, recourseDualRhs, mulVec, dotProduct, hk]
    have hu := hu_act (Sum.inl (Sum.inl k)) hact
    simp only [recourseDualMatrix, mulVec, dotProduct, of_apply, ite_mul, neg_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hu
    linarith

/-- Every dual feasible vector `lam ∈ P.recourseDualPolyhedron` decomposes as a convex combination
of extreme points of `P.recourseDualPolyhedron` plus a dual recession ray `d ≥ 0` with
`Wᵀ *ᵥ d = 0`. -/
private lemma exists_extremePoints_decomp_recourseDual (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    [DecidableEq ιH] :
    ∀ (n : ℕ) (lam : ιH → ℝ),
      lam ∈ P.recourseDualPolyhedron →
      (Finset.univ.filter fun k : ιH ↦ lam k ≠ 0).card ≤ n →
      ∃ (m : ℕ) (w : Fin m → ℝ) (e : Fin m → (ιH → ℝ)) (d : ιH → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, e i ∈ Set.extremePoints ℝ P.recourseDualPolyhedron) ∧
        0 ≤ d ∧ P.Wᵀ *ᵥ d = 0 ∧ lam = (∑ i, w i • e i) + d := by
  intro n
  induction n with
  | zero =>
    intro lam hlam hcard
    have hext : lam ∈ Set.extremePoints ℝ P.recourseDualPolyhedron := by
      by_contra hnot
      obtain ⟨u, hu_ne, _, hu_zero⟩ :=
        P.exists_nonzero_ker_of_not_extremePoint_recourseDual hlam hnot
      apply hu_ne
      ext k
      refine hu_zero k ?_
      by_contra hk
      have hmem : k ∈ Finset.univ.filter fun k : ιH ↦ lam k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hpos : 0 < (Finset.univ.filter fun k : ιH ↦ lam k ≠ 0).card :=
        Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    exact ⟨1, fun _ ↦ 1, fun _ ↦ lam, 0, fun _ ↦ zero_le_one, by simp, fun _ ↦ hext,
      le_rfl, mulVec_zero P.Wᵀ, by simp⟩
  | succ n ih =>
    intro lam hlam hcard
    by_cases hext : lam ∈ Set.extremePoints ℝ P.recourseDualPolyhedron
    · exact ⟨1, fun _ ↦ 1, fun _ ↦ lam, 0, fun _ ↦ zero_le_one, by simp, fun _ ↦ hext,
        le_rfl, mulVec_zero P.Wᵀ, by simp⟩
    · obtain ⟨u, hu_ne, hWu, hu_zero⟩ :=
        P.exists_nonzero_ker_of_not_extremePoint_recourseDual hlam hext
      have hex_k₀ : ∃ k₀ : ιH, u k₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu_ne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex_k₀
      let v : ιH → ℝ := if 0 < u k₀ then u else -u
      have hv_pos_k₀ : 0 < v k₀ := by
        dsimp only [v]
        split_ifs with hpos
        · exact hpos
        · have hlt : u k₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk₀
          simp [hlt]
      have hWv : P.Wᵀ *ᵥ v = 0 := by
        dsimp only [v]
        split_ifs
        · exact hWu
        · rw [mulVec_neg, hWu, neg_zero]
      have hv_zero : ∀ k : ιH, lam k = 0 → v k = 0 := by
        intro k hk
        dsimp only [v]
        split_ifs
        · exact hu_zero k hk
        · simp [hu_zero k hk]
      obtain ⟨hlam_nonneg, hWlam⟩ := P.mem_recourseDualPolyhedron_iff.mp hlam
      let Spos : Finset ιH := Finset.univ.filter fun k : ιH ↦ 0 < v k
      have hSpos_ne : Spos.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hv_pos_k₀⟩⟩
      let t₁ : ℝ := Spos.inf' hSpos_ne (fun k ↦ lam k / v k)
      have ht₁_pos : 0 < t₁ := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        have hvk : 0 < v k := (Finset.mem_filter.mp hk).2
        have hlamk : 0 < lam k :=
          lt_of_le_of_ne (hlam_nonneg k) (Ne.symm fun h0 ↦ hvk.ne' (hv_zero k h0))
        exact div_pos hlamk hvk
      obtain ⟨k₁, hk₁_mem, ht₁_eq'⟩ := Finset.exists_mem_eq_inf' hSpos_ne (fun k ↦ lam k / v k)
      have ht₁_eq : t₁ = lam k₁ / v k₁ := ht₁_eq'
      have hvk₁ : 0 < v k₁ := (Finset.mem_filter.mp hk₁_mem).2
      let lam₁ : ιH → ℝ := lam - t₁ • v
      have hlam₁ : lam₁ ∈ P.recourseDualPolyhedron := by
        rw [P.mem_recourseDualPolyhedron_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · simp only [lam₁, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hvk : 0 < v k
          · have hle : t₁ ≤ lam k / v k :=
              Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩)
            have hmul : t₁ * v k ≤ lam k := (le_div_iff₀ hvk).mp hle
            linarith
          · have hvle : v k ≤ 0 := not_lt.mp hvk
            have hmul : t₁ * v k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le hvle
            have hlk : (0 : ℝ) ≤ lam k := hlam_nonneg k
            linarith
        · simp only [lam₁, mulVec_sub, mulVec_smul, hWlam, hWv, smul_zero, sub_zero]
      have hlam₁_k₁ : lam₁ k₁ = 0 := by
        simp only [lam₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [ht₁_eq, div_mul_cancel₀ _ hvk₁.ne', sub_self]
      have hcard₁ : (Finset.univ.filter fun k : ιH ↦ lam₁ k ≠ 0).card ≤ n := by
        have hsub : (Finset.univ.filter fun k : ιH ↦ lam₁ k ≠ 0) ⊂
            (Finset.univ.filter fun k : ιH ↦ lam k ≠ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            intro h0
            apply hk
            simp [lam₁, h0, hv_zero k h0]
          · have hk₁_in : k₁ ∈ Finset.univ.filter fun k : ιH ↦ lam k ≠ 0 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, fun h0 ↦ hvk₁.ne' (hv_zero k₁ h0)⟩
            rw [← heq] at hk₁_in
            exact (Finset.mem_filter.mp hk₁_in).2 hlam₁_k₁
        have hlt := Finset.card_lt_card hsub
        omega
      by_cases hneg : ∃ k : ιH, v k < 0
      · let Sneg : Finset ιH := Finset.univ.filter fun k : ιH ↦ v k < 0
        obtain ⟨kneg, hkneg⟩ := hneg
        have hSneg_ne : Sneg.Nonempty := ⟨kneg, Finset.mem_filter.mpr ⟨Finset.mem_univ kneg, hkneg⟩⟩
        let t₂ : ℝ := Sneg.inf' hSneg_ne (fun k ↦ lam k / (-v k))
        have ht₂_pos : 0 < t₂ := by
          rw [Finset.lt_inf'_iff]
          intro k hk
          have hvk : v k < 0 := (Finset.mem_filter.mp hk).2
          have hlamk : 0 < lam k :=
            lt_of_le_of_ne (hlam_nonneg k) (Ne.symm fun h0 ↦ hvk.ne (hv_zero k h0))
          exact div_pos hlamk (neg_pos.mpr hvk)
        obtain ⟨k₂, hk₂_mem, ht₂_eq'⟩ := Finset.exists_mem_eq_inf' hSneg_ne (fun k ↦ lam k / (-v k))
        have ht₂_eq : t₂ = lam k₂ / (-v k₂) := ht₂_eq'
        have hvk₂ : v k₂ < 0 := (Finset.mem_filter.mp hk₂_mem).2
        let lam₂ : ιH → ℝ := lam + t₂ • v
        have hlam₂ : lam₂ ∈ P.recourseDualPolyhedron := by
          rw [P.mem_recourseDualPolyhedron_iff]
          refine ⟨fun k ↦ ?_, ?_⟩
          · simp only [lam₂, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hvk : v k < 0
            · have hle : t₂ ≤ lam k / (-v k) :=
                Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩)
              have hmul : t₂ * (-v k) ≤ lam k := (le_div_iff₀ (neg_pos.mpr hvk)).mp hle
              linarith
            · have hvge : 0 ≤ v k := not_lt.mp hvk
              have hmul : 0 ≤ t₂ * v k := mul_nonneg ht₂_pos.le hvge
              have hlk : (0 : ℝ) ≤ lam k := hlam_nonneg k
              linarith
          · simp only [lam₂, mulVec_add, mulVec_smul, hWlam, hWv, smul_zero, add_zero]
        have hlam₂_k₂ : lam₂ k₂ = 0 := by
          have hneg_ne : -v k₂ ≠ 0 := (neg_pos.mpr hvk₂).ne'
          simp only [lam₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [ht₂_eq]
          have hmul : lam k₂ / (-v k₂) * v k₂ = -lam k₂ := by
            rw [div_mul_eq_mul_div, div_eq_iff hneg_ne]
            ring
          linarith
        have hcard₂ : (Finset.univ.filter fun k : ιH ↦ lam₂ k ≠ 0).card ≤ n := by
          have hsub : (Finset.univ.filter fun k : ιH ↦ lam₂ k ≠ 0) ⊂
              (Finset.univ.filter fun k : ιH ↦ lam k ≠ 0) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              intro h0
              apply hk
              simp [lam₂, h0, hv_zero k h0]
            · have hk₂_in : k₂ ∈ Finset.univ.filter fun k : ιH ↦ lam k ≠ 0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, fun h0 ↦ hvk₂.ne (hv_zero k₂ h0)⟩
              rw [← heq] at hk₂_in
              exact (Finset.mem_filter.mp hk₂_in).2 hlam₂_k₂
          have hlt := Finset.card_lt_card hsub
          omega
        obtain ⟨m₁, w₁, e₁, d₁, hw₁, hw₁_sum, he₁, hd₁_nonneg, hWd₁, hlam₁_eq⟩ :=
          ih lam₁ hlam₁ hcard₁
        obtain ⟨m₂, w₂, e₂, d₂, hw₂, hw₂_sum, he₂, hd₂_nonneg, hWd₂, hlam₂_eq⟩ :=
          ih lam₂ hlam₂ hcard₂
        have hdenom_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        let a : ℝ := t₂ / (t₁ + t₂)
        let b : ℝ := t₁ / (t₁ + t₂)
        have ha : 0 ≤ a := div_nonneg ht₂_pos.le hdenom_pos.le
        have hb : 0 ≤ b := div_nonneg ht₁_pos.le hdenom_pos.le
        have hab : a + b = 1 := by
          dsimp only [a, b]
          rw [← add_div, add_comm, div_self hdenom_pos.ne']
        refine ⟨m₁ + m₂, Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j),
          Fin.addCases e₁ e₂, a • d₁ + b • d₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          cases i using Fin.addCases with
          | left i₁ => simp only [Fin.addCases_left]; exact mul_nonneg ha (hw₁ i₁)
          | right i₂ => simp only [Fin.addCases_right]; exact mul_nonneg hb (hw₂ i₂)
        · rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw₁_sum, hw₂_sum,
            mul_one, hab]
        · intro i
          cases i using Fin.addCases with
          | left i₁ => simp only [Fin.addCases_left]; exact he₁ i₁
          | right i₂ => simp only [Fin.addCases_right]; exact he₂ i₂
        · exact add_nonneg (smul_nonneg ha hd₁_nonneg) (smul_nonneg hb hd₂_nonneg)
        · rw [mulVec_add, mulVec_smul, mulVec_smul, hWd₁, hWd₂, smul_zero, smul_zero, add_zero]
        · rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum]
          ext k
          have h1 := congrFun hlam₁_eq k
          have h2 := congrFun hlam₂_eq k
          simp only [lam₁, lam₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          have ha1 : a * (lam k - t₁ * v k) = a * ((∑ i, w₁ i • e₁ i) k + d₁ k) :=
            congrArg (a * ·) h1
          have hb2 : b * (lam k + t₂ * v k) = b * ((∑ i, w₂ i • e₂ i) k + d₂ k) :=
            congrArg (b * ·) h2
          have hcomb : a * lam k + b * lam k = lam k := by
            rw [← add_mul, hab, one_mul]
          have hcancel : a * (t₁ * v k) = b * (t₂ * v k) := by
            dsimp only [a, b]
            ring
          linarith
      · push Not at hneg
        obtain ⟨m, w, e, d, hw, hw_sum, he, hd_nonneg, hWd, hlam₁_eq⟩ := ih lam₁ hlam₁ hcard₁
        refine ⟨m, w, e, d + t₁ • v, hw, hw_sum, he,
          add_nonneg hd_nonneg (smul_nonneg ht₁_pos.le hneg), ?_, ?_⟩
        · rw [mulVec_add, mulVec_smul, hWd, hWv, smul_zero, add_zero]
        · ext k
          have h1 := congrFun hlam₁_eq k
          simp only [lam₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
          linarith

/-- Under dual feasibility `P.RecourseDualFeasible`, the set of extreme points of the recourse
dual polyhedron is nonempty. -/
private lemma extremePoints_recourseDualPolyhedron_nonempty (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    [DecidableEq ιH] (hdual : P.RecourseDualFeasible) :
    (Set.extremePoints ℝ P.recourseDualPolyhedron).Nonempty := by
  obtain ⟨lam, hlam_nonneg, hlam_eq⟩ := hdual
  have hlam : lam ∈ P.recourseDualPolyhedron :=
    P.mem_recourseDualPolyhedron_iff.mpr ⟨hlam_nonneg, hlam_eq⟩
  obtain ⟨m, w, e, _, _, hw_sum, he, _, _, _⟩ :=
    P.exists_extremePoints_decomp_recourseDual _ lam hlam le_rfl
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    exact absurd hw_sum (by simp)
  exact ⟨e (⟨0, hm⟩ : Fin m), he (⟨0, hm⟩ : Fin m)⟩

/-- **Vertex representation of `P.recourseVal`**: when `(P.recourseSet x v).Nonempty` and
`P.RecourseDualFeasible`, `P.recourseVal x v` equals the maximum of
`-(e ⬝ᵥ (h - T *ᵥ x - M *ᵥ v))` over the finite nonempty set of extreme points `e` of the
recourse dual polyhedron. -/
private lemma recourseVal_eq_sup'_extremePoints_dual (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    [DecidableEq ιH] {x : ιx → ℝ} {v : ιv → ℝ} (hne : (P.recourseSet x v).Nonempty)
    (hdual : P.RecourseDualFeasible) :
    P.recourseVal x v =
      (P.finite_extremePoints_recourseDualPolyhedron.toFinset).sup'
        (P.finite_extremePoints_recourseDualPolyhedron.toFinset_nonempty.mpr
          (P.extremePoints_recourseDualPolyhedron_nonempty hdual))
        (fun e ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) := by
  let E := P.finite_extremePoints_recourseDualPolyhedron.toFinset
  have hE_ne : E.Nonempty :=
    P.finite_extremePoints_recourseDualPolyhedron.toFinset_nonempty.mpr
      (P.extremePoints_recourseDualPolyhedron_nonempty hdual)
  refine le_antisymm ?_ ?_
  · obtain ⟨lam, hlam_nonneg, hlam_eq, hlam_val⟩ := P.exists_recourseDual_attained hne hdual
    have hlam : lam ∈ P.recourseDualPolyhedron :=
      P.mem_recourseDualPolyhedron_iff.mpr ⟨hlam_nonneg, hlam_eq⟩
    obtain ⟨m, w, e, d, hw, hw_sum, he, hd_nonneg, hWd, hlam_decomp⟩ :=
      P.exists_extremePoints_decomp_recourseDual _ lam hlam le_rfl
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀' := (P.mem_recourseSet_iff).mp hy₀
    have hd_le : -(d ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) ≤ 0 := by
      have hpair : (P.Wᵀ *ᵥ d) ⬝ᵥ y₀ = d ⬝ᵥ (P.W *ᵥ y₀) :=
        transpose_mulVec_dotProduct P.W d y₀
      have hle : d ⬝ᵥ (P.W *ᵥ y₀) ≤ d ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy₀' k) (hd_nonneg k)
      rw [hWd, zero_dotProduct] at hpair
      linarith
    rw [← hlam_val, hlam_decomp, add_dotProduct, neg_add]
    calc -((∑ i : Fin m, w i • e i) ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) +
          -(d ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))
        ≤ -((∑ i : Fin m, w i • e i) ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) + 0 := by gcongr
      _ = ∑ i : Fin m, w i * -(e i ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)) := by
          rw [add_zero, sum_dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_dotProduct, smul_eq_mul, mul_neg]
      _ ≤ ∑ i : Fin m, w i * E.sup' hE_ne (fun e' ↦ -(e' ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
          exact Finset.le_sup' (f := fun e' ↦ -(e' ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)))
            (P.finite_extremePoints_recourseDualPolyhedron.mem_toFinset.mpr (he i))
      _ = (∑ i : Fin m, w i) * E.sup' hE_ne (fun e' ↦ -(e' ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) :=
          (Finset.sum_mul Finset.univ w _).symm
      _ = E.sup' hE_ne (fun e' ↦ -(e' ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) := by rw [hw_sum, one_mul]
  · rw [Finset.sup'_le_iff]
    intro e he_mem
    have he_ext : e ∈ Set.extremePoints ℝ P.recourseDualPolyhedron :=
      P.finite_extremePoints_recourseDualPolyhedron.mem_toFinset.mp he_mem
    obtain ⟨he_nonneg, he_eq⟩ := P.mem_recourseDualPolyhedron_iff.mp he_ext.1
    exact P.dual_le_recourseVal hne he_nonneg he_eq

/-- Under dual feasibility `P.RecourseDualFeasible`, `v ↦ P.recourseVal x v` is continuous on the
feasible uncertainty domain `{v : ιv → ℝ | (P.recourseSet x v).Nonempty}`. -/
theorem continuousOn_recourseVal_right (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ)
    (hdual : P.RecourseDualFeasible) :
    ContinuousOn (fun v ↦ P.recourseVal x v) {v : ιv → ℝ | (P.recourseSet x v).Nonempty} := by
  classical
  let E := P.finite_extremePoints_recourseDualPolyhedron.toFinset
  have hE_ne : E.Nonempty :=
    P.finite_extremePoints_recourseDualPolyhedron.toFinset_nonempty.mpr
      (P.extremePoints_recourseDualPolyhedron_nonempty hdual)
  have hcont' : Continuous
      (E.sup' hE_ne fun e (v : ιv → ℝ) ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) := by
    refine Continuous.finset_sup' hE_ne fun e _ ↦ ?_
    have hlin : (fun v : ιv → ℝ ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) =
        fun v ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x)) + ∑ j : ιv, (P.Mᵀ *ᵥ e) j * v j := by
      ext v
      rw [dotProduct_sub, ← transpose_mulVec_dotProduct]
      simp only [dotProduct]
      ring
    rw [hlin]
    fun_prop
  have hcont : Continuous
      (fun v : ιv → ℝ ↦ E.sup' hE_ne (fun e ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v)))) := by
    convert hcont' using 1
    ext v
    exact (Finset.sup'_apply
      (f := fun e (v : ιv → ℝ) ↦ -(e ⬝ᵥ (P.h - P.T *ᵥ x - P.M *ᵥ v))) hE_ne v).symm
  exact hcont.continuousOn.congr fun v hv ↦ P.recourseVal_eq_sup'_extremePoints_dual hv hdual

end TwoStageLinearRO

end RecourseDuality

/-! ### 4. Multi-subset uncertainty set (`\eqref{eq:union_set}`) and worst-case RO objective -/

section MultiSubsetRO

/-- Union representation `\mathcal{V} := \bigcup_{k} \mathcal{V}_k` (`\eqref{eq:union_set}`) of a
multi-subset uncertainty set indexed by `κ`. -/
def unionUncertaintySet {κ ιv : Type*} (Vsub : κ → Set (ιv → ℝ)) : Set (ιv → ℝ) :=
  ⋃ k, Vsub k

/-- Definitional equality for `unionUncertaintySet`. -/
lemma unionUncertaintySet_def {κ ιv : Type*} (Vsub : κ → Set (ιv → ℝ)) :
    unionUncertaintySet Vsub = ⋃ k, Vsub k := by
  simp only [unionUncertaintySet]

/-- Membership in `unionUncertaintySet Vsub` holds if and only if `v ∈ Vsub k` for some `k`. -/
@[simp, grind =]
lemma mem_unionUncertaintySet_iff {κ ιv : Type*} {Vsub : κ → Set (ιv → ℝ)} {v : ιv → ℝ} :
    v ∈ unionUncertaintySet Vsub ↔ ∃ k, v ∈ Vsub k := by
  simp only [unionUncertaintySet, Set.mem_iUnion]

/-- Each subset `Vsub k` is contained in `unionUncertaintySet Vsub`. -/
lemma subset_unionUncertaintySet {κ ιv : Type*} (Vsub : κ → Set (ιv → ℝ)) (k : κ) :
    Vsub k ⊆ unionUncertaintySet Vsub :=
  Set.subset_iUnion Vsub k

/-- `unionUncertaintySet Vsub` is nonempty if and only if some subset `Vsub k` is nonempty. -/
@[simp]
lemma unionUncertaintySet_nonempty_iff {κ ιv : Type*} {Vsub : κ → Set (ιv → ℝ)} :
    (unionUncertaintySet Vsub).Nonempty ↔ ∃ k, (Vsub k).Nonempty := by
  simp only [unionUncertaintySet, Set.nonempty_iUnion]

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- Worst-case second-stage recourse value `\sup_{v \in \mathcal{V}} \inf_{y} b^\top y` for a
first-stage decision `x`. -/
noncomputable def worstCaseRecourse (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) : ℝ :=
  sSup ((fun v ↦ P.recourseVal x v) '' P.V)

/-- Definitional equality for `TwoStageLinearRO.worstCaseRecourse`. -/
lemma worstCaseRecourse_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    P.worstCaseRecourse x = sSup ((fun v ↦ P.recourseVal x v) '' P.V) := by
  simp only [worstCaseRecourse]

/-- Two-stage robust optimization objective `c^\top x + \sup_{v \in \mathcal{V}} \inf_{y} b^\top y`
(`\eqref{eq:worst_obj}`). -/
noncomputable def roObjective (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) : ℝ :=
  P.c ⬝ᵥ x + P.worstCaseRecourse x

/-- Definitional equality for `TwoStageLinearRO.roObjective`. -/
lemma roObjective_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    P.roObjective x = P.c ⬝ᵥ x + P.worstCaseRecourse x := by
  simp only [roObjective]

/-- Optimal value `\inf_{x} \mathrm{roObjective}(x)` of the two-stage linear RO problem
`\eqref{eq:ro}` over first-stage feasible decisions `x`. -/
noncomputable def roOptVal (P : TwoStageLinearRO ιx ιy ιv ιA ιH) : ℝ :=
  sInf ((fun x ↦ P.roObjective x) '' {x | P.FirstStageFeasible x})

/-- Definitional equality for `TwoStageLinearRO.roOptVal`. -/
lemma roOptVal_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH) :
    P.roOptVal = sInf ((fun x ↦ P.roObjective x) '' {x | P.FirstStageFeasible x}) := by
  simp only [roOptVal]

/-- Decomposition of `P.worstCaseRecourse x` over a finite nonempty union of compact uncertainty
subsets `P.V = unionUncertaintySet Vsub`: the worst-case recourse value equals the maximum of
the subset-wise suprema. -/
theorem worstCaseRecourse_eq_iSup_subsets (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {κ : Type*} [Fintype κ] [Nonempty κ] {Vsub : κ → Set (ιv → ℝ)}
    (hV : P.V = unionUncertaintySet Vsub) (hne_sub : ∀ k, (Vsub k).Nonempty)
    (hcomp_sub : ∀ k, IsCompact (Vsub k)) {x : ιx → ℝ}
    (hrc_x : ∀ v ∈ P.V, (P.recourseSet x v).Nonempty) (hdual : P.RecourseDualFeasible) :
    P.worstCaseRecourse x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k)) := by
  have hsub_bdd (k : κ) : BddAbove ((fun v ↦ P.recourseVal x v) '' Vsub k) := by
    have hsub_feas : Vsub k ⊆ {v : ιv → ℝ | (P.recourseSet x v).Nonempty} := fun v hv ↦
      hrc_x v (hV ▸ subset_unionUncertaintySet Vsub k hv)
    exact ((hcomp_sub k).image_of_continuousOn
      ((P.continuousOn_recourseVal_right x hdual).mono hsub_feas)).bddAbove
  have hV_bdd : BddAbove ((fun v ↦ P.recourseVal x v) '' P.V) := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [hV, mem_unionUncertaintySet_iff] at hv
    obtain ⟨k, hvk⟩ := hv
    exact (le_csSup (hsub_bdd k) ⟨v, hvk, rfl⟩).trans
      (Finset.le_sup' (fun k ↦ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k)) (Finset.mem_univ k))
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hV_ne : P.V.Nonempty := hV ▸ unionUncertaintySet_nonempty_iff.mpr ⟨k₀, hne_sub k₀⟩
    refine csSup_le (hV_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [hV, mem_unionUncertaintySet_iff] at hv
    obtain ⟨k, hvk⟩ := hv
    exact (le_csSup (hsub_bdd k) ⟨v, hvk, rfl⟩).trans
      (Finset.le_sup' (fun k ↦ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k)) (Finset.mem_univ k))
  · rw [Finset.sup'_le_iff]
    intro k _
    refine csSup_le ((hne_sub k).image _) ?_
    rintro _ ⟨v, hvk, rfl⟩
    exact le_csSup hV_bdd ⟨v, hV ▸ subset_unionUncertaintySet Vsub k hvk, rfl⟩

/-- **Extreme-point worst-case attainment across polyhedral uncertainty subsets**: when
`P.V = unionUncertaintySet (fun k ↦ (D k).halfspacePolyhedron (d k))` is a finite nonempty union
of nonempty bounded half-space polyhedra, `P.FirstStageFeasible x`, `P.RelativelyCompleteRecourse`,
and `P.RecourseDualFeasible`, the worst-case recourse value `P.worstCaseRecourse x` is attained at
an extreme point of one of the polyhedral subsets. -/
theorem exists_worstCaseRecourse_attained_extremePoint (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {κ : Type*} [Finite κ] [Nonempty κ] {ιD : κ → Type*} [∀ k, Finite (ιD k)]
    (D : ∀ k : κ, Matrix (ιD k) ιv ℝ) (d : ∀ k : κ, ιD k → ℝ)
    (hV : P.V = unionUncertaintySet (fun k ↦ (D k).halfspacePolyhedron (d k)))
    (hne_sub : ∀ k, ((D k).halfspacePolyhedron (d k)).Nonempty)
    (hbdd_sub : ∀ k, Bornology.IsBounded ((D k).halfspacePolyhedron (d k)))
    {x : ιx → ℝ} (hx : P.FirstStageFeasible x) (hrc : P.RelativelyCompleteRecourse)
    (hdual : P.RecourseDualFeasible) :
    ∃ k : κ, ∃ v ∈ Set.extremePoints ℝ ((D k).halfspacePolyhedron (d k)),
      P.worstCaseRecourse x = P.recourseVal x v := by
  have := Fintype.ofFinite κ
  let Vsub : κ → Set (ιv → ℝ) := fun k ↦ (D k).halfspacePolyhedron (d k)
  have hcomp_sub (k : κ) : IsCompact (Vsub k) :=
    Metric.isCompact_of_isClosed_isBounded ((D k).isClosed_halfspacePolyhedron (d k)) (hbdd_sub k)
  have hdecomp := P.worstCaseRecourse_eq_iSup_subsets hV hne_sub hcomp_sub (hrc x hx) hdual
  obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k ↦ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k))
  let E : Set (ιv → ℝ) := Set.extremePoints ℝ (Vsub k₀)
  have hE_fin : E.Finite := (D k₀).finite_extremePoints_halfspacePolyhedron (d k₀)
  have hconv_E : convexHull ℝ E = Vsub k₀ :=
    (D k₀).convexHull_extremePoints_halfspacePolyhedron (hbdd_sub k₀)
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hv_emp : Vsub k₀ = ∅ := by
      rw [← hconv_E, hemp]
      simp
    exact (hne_sub k₀).ne_empty hv_emp
  have hE_fin_ne : hE_fin.toFinset.Nonempty := hE_fin.toFinset_nonempty.mpr hE_ne
  obtain ⟨v₀, hv₀_fin, hv₀_max⟩ :=
    Finset.exists_max_image hE_fin.toFinset (fun v ↦ P.recourseVal x v) hE_fin_ne
  have hv₀_ext : v₀ ∈ E := hE_fin.mem_toFinset.mp hv₀_fin
  have hE_feas : ∀ u ∈ E, (P.recourseSet x u).Nonempty := fun u hu ↦
    hrc x hx u (hV ▸ subset_unionUncertaintySet Vsub k₀ (extremePoints_subset hu))
  have hsub_le : sSup ((fun v ↦ P.recourseVal x v) '' Vsub k₀) ≤ P.recourseVal x v₀ := by
    refine csSup_le ((hne_sub k₀).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [← hconv_E] at hv
    obtain ⟨u, hu_ext, hvu⟩ := P.exists_recourseVal_ge_of_mem_convexHull_finite hE_fin hv hE_feas
    exact hvu.trans (hv₀_max u (hE_fin.mem_toFinset.mpr hu_ext))
  have hle_sup : P.recourseVal x v₀ ≤ sSup ((fun v ↦ P.recourseVal x v) '' Vsub k₀) := by
    have hsub_feas : Vsub k₀ ⊆ {v : ιv → ℝ | (P.recourseSet x v).Nonempty} := fun v hv ↦
      hrc x hx v (hV ▸ subset_unionUncertaintySet Vsub k₀ hv)
    have hsub_bdd : BddAbove ((fun v ↦ P.recourseVal x v) '' Vsub k₀) :=
      ((hcomp_sub k₀).image_of_continuousOn
        ((P.continuousOn_recourseVal_right x hdual).mono hsub_feas)).bddAbove
    exact le_csSup hsub_bdd ⟨v₀, extremePoints_subset hv₀_ext, rfl⟩
  exact ⟨k₀, v₀, hv₀_ext, by rw [hdecomp, hk₀_eq]; exact le_antisymm hsub_le hle_sup⟩

end TwoStageLinearRO

end MultiSubsetRO

end Papers.arxiv_2502_11867
