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

public import PaperLib.Optimization.Convex.McCormick.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2510_20650.Relaxation

/-!
# Quadratically Constrained Quadratic Programs and McCormick Relaxations

This module formalizes under standard Lean axioms the general quadratically constrained quadratic
programming (QCQP) formulation, bilinear bipartite programs (BBPs), the lifted McCormick linear
programming relaxation, spatial branching on box domains, and the remaining optimality gap metric
of Santanu S. Dey, Dahye Han, and Yang Wang, *"Extreme Strong Branching for QCQPs"*
(`arXiv:2510.20650v1`):

1. **Quadratic forms, box domains, and general QCQPs**: Quadratic functions
   `quadFun Q p x = x ⬝ᵥ Q.mulVec x + p ⬝ᵥ x`, hyperrectangular variable boxes `boxSet lb ub`,
   compactness and convexity of box domains, the `QCQP` problem structure with objective
   `QCQP.obj`, constraints `QCQP.constraintVal`, compact feasible set `QCQP.feasibleSet`,
   extended-real optimal value `QCQP.minObjVal`, global minimizer attainment, and bipartite
   bilinear programs (`QCQP.IsBipartiteBilinear`).
2. **McCormick envelopes (`PaperLib.Optimization.McCormick.Basic`)**: The entrywise McCormick
   linear inequalities (`InMcCormickEnvelope`, defined via `Optimization.mccormickLower` and
   `Optimization.mccormickUpper` and linked to `Optimization.IsMcCormickEnv`) for an auxiliary
   matrix `W` approximating `outerProd x`, envelope validity on `boxSet lb ub`, pointwise lower and
   upper linear bounds, exactness whenever a coordinate lies at its lower or upper bound (and on
   singleton boxes `lb = ub`), the classical quarter-width gap bound
   `|W i j - x i * x j| ≤ (ub i - lb i) * (ub j - lb j) / 4`, and monotonicity of envelope
   membership under box expansion (`inMcCormickEnvelope_mono`).
3. **Lifted McCormick LP relaxation and spatial branching**: Linearized quadratic forms
   `linQuadFun`, the lifted McCormick polyhedron `QCQP.mccormickLiftedSet`, convexity, closedness,
   and unconditional compactness of `QCQP.mccormickLiftedSet`, LP minimizer attainment, the valid
   dual bound `P.mccormickMinVal lb ub ≤ P.minObjVal lb ub`, exactness on degenerate boxes, child
   box updates `branchUpperBound` and `branchLowerBound`, monotonicity of left- and right-child
   McCormick values in the branching threshold `α`, projected epigraph convex relaxations
   `QCQP.mccormickEpigraphSet` bridging to `epigraphLift`, and a concrete nonconvex two-variable
   bipartite bilinear benchmark instance exhibiting a strict root relaxation gap and strict dual
   bound improvement on both branched children.
4. **Remaining optimality gap**: Relative gap `remainingOptimalityGap zStar zLb` and percentage
   `remainingOptimalityGapPct zStar zLb`, non-negativity, zero-gap characterization for
   `zStar ≠ 0`, and strict/weak decrease as valid lower bounds `zLb ≤ zStar` tighten.

## Main declarations

* `Papers.arxiv_2510_20650.quadFun`, `Papers.arxiv_2510_20650.boxSet`,
  `Papers.arxiv_2510_20650.QCQP`: quadratic functions, variable bound boxes, and general QCQPs.
* `Papers.arxiv_2510_20650.QCQP.IsBipartiteBilinear`: bipartite bilinear QCQP predicate.
* `Papers.arxiv_2510_20650.InMcCormickEnvelope`, `Papers.arxiv_2510_20650.outerProd`,
  `Papers.arxiv_2510_20650.abs_sub_mul_le_quarter_width`,
  `Papers.arxiv_2510_20650.inMcCormickEnvelope_mono`: McCormick envelope inequalities, error
  bounds, and box-inclusion monotonicity.
* `Papers.arxiv_2510_20650.QCQP.mccormickLiftedSet`,
  `Papers.arxiv_2510_20650.QCQP.mccormickMinVal`,
  `Papers.arxiv_2510_20650.mccormickMinVal_le_minObjVal`,
  `Papers.arxiv_2510_20650.isCompact_mccormickLiftedSet`: lifted McCormick LP relaxation, dual
  bound, and compactness.
* `Papers.arxiv_2510_20650.branchUpperBound`, `Papers.arxiv_2510_20650.branchLowerBound`,
  `Papers.arxiv_2510_20650.antitone_mccormickLeftVal`,
  `Papers.arxiv_2510_20650.monotone_mccormickRightVal`,
  `Papers.arxiv_2510_20650.QCQP.mccormickEpigraphSet`: branched McCormick relaxations and
  epigraph projection.
* `Papers.arxiv_2510_20650.remainingOptimalityGap`,
  `Papers.arxiv_2510_20650.remainingOptimalityGapPct`: remaining optimality gap metrics.

## Source correspondence

* Section 1 & Section 4.1 (`main_arxiv.tex`, lines 86, 368, 469):
  `QCQP.IsBipartiteBilinear`, `Q0_diag_eq_zero_of_isBipartiteBilinear`,
  `Q_diag_eq_zero_of_isBipartiteBilinear`.
* Section 3 (`\label{eq:general_qcqp}`, lines 320–330):
  `quadFun`, `boxSet`, `QCQP`, `QCQP.obj`, `QCQP.constraintVal`, `QCQP.feasibleSet`,
  `QCQP.minObjVal`, `exists_global_minimizer_of_feasible`.
* Section 3 (`\label{eq:mccormick_relaxation}`, lines 334–349):
  `InMcCormickEnvelope`, `outerProd`, `inMcCormickEnvelope_outerProd`,
  `abs_sub_mul_le_quarter_width`, `inMcCormickEnvelope_mono`, `linQuadFun`,
  `QCQP.mccormickLiftedSet`, `QCQP.mccormickObj`, `QCQP.mccormickMinVal`,
  `mccormickMinVal_le_minObjVal`, `branchUpperBound`, `branchLowerBound`,
  `antitone_mccormickLeftVal`, `monotone_mccormickRightVal`, `QCQP.mccormickEpigraphSet`.
* Section 4 (`\label{section:comp_results}`, line 361):
  `remainingOptimalityGap`, `remainingOptimalityGapPct`, `remainingOptimalityGap_eq_zero_iff`,
  `remainingOptimalityGap_anti_lb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20650

open PaperLib

/-! ### Quadratic functions and hyperrectangular variable boxes -/

/-- Inhomogeneous quadratic function `x ↦ x ⬝ᵥ Q.mulVec x + p ⬝ᵥ x` on `Fin n → ℝ`. -/
def quadFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ Q.mulVec x + p ⬝ᵥ x

/-- Unfolding equation for `quadFun`. -/
theorem quadFun_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ) :
    quadFun Q p x = x ⬝ᵥ Q.mulVec x + p ⬝ᵥ x := rfl

/-- Evaluating `quadFun Q p` at the origin yields `0`. -/
@[simp, grind =]
theorem quadFun_zero_x {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    quadFun Q p 0 = 0 := by simp [quadFun]

/-- When the quadratic matrix vanishes, `quadFun 0 p x` reduces to `p ⬝ᵥ x`. -/
theorem quadFun_zero_matrix {n : ℕ} (p x : Fin n → ℝ) :
    quadFun 0 p x = p ⬝ᵥ x := by simp [quadFun]

/-- Coordinate double-sum expansion of `quadFun Q p x`. -/
theorem quadFun_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ) :
    quadFun Q p x = (∑ i, ∑ j, Q i j * (x i * x j)) + p ⬝ᵥ x := by
  rw [quadFun_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every quadratic function `quadFun Q p : (Fin n → ℝ) → ℝ` is continuous. -/
theorem continuous_quadFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Continuous (quadFun Q p) := by
  unfold quadFun
  exact (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).add
    (continuous_const.dotProduct continuous_id)

/-- Axis-aligned coordinate box `{x : Fin n → ℝ | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}` defined by lower
and upper bound vectors `lb` and `ub`. -/
def boxSet {n : ℕ} (lb ub : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}

/-- Unfolding equation for `boxSet`. -/
theorem boxSet_def {n : ℕ} (lb ub : Fin n → ℝ) :
    boxSet lb ub = {x | ∀ i, lb i ≤ x i ∧ x i ≤ ub i} := rfl

/-- Coordinatewise membership characterization for `boxSet lb ub`. -/
@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {lb ub x : Fin n → ℝ} :
    x ∈ boxSet lb ub ↔ ∀ i, lb i ≤ x i ∧ x i ≤ ub i := Iff.rfl

/-- Representation of `boxSet lb ub` as a Cartesian product of closed intervals `Set.Icc`. -/
theorem boxSet_eq_univ_pi {n : ℕ} (lb ub : Fin n → ℝ) :
    boxSet lb ub = Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i) := by
  ext x; simp [Set.Icc]

/-- `boxSet lb ub` is nonempty if and only if `lb i ≤ ub i` for every coordinate `i`. -/
theorem boxSet_nonempty_iff {n : ℕ} {lb ub : Fin n → ℝ} :
    (boxSet lb ub).Nonempty ↔ ∀ i, lb i ≤ ub i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨lb, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- If `ub i < lb i` at some coordinate `i`, then `boxSet lb ub` is empty. -/
theorem boxSet_eq_empty_of_lt {n : ℕ} {lb ub : Fin n → ℝ} {i : Fin n} (h : ub i < lb i) :
    boxSet lb ub = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ h.not_ge ((hx i).1.trans (hx i).2)

/-- When the lower and upper bound vectors coincide, `boxSet lb lb` is the singleton `{lb}`. -/
@[simp, grind =]
theorem boxSet_self {n : ℕ} (lb : Fin n → ℝ) : boxSet lb lb = {lb} := by
  ext x
  simp only [mem_boxSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext fun i ↦ le_antisymm (h i).2 (h i).1,
    fun h ↦ h ▸ fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Every coordinate box `boxSet lb ub` is convex. -/
theorem convex_boxSet {n : ℕ} (lb ub : Fin n → ℝ) : Convex ℝ (boxSet lb ub) :=
  boxSet_eq_univ_pi lb ub ▸ convex_pi fun i _ ↦ convex_Icc (lb i) (ub i)

/-- Every coordinate box `boxSet lb ub` is topologically closed. -/
theorem isClosed_boxSet {n : ℕ} (lb ub : Fin n → ℝ) : IsClosed (boxSet lb ub) :=
  boxSet_eq_univ_pi lb ub ▸ isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every coordinate box `boxSet lb ub` is compact. -/
theorem isCompact_boxSet {n : ℕ} (lb ub : Fin n → ℝ) : IsCompact (boxSet lb ub) :=
  boxSet_eq_univ_pi lb ub ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Relaxing lower bounds downward and upper bounds upward expands `boxSet`. -/
theorem boxSet_mono {n : ℕ} {lb₁ ub₁ lb₂ ub₂ : Fin n → ℝ}
    (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i) :
    boxSet lb₁ ub₁ ⊆ boxSet lb₂ ub₂ :=
  fun _ hx i ↦ ⟨(hlb i).trans (hx i).1, (hx i).2.trans (hub i)⟩

/-! ### General QCQPs and bilinear bipartite programs -/

/-- General quadratically constrained quadratic program in `n` decision variables and `m`
quadratic inequality constraints `x ⬝ᵥ (Q k).mulVec x + p k ⬝ᵥ x ≤ r k`. -/
@[ext]
structure QCQP (n m : ℕ) where
  /-- Quadratic matrix of the objective function. -/
  Q0 : Matrix (Fin n) (Fin n) ℝ
  /-- Linear coefficient vector of the objective function. -/
  p0 : Fin n → ℝ
  /-- Quadratic matrices of the `m` inequality constraints. -/
  Q : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- Linear coefficient vectors of the `m` inequality constraints. -/
  p : Fin m → Fin n → ℝ
  /-- Right-hand-side constants of the `m` inequality constraints. -/
  r : Fin m → ℝ

/-- Quadratic objective function `x ↦ quadFun P.Q0 P.p0 x` of a `QCQP`. -/
def QCQP.obj {n m : ℕ} (P : QCQP n m) (x : Fin n → ℝ) : ℝ := quadFun P.Q0 P.p0 x

/-- Unfolding equation for `QCQP.obj`. -/
theorem QCQP.obj_def {n m : ℕ} (P : QCQP n m) (x : Fin n → ℝ) :
    P.obj x = quadFun P.Q0 P.p0 x := rfl

/-- Left-hand-side quadratic function `x ↦ quadFun (P.Q k) (P.p k) x` of constraint `k`. -/
def QCQP.constraintVal {n m : ℕ} (P : QCQP n m) (k : Fin m) (x : Fin n → ℝ) : ℝ :=
  quadFun (P.Q k) (P.p k) x

/-- Unfolding equation for `QCQP.constraintVal`. -/
theorem QCQP.constraintVal_def {n m : ℕ} (P : QCQP n m) (k : Fin m) (x : Fin n → ℝ) :
    P.constraintVal k x = quadFun (P.Q k) (P.p k) x := rfl

/-- Feasible set `{x ∈ boxSet lb ub | ∀ k, P.constraintVal k x ≤ P.r k}` of `P` on `[lb, ub]`. -/
def QCQP.feasibleSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ boxSet lb ub | ∀ k, P.constraintVal k x ≤ P.r k}

/-- Unfolding equation for `QCQP.feasibleSet`. -/
theorem QCQP.feasibleSet_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.feasibleSet lb ub = {x ∈ boxSet lb ub | ∀ k, P.constraintVal k x ≤ P.r k} := rfl

/-- Extended-real optimal objective value `minVal P.obj (P.feasibleSet lb ub)` of `P` over box
`[lb, ub]`, equal to `⊤` when `P.feasibleSet lb ub = ∅`. -/
noncomputable def QCQP.minObjVal {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) : EReal :=
  minVal P.obj (P.feasibleSet lb ub)

/-- Unfolding equation for `QCQP.minObjVal`. -/
theorem QCQP.minObjVal_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.minObjVal lb ub = minVal P.obj (P.feasibleSet lb ub) := rfl

/-- Membership characterization for `P.feasibleSet lb ub`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {n m : ℕ} {P : QCQP n m} {lb ub x : Fin n → ℝ} :
    x ∈ P.feasibleSet lb ub ↔ x ∈ boxSet lb ub ∧ ∀ k, P.constraintVal k x ≤ P.r k := Iff.rfl

/-- Every feasible point of `P` on `[lb, ub]` lies in `boxSet lb ub`. -/
theorem feasibleSet_subset_boxSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.feasibleSet lb ub ⊆ boxSet lb ub := fun _ hx ↦ hx.1

/-- Continuity of the QCQP objective `P.obj`. -/
theorem continuous_obj {n m : ℕ} (P : QCQP n m) : Continuous P.obj :=
  continuous_quadFun P.Q0 P.p0

/-- Continuity of each QCQP constraint function `P.constraintVal k`. -/
theorem continuous_constraintVal {n m : ℕ} (P : QCQP n m) (k : Fin m) :
    Continuous (P.constraintVal k) :=
  continuous_quadFun (P.Q k) (P.p k)

/-- The feasible set `P.feasibleSet lb ub` of a QCQP on a closed box is closed. -/
theorem isClosed_feasibleSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    IsClosed (P.feasibleSet lb ub) := by
  have hEq : P.feasibleSet lb ub =
      boxSet lb ub ∩ Set.iInter fun k ↦ {x | P.constraintVal k x ≤ P.r k} := by
    ext x; simp
  rw [hEq]
  exact (isClosed_boxSet lb ub).inter
    (isClosed_iInter fun k ↦ isClosed_le (continuous_constraintVal P k) continuous_const)

/-- The feasible set `P.feasibleSet lb ub` of a QCQP on a finite-dimensional box is compact. -/
theorem isCompact_feasibleSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    IsCompact (P.feasibleSet lb ub) :=
  (isCompact_boxSet lb ub).of_isClosed_subset (isClosed_feasibleSet P lb ub)
    (feasibleSet_subset_boxSet P lb ub)

/-- Whenever `P.feasibleSet lb ub` is nonempty, `P.obj` attains a global minimizer on
`P.feasibleSet lb ub` matching `P.minObjVal lb ub`. -/
theorem exists_global_minimizer_of_feasible {n m : ℕ} (P : QCQP n m) {lb ub : Fin n → ℝ}
    (hne : (P.feasibleSet lb ub).Nonempty) :
    ∃ x ∈ P.feasibleSet lb ub,
      IsMinOn P.obj (P.feasibleSet lb ub) x ∧ P.minObjVal lb ub = (P.obj x : EReal) :=
  exists_isMinOn_and_minVal_eq_of_isCompact (isCompact_feasibleSet P lb ub) hne
    (continuous_obj P).continuousOn

/-- Expanding the variable box `[lb, ub]` expands `P.feasibleSet lb ub`. -/
theorem feasibleSet_mono {n m : ℕ} (P : QCQP n m) {lb₁ ub₁ lb₂ ub₂ : Fin n → ℝ}
    (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i) :
    P.feasibleSet lb₁ ub₁ ⊆ P.feasibleSet lb₂ ub₂ :=
  fun _ hx ↦ ⟨boxSet_mono hlb hub hx.1, hx.2⟩

/-- Expanding the variable box `[lb, ub]` can only decrease or preserve `P.minObjVal lb ub`. -/
theorem minObjVal_anti_box {n m : ℕ} (P : QCQP n m) {lb₁ ub₁ lb₂ ub₂ : Fin n → ℝ}
    (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i) :
    P.minObjVal lb₂ ub₂ ≤ P.minObjVal lb₁ ub₁ :=
  minVal_anti (feasibleSet_mono P hlb hub)

/-- Predicate stating that `P` is a bilinear bipartite program with respect to variable
bipartition `part : Fin n → Bool`: all quadratic coefficients within the same partition block
vanish in both the objective and all constraints. -/
def QCQP.IsBipartiteBilinear {n m : ℕ} (P : QCQP n m) (part : Fin n → Bool) : Prop :=
  (∀ i j, part i = part j → P.Q0 i j = 0) ∧ ∀ k i j, part i = part j → P.Q k i j = 0

/-- Unfolding equation for `QCQP.IsBipartiteBilinear`. -/
theorem QCQP.isBipartiteBilinear_def {n m : ℕ} (P : QCQP n m) (part : Fin n → Bool) :
    P.IsBipartiteBilinear part =
      ((∀ i j, part i = part j → P.Q0 i j = 0) ∧ ∀ k i j, part i = part j → P.Q k i j = 0) :=
  rfl

/-- In a bilinear bipartite QCQP, every diagonal entry of the objective matrix `P.Q0` vanishes
(no pure squared terms `x i ^ 2` appear). -/
theorem Q0_diag_eq_zero_of_isBipartiteBilinear {n m : ℕ} {P : QCQP n m} {part : Fin n → Bool}
    (hBip : P.IsBipartiteBilinear part) (i : Fin n) : P.Q0 i i = 0 :=
  hBip.1 i i rfl

/-- In a bilinear bipartite QCQP, every diagonal entry of every constraint matrix `P.Q k`
vanishes. -/
theorem Q_diag_eq_zero_of_isBipartiteBilinear {n m : ℕ} {P : QCQP n m} {part : Fin n → Bool}
    (hBip : P.IsBipartiteBilinear part) (k : Fin m) (i : Fin n) : P.Q k i i = 0 :=
  hBip.2 k i i rfl

/-! ### McCormick envelope inequalities, error bounds, and box monotonicity -/

/-- Entrywise McCormick envelope membership relating a decision vector `x : Fin n → ℝ` and an
auxiliary matrix `W : Matrix (Fin n) (Fin n) ℝ` over coordinate bounds `lb` and `ub`, expressed
via the canonical McCormick envelope bounds `Optimization.mccormickLower` and
`Optimization.mccormickUpper` from `PaperLib.Optimization.McCormick.Basic`. -/
def InMcCormickEnvelope {n : ℕ} (lb ub x : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j,
    Optimization.mccormickLower (lb i) (ub i) (lb j) (ub j) (x i) (x j) ≤ W i j ∧
    W i j ≤ Optimization.mccormickUpper (lb i) (ub i) (lb j) (ub j) (x i) (x j)

/-- Unfolding equation for `InMcCormickEnvelope`. -/
theorem inMcCormickEnvelope_def {n : ℕ} (lb ub x : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    InMcCormickEnvelope lb ub x W =
      ∀ i j,
        Optimization.mccormickLower (lb i) (ub i) (lb j) (ub j) (x i) (x j) ≤ W i j ∧
        W i j ≤ Optimization.mccormickUpper (lb i) (ub i) (lb j) (ub j) (x i) (x j) := rfl

/-- On `boxSet lb ub`, `InMcCormickEnvelope lb ub x W` is equivalent to entrywise
`Optimization.IsMcCormickEnv (lb i) (ub i) (lb j) (ub j) (x i) (x j) (W i j)`. -/
theorem inMcCormickEnvelope_iff_isMcCormickEnv {n : ℕ} {lb ub x : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ boxSet lb ub) :
    InMcCormickEnvelope lb ub x W ↔
      ∀ i j, Optimization.IsMcCormickEnv (lb i) (ub i) (lb j) (ub j) (x i) (x j) (W i j) := by
  refine forall₂_congr fun i j ↦ ?_
  rw [Optimization.isMcCormickEnv_iff_bounds]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨(hx i).1, (hx i).2, (hx j).1, (hx j).2, hlo, hhi⟩,
    fun ⟨_, _, _, _, hlo, hhi⟩ ↦ ⟨hlo, hhi⟩⟩

/-- Logical characterization of `InMcCormickEnvelope lb ub x W` as the four explicit linear
inequalities of `\label{eq:mccormick_relaxation}`. -/
@[simp, grind =]
theorem inMcCormickEnvelope_iff {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} :
    InMcCormickEnvelope lb ub x W ↔
      ∀ i j,
        0 ≤ W i j - lb j * x i - lb i * x j + lb i * lb j ∧
        W i j - ub j * x i - lb i * x j + lb i * ub j ≤ 0 ∧
        W i j - lb j * x i - ub i * x j + ub i * lb j ≤ 0 ∧
        0 ≤ W i j - ub j * x i - ub i * x j + ub i * ub j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [Optimization.mccormickLower_def, Optimization.mccormickUpper_def, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Rank-one outer product matrix `(x i * x j)_{i, j}` of a vector `x : Fin n → ℝ`. -/
def outerProd {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i * x j

/-- Unfolding equation for `outerProd`. -/
theorem outerProd_def {n : ℕ} (x : Fin n → ℝ) :
    outerProd x = Matrix.of fun i j ↦ x i * x j := rfl

/-- Entrywise evaluation of `outerProd x`. -/
@[simp, grind =]
theorem outerProd_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    outerProd x i j = x i * x j := rfl

/-- Envelope validity: for every `x ∈ boxSet lb ub`, the exact bilinear outer product
`outerProd x` satisfies all four McCormick inequalities on `[lb, ub]`. -/
theorem inMcCormickEnvelope_outerProd {n : ℕ} {lb ub x : Fin n → ℝ} (hx : x ∈ boxSet lb ub) :
    InMcCormickEnvelope lb ub x (outerProd x) := fun i j ↦
  ⟨Optimization.mccormickLower_le_mul (hx i).1 (hx i).2 (hx j).1 (hx j).2,
   Optimization.mul_le_mccormickUpper (hx i).1 (hx i).2 (hx j).1 (hx j).2⟩

/-- Pointwise McCormick convex-underestimator lower bound on `W i j`. -/
theorem mccormick_lower_bound {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : InMcCormickEnvelope lb ub x W) (i j : Fin n) :
    max (lb j * x i + lb i * x j - lb i * lb j)
      (ub j * x i + ub i * x j - ub i * ub j) ≤ W i j := by
  rw [← Optimization.mccormickLower_def]
  exact (hW i j).1

/-- Pointwise McCormick concave-overestimator upper bound on `W i j`. -/
theorem mccormick_upper_bound {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : InMcCormickEnvelope lb ub x W) (i j : Fin n) :
    W i j ≤ min (ub j * x i + lb i * x j - lb i * ub j)
      (lb j * x i + ub i * x j - ub i * lb j) := by
  rw [← Optimization.mccormickUpper_def]
  exact (hW i j).2

/-- Exactness at the left lower bound: if `x i = lb i`, then any `W` in the McCormick envelope
satisfies `W i j = x i * x j`. -/
theorem W_eq_mul_of_eq_lb_left {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hxi : x i = lb i) (hW : InMcCormickEnvelope lb ub x W) (j : Fin n) :
    W i j = x i * x j := by
  obtain ⟨h1, h2, _, _⟩ := inMcCormickEnvelope_iff.mp hW i j
  rw [hxi] at h1 h2 ⊢; linarith

/-- Exactness at the left upper bound: if `x i = ub i`, then any `W` in the McCormick envelope
satisfies `W i j = x i * x j`. -/
theorem W_eq_mul_of_eq_ub_left {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hxi : x i = ub i) (hW : InMcCormickEnvelope lb ub x W) (j : Fin n) :
    W i j = x i * x j := by
  obtain ⟨_, _, h3, h4⟩ := inMcCormickEnvelope_iff.mp hW i j
  rw [hxi] at h3 h4 ⊢; linarith

/-- Exactness at the right lower bound: if `x j = lb j`, then any `W` in the McCormick envelope
satisfies `W i j = x i * x j`. -/
theorem W_eq_mul_of_eq_lb_right {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} (hxj : x j = lb j) (hW : InMcCormickEnvelope lb ub x W) (i : Fin n) :
    W i j = x i * x j := by
  obtain ⟨h1, _, h3, _⟩ := inMcCormickEnvelope_iff.mp hW i j
  rw [hxj] at h1 h3 ⊢; linarith

/-- Exactness at the right upper bound: if `x j = ub j`, then any `W` in the McCormick envelope
satisfies `W i j = x i * x j`. -/
theorem W_eq_mul_of_eq_ub_right {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} (hxj : x j = ub j) (hW : InMcCormickEnvelope lb ub x W) (i : Fin n) :
    W i j = x i * x j := by
  obtain ⟨_, h2, _, h4⟩ := inMcCormickEnvelope_iff.mp hW i j
  rw [hxj] at h2 h4 ⊢; linarith

/-- On a singleton box (`lb = ub`), the McCormick envelope collapses to `W = outerProd x`. -/
theorem W_eq_outerProd_of_eq_bounds {n : ℕ} {lb ub x : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hEq : lb = ub) (hx : x ∈ boxSet lb ub) (hW : InMcCormickEnvelope lb ub x W) :
    W = outerProd x := by
  ext i j
  have hxi : x i = lb i := le_antisymm (hEq ▸ (hx i).2) (hx i).1
  exact W_eq_mul_of_eq_lb_left hxi hW j

/-- Classical McCormick relaxation error bound: for any `x ∈ boxSet lb ub` and `W` in the
McCormick envelope over `[lb, ub]`, the entrywise approximation error `|W i j - x i * x j|` is at
most one quarter of the product of the coordinate box widths `(ub i - lb i) * (ub j - lb j) / 4`. -/
theorem abs_sub_mul_le_quarter_width {n : ℕ} {lb ub x : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ boxSet lb ub) (hW : InMcCormickEnvelope lb ub x W)
    (i j : Fin n) :
    |W i j - x i * x j| ≤ (ub i - lb i) * (ub j - lb j) / 4 := by
  obtain ⟨hlo, hhi⟩ := hW i j
  have hsub := Optimization.mul_sub_mccormickLower_le (hx i) (hx j)
  have hsup := Optimization.mccormickUpper_sub_mul_le (hx i) (hx j)
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Box-inclusion monotonicity of the McCormick envelope: if `[lb₁, ub₁] ⊆ [lb₂, ub₂]`,
`x ∈ boxSet lb₁ ub₁`, and `(x, W)` satisfies the McCormick inequalities on the tighter box
`[lb₁, ub₁]`, then `(x, W)` also satisfies the McCormick inequalities on the wider box
`[lb₂, ub₂]`. -/
theorem inMcCormickEnvelope_mono {n : ℕ} {lb₁ ub₁ lb₂ ub₂ x : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i)
    (hx : x ∈ boxSet lb₁ ub₁) (hW : InMcCormickEnvelope lb₁ ub₁ x W) :
    InMcCormickEnvelope lb₂ ub₂ x W := by
  rw [inMcCormickEnvelope_iff]
  intro i j
  obtain ⟨hx1i, hx2i⟩ := hx i
  obtain ⟨hx1j, hx2j⟩ := hx j
  obtain ⟨h1, h2, h3, h4⟩ := inMcCormickEnvelope_iff.mp hW i j
  have hlbi : 0 ≤ lb₁ i - lb₂ i := sub_nonneg.mpr (hlb i)
  have hlbj : 0 ≤ lb₁ j - lb₂ j := sub_nonneg.mpr (hlb j)
  have hubi : 0 ≤ ub₂ i - ub₁ i := sub_nonneg.mpr (hub i)
  have hubj : 0 ≤ ub₂ j - ub₁ j := sub_nonneg.mpr (hub j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hlbj (sub_nonneg.mpr hx1i),
      mul_nonneg hlbi (sub_nonneg.mpr ((hlb j).trans hx1j))]
  · nlinarith [mul_nonneg hubj (sub_nonneg.mpr hx1i),
      mul_nonneg hlbi (sub_nonneg.mpr (hx2j.trans (hub j)))]
  · nlinarith [mul_nonneg hubi (sub_nonneg.mpr hx1j),
      mul_nonneg hlbj (sub_nonneg.mpr (hx2i.trans (hub i)))]
  · nlinarith [mul_nonneg hubj (sub_nonneg.mpr hx2i),
      mul_nonneg hubi (sub_nonneg.mpr (hx2j.trans (hub j)))]

/-! ### Lifted McCormick LP relaxation, convexity, compactness, and dual bound -/

/-- Linearized quadratic form `(x, W) ↦ (∑ i, ∑ j, Q i j * W i j) + p ⬝ᵥ x` obtained by replacing
each bilinear product `x i * x j` with the lifted variable `W i j`. -/
def linQuadFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, Q i j * W i j) + p ⬝ᵥ x

/-- Unfolding equation for `linQuadFun`. -/
theorem linQuadFun_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    linQuadFun Q p x W = (∑ i, ∑ j, Q i j * W i j) + p ⬝ᵥ x := rfl

/-- Evaluating `linQuadFun Q p x` on `outerProd x` recovers `quadFun Q p x` identically. -/
@[simp, grind =]
theorem linQuadFun_outerProd {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ) :
    linQuadFun Q p x (outerProd x) = quadFun Q p x := by
  rw [linQuadFun_def, quadFun_eq_sum]; rfl

/-- Evaluating `linQuadFun Q p` at `(0, 0)` yields `0`. -/
@[simp, grind =]
theorem linQuadFun_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    linQuadFun Q p 0 0 = 0 := by simp [linQuadFun]

/-- Additivity of `linQuadFun Q p` in the lifted pair `(x, W)`. -/
theorem linQuadFun_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p x₁ x₂ : Fin n → ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) :
    linQuadFun Q p (x₁ + x₂) (W₁ + W₂) = linQuadFun Q p x₁ W₁ + linQuadFun Q p x₂ W₂ := by
  simp only [linQuadFun_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib, dotProduct_add]
  ring

/-- Scalar homogeneity of `linQuadFun Q p` in the lifted pair `(x, W)`. -/
theorem linQuadFun_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (a : ℝ)
    (x : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    linQuadFun Q p (a • x) (a • W) = a * linQuadFun Q p x W := by
  simp only [linQuadFun_def, Matrix.smul_apply, smul_eq_mul, dotProduct_smul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuity of `(x, W) ↦ linQuadFun Q p x W` on the product space
`(Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_linQuadFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Continuous (fun xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ linQuadFun Q p xw.1 xw.2) :=
  (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_snd.matrix_elem i j)).add
    (continuous_const.dotProduct continuous_fst)

/-- Lifted McCormick LP feasible polyhedron of a `QCQP` on variable bounds `[lb, ub]`. -/
def QCQP.mccormickLiftedSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {xw | xw.1 ∈ boxSet lb ub ∧ InMcCormickEnvelope lb ub xw.1 xw.2 ∧
    ∀ k, linQuadFun (P.Q k) (P.p k) xw.1 xw.2 ≤ P.r k}

/-- Unfolding equation for `QCQP.mccormickLiftedSet`. -/
theorem QCQP.mccormickLiftedSet_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.mccormickLiftedSet lb ub =
      {xw | xw.1 ∈ boxSet lb ub ∧ InMcCormickEnvelope lb ub xw.1 xw.2 ∧
        ∀ k, linQuadFun (P.Q k) (P.p k) xw.1 xw.2 ≤ P.r k} := rfl

/-- Linearized objective `xw ↦ linQuadFun P.Q0 P.p0 xw.1 xw.2` of the McCormick LP relaxation. -/
def QCQP.mccormickObj {n m : ℕ} (P : QCQP n m)
    (xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  linQuadFun P.Q0 P.p0 xw.1 xw.2

/-- Unfolding equation for `QCQP.mccormickObj`. -/
theorem QCQP.mccormickObj_def {n m : ℕ} (P : QCQP n m)
    (xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    P.mccormickObj xw = linQuadFun P.Q0 P.p0 xw.1 xw.2 := rfl

/-- Extended-real optimal objective value of the lifted McCormick LP relaxation of `P` on box
`[lb, ub]`. -/
noncomputable def QCQP.mccormickMinVal {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) : EReal :=
  minVal P.mccormickObj (P.mccormickLiftedSet lb ub)

/-- Unfolding equation for `QCQP.mccormickMinVal`. -/
theorem QCQP.mccormickMinVal_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.mccormickMinVal lb ub = minVal P.mccormickObj (P.mccormickLiftedSet lb ub) := rfl

/-- Membership characterization for `P.mccormickLiftedSet lb ub`. -/
@[simp, grind =]
theorem mem_mccormickLiftedSet_iff {n m : ℕ} {P : QCQP n m} {lb ub : Fin n → ℝ}
    {xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} :
    xw ∈ P.mccormickLiftedSet lb ub ↔
      xw.1 ∈ boxSet lb ub ∧ InMcCormickEnvelope lb ub xw.1 xw.2 ∧
        ∀ k, linQuadFun (P.Q k) (P.p k) xw.1 xw.2 ≤ P.r k := Iff.rfl

/-- Continuity of `P.mccormickObj`. -/
theorem continuous_mccormickObj {n m : ℕ} (P : QCQP n m) : Continuous P.mccormickObj :=
  continuous_linQuadFun P.Q0 P.p0

/-- Every QCQP-feasible vector `x ∈ P.feasibleSet lb ub` lifts via `(x, outerProd x)` into the
McCormick LP feasible region `P.mccormickLiftedSet lb ub`. -/
theorem mem_mccormickLiftedSet_outerProd {n m : ℕ} {P : QCQP n m} {lb ub x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet lb ub) :
    (x, outerProd x) ∈ P.mccormickLiftedSet lb ub :=
  ⟨hx.1, inMcCormickEnvelope_outerProd hx.1, fun k ↦ (linQuadFun_outerProd _ _ x).trans_le (hx.2 k)⟩

/-- Valid dual bound of the McCormick relaxation: on every variable box `[lb, ub]`, the optimal
value `P.mccormickMinVal lb ub` of the McCormick LP relaxation is a lower bound on the true QCQP
optimal value `P.minObjVal lb ub`. -/
theorem mccormickMinVal_le_minObjVal {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.mccormickMinVal lb ub ≤ P.minObjVal lb ub := by
  rw [QCQP.minObjVal_def, le_minVal_iff]
  intro x hx
  calc
    P.mccormickMinVal lb ub
        ≤ (P.mccormickObj (x, outerProd x) : EReal) :=
          minVal_le_of_mem (mem_mccormickLiftedSet_outerProd hx)
    _ = (P.obj x : EReal) := by rw [QCQP.mccormickObj_def, linQuadFun_outerProd, QCQP.obj_def]

/-- Exactness on singleton boxes: when `lb = ub`, the McCormick relaxation value coincides with
the exact QCQP value `P.minObjVal lb lb` (both when `lb` is feasible and when infeasible). -/
theorem mccormickMinVal_eq_minObjVal_of_eq {n m : ℕ} (P : QCQP n m) (lb : Fin n → ℝ) :
    P.mccormickMinVal lb lb = P.minObjVal lb lb := by
  refine le_antisymm (mccormickMinVal_le_minObjVal P lb lb) ?_
  rw [QCQP.mccormickMinVal_def, le_minVal_iff]
  rintro ⟨x, W⟩ ⟨hx, hW, hcon⟩
  have hWeq : W = outerProd x := W_eq_outerProd_of_eq_bounds rfl hx hW
  have hfeas : x ∈ P.feasibleSet lb lb := ⟨hx, fun k ↦ by
    rw [QCQP.constraintVal_def, ← linQuadFun_outerProd, ← hWeq]; exact hcon k⟩
  calc
    P.minObjVal lb lb ≤ (P.obj x : EReal) := minVal_le_of_mem hfeas
    _ = (P.mccormickObj (x, W) : EReal) := by
          rw [hWeq, QCQP.mccormickObj_def, linQuadFun_outerProd, QCQP.obj_def]

/-- Convexity of the set of pairs `(x, W)` satisfying the McCormick envelope inequalities. -/
theorem convex_inMcCormickEnvelope {n : ℕ} (lb ub : Fin n → ℝ) :
    Convex ℝ
      {xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | InMcCormickEnvelope lb ub xw.1 xw.2} := by
  have hcomb : ∀ {c d u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ},
      a + b = 1 →
        (a * w₁ + b * w₂) - c * (a * u₁ + b * u₂) - d * (a * v₁ + b * v₂) + d * c =
          a * (w₁ - c * u₁ - d * v₁ + d * c) + b * (w₂ - c * u₂ - d * v₂ + d * c) := by
    intro c d u₁ v₁ w₁ u₂ v₂ w₂ a b hab
    calc
      (a * w₁ + b * w₂) - c * (a * u₁ + b * u₂) - d * (a * v₁ + b * v₂) + d * c
          = (a * w₁ + b * w₂) - c * (a * u₁ + b * u₂) - d * (a * v₁ + b * v₂) +
              (a + b) * (d * c) := by rw [hab, one_mul]
      _ = a * (w₁ - c * u₁ - d * v₁ + d * c) + b * (w₂ - c * u₂ - d * v₂ + d * c) := by ring
  rintro ⟨x₁, W₁⟩ h₁ ⟨x₂, W₂⟩ h₂ a b ha hb hab
  change InMcCormickEnvelope lb ub (a • x₁ + b • x₂) (a • W₁ + b • W₂)
  rw [inMcCormickEnvelope_iff]
  intro i j
  change InMcCormickEnvelope lb ub x₁ W₁ at h₁
  change InMcCormickEnvelope lb ub x₂ W₂ at h₂
  obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := inMcCormickEnvelope_iff.mp h₁ i j
  obtain ⟨h1₂, h2₂, h3₂, h4₂⟩ := inMcCormickEnvelope_iff.mp h₂ i j
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomb hab]; exact add_nonneg (mul_nonneg ha h1₁) (mul_nonneg hb h1₂)
  · rw [hcomb hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h2₁)
      (mul_nonpos_of_nonneg_of_nonpos hb h2₂)
  · rw [hcomb hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h3₁)
      (mul_nonpos_of_nonneg_of_nonpos hb h3₂)
  · rw [hcomb hab]; exact add_nonneg (mul_nonneg ha h4₁) (mul_nonneg hb h4₂)

/-- Convexity of the lifted McCormick LP feasible set `P.mccormickLiftedSet lb ub`. -/
theorem convex_mccormickLiftedSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Convex ℝ (P.mccormickLiftedSet lb ub) := by
  intro xw₁ h₁ xw₂ h₂ a b ha hb hab
  refine ⟨convex_boxSet lb ub h₁.1 h₂.1 ha hb hab,
    convex_inMcCormickEnvelope lb ub h₁.2.1 h₂.2.1 ha hb hab, fun k ↦ ?_⟩
  change linQuadFun (P.Q k) (P.p k) (a • xw₁.1 + b • xw₂.1) (a • xw₁.2 + b • xw₂.2) ≤ P.r k
  rw [linQuadFun_add, linQuadFun_smul, linQuadFun_smul]
  calc
    a * linQuadFun (P.Q k) (P.p k) xw₁.1 xw₁.2 + b * linQuadFun (P.Q k) (P.p k) xw₂.1 xw₂.2
        ≤ a * P.r k + b * P.r k :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 k) ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2 k) hb)
    _ = (a + b) * P.r k := (add_mul a b (P.r k)).symm
    _ = P.r k := by rw [hab, one_mul]

private theorem isClosed_inMcCormickEnvelope {n : ℕ} (lb ub : Fin n → ℝ) :
    IsClosed {xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
      InMcCormickEnvelope lb ub xw.1 xw.2} := by
  have hEq : {xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | InMcCormickEnvelope lb ub xw.1 xw.2} =
      Set.iInter fun i ↦ Set.iInter fun j ↦
        {xw | 0 ≤ xw.2 i j - lb j * xw.1 i - lb i * xw.1 j + lb i * lb j} ∩
        ({xw | xw.2 i j - ub j * xw.1 i - lb i * xw.1 j + lb i * ub j ≤ 0} ∩
        ({xw | xw.2 i j - lb j * xw.1 i - ub i * xw.1 j + ub i * lb j ≤ 0} ∩
         {xw | 0 ≤ xw.2 i j - ub j * xw.1 i - ub i * xw.1 j + ub i * ub j})) := by
    ext xw
    simp only [Set.mem_ofPred_eq, inMcCormickEnvelope_iff, Set.mem_iInter, Set.mem_inter_iff]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hcW : Continuous (fun xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ xw.2 i j) :=
    continuous_snd.matrix_elem i j
  have hci : Continuous (fun xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ xw.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hcj : Continuous (fun xw : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ xw.1 j) :=
    (continuous_apply j).comp continuous_fst
  refine (isClosed_le continuous_const
      (((hcW.sub (continuous_const.mul hci)).sub (continuous_const.mul hcj)).add
        continuous_const)).inter ?_
  refine (isClosed_le
      (((hcW.sub (continuous_const.mul hci)).sub (continuous_const.mul hcj)).add
        continuous_const) continuous_const).inter ?_
  exact (isClosed_le
      (((hcW.sub (continuous_const.mul hci)).sub (continuous_const.mul hcj)).add
        continuous_const) continuous_const).inter
    (isClosed_le continuous_const
      (((hcW.sub (continuous_const.mul hci)).sub (continuous_const.mul hcj)).add
        continuous_const))

/-- Topological closedness of the lifted McCormick LP feasible set `P.mccormickLiftedSet lb ub`
for all bound vectors `lb` and `ub`. -/
theorem isClosed_mccormickLiftedSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    IsClosed (P.mccormickLiftedSet lb ub) := by
  have hEq : P.mccormickLiftedSet lb ub =
      {xw | xw.1 ∈ boxSet lb ub} ∩
      ({xw | InMcCormickEnvelope lb ub xw.1 xw.2} ∩
        Set.iInter fun k ↦ {xw | linQuadFun (P.Q k) (P.p k) xw.1 xw.2 ≤ P.r k}) := by
    ext xw; simp
  rw [hEq]
  refine ((isClosed_boxSet lb ub).preimage continuous_fst).inter ?_
  exact (isClosed_inMcCormickEnvelope lb ub).inter
    (isClosed_iInter fun k ↦ isClosed_le (continuous_linQuadFun (P.Q k) (P.p k)) continuous_const)

private theorem abs_mul_le_sq_of_abs_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hC : 0 ≤ C) :
    -C ^ 2 ≤ a * b ∧ a * b ≤ C ^ 2 :=
  abs_le.mp <| by rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg b) hC

/-- Compactness of the lifted McCormick LP feasible set `P.mccormickLiftedSet lb ub` for arbitrary
bound vectors `lb, ub : Fin n → ℝ` (including empty boxes where `ub i < lb i`). -/
theorem isCompact_mccormickLiftedSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    IsCompact (P.mccormickLiftedSet lb ub) := by
  let C : ℝ := ∑ k : Fin n, (|lb k| + |ub k|)
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbound_coord : ∀ k : Fin n, |lb k| + |ub k| ≤ C := fun k ↦
    Finset.single_le_sum (fun m _ ↦ add_nonneg (abs_nonneg (lb m)) (abs_nonneg (ub m)))
      (Finset.mem_univ k)
  have hSub : P.mccormickLiftedSet lb ub ⊆
      boxSet lb ub ×ˢ (Set.Icc (-(3 * C ^ 2)) (3 * C ^ 2)).matrix := by
    rintro ⟨x, W⟩ ⟨hx, hW, _⟩
    refine ⟨hx, ?_⟩
    rw [Set.mem_matrix]
    intro i j
    have hxi : |x i| ≤ C := (abs_le.mpr
      ⟨by linarith [neg_abs_le (lb i), abs_nonneg (ub i), (hx i).1],
       by linarith [le_abs_self (ub i), abs_nonneg (lb i), (hx i).2]⟩).trans (hbound_coord i)
    have hxj : |x j| ≤ C := (abs_le.mpr
      ⟨by linarith [neg_abs_le (lb j), abs_nonneg (ub j), (hx j).1],
       by linarith [le_abs_self (ub j), abs_nonneg (lb j), (hx j).2]⟩).trans (hbound_coord j)
    have hlbi : |lb i| ≤ C := (le_add_of_nonneg_right (abs_nonneg (ub i))).trans (hbound_coord i)
    have hlbj : |lb j| ≤ C := (le_add_of_nonneg_right (abs_nonneg (ub j))).trans (hbound_coord j)
    have hubj : |ub j| ≤ C := (le_add_of_nonneg_left (abs_nonneg (lb j))).trans (hbound_coord j)
    obtain ⟨hm1, hm2, _, _⟩ := inMcCormickEnvelope_iff.mp hW i j
    have p1 := abs_mul_le_sq_of_abs_le hlbj hxi hC_nonneg
    have p2 := abs_mul_le_sq_of_abs_le hlbi hxj hC_nonneg
    have p3 := abs_mul_le_sq_of_abs_le hlbi hlbj hC_nonneg
    have p4 := abs_mul_le_sq_of_abs_le hubj hxi hC_nonneg
    have p5 := abs_mul_le_sq_of_abs_le hlbi hubj hC_nonneg
    exact ⟨by linarith, by linarith⟩
  exact ((isCompact_boxSet lb ub).prod isCompact_Icc.matrix).of_isClosed_subset
    (isClosed_mccormickLiftedSet P lb ub) hSub

/-- Attainment of the McCormick LP relaxation optimal value: whenever
`P.mccormickLiftedSet lb ub` is nonempty, there exists an optimal lifted solution `(x, W)`
attaining `P.mccormickMinVal lb ub`. -/
theorem exists_mccormick_minimizer {n m : ℕ} (P : QCQP n m) {lb ub : Fin n → ℝ}
    (hne : (P.mccormickLiftedSet lb ub).Nonempty) :
    ∃ xw ∈ P.mccormickLiftedSet lb ub,
      IsMinOn P.mccormickObj (P.mccormickLiftedSet lb ub) xw ∧
        P.mccormickMinVal lb ub = (P.mccormickObj xw : EReal) :=
  exists_isMinOn_and_minVal_eq_of_isCompact (isCompact_mccormickLiftedSet P lb ub) hne
    (continuous_mccormickObj P).continuousOn

/-- Expanding the coordinate box `[lb₁, ub₁] ⊆ [lb₂, ub₂]` expands the lifted McCormick LP
polyhedron `P.mccormickLiftedSet`. -/
theorem mccormickLiftedSet_mono {n m : ℕ} (P : QCQP n m) {lb₁ ub₁ lb₂ ub₂ : Fin n → ℝ}
    (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i) :
    P.mccormickLiftedSet lb₁ ub₁ ⊆ P.mccormickLiftedSet lb₂ ub₂ :=
  fun _ hxw ↦ ⟨boxSet_mono hlb hub hxw.1,
    inMcCormickEnvelope_mono hlb hub hxw.1 hxw.2.1, hxw.2.2⟩

/-- Tightening the coordinate box `[lb₁, ub₁] ⊆ [lb₂, ub₂]` tightens (increases or preserves) the
McCormick dual bound `P.mccormickMinVal`. -/
theorem mccormickMinVal_anti_box {n m : ℕ} (P : QCQP n m) {lb₁ ub₁ lb₂ ub₂ : Fin n → ℝ}
    (hlb : ∀ i, lb₂ i ≤ lb₁ i) (hub : ∀ i, ub₁ i ≤ ub₂ i) :
    P.mccormickMinVal lb₂ ub₂ ≤ P.mccormickMinVal lb₁ ub₁ :=
  minVal_anti (mccormickLiftedSet_mono P hlb hub)

/-! ### Branched McCormick relaxations and epigraph projection -/

/-- Updated upper-bound vector `Function.update ub i (min (ub i) α)` for the left spatial branch
`x i ≤ α`. -/
def branchUpperBound {n : ℕ} (ub : Fin n → ℝ) (i : Fin n) (α : ℝ) : Fin n → ℝ :=
  Function.update ub i (min (ub i) α)

/-- Updated lower-bound vector `Function.update lb i (max (lb i) α)` for the right spatial branch
`α ≤ x i`. -/
def branchLowerBound {n : ℕ} (lb : Fin n → ℝ) (i : Fin n) (α : ℝ) : Fin n → ℝ :=
  Function.update lb i (max (lb i) α)

/-- Unfolding equation for `branchUpperBound`. -/
theorem branchUpperBound_def {n : ℕ} (ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    branchUpperBound ub i α = Function.update ub i (min (ub i) α) := rfl

/-- Unfolding equation for `branchLowerBound`. -/
theorem branchLowerBound_def {n : ℕ} (lb : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    branchLowerBound lb i α = Function.update lb i (max (lb i) α) := rfl

/-- Evaluation of `branchUpperBound ub i α` at the branched coordinate `i`. -/
@[simp, grind =]
theorem branchUpperBound_same {n : ℕ} (ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    branchUpperBound ub i α i = min (ub i) α := by simp [branchUpperBound]

/-- Evaluation of `branchUpperBound ub i α` at an unbranched coordinate `j ≠ i`. -/
theorem branchUpperBound_ne {n : ℕ} (ub : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) (α : ℝ) :
    branchUpperBound ub i α j = ub j := by simp [branchUpperBound, h]

/-- Evaluation of `branchLowerBound lb i α` at the branched coordinate `i`. -/
@[simp, grind =]
theorem branchLowerBound_same {n : ℕ} (lb : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    branchLowerBound lb i α i = max (lb i) α := by simp [branchLowerBound]

/-- Evaluation of `branchLowerBound lb i α` at an unbranched coordinate `j ≠ i`. -/
theorem branchLowerBound_ne {n : ℕ} (lb : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) (α : ℝ) :
    branchLowerBound lb i α j = lb j := by simp [branchLowerBound, h]

/-- Coordinatewise inequality `branchUpperBound ub i α j ≤ ub j`. -/
theorem branchUpperBound_le {n : ℕ} (ub : Fin n → ℝ) (i : Fin n) (α : ℝ) (j : Fin n) :
    branchUpperBound ub i α j ≤ ub j := by
  by_cases h : j = i
  · subst h; simp
  · rw [branchUpperBound_ne ub h α]

/-- Coordinatewise inequality `lb j ≤ branchLowerBound lb i α j`. -/
theorem le_branchLowerBound {n : ℕ} (lb : Fin n → ℝ) (i : Fin n) (α : ℝ) (j : Fin n) :
    lb j ≤ branchLowerBound lb i α j := by
  by_cases h : j = i
  · subst h; simp
  · rw [branchLowerBound_ne lb h α]

/-- Coordinatewise monotonicity of `branchUpperBound ub i α` in the threshold `α`. -/
theorem monotone_branchUpperBound {n : ℕ} (ub : Fin n → ℝ) (i : Fin n) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (j : Fin n) :
    branchUpperBound ub i α₁ j ≤ branchUpperBound ub i α₂ j := by
  by_cases h : j = i
  · subst h; simp only [branchUpperBound_same]; exact min_le_min_left (ub j) hα
  · simp [branchUpperBound_ne ub h]

/-- Coordinatewise monotonicity of `branchLowerBound lb i α` in the threshold `α`. -/
theorem monotone_branchLowerBound {n : ℕ} (lb : Fin n → ℝ) (i : Fin n) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (j : Fin n) :
    branchLowerBound lb i α₁ j ≤ branchLowerBound lb i α₂ j := by
  by_cases h : j = i
  · subst h; simp only [branchLowerBound_same]; exact max_le_max_left (lb j) hα
  · simp [branchLowerBound_ne lb h]

/-- Intersecting `boxSet lb ub` with `leftHalfspace i α` updates the upper bound to
`branchUpperBound ub i α`. -/
theorem boxSet_inter_leftHalfspace_eq {n : ℕ} (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    boxSet lb ub ∩ leftHalfspace i α = boxSet lb (branchUpperBound ub i α) := by
  ext x
  simp only [Set.mem_inter_iff, mem_boxSet_iff, mem_leftHalfspace_iff]
  constructor
  · rintro ⟨hx, hxi⟩ j
    by_cases h : j = i
    · subst h; rw [branchUpperBound_same]; exact ⟨(hx j).1, le_min (hx j).2 hxi⟩
    · rw [branchUpperBound_ne ub h α]; exact hx j
  · intro hx
    refine ⟨fun j ↦ ⟨(hx j).1, (hx j).2.trans (branchUpperBound_le ub i α j)⟩, ?_⟩
    have hi := (hx i).2
    rw [branchUpperBound_same] at hi
    exact hi.trans (min_le_right _ _)

/-- Intersecting `boxSet lb ub` with `rightHalfspace i α` updates the lower bound to
`branchLowerBound lb i α`. -/
theorem boxSet_inter_rightHalfspace_eq {n : ℕ} (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    boxSet lb ub ∩ rightHalfspace i α = boxSet (branchLowerBound lb i α) ub := by
  ext x
  simp only [Set.mem_inter_iff, mem_boxSet_iff, mem_rightHalfspace_iff]
  constructor
  · rintro ⟨hx, hxi⟩ j
    by_cases h : j = i
    · subst h; rw [branchLowerBound_same]; exact ⟨max_le (hx j).1 hxi, (hx j).2⟩
    · rw [branchLowerBound_ne lb h α]; exact hx j
  · intro hx
    refine ⟨fun j ↦ ⟨(le_branchLowerBound lb i α j).trans (hx j).1, (hx j).2⟩, ?_⟩
    have hi := (hx i).1
    rw [branchLowerBound_same] at hi
    exact (le_max_right _ _).trans hi

/-- Intersecting `P.feasibleSet lb ub` with `leftHalfspace i α` equals the feasible set on
`[lb, branchUpperBound ub i α]`. -/
theorem feasibleSet_inter_leftHalfspace_eq {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (i : Fin n) (α : ℝ) :
    P.feasibleSet lb ub ∩ leftHalfspace i α = P.feasibleSet lb (branchUpperBound ub i α) := by
  ext x
  change (x ∈ boxSet lb ub ∧ ∀ k, P.constraintVal k x ≤ P.r k) ∧ x ∈ leftHalfspace i α ↔
    x ∈ boxSet lb (branchUpperBound ub i α) ∧ ∀ k, P.constraintVal k x ≤ P.r k
  rw [← boxSet_inter_leftHalfspace_eq, Set.mem_inter_iff]
  tauto

/-- Intersecting `P.feasibleSet lb ub` with `rightHalfspace i α` equals the feasible set on
`[branchLowerBound lb i α, ub]`. -/
theorem feasibleSet_inter_rightHalfspace_eq {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (i : Fin n) (α : ℝ) :
    P.feasibleSet lb ub ∩ rightHalfspace i α = P.feasibleSet (branchLowerBound lb i α) ub := by
  ext x
  change (x ∈ boxSet lb ub ∧ ∀ k, P.constraintVal k x ≤ P.r k) ∧ x ∈ rightHalfspace i α ↔
    x ∈ boxSet (branchLowerBound lb i α) ub ∧ ∀ k, P.constraintVal k x ≤ P.r k
  rw [← boxSet_inter_rightHalfspace_eq, Set.mem_inter_iff]
  tauto

/-- Monotonicity of left-child McCormick LP relaxations: as the branching threshold `α` increases,
the rebuilt left-child McCormick optimal value `P.mccormickMinVal lb (branchUpperBound ub i α)`
is monotonically non-increasing. -/
theorem antitone_mccormickLeftVal {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n) :
    Antitone (fun α ↦ P.mccormickMinVal lb (branchUpperBound ub i α)) :=
  fun _ _ hα ↦ mccormickMinVal_anti_box P (fun _ ↦ le_rfl) (monotone_branchUpperBound ub i hα)

/-- Monotonicity of right-child McCormick LP relaxations: as the branching threshold `α`
increases, the rebuilt right-child McCormick optimal value
`P.mccormickMinVal (branchLowerBound lb i α) ub` is monotonically non-decreasing. -/
theorem monotone_mccormickRightVal {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n) :
    Monotone (fun α ↦ P.mccormickMinVal (branchLowerBound lb i α) ub) :=
  fun _ _ hα ↦ mccormickMinVal_anti_box P (monotone_branchLowerBound lb i hα) (fun _ ↦ le_rfl)

/-- Every left-child McCormick dual bound is at least as tight as the parent node's McCormick dual
bound. -/
theorem mccormickMinVal_le_left_branch {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    P.mccormickMinVal lb ub ≤ P.mccormickMinVal lb (branchUpperBound ub i α) :=
  mccormickMinVal_anti_box P (fun _ ↦ le_rfl) (branchUpperBound_le ub i α)

/-- Every right-child McCormick dual bound is at least as tight as the parent node's McCormick
dual bound. -/
theorem mccormickMinVal_le_right_branch {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    P.mccormickMinVal lb ub ≤ P.mccormickMinVal (branchLowerBound lb i α) ub :=
  mccormickMinVal_anti_box P (le_branchLowerBound lb i α) (fun _ ↦ le_rfl)

/-- Projected epigraph convex relaxation of `P` in `Fin (n + 1) → ℝ`, consisting of points
`(x, t)` for which some lifted matrix `W` satisfies `(x, W) ∈ P.mccormickLiftedSet lb ub` and
`P.mccormickObj (x, W) ≤ t`. -/
def QCQP.mccormickEpigraphSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {xt | ∃ W, ((xt ∘ Fin.castSucc), W) ∈ P.mccormickLiftedSet lb ub ∧
    P.mccormickObj (xt ∘ Fin.castSucc, W) ≤ xt (Fin.last n)}

/-- Unfolding equation for `QCQP.mccormickEpigraphSet`. -/
theorem QCQP.mccormickEpigraphSet_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.mccormickEpigraphSet lb ub =
      {xt | ∃ W, ((xt ∘ Fin.castSucc), W) ∈ P.mccormickLiftedSet lb ub ∧
        P.mccormickObj (xt ∘ Fin.castSucc, W) ≤ xt (Fin.last n)} := rfl

/-- Membership characterization for `P.mccormickEpigraphSet lb ub`. -/
@[simp, grind =]
theorem mem_mccormickEpigraphSet_iff {n m : ℕ} {P : QCQP n m} {lb ub : Fin n → ℝ}
    {xt : Fin (n + 1) → ℝ} :
    xt ∈ P.mccormickEpigraphSet lb ub ↔
      ∃ W, ((xt ∘ Fin.castSucc), W) ∈ P.mccormickLiftedSet lb ub ∧
        P.mccormickObj (xt ∘ Fin.castSucc, W) ≤ xt (Fin.last n) := Iff.rfl

/-- Convexity of the projected McCormick epigraph relaxation `P.mccormickEpigraphSet lb ub`. -/
theorem convex_mccormickEpigraphSet {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Convex ℝ (P.mccormickEpigraphSet lb ub) := by
  rintro xt₁ ⟨W₁, h₁, hle₁⟩ xt₂ ⟨W₂, h₂, hle₂⟩ a b ha hb hab
  refine ⟨a • W₁ + b • W₂, ?_, ?_⟩
  · have hcomp : ((a • xt₁ + b • xt₂) ∘ Fin.castSucc, a • W₁ + b • W₂) =
        a • (xt₁ ∘ Fin.castSucc, W₁) + b • (xt₂ ∘ Fin.castSucc, W₂) := rfl
    rw [hcomp]
    exact convex_mccormickLiftedSet P lb ub h₁ h₂ ha hb hab
  · have hcomp : (a • xt₁ + b • xt₂) ∘ Fin.castSucc =
        a • (xt₁ ∘ Fin.castSucc) + b • (xt₂ ∘ Fin.castSucc) := rfl
    rw [hcomp, QCQP.mccormickObj_def, linQuadFun_add, linQuadFun_smul, linQuadFun_smul]
    calc
      a * linQuadFun P.Q0 P.p0 (xt₁ ∘ Fin.castSucc) W₁ +
          b * linQuadFun P.Q0 P.p0 (xt₂ ∘ Fin.castSucc) W₂
          ≤ a * xt₁ (Fin.last n) + b * xt₂ (Fin.last n) :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
      _ = (a • xt₁ + b • xt₂) (Fin.last n) := by simp [smul_eq_mul]

/-- `P.mccormickEpigraphSet lb ub` is a genuine convex relaxation of the epigraph-lifted QCQP
feasible region `epigraphLift P.obj (P.feasibleSet lb ub)`. -/
theorem epigraphLift_feasibleSet_subset_mccormickEpigraphSet {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) :
    epigraphLift P.obj (P.feasibleSet lb ub) ⊆ P.mccormickEpigraphSet lb ub := by
  intro xt hxt
  rw [mem_epigraphLift_iff] at hxt
  refine ⟨outerProd (xt ∘ Fin.castSucc), mem_mccormickLiftedSet_outerProd hxt.1, ?_⟩
  rw [QCQP.mccormickObj_def, linQuadFun_outerProd, ← QCQP.obj_def]
  exact hxt.2

/-- Minimizing the linear epigraph objective `linearObj (epigraphCost n)` over
`P.mccormickEpigraphSet lb ub` equals the lifted McCormick LP optimal value
`P.mccormickMinVal lb ub`. -/
theorem minVal_mccormickEpigraphSet_eq {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    minVal (linearObj (epigraphCost n)) (P.mccormickEpigraphSet lb ub) =
      P.mccormickMinVal lb ub := by
  apply le_antisymm
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hxw
    let xt : Fin (n + 1) → ℝ := Fin.snoc x (P.mccormickObj (x, W))
    have hproj : xt ∘ Fin.castSucc = x := by ext i; simp [xt]
    have hlast : xt (Fin.last n) = P.mccormickObj (x, W) := by simp [xt]
    have hmem : xt ∈ P.mccormickEpigraphSet lb ub := by
      rw [mem_mccormickEpigraphSet_iff, hproj, hlast]
      exact ⟨W, hxw, le_rfl⟩
    calc
      minVal (linearObj (epigraphCost n)) (P.mccormickEpigraphSet lb ub)
          ≤ (linearObj (epigraphCost n) xt : EReal) := minVal_le_of_mem hmem
      _ = (P.mccormickObj (x, W) : EReal) := by rw [linearObj_epigraphCost, hlast]
  · rw [le_minVal_iff]
    rintro xt ⟨W, hxw, hle⟩
    calc
      P.mccormickMinVal lb ub
          ≤ (P.mccormickObj (xt ∘ Fin.castSucc, W) : EReal) := minVal_le_of_mem hxw
      _ ≤ (xt (Fin.last n) : EReal) := EReal.coe_le_coe_iff.mpr hle
      _ = (linearObj (epigraphCost n) xt : EReal) := by rw [linearObj_epigraphCost]

/-- Left-branch epigraph relaxation inclusion: `P.mccormickEpigraphSet lb (branchUpperBound ub i α)`
relaxes `epigraphLift P.obj (P.feasibleSet lb ub) ∩ leftHalfspace i.castSucc α`. -/
theorem epigraphLift_inter_leftHalfspace_subset_mccormickEpigraphSet {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    epigraphLift P.obj (P.feasibleSet lb ub) ∩ leftHalfspace i.castSucc α ⊆
      P.mccormickEpigraphSet lb (branchUpperBound ub i α) := by
  rw [← epigraphLift_inter_leftHalfspace, feasibleSet_inter_leftHalfspace_eq]
  exact epigraphLift_feasibleSet_subset_mccormickEpigraphSet P lb (branchUpperBound ub i α)

/-- Right-branch epigraph relaxation inclusion:
`P.mccormickEpigraphSet (branchLowerBound lb i α) ub` relaxes
`epigraphLift P.obj (P.feasibleSet lb ub) ∩ rightHalfspace i.castSucc α`. -/
theorem epigraphLift_inter_rightHalfspace_subset_mccormickEpigraphSet {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    epigraphLift P.obj (P.feasibleSet lb ub) ∩ rightHalfspace i.castSucc α ⊆
      P.mccormickEpigraphSet (branchLowerBound lb i α) ub := by
  rw [← epigraphLift_inter_rightHalfspace, feasibleSet_inter_rightHalfspace_eq]
  exact epigraphLift_feasibleSet_subset_mccormickEpigraphSet P (branchLowerBound lb i α) ub

/-- QCQP lower-bound tightening from a pruned left McCormick branch: if the left-child McCormick
dual bound strictly exceeds `objUb`, then every QCQP-feasible `x ∈ P.feasibleSet lb ub` with
`P.obj x ≤ objUb` satisfies `α < x i`. -/
theorem qcqp_lt_coord_of_left_mccormick_pruned {n m : ℕ} {P : QCQP n m} {lb ub : Fin n → ℝ}
    {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hPrune : (objUb : EReal) < P.mccormickMinVal lb (branchUpperBound ub i α))
    (hx : x ∈ P.feasibleSet lb ub) (hub : P.obj x ≤ objUb) :
    α < x i := by
  let xt : Fin (n + 1) → ℝ := Fin.snoc x (P.obj x)
  have hxt : xt ∈ epigraphLift P.obj (P.feasibleSet lb ub) := by
    rw [mem_epigraphLift_iff]
    exact ⟨by convert hx using 1; ext j; simp [xt], by simp [xt]⟩
  have hcost : linearObj (epigraphCost n) xt ≤ objUb := by
    rw [linearObj_epigraphCost]; simpa [xt] using hub
  have hPruneEpi :
      (objUb : EReal) <
        minVal (linearObj (epigraphCost n)) (P.mccormickEpigraphSet lb (branchUpperBound ub i α)) :=
    (minVal_mccormickEpigraphSet_eq P lb (branchUpperBound ub i α)).symm ▸ hPrune
  have hlt := lt_coord_of_left_branch_pruned
    (epigraphLift_inter_leftHalfspace_subset_mccormickEpigraphSet P lb ub i α)
    (Or.inr hPruneEpi) hxt hcost
  simpa [xt] using hlt

/-- QCQP upper-bound tightening from a pruned right McCormick branch: if the right-child McCormick
dual bound strictly exceeds `objUb`, then every QCQP-feasible `x ∈ P.feasibleSet lb ub` with
`P.obj x ≤ objUb` satisfies `x i < α`. -/
theorem qcqp_coord_lt_of_right_mccormick_pruned {n m : ℕ} {P : QCQP n m} {lb ub : Fin n → ℝ}
    {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hPrune : (objUb : EReal) < P.mccormickMinVal (branchLowerBound lb i α) ub)
    (hx : x ∈ P.feasibleSet lb ub) (hub : P.obj x ≤ objUb) :
    x i < α := by
  let xt : Fin (n + 1) → ℝ := Fin.snoc x (P.obj x)
  have hxt : xt ∈ epigraphLift P.obj (P.feasibleSet lb ub) := by
    rw [mem_epigraphLift_iff]
    exact ⟨by convert hx using 1; ext j; simp [xt], by simp [xt]⟩
  have hcost : linearObj (epigraphCost n) xt ≤ objUb := by
    rw [linearObj_epigraphCost]; simpa [xt] using hub
  have hPruneEpi :
      (objUb : EReal) <
        minVal (linearObj (epigraphCost n)) (P.mccormickEpigraphSet (branchLowerBound lb i α) ub) :=
    (minVal_mccormickEpigraphSet_eq P (branchLowerBound lb i α) ub).symm ▸ hPrune
  have hlt := coord_lt_of_right_branch_pruned
    (epigraphLift_inter_rightHalfspace_subset_mccormickEpigraphSet P lb ub i α)
    (Or.inr hPruneEpi) hxt hcost
  simpa [xt] using hlt

/-! ### Non-degenerate bipartite bilinear QCQP benchmark instance -/

/-- Nonconvex two-variable bipartite bilinear QCQP minimizing `-x 0 * x 1` subject to
`x 0 + x 1 ≤ 2`. -/
def bilinearExampleQCQP : QCQP 2 1 where
  Q0 := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 0
  p0 := 0
  Q := fun _ ↦ 0
  p := fun _ _ ↦ 1
  r := fun _ ↦ 2

/-- `bilinearExampleQCQP` is a genuine bipartite bilinear program under the coordinate bipartition
`i ↦ decide (i = 0)` with nonzero bilinear objective coupling `Q0 0 1 = -1`. -/
theorem isBipartiteBilinear_bilinearExampleQCQP :
    bilinearExampleQCQP.IsBipartiteBilinear (fun i ↦ decide (i = 0)) ∧
      bilinearExampleQCQP.Q0 0 1 = -1 := by
  refine ⟨⟨fun i j hpart ↦ ?_, fun _ _ _ _ ↦ rfl⟩, by simp [bilinearExampleQCQP]⟩
  fin_cases i <;> fin_cases j <;> simp_all [bilinearExampleQCQP]

/-- On the box `[0, 2] × [0, 2]`, `bilinearExampleQCQP` has exact global minimum `-1`, root
McCormick LP dual bound `-2 < -1`, and strictly improved child McCormick dual bounds (`≥ -4 / 3`)
on both children when branching on `x 0` at midpoint `α = 1`. -/
theorem bilinearExampleQCQP_gap_and_branch_improvement :
    let lb : Fin 2 → ℝ := 0
    let ub : Fin 2 → ℝ := fun _ ↦ 2
    bilinearExampleQCQP.minObjVal lb ub = ((-1 : ℝ) : EReal) ∧
      bilinearExampleQCQP.mccormickMinVal lb ub = ((-2 : ℝ) : EReal) ∧
      ((-4 / 3 : ℝ) : EReal) ≤
        bilinearExampleQCQP.mccormickMinVal lb (branchUpperBound ub 0 1) ∧
      ((-4 / 3 : ℝ) : EReal) ≤
        bilinearExampleQCQP.mccormickMinVal (branchLowerBound lb 0 1) ub := by
  intro lb ub
  have hobj_eval : ∀ x : Fin 2 → ℝ, bilinearExampleQCQP.obj x = -(x 0 * x 1) := by
    intro x
    rw [QCQP.obj_def, quadFun_eq_sum, Fin.sum_univ_two]
    simp [bilinearExampleQCQP]
  have hmcc_eval : ∀ (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      bilinearExampleQCQP.mccormickObj (x, W) = -W 0 1 := by
    intro x W
    rw [QCQP.mccormickObj_def, linQuadFun_def, Fin.sum_univ_two]
    simp [bilinearExampleQCQP]
  have hcon_eval : ∀ (k : Fin 1) (x : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      linQuadFun (bilinearExampleQCQP.Q k) (bilinearExampleQCQP.p k) x W = x 0 + x 1 := by
    intro k x W
    rw [linQuadFun_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, dotProduct, bilinearExampleQCQP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · let xStar : Fin 2 → ℝ := fun _ ↦ 1
      have hxStar : xStar ∈ bilinearExampleQCQP.feasibleSet lb ub := by
        refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
        · fin_cases i <;> simp [xStar, lb, ub]
        · rw [QCQP.constraintVal_def, ← linQuadFun_outerProd, hcon_eval k]
          simp [xStar, bilinearExampleQCQP]; norm_num
      calc
        bilinearExampleQCQP.minObjVal lb ub
            ≤ (bilinearExampleQCQP.obj xStar : EReal) := minVal_le_of_mem hxStar
        _ = ((-1 : ℝ) : EReal) := by rw [hobj_eval]; simp [xStar]
    · rw [QCQP.minObjVal_def, le_minVal_iff]
      intro x hx
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hx.2 0
        rw [QCQP.constraintVal_def, ← linQuadFun_outerProd, hcon_eval] at hk
        simpa [bilinearExampleQCQP] using hk
      have hx0 : 0 ≤ x 0 := (hx.1 0).1
      have hx1 : 0 ≤ x 1 := (hx.1 1).1
      rw [hobj_eval, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x 0 - x 1)]
  · apply le_antisymm
    · let x₀ : Fin 2 → ℝ := fun _ ↦ 1
      let W₀ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1
      have hmem : (x₀, W₀) ∈ bilinearExampleQCQP.mccormickLiftedSet lb ub := by
        refine ⟨fun i ↦ ?_, inMcCormickEnvelope_iff.mpr fun i j ↦ ?_, fun k ↦ ?_⟩
        · fin_cases i <;> simp [x₀, lb, ub]
        · fin_cases i <;> fin_cases j <;> simp [x₀, W₀, lb, ub] <;> norm_num
        · rw [hcon_eval k]; simp [x₀, bilinearExampleQCQP]; norm_num
      calc
        bilinearExampleQCQP.mccormickMinVal lb ub
            ≤ (bilinearExampleQCQP.mccormickObj (x₀, W₀) : EReal) := minVal_le_of_mem hmem
        _ = ((-2 : ℝ) : EReal) := by rw [hmcc_eval]; simp [W₀]
    · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
      rintro ⟨x, W⟩ ⟨_, hW, hcon⟩
      obtain ⟨_, h2, h3, _⟩ := inMcCormickEnvelope_iff.mp hW 0 1
      change W 0 1 - ub 1 * x 0 - lb 0 * x 1 + lb 0 * ub 1 ≤ 0 at h2
      change W 0 1 - lb 1 * x 0 - ub 0 * x 1 + ub 0 * lb 1 ≤ 0 at h3
      simp only [lb, ub, Pi.zero_apply] at h2 h3
      have hsum : x 0 + x 1 ≤ 2 := by
        have hk := hcon 0
        rw [hcon_eval] at hk
        simpa [bilinearExampleQCQP] using hk
      rw [hmcc_eval, EReal.coe_le_coe_iff]
      linarith
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ ⟨_, hW, hcon⟩
    obtain ⟨_, h2, h3, _⟩ := inMcCormickEnvelope_iff.mp hW 0 1
    change W 0 1 - branchUpperBound ub 0 1 1 * x 0 - lb 0 * x 1 +
      lb 0 * branchUpperBound ub 0 1 1 ≤ 0 at h2
    change W 0 1 - lb 1 * x 0 - branchUpperBound ub 0 1 0 * x 1 +
      branchUpperBound ub 0 1 0 * lb 1 ≤ 0 at h3
    have hub0 : branchUpperBound ub 0 1 0 = 1 := by simp [ub]
    have hub1 : branchUpperBound ub 0 1 1 = 2 := branchUpperBound_ne ub (by decide) 1
    rw [hub1] at h2
    rw [hub0] at h3
    simp only [lb, Pi.zero_apply] at h2 h3
    have hsum : x 0 + x 1 ≤ 2 := by
      have hk := hcon 0
      rw [hcon_eval] at hk
      simpa [bilinearExampleQCQP] using hk
    rw [hmcc_eval, EReal.coe_le_coe_iff]
    linarith
  · rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ ⟨_, hW, hcon⟩
    obtain ⟨_, h2, h3, _⟩ := inMcCormickEnvelope_iff.mp hW 0 1
    change W 0 1 - ub 1 * x 0 - branchLowerBound lb 0 1 0 * x 1 +
      branchLowerBound lb 0 1 0 * ub 1 ≤ 0 at h2
    change W 0 1 - branchLowerBound lb 0 1 1 * x 0 - ub 0 * x 1 +
      ub 0 * branchLowerBound lb 0 1 1 ≤ 0 at h3
    have hlb0 : branchLowerBound lb 0 1 0 = 1 := by simp [lb]
    have hlb1 : branchLowerBound lb 0 1 1 = 0 := branchLowerBound_ne lb (by decide) 1
    rw [hlb0] at h2
    rw [hlb1] at h3
    simp only [ub] at h2 h3
    have hsum : x 0 + x 1 ≤ 2 := by
      have hk := hcon 0
      rw [hcon_eval] at hk
      simpa [bilinearExampleQCQP] using hk
    rw [hmcc_eval, EReal.coe_le_coe_iff]
    linarith

/-! ### Remaining optimality gap metric -/

/-- Relative remaining optimality gap `|zStar - zLb| / |zStar|` comparing a dual lower bound
`zLb` against an incumbent objective value `zStar`. -/
noncomputable def remainingOptimalityGap (zStar zLb : ℝ) : ℝ :=
  |zStar - zLb| / |zStar|

/-- Unfolding equation for `remainingOptimalityGap`. -/
theorem remainingOptimalityGap_def (zStar zLb : ℝ) :
    remainingOptimalityGap zStar zLb = |zStar - zLb| / |zStar| := rfl

/-- Percentage remaining optimality gap `100 * (|zStar - zLb| / |zStar|)`. -/
noncomputable def remainingOptimalityGapPct (zStar zLb : ℝ) : ℝ :=
  100 * remainingOptimalityGap zStar zLb

/-- Unfolding equation for `remainingOptimalityGapPct`. -/
theorem remainingOptimalityGapPct_def (zStar zLb : ℝ) :
    remainingOptimalityGapPct zStar zLb = 100 * remainingOptimalityGap zStar zLb := rfl

/-- The remaining optimality gap is always non-negative. -/
theorem remainingOptimalityGap_nonneg (zStar zLb : ℝ) :
    0 ≤ remainingOptimalityGap zStar zLb :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The percentage remaining optimality gap is always non-negative. -/
theorem remainingOptimalityGapPct_nonneg (zStar zLb : ℝ) :
    0 ≤ remainingOptimalityGapPct zStar zLb :=
  mul_nonneg (by norm_num) (remainingOptimalityGap_nonneg zStar zLb)

/-- When the lower bound matches the incumbent (`zLb = zStar`), the remaining optimality gap is
zero. -/
@[simp, grind =]
theorem remainingOptimalityGap_self (zStar : ℝ) :
    remainingOptimalityGap zStar zStar = 0 := by simp [remainingOptimalityGap]

/-- When the lower bound matches the incumbent (`zLb = zStar`), the percentage remaining
optimality gap is zero. -/
@[simp, grind =]
theorem remainingOptimalityGapPct_self (zStar : ℝ) :
    remainingOptimalityGapPct zStar zStar = 0 := by simp [remainingOptimalityGapPct]

/-- For a nonzero incumbent `zStar ≠ 0`, `remainingOptimalityGap zStar zLb = 0` holds if and only
if `zLb = zStar`. -/
theorem remainingOptimalityGap_eq_zero_iff {zStar zLb : ℝ} (hz : zStar ≠ 0) :
    remainingOptimalityGap zStar zLb = 0 ↔ zLb = zStar := by
  rw [remainingOptimalityGap_def, div_eq_zero_iff]
  simp only [abs_eq_zero, hz, or_false, sub_eq_zero]
  exact eq_comm

/-- For a nonzero incumbent `zStar ≠ 0`, `remainingOptimalityGapPct zStar zLb = 0` holds if and
only if `zLb = zStar`. -/
theorem remainingOptimalityGapPct_eq_zero_iff {zStar zLb : ℝ} (hz : zStar ≠ 0) :
    remainingOptimalityGapPct zStar zLb = 0 ↔ zLb = zStar := by
  rw [remainingOptimalityGapPct_def, mul_eq_zero]
  simp [remainingOptimalityGap_eq_zero_iff hz]

/-- For a nonzero incumbent `zStar ≠ 0`, strictly tightening a valid lower bound
(`zLb₁ < zLb₂ ≤ zStar`) strictly decreases the remaining optimality gap. -/
theorem remainingOptimalityGap_strictAnti_lb {zStar zLb₁ zLb₂ : ℝ} (hz : zStar ≠ 0)
    (h₁₂ : zLb₁ < zLb₂) (h₂ : zLb₂ ≤ zStar) :
    remainingOptimalityGap zStar zLb₂ < remainingOptimalityGap zStar zLb₁ := by
  rw [remainingOptimalityGap_def, remainingOptimalityGap_def]
  refine div_lt_div_of_pos_right ?_ (abs_pos.mpr hz)
  rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr (h₁₂.le.trans h₂))]
  linarith

/-- For a nonzero incumbent `zStar ≠ 0`, tightening a valid lower bound (`zLb₁ ≤ zLb₂ ≤ zStar`)
weakly decreases the remaining optimality gap. -/
theorem remainingOptimalityGap_anti_lb {zStar zLb₁ zLb₂ : ℝ} (hz : zStar ≠ 0)
    (h₁₂ : zLb₁ ≤ zLb₂) (h₂ : zLb₂ ≤ zStar) :
    remainingOptimalityGap zStar zLb₂ ≤ remainingOptimalityGap zStar zLb₁ := by
  rcases h₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (remainingOptimalityGap_strictAnti_lb hz hlt h₂).le

/-- Tightening a valid lower bound (`zLb₁ ≤ zLb₂ ≤ zStar`) for `zStar ≠ 0` weakly decreases the
percentage remaining optimality gap. -/
theorem remainingOptimalityGapPct_anti_lb {zStar zLb₁ zLb₂ : ℝ} (hz : zStar ≠ 0)
    (h₁₂ : zLb₁ ≤ zLb₂) (h₂ : zLb₂ ≤ zStar) :
    remainingOptimalityGapPct zStar zLb₂ ≤ remainingOptimalityGapPct zStar zLb₁ :=
  mul_le_mul_of_nonneg_left (remainingOptimalityGap_anti_lb hz h₁₂ h₂) (by norm_num)

end Papers.arxiv_2510_20650
