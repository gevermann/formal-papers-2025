module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Structures for the ORACLE Near-Optimal Exploration Method

Core mathematical structures and `@[simp]` / `@[ext]` APIs for the system linear program,
full and projected near-optimal spaces, implicit convex-hull inner approximations, outer
halfspace polyhedra, the max-min Hausdorff convergence metric, standard-form bilevel linear
programs, and ORACLE iteration states.

## Main declarations

- `Papers.«arxiv-2509.26452».LinearProgram`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsFeasible`,
  `Papers.«arxiv-2509.26452».LinearProgram.feasibleSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsOptimal`,
  `Papers.«arxiv-2509.26452».LinearProgram.optVal`,
  `Papers.«arxiv-2509.26452».LinearProgram.nearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.projectedNearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsMGAOptimal`.
- `Papers.«arxiv-2509.26452».innerApprox`,
  `Papers.«arxiv-2509.26452».HalfspaceFamily`,
  `Papers.«arxiv-2509.26452».HalfspaceFamily.outerApprox`,
  `Papers.«arxiv-2509.26452».HalfspaceFamily.appendCut`,
  `Papers.«arxiv-2509.26452».maxMinDist`.
- `Papers.«arxiv-2509.26452».StandardBilevelLP`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsUpperFeasible`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsLowerFeasible`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsLowerOptimal`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsBilevelFeasible`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsBilevelOptimal`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.lowerIneqSlack`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsLowerKKT`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsSingleLevelKKTOptimal`.
- `Papers.«arxiv-2509.26452».OracleIterate`,
  `Papers.«arxiv-2509.26452».OracleIterate.innerSet`,
  `Papers.«arxiv-2509.26452».OracleIterate.gap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 2.1 (`\label{eq: system-model-LP}`, `\label{eq: define-full-nearopt-space}`,
  `\label{eq: set-noteation-Zeps}`): `LinearProgram`, `nearOptimalSet`, `projectedNearOptimalSet`.
- Section 2.2 (`\label{eq:MGA}`): `IsMGAOptimal`.
- Section 3.1 & Section 3.2 (`\label{eq: define-IA}`, `\label{eq: def-OA}`,
  `\label{eq: maxmin_dist_prob}`): `innerApprox`, `HalfspaceFamily`, `outerApprox`, `maxMinDist`,
  `OracleIterate`.
- Appendix B.2 (`\label{eqn: standard-bilevel}`, `\label{eq: single-reform-kkt-stat}`–
  `\label{eq: comp-con-need-reform}`): `StandardBilevelLP`, `IsLowerKKT`,
  `IsSingleLevelKKTOptimal`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. System Linear Program and Near-Optimal Spaces -/

/-- A linear program $\min \{c^\top x \mid A x \le b,\; F x = d\}$ in $\mathbb{R}^{n_x}$ with
$n_i$ inequality constraints and $n_e$ equality constraints. -/
@[ext]
structure LinearProgram (n_x n_i n_e : ℕ) where
  /-- Inequality constraint matrix $A \in \mathbb{R}^{n_i \times n_x}$. -/
  ineqMat : Matrix (Fin n_i) (Fin n_x) ℝ
  /-- Inequality right-hand side $b \in \mathbb{R}^{n_i}$. -/
  ineqRhs : Fin n_i → ℝ
  /-- Equality constraint matrix $F \in \mathbb{R}^{n_e \times n_x}$. -/
  eqMat : Matrix (Fin n_e) (Fin n_x) ℝ
  /-- Equality right-hand side $d \in \mathbb{R}^{n_e}$. -/
  eqRhs : Fin n_e → ℝ
  /-- Linear cost vector $c \in \mathbb{R}^{n_x}$. -/
  cost : Fin n_x → ℝ

namespace LinearProgram

section Core

variable {n_x n_i n_e : ℕ} (P : LinearProgram n_x n_i n_e)

/-- Feasibility of a decision vector $x \in \mathbb{R}^{n_x}$ for the linear program `P`:
$A x \le b$ and $F x = d$. -/
def IsFeasible (x : Fin n_x → ℝ) : Prop :=
  P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs

lemma isFeasible_def (x : Fin n_x → ℝ) :
    P.IsFeasible x = (P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs) :=
  rfl

@[simp, grind =]
lemma isFeasible_iff {x : Fin n_x → ℝ} :
    P.IsFeasible x ↔ P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs :=
  Iff.rfl

/-- The feasible region $\{x \mid A x \le b,\; F x = d\}$ of `P`. -/
def feasibleSet : Set (Fin n_x → ℝ) :=
  {x | P.IsFeasible x}

lemma feasibleSet_def : P.feasibleSet = {x | P.IsFeasible x} :=
  rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {x : Fin n_x → ℝ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x :=
  Iff.rfl

/-- Optimality of $x \in \mathbb{R}^{n_x}$ for the linear program `P`. -/
def IsOptimal (x : Fin n_x → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.cost ⬝ᵥ x ≤ P.cost ⬝ᵥ x'

lemma isOptimal_def (x : Fin n_x → ℝ) :
    P.IsOptimal x = (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.cost ⬝ᵥ x ≤ P.cost ⬝ᵥ x') :=
  rfl

@[simp, grind =]
lemma isOptimal_iff {x : Fin n_x → ℝ} :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.cost ⬝ᵥ x ≤ P.cost ⬝ᵥ x' :=
  Iff.rfl

/-- Optimal objective value $v^*$ of `P`, defined as the infimum of `P.cost ⬝ᵥ x` over the
feasible set. -/
noncomputable def optVal : ℝ :=
  sInf ((P.cost ⬝ᵥ ·) '' P.feasibleSet)

lemma optVal_def : P.optVal = sInf ((P.cost ⬝ᵥ ·) '' P.feasibleSet) :=
  rfl

/-- The full near-optimal space $\mathcal{X}_\varepsilon = \{x \mid A x \le b,\; F x = d,\;
c^\top x \le v^* (1 + \varepsilon)\}$. -/
def nearOptimalSet (vStar ε : ℝ) : Set (Fin n_x → ℝ) :=
  {x | P.IsFeasible x ∧ P.cost ⬝ᵥ x ≤ vStar * (1 + ε)}

lemma nearOptimalSet_def (vStar ε : ℝ) :
    P.nearOptimalSet vStar ε = {x | P.IsFeasible x ∧ P.cost ⬝ᵥ x ≤ vStar * (1 + ε)} :=
  rfl

@[simp, grind =]
lemma mem_nearOptimalSet_iff {vStar ε : ℝ} {x : Fin n_x → ℝ} :
    x ∈ P.nearOptimalSet vStar ε ↔ P.IsFeasible x ∧ P.cost ⬝ᵥ x ≤ vStar * (1 + ε) :=
  Iff.rfl

/-- The projected near-optimal space $\mathcal{Z}_\varepsilon = \{z \mid \exists x,\; S x = z \land
x \in \mathcal{X}_\varepsilon\}$ under a linear projection matrix $S$. -/
def projectedNearOptimalSet {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) :
    Set (Fin n_z → ℝ) :=
  {z | ∃ x, S *ᵥ x = z ∧ x ∈ P.nearOptimalSet vStar ε}

lemma projectedNearOptimalSet_def {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) :
    P.projectedNearOptimalSet S vStar ε = {z | ∃ x, S *ᵥ x = z ∧ x ∈ P.nearOptimalSet vStar ε} :=
  rfl

@[simp, grind =]
lemma mem_projectedNearOptimalSet_iff {n_z : ℕ} {S : Matrix (Fin n_z) (Fin n_x) ℝ}
    {vStar ε : ℝ} {z : Fin n_z → ℝ} :
    z ∈ P.projectedNearOptimalSet S vStar ε ↔ ∃ x, S *ᵥ x = z ∧ x ∈ P.nearOptimalSet vStar ε :=
  Iff.rfl

/-- Optimality of $z \in \mathbb{R}^{n_z}$ for the MGA subproblem
$\min_{z \in \mathcal{Z}_\varepsilon} w^\top z$ with exploration weight vector $w$. -/
def IsMGAOptimal {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ)
    (w z : Fin n_z → ℝ) : Prop :=
  z ∈ P.projectedNearOptimalSet S vStar ε ∧
    ∀ z', z' ∈ P.projectedNearOptimalSet S vStar ε → w ⬝ᵥ z ≤ w ⬝ᵥ z'

lemma isMGAOptimal_def {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ)
    (w z : Fin n_z → ℝ) :
    P.IsMGAOptimal S vStar ε w z =
      (z ∈ P.projectedNearOptimalSet S vStar ε ∧
        ∀ z', z' ∈ P.projectedNearOptimalSet S vStar ε → w ⬝ᵥ z ≤ w ⬝ᵥ z') :=
  rfl

@[simp, grind =]
lemma isMGAOptimal_iff {n_z : ℕ} {S : Matrix (Fin n_z) (Fin n_x) ℝ} {vStar ε : ℝ}
    {w z : Fin n_z → ℝ} :
    P.IsMGAOptimal S vStar ε w z ↔
      z ∈ P.projectedNearOptimalSet S vStar ε ∧
        ∀ z', z' ∈ P.projectedNearOptimalSet S vStar ε → w ⬝ᵥ z ≤ w ⬝ᵥ z' :=
  Iff.rfl

end Core

end LinearProgram

/-! ### 2. Inner Approximation, Outer Halfspace Polyhedron, and Max-Min Metric -/

section Approximations

/-- Implicit convex-hull inner approximation $\mathcal{I} = \{\sum_i \lambda_i z_i \mid
\lambda \ge 0,\; \sum_i \lambda_i = 1\}$ generated by a finite indexed point family `pts`. -/
def innerApprox {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} (pts : Fin m → E) : Set E :=
  {z | ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = z}

lemma innerApprox_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} (pts : Fin m → E) :
    innerApprox pts =
      {z | ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = z} :=
  rfl

@[simp, grind =]
lemma mem_innerApprox_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} {pts : Fin m → E}
    {z : E} :
    z ∈ innerApprox pts ↔
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = z :=
  Iff.rfl

/-- A finite family of linear halfspace inequalities $y_{O_i}^\top (z - z_{O_i}) \le 0$ in
$\mathbb{R}^{n_z}$ defining an outer polyhedral approximation $\mathcal{O}$. -/
@[ext]
structure HalfspaceFamily (n_O n_z : ℕ) where
  /-- Outward normal vectors $y_{O_i} \in \mathbb{R}^{n_z}$. -/
  normal : Fin n_O → (Fin n_z → ℝ)
  /-- Reference boundary points $z_{O_i} \in \mathbb{R}^{n_z}$ on each hyperplane. -/
  anchor : Fin n_O → (Fin n_z → ℝ)

namespace HalfspaceFamily

/-- The outer polyhedral region $\{z \mid \forall i,\; y_{O_i}^\top (z - z_{O_i}) \le 0\}$ cut out
by `H`. -/
def outerApprox {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) : Set (Fin n_z → ℝ) :=
  {z | ∀ i, H.normal i ⬝ᵥ (z - H.anchor i) ≤ 0}

lemma outerApprox_def {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) :
    H.outerApprox = {z | ∀ i, H.normal i ⬝ᵥ (z - H.anchor i) ≤ 0} :=
  rfl

@[simp, grind =]
lemma mem_outerApprox_iff {n_O n_z : ℕ} {H : HalfspaceFamily n_O n_z} {z : Fin n_z → ℝ} :
    z ∈ H.outerApprox ↔ ∀ i, H.normal i ⬝ᵥ (z - H.anchor i) ≤ 0 :=
  Iff.rfl

/-- Appends one halfspace cut $y^\top (z - z_0) \le 0$ to a `HalfspaceFamily`. -/
def appendCut {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) (y z0 : Fin n_z → ℝ) :
    HalfspaceFamily (n_O + 1) n_z where
  normal := Fin.snoc H.normal y
  anchor := Fin.snoc H.anchor z0

lemma appendCut_def {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) (y z0 : Fin n_z → ℝ) :
    H.appendCut y z0 = ⟨Fin.snoc H.normal y, Fin.snoc H.anchor z0⟩ :=
  rfl

@[simp, grind =]
lemma outerApprox_appendCut {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) (y z0 : Fin n_z → ℝ) :
    (H.appendCut y z0).outerApprox = H.outerApprox ∩ {z | y ⬝ᵥ (z - z0) ≤ 0} := by
  ext z
  simp only [mem_outerApprox_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, appendCut]
  rw [Fin.forall_fin_succ']
  simp

end HalfspaceFamily

/-- Max-min convergence distance $d_{\mathcal{I}\mathcal{O}} = \sup_{z_O \in \mathcal{O}}
\mathrm{dist}(z_O, \mathcal{I})$ between an inner set `I` and an outer set `O`. -/
noncomputable def maxMinDist {E : Type*} [PseudoMetricSpace E] (I O : Set E) : ℝ :=
  sSup ((fun zO ↦ Metric.infDist zO I) '' O)

lemma maxMinDist_def {E : Type*} [PseudoMetricSpace E] (I O : Set E) :
    maxMinDist I O = sSup ((fun zO ↦ Metric.infDist zO I) '' O) :=
  rfl

end Approximations

/-! ### 3. Standard-Form Bilevel Linear Program -/

/-- Standard-form bilevel linear program with upper-level decision $x_U \in \mathbb{R}^{n_{x_U}}$
and lower-level decision $y_L \in \mathbb{R}^{n_{y_L}}$. -/
@[ext]
structure StandardBilevelLP (n_xU n_yL n_IU n_IL n_EL : ℕ) where
  /-- Upper-level inequality matrix $A_U$. -/
  upperMat : Matrix (Fin n_IU) (Fin n_xU) ℝ
  /-- Upper-level inequality right-hand side $b_U$. -/
  upperRhs : Fin n_IU → ℝ
  /-- Lower-level objective vector $c_t$ (upper-level minimizes $-c_t^\top y_L$). -/
  lowerCost : Fin n_yL → ℝ
  /-- Lower-level inequality matrix $B_L$ multiplying $y_L$. -/
  lowerIneqMatY : Matrix (Fin n_IL) (Fin n_yL) ℝ
  /-- Lower-level inequality matrix $C_L$ multiplying $x_U$. -/
  lowerIneqMatX : Matrix (Fin n_IL) (Fin n_xU) ℝ
  /-- Lower-level inequality right-hand side $d_L$. -/
  lowerIneqRhs : Fin n_IL → ℝ
  /-- Lower-level equality matrix $F_L$. -/
  lowerEqMat : Matrix (Fin n_EL) (Fin n_yL) ℝ
  /-- Lower-level equality right-hand side $e_L$. -/
  lowerEqRhs : Fin n_EL → ℝ

namespace StandardBilevelLP

variable {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)

/-- Upper-level feasibility $A_U x_U \le b_U$. -/
def IsUpperFeasible (xU : Fin n_xU → ℝ) : Prop :=
  B.upperMat *ᵥ xU ≤ B.upperRhs

lemma isUpperFeasible_def (xU : Fin n_xU → ℝ) :
    B.IsUpperFeasible xU = (B.upperMat *ᵥ xU ≤ B.upperRhs) :=
  rfl

@[simp, grind =]
lemma isUpperFeasible_iff {xU : Fin n_xU → ℝ} :
    B.IsUpperFeasible xU ↔ B.upperMat *ᵥ xU ≤ B.upperRhs :=
  Iff.rfl

/-- Lower-level feasibility $B_L y_L + C_L x_U \le d_L$ and $F_L y_L = e_L$. -/
def IsLowerFeasible (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) : Prop :=
  B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU ≤ B.lowerIneqRhs ∧
    B.lowerEqMat *ᵥ yL = B.lowerEqRhs

lemma isLowerFeasible_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsLowerFeasible xU yL =
      (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU ≤ B.lowerIneqRhs ∧
        B.lowerEqMat *ᵥ yL = B.lowerEqRhs) :=
  rfl

@[simp, grind =]
lemma isLowerFeasible_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} :
    B.IsLowerFeasible xU yL ↔
      B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU ≤ B.lowerIneqRhs ∧
        B.lowerEqMat *ᵥ yL = B.lowerEqRhs :=
  Iff.rfl

/-- Lower-level optimality of $y_L$ given $x_U$: minimizing $c_t^\top y_L$ over lower-level
feasible vectors. -/
def IsLowerOptimal (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) : Prop :=
  B.IsLowerFeasible xU yL ∧
    ∀ yL', B.IsLowerFeasible xU yL' → B.lowerCost ⬝ᵥ yL ≤ B.lowerCost ⬝ᵥ yL'

lemma isLowerOptimal_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsLowerOptimal xU yL =
      (B.IsLowerFeasible xU yL ∧
        ∀ yL', B.IsLowerFeasible xU yL' → B.lowerCost ⬝ᵥ yL ≤ B.lowerCost ⬝ᵥ yL') :=
  rfl

@[simp, grind =]
lemma isLowerOptimal_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} :
    B.IsLowerOptimal xU yL ↔
      B.IsLowerFeasible xU yL ∧
        ∀ yL', B.IsLowerFeasible xU yL' → B.lowerCost ⬝ᵥ yL ≤ B.lowerCost ⬝ᵥ yL' :=
  Iff.rfl

/-- Bilevel feasibility of $(x_U, y_L)$: upper-level feasible and lower-level optimal. -/
def IsBilevelFeasible (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) : Prop :=
  B.IsUpperFeasible xU ∧ B.IsLowerOptimal xU yL

lemma isBilevelFeasible_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsBilevelFeasible xU yL = (B.IsUpperFeasible xU ∧ B.IsLowerOptimal xU yL) :=
  rfl

@[simp, grind =]
lemma isBilevelFeasible_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} :
    B.IsBilevelFeasible xU yL ↔ B.IsUpperFeasible xU ∧ B.IsLowerOptimal xU yL :=
  Iff.rfl

/-- Bilevel optimality of $(x_U, y_L)$ for minimizing $-c_t^\top y_L$ over bilevel-feasible
pairs. -/
def IsBilevelOptimal (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) : Prop :=
  B.IsBilevelFeasible xU yL ∧
    ∀ xU' yL', B.IsBilevelFeasible xU' yL' → -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL')

lemma isBilevelOptimal_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsBilevelOptimal xU yL =
      (B.IsBilevelFeasible xU yL ∧
        ∀ xU' yL', B.IsBilevelFeasible xU' yL' → -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL')) :=
  rfl

@[simp, grind =]
lemma isBilevelOptimal_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} :
    B.IsBilevelOptimal xU yL ↔
      B.IsBilevelFeasible xU yL ∧
        ∀ xU' yL', B.IsBilevelFeasible xU' yL' → -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL') :=
  Iff.rfl

/-- Nonnegative lower-level inequality slack $d_L - (B_L y_L + C_L x_U)$. -/
def lowerIneqSlack (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) : Fin n_IL → ℝ :=
  B.lowerIneqRhs - (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU)

lemma lowerIneqSlack_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.lowerIneqSlack xU yL = B.lowerIneqRhs - (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU) :=
  rfl

@[simp, grind =]
lemma lowerIneqSlack_apply (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) (i : Fin n_IL) :
    B.lowerIneqSlack xU yL i =
      B.lowerIneqRhs i - (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU) i :=
  rfl

/-- Lower-level KKT conditions for `B` at $(x_U, y_L, \lambda_L, \eta_L)$: primal feasibility,
stationarity $c_t + B_L^\top \lambda_L + F_L^\top \eta_L = 0$, dual feasibility $\lambda_L \ge 0$,
and complementarity $\lambda_{L, i} (B_{L, i} y_L + C_{L, i} x_U - d_{L, i}) = 0$. -/
def IsLowerKKT (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ)
    (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ) : Prop :=
  B.IsLowerFeasible xU yL ∧
    B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0 ∧
    (∀ i, 0 ≤ lamL i) ∧
    ∀ i, lamL i * (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i = 0

lemma isLowerKKT_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ)
    (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ) :
    B.IsLowerKKT xU yL lamL etaL =
      (B.IsLowerFeasible xU yL ∧
        B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0 ∧
        (∀ i, 0 ≤ lamL i) ∧
        ∀ i, lamL i * (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i = 0) :=
  rfl

@[simp, grind =]
lemma isLowerKKT_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ}
    {lamL : Fin n_IL → ℝ} {etaL : Fin n_EL → ℝ} :
    B.IsLowerKKT xU yL lamL etaL ↔
      B.IsLowerFeasible xU yL ∧
        B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0 ∧
        (∀ i, 0 ≤ lamL i) ∧
        ∀ i, lamL i * (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i = 0 :=
  Iff.rfl

/-- Single-level KKT-reformulated optimality for `B`: minimizing $-c_t^\top y_L$ subject to
upper-level feasibility and lower-level KKT conditions. -/
def IsSingleLevelKKTOptimal (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ)
    (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ) : Prop :=
  B.IsUpperFeasible xU ∧ B.IsLowerKKT xU yL lamL etaL ∧
    ∀ xU' yL' lamL' etaL',
      B.IsUpperFeasible xU' → B.IsLowerKKT xU' yL' lamL' etaL' →
        -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL')

lemma isSingleLevelKKTOptimal_def (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ)
    (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ) :
    B.IsSingleLevelKKTOptimal xU yL lamL etaL =
      (B.IsUpperFeasible xU ∧ B.IsLowerKKT xU yL lamL etaL ∧
        ∀ xU' yL' lamL' etaL',
          B.IsUpperFeasible xU' → B.IsLowerKKT xU' yL' lamL' etaL' →
            -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL')) :=
  rfl

@[simp, grind =]
lemma isSingleLevelKKTOptimal_iff {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ}
    {lamL : Fin n_IL → ℝ} {etaL : Fin n_EL → ℝ} :
    B.IsSingleLevelKKTOptimal xU yL lamL etaL ↔
      B.IsUpperFeasible xU ∧ B.IsLowerKKT xU yL lamL etaL ∧
        ∀ xU' yL' lamL' etaL',
          B.IsUpperFeasible xU' → B.IsLowerKKT xU' yL' lamL' etaL' →
            -(B.lowerCost ⬝ᵥ yL) ≤ -(B.lowerCost ⬝ᵥ yL') :=
  Iff.rfl

end StandardBilevelLP

/-! ### 4. ORACLE Iteration State -/

/-- State of the ORACLE sandwich approximation in $\ell_p^n$, maintaining a finite set of known
near-optimal points `innerPts` and an outer enclosing region `outerSet`. -/
@[ext]
structure OracleIterate {n_z : ℕ} (p : ℝ≥0∞) where
  /-- Known near-optimal exploratory vectors whose convex hull forms $\mathcal{I}$. -/
  innerPts : Finset (PiLp p (fun _ : Fin n_z ↦ ℝ))
  /-- Current outer enclosing region $\mathcal{O}$. -/
  outerSet : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))

namespace OracleIterate

/-- The inner convex-hull polytope $\mathcal{I} = \mathrm{conv}(\mathrm{innerPts})$ of an
`OracleIterate`. -/
def innerSet {n_z : ℕ} {p : ℝ≥0∞} (st : OracleIterate (n_z := n_z) p) :
    Set (PiLp p (fun _ : Fin n_z ↦ ℝ)) :=
  convexHull ℝ (st.innerPts : Set (PiLp p (fun _ : Fin n_z ↦ ℝ)))

lemma innerSet_def {n_z : ℕ} {p : ℝ≥0∞} (st : OracleIterate (n_z := n_z) p) :
    st.innerSet = convexHull ℝ (st.innerPts : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :=
  rfl

@[simp, grind =]
lemma mem_innerSet_iff {n_z : ℕ} {p : ℝ≥0∞} {st : OracleIterate (n_z := n_z) p}
    {z : PiLp p (fun _ : Fin n_z ↦ ℝ)} :
    z ∈ st.innerSet ↔ z ∈ convexHull ℝ (st.innerPts : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :=
  Iff.rfl

/-- `st.innerSet` is convex. -/
theorem convex_innerSet {n_z : ℕ} {p : ℝ≥0∞} (st : OracleIterate (n_z := n_z) p) :
    Convex ℝ st.innerSet :=
  convex_convexHull ℝ (st.innerPts : Set (PiLp p (fun _ : Fin n_z ↦ ℝ)))

/-- `st.innerSet` is nonempty iff `st.innerPts` is nonempty. -/
@[simp]
theorem nonempty_innerSet_iff {n_z : ℕ} {p : ℝ≥0∞} (st : OracleIterate (n_z := n_z) p) :
    st.innerSet.Nonempty ↔ st.innerPts.Nonempty :=
  convexHull_nonempty_iff

/-- The current max-min convergence gap $d_{\mathcal{I}\mathcal{O}}$ of `st`. -/
noncomputable def gap {n_z : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (st : OracleIterate (n_z := n_z) p) :
    ℝ :=
  maxMinDist st.innerSet st.outerSet

lemma gap_def {n_z : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (st : OracleIterate (n_z := n_z) p) :
    st.gap = maxMinDist st.innerSet st.outerSet :=
  rfl

end OracleIterate

end Papers.arxiv_2509_26452
