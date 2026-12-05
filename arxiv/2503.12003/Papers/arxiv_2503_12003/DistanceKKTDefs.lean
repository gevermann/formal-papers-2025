module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.Defs

/-!
# Section III–IV Definitions: Squared Distance Optimization, KKT Sensitivity, and CBF-QP

This module formalizes the Section III and Section IV definitions from James Usevitch and Jackson
Sahleen, *"Safety for Time-Varying Parameterized Sets Using Control Barrier Function Methods"*
(`arXiv:2503.12003v1`):

1. **Minimum squared distance problems (`root.tex:242-266`)**:
   - Exact minimum squared distance `minSqDist` and overapproximated
     minimum squared distance `lseMinSqDist`.
   - Constraint functions `egoLseConstraint` and `unsafeLseConstraint`, feasible set
     `lseDistFeasibleSet`, and optimal point
     predicate `IsLseDistOptimalPair`.
2. **KKT implicit sensitivity and Jacobian blocks (`root.tex:297-421`)**:
   - Strict complementarity `HoldsStrictComplementarity`, parametric Lagrangian
     `parametricLagrangian`, KKT conditions `IsParametricKKT`, implicit KKT residual map
     `kktImplicitMap`, partial Jacobians `kktJacobianNu` and `kktJacobianTheta`, and block matrices
     $A, B$.
3. **Control barrier function QP and Section IV unicycle dynamics (`root.tex:423-562`)**:
   - Candidate CBF `setCbf`, extended class-$\mathcal{K}$ predicate
     `IsExtendedClassK`, Lie derivative LHS `cbfLieDerivLHS`, feasible
     safe control set `feasibleSafeControlSet` ($K(\bm \lambda_E, \bm \lambda)$), multi-constraint
     CBF-QP optimality `IsSafeControlQPOptimal`, and
     Section IV unicycle input-output linearization.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology

/-! ## 1. Squared Distance Optimization Problems (`root.tex:242-266`) -/

/-- The squared distance objective $\frac{1}{2} \|\bm z_E - \bm z_j\|_2^2$
(`root.tex:245`, `255`). -/
noncomputable def halfNormSubSq {N : ℕ}
    (zE zj : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 : ℝ)⁻¹ * ‖zE - zj‖ ^ 2

theorem halfNormSubSq_def {N : ℕ} (zE zj : EuclideanSpace ℝ (Fin N)) :
    halfNormSubSq zE zj = (2 : ℝ)⁻¹ * ‖zE - zj‖ ^ 2 := by rfl

@[simp]
theorem halfNormSubSq_apply {N : ℕ} (zE zj : EuclideanSpace ℝ (Fin N)) :
    halfNormSubSq zE zj = (2 : ℝ)⁻¹ * ‖zE - zj‖ ^ 2 := by rfl

theorem halfNormSubSq_nonneg {N : ℕ} (zE zj : EuclideanSpace ℝ (Fin N)) :
    0 ≤ halfNormSubSq zE zj := by
  rw [halfNormSubSq_def]
  positivity

theorem halfNormSubSq_self {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    halfNormSubSq z z = 0 := by
  simp

theorem halfNormSubSq_eq_zero_iff {N : ℕ} {zE zj : EuclideanSpace ℝ (Fin N)} :
    halfNormSubSq zE zj = 0 ↔ zE = zj := by
  simp [sub_eq_zero]

/-- The exact minimum squared distance $d(\bm \lambda_E, \bm \lambda_j) =
\inf \{ \frac{1}{2} \|\bm z_E - \bm z_j\|_2^2 \mid \bm z_E \in S_E(\bm \lambda_E),\,
\bm z_j \in \overline{S}_j(\bm \lambda_j) \}$ (`\label{eq:min_dist_func}`, `root.tex:245-248`). -/
noncomputable def minSqDist {N ME Mj : ℕ}
    (SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N)))
    (Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N)))
    (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
    halfNormSubSq p.1 p.2) '' (SE lamE ×ˢ Sbarj lamj))

theorem minSqDist_def {N ME Mj : ℕ}
    (SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N)))
    (Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N)))
    (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    minSqDist SE Sbarj lamE lamj =
      sInf ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        halfNormSubSq p.1 p.2) '' (SE lamE ×ˢ Sbarj lamj)) := by rfl

/-- The first $LSE_\epsilon^+$ inequality constraint function
$LSE_\epsilon^+(\bm F_E(\bm z_E, \bm \lambda_E)) - \frac{\log(n_{F_E} + 1)}{\epsilon}$
(`\label{eq:convexLSE}`, `root.tex:264`). -/
noncomputable def egoLseConstraint {N ME nFE : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (ε : ℝ) (zE : EuclideanSpace ℝ (Fin N)) (lamE : EuclideanSpace ℝ (Fin ME)) : ℝ :=
  lseEpsPlus ε (fun i ↦ FE i zE lamE) - Real.log ((nFE : ℝ) + 1) / ε

theorem egoLseConstraint_def {N ME nFE : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (ε : ℝ) (zE : EuclideanSpace ℝ (Fin N)) (lamE : EuclideanSpace ℝ (Fin ME)) :
    egoLseConstraint FE ε zE lamE =
      lseEpsPlus ε (fun i ↦ FE i zE lamE) - Real.log ((nFE : ℝ) + 1) / ε := by rfl

@[simp]
theorem egoLseConstraint_nonpos_iff {N ME nFE : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {ε : ℝ} {zE : EuclideanSpace ℝ (Fin N)} {lamE : EuclideanSpace ℝ (Fin ME)} :
    egoLseConstraint FE ε zE lamE ≤ 0 ↔ zE ∈ lseOverapproxSet FE ε lamE := by
  rw [egoLseConstraint_def, sub_nonpos, mem_lseOverapproxSet_iff]

/-- The second $LSE_\epsilon^+$ inequality constraint function
$LSE_\epsilon^+(\bm F_j(\bm z_j, \bm \lambda_j)) - \frac{\log(n_{F_j} + 1)}{\epsilon}$
(`\label{eq:convexLSEnumber2}`, `root.tex:265`). -/
noncomputable def unsafeLseConstraint {N Mj nFj : ℕ}
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (zj : EuclideanSpace ℝ (Fin N)) (lamj : EuclideanSpace ℝ (Fin Mj)) : ℝ :=
  lseEpsPlus ε (fun k ↦ Fj k zj lamj) - Real.log ((nFj : ℝ) + 1) / ε

theorem unsafeLseConstraint_def {N Mj nFj : ℕ}
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (zj : EuclideanSpace ℝ (Fin N)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    unsafeLseConstraint Fj ε zj lamj =
      lseEpsPlus ε (fun k ↦ Fj k zj lamj) - Real.log ((nFj : ℝ) + 1) / ε := by rfl

@[simp]
theorem unsafeLseConstraint_nonpos_iff {N Mj nFj : ℕ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {zj : EuclideanSpace ℝ (Fin N)} {lamj : EuclideanSpace ℝ (Fin Mj)} :
    unsafeLseConstraint Fj ε zj lamj ≤ 0 ↔ zj ∈ lseOverapproxSet Fj ε lamj := by
  rw [unsafeLseConstraint_def, sub_nonpos, mem_lseOverapproxSet_iff]

/-- The feasible pair set
$(S_E)_\epsilon^+(\bm \lambda_E) \times (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ for Problem
(`\label{eq:LSE_min_dist_func}`, `root.tex:255-266`). -/
def lseDistFeasibleSet {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  lseOverapproxSet FE ε lamE ×ˢ lseOverapproxSet Fj ε lamj

theorem lseDistFeasibleSet_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    lseDistFeasibleSet FE Fj ε lamE lamj =
      lseOverapproxSet FE ε lamE ×ˢ lseOverapproxSet Fj ε lamj := by rfl

@[simp]
theorem mem_lseDistFeasibleSet_iff {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)} :
    p ∈ lseDistFeasibleSet FE Fj ε lamE lamj ↔
      p.1 ∈ lseOverapproxSet FE ε lamE ∧ p.2 ∈ lseOverapproxSet Fj ε lamj := by rfl

/-- The overapproximated minimum squared distance function
$d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ (`\label{eq:LSE_min_dist_func}`,
`root.tex:255-266`). -/
noncomputable def lseMinSqDist {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
    halfNormSubSq p.1 p.2) '' lseDistFeasibleSet FE Fj ε lamE lamj)

theorem lseMinSqDist_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    lseMinSqDist FE Fj ε lamE lamj =
      sInf ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        halfNormSubSq p.1 p.2) '' lseDistFeasibleSet FE Fj ε lamE lamj) := by rfl

/-- Optimality predicate for a pair $(\bm z_E^*, \bm z_j^*)$ in the overapproximated minimum
squared distance problem (`\label{eq:LSE_min_dist_func}`, `root.tex:255-266`). -/
def IsLseDistOptimalPair {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (zEStar zjStar : EuclideanSpace ℝ (Fin N)) : Prop :=
  (zEStar, zjStar) ∈ lseDistFeasibleSet FE Fj ε lamE lamj ∧
    ∀ p ∈ lseDistFeasibleSet FE Fj ε lamE lamj,
      halfNormSubSq zEStar zjStar ≤ halfNormSubSq p.1 p.2

theorem isLseDistOptimalPair_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (zEStar zjStar : EuclideanSpace ℝ (Fin N)) :
    IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar =
      ((zEStar, zjStar) ∈ lseDistFeasibleSet FE Fj ε lamE lamj ∧
        ∀ p ∈ lseDistFeasibleSet FE Fj ε lamE lamj,
          halfNormSubSq zEStar zjStar ≤ halfNormSubSq p.1 p.2) := by rfl

@[simp]
theorem isLseDistOptimalPair_iff {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)} :
    IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar ↔
      (zEStar, zjStar) ∈ lseDistFeasibleSet FE Fj ε lamE lamj ∧
        ∀ p ∈ lseDistFeasibleSet FE Fj ε lamE lamj,
          halfNormSubSq zEStar zjStar ≤ halfNormSubSq p.1 p.2 := by rfl

/-! ## 2. KKT Implicit Sensitivity and Jacobian Blocks (`root.tex:297-421`) -/

/-- Strict complementarity predicate for $m$ inequality constraints
$\mathcal{F}_i(\bm z^*, \bm \theta) \le 0$ with multipliers $\bm \mu^*$:
$\{i \mid \mu_i^* = 0 \text{ and } \mathcal{F}_i(\bm z^*, \bm \theta) = 0\} = \emptyset$
(`root.tex:315`, Footnote 1). -/
def HoldsStrictComplementarity {m : ℕ} (muStar Fval : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ¬ (muStar i = 0 ∧ Fval i = 0)

theorem holdsStrictComplementarity_def {m : ℕ} (muStar Fval : Fin m → ℝ) :
    HoldsStrictComplementarity muStar Fval =
      (∀ i : Fin m, ¬ (muStar i = 0 ∧ Fval i = 0)) := by rfl

@[simp]
theorem holdsStrictComplementarity_iff {m : ℕ} {muStar Fval : Fin m → ℝ} :
    HoldsStrictComplementarity muStar Fval ↔
      ∀ i : Fin m, ¬ (muStar i = 0 ∧ Fval i = 0) := by rfl

/-- Lagrangian $L(\bm z, \bm \mu, \bm \theta) = \mathcal{F}_0(\bm z, \bm \theta) +
\bm \mu^\intercal \mathcal{F}(\bm z, \bm \theta)$ (`root.tex:308`). -/
def parametricLagrangian {n m p : ℕ}
    (F0 : (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) : ℝ :=
  F0 z theta + ∑ i : Fin m, mu i * F i z theta

theorem parametricLagrangian_def {n m p : ℕ}
    (F0 : (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) :
    parametricLagrangian F0 F z mu theta =
      F0 z theta + ∑ i : Fin m, mu i * F i z theta := by rfl

/-- KKT conditions for $\min_{\bm z} \mathcal{F}_0(\bm z, \bm \theta)$ subject to
$\mathcal{F}(\bm z, \bm \theta) \le 0$ (`root.tex:311-314`). -/
structure IsParametricKKT {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (zStar : Fin n → ℝ) (muStar : Fin m → ℝ) (theta : Fin p → ℝ) : Prop where
  /-- Primal feasibility $\mathcal{F}_i(\bm z^*, \bm \theta) \le 0$. -/
  primal_feasible : ∀ i : Fin m, F i zStar theta ≤ 0
  /-- Dual nonnegativity $\mu_i^* \ge 0$. -/
  dual_nonneg : ∀ i : Fin m, 0 ≤ muStar i
  /-- Complementary slackness $\mu_i^* \mathcal{F}_i(\bm z^*, \bm \theta) = 0$. -/
  compl_slackness : ∀ i : Fin m, muStar i * F i zStar theta = 0
  /-- Stationarity $\frac{\partial}{\partial \bm z} L(\bm z^*, \bm \mu^*, \bm \theta) = 0$. -/
  stationarity : ∀ j : Fin n,
    gradF0 zStar theta j + ∑ i : Fin m, muStar i * gradF i zStar theta j = 0

/-- The implicit KKT residual map $\mathcal{G}(\bm z, \bm \mu, \bm \theta) =
\begin{bmatrix} \frac{\partial}{\partial \bm z} L(\bm z, \bm \mu, \bm \theta) \\
\mathrm{diag}(\bm \mu)\mathcal{F}(\bm z, \bm \theta) \end{bmatrix}$
(`\label{eq:G^implicit}`, `root.tex:318`). -/
def kktImplicitMap {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) :
    Fin n ⊕ Fin m → ℝ :=
  Sum.elim
    (fun j ↦ gradF0 z theta j + ∑ i : Fin m, mu i * gradF i z theta j)
    (fun i ↦ mu i * F i z theta)

theorem kktImplicitMap_def {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) :
    kktImplicitMap gradF0 F gradF z mu theta =
      Sum.elim
        (fun j ↦ gradF0 z theta j + ∑ i : Fin m, mu i * gradF i z theta j)
        (fun i ↦ mu i * F i z theta) := by rfl

@[simp]
theorem kktImplicitMap_inl {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) (j : Fin n) :
    kktImplicitMap gradF0 F gradF z mu theta (Sum.inl j) =
      gradF0 z theta j + ∑ i : Fin m, mu i * gradF i z theta j := by rfl

@[simp]
theorem kktImplicitMap_inr {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (mu : Fin m → ℝ) (theta : Fin p → ℝ) (i : Fin m) :
    kktImplicitMap gradF0 F gradF z mu theta (Sum.inr i) =
      mu i * F i z theta := by rfl

/-- The partial Jacobian matrix $\frac{\partial \mathcal{G}(\bm \nu, \bm \theta)}{\partial \bm \nu}
= \begin{bmatrix} A & B^\intercal \\ \mathrm{diag}(\bm \mu) B & \mathrm{diag}(\mathcal{F})
\end{bmatrix}$ (`\label{eq:Jacobian1}`, `root.tex:325-328`, `385`). -/
def kktJacobianNu {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin m → ℝ)
    (Fval : Fin m → ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks A Bᵀ (Matrix.diagonal mu * B) (Matrix.diagonal Fval)

theorem kktJacobianNu_def {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin m → ℝ)
    (Fval : Fin m → ℝ) :
    kktJacobianNu A B mu Fval =
      Matrix.fromBlocks A Bᵀ (Matrix.diagonal mu * B) (Matrix.diagonal Fval) := by rfl

/-- The partial Jacobian matrix
$\frac{\partial \mathcal{G}(\bm \nu, \bm \theta)}{\partial \bm \theta}$
(`\label{eq:Jacobian2}`, `root.tex:329-332`). -/
def kktJacobianTheta {d m p : ℕ}
    (dGradL_dTheta : Matrix (Fin d) (Fin p) ℝ)
    (dF_dTheta : Matrix (Fin m) (Fin p) ℝ)
    (mu : Fin m → ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin p) ℝ :=
  Matrix.of (Sum.elim (fun j k ↦ dGradL_dTheta j k) (fun i k ↦ mu i * dF_dTheta i k))

theorem kktJacobianTheta_def {d m p : ℕ}
    (dGradL_dTheta : Matrix (Fin d) (Fin p) ℝ)
    (dF_dTheta : Matrix (Fin m) (Fin p) ℝ)
    (mu : Fin m → ℝ) :
    kktJacobianTheta dGradL_dTheta dF_dTheta mu =
      Matrix.of (Sum.elim (fun j k ↦ dGradL_dTheta j k) (fun i k ↦ mu i * dF_dTheta i k)) := by
  rfl

/-- The $2N \times 2N$ Hessian matrix $\begin{bmatrix} I & -I \\ -I & I \end{bmatrix}$ of
$\frac{1}{2} \|\bm z_E - \bm z_j\|_2^2$ (`root.tex:369`). -/
def distDiffHessianBlock (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) (-1 : Matrix (Fin N) (Fin N) ℝ)
    (-1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin N) (Fin N) ℝ)

theorem distDiffHessianBlock_def (N : ℕ) :
    distDiffHessianBlock N =
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) (-1 : Matrix (Fin N) (Fin N) ℝ)
        (-1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- The matrix $A = \frac{\partial^2}{\partial \bm z^2} L(\bm z^*, \bm \mu^*, \bm \theta) \in
\mathbb{R}^{(2N) \times (2N)}$ in the proof of Theorem 2
(`\label{eq:Amatrix}`, `root.tex:365-370`). -/
def lseDistKKTBlockA {N : ℕ}
    (HE Hj : Matrix (Fin N) (Fin N) ℝ) (mu1 mu2 : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  distDiffHessianBlock N + Matrix.fromBlocks (mu1 • HE) 0 0 (mu2 • Hj)

theorem lseDistKKTBlockA_def {N : ℕ}
    (HE Hj : Matrix (Fin N) (Fin N) ℝ) (mu1 mu2 : ℝ) :
    lseDistKKTBlockA HE Hj mu1 mu2 =
      distDiffHessianBlock N + Matrix.fromBlocks (mu1 • HE) 0 0 (mu2 • Hj) := by rfl

/-- The matrix $B \in \mathbb{R}^{2 \times 2N}$ of constraint gradients in the proof of Theorem 2
(`\label{eq:Bmatrix}`, `root.tex:375-376`). -/
def lseDistKKTBlockB {N : ℕ} (gE gj : Fin N → ℝ) :
    Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun i k ↦
    Fin.cases
      (Sum.elim gE (fun _ ↦ 0) k)
      (fun _ ↦ Sum.elim (fun _ ↦ 0) gj k)
      i

theorem lseDistKKTBlockB_def {N : ℕ} (gE gj : Fin N → ℝ) :
    lseDistKKTBlockB gE gj =
      Matrix.of fun i k ↦
        Fin.cases
          (Sum.elim gE (fun _ ↦ 0) k)
          (fun _ ↦ Sum.elim (fun _ ↦ 0) gj k)
          i := by rfl

@[simp]
theorem lseDistKKTBlockB_zero_inl {N : ℕ} (gE gj : Fin N → ℝ) (k : Fin N) :
    lseDistKKTBlockB gE gj 0 (Sum.inl k) = gE k := by rfl

@[simp]
theorem lseDistKKTBlockB_zero_inr {N : ℕ} (gE gj : Fin N → ℝ) (k : Fin N) :
    lseDistKKTBlockB gE gj 0 (Sum.inr k) = 0 := by rfl

@[simp]
theorem lseDistKKTBlockB_one_inl {N : ℕ} (gE gj : Fin N → ℝ) (k : Fin N) :
    lseDistKKTBlockB gE gj 1 (Sum.inl k) = 0 := by rfl

@[simp]
theorem lseDistKKTBlockB_one_inr {N : ℕ} (gE gj : Fin N → ℝ) (k : Fin N) :
    lseDistKKTBlockB gE gj 1 (Sum.inr k) = gj k := by rfl

/-! ## 3. Control Barrier Function QP and Section IV Unicycle Dynamics (`root.tex:423-562`) -/

/-- The candidate control barrier function $h_j(\bm \lambda_E, \bm \lambda_j) =
d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) - R$ (`\label{eq:h_j_definition}`, `root.tex:431`). -/
noncomputable def setCbf {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) : ℝ :=
  lseMinSqDist FE Fj ε lamE lamj - R

theorem setCbf_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    setCbf FE Fj ε R lamE lamj = lseMinSqDist FE Fj ε lamE lamj - R := by rfl

@[simp]
theorem setCbf_nonneg_iff {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε R : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)} :
    0 ≤ setCbf FE Fj ε R lamE lamj ↔ R ≤ lseMinSqDist FE Fj ε lamE lamj := by
  rw [setCbf_def, sub_nonneg]

/-- The actual implicit KKT residual map $\mathcal{G}(\bm \theta, \bm \nu)$ of Problem
`\eqref{eq:LSE_min_dist_func}` (`\label{eq:G^implicit}`, `root.tex:318`, `344-345`), evaluated at
$\bm \theta = (\bm \lambda_E, \bm \lambda_j)$ and $\bm \nu = ((\bm z_E, \bm z_j), \bm \mu)$ using
the actual gradients of `egoLseConstraint` and `unsafeLseConstraint`. -/
noncomputable def lseDistKKTMap {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) :
    (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj)) ×
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)) →
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ) :=
  fun ⟨⟨lamE, lamj⟩, ⟨⟨zE, zj⟩, mu⟩⟩ ↦
    ((zE - zj + mu 0 • gradient (fun z ↦ egoLseConstraint FE ε z lamE) zE,
      zj - zE + mu 1 • gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zj),
     ![mu 0 * egoLseConstraint FE ε zE lamE, mu 1 * unsafeLseConstraint Fj ε zj lamj])

theorem lseDistKKTMap_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (zE zj : EuclideanSpace ℝ (Fin N)) (mu : Fin 2 → ℝ) :
    lseDistKKTMap FE Fj ε ((lamE, lamj), ((zE, zj), mu)) =
      ((zE - zj + mu 0 • gradient (fun z ↦ egoLseConstraint FE ε z lamE) zE,
        zj - zE + mu 1 • gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zj),
       ![mu 0 * egoLseConstraint FE ε zE lamE, mu 1 * unsafeLseConstraint Fj ε zj lamj]) := by
  rfl

/-- The actual partial gradient $\frac{\partial h_j}{\partial \bm \lambda_E}$ of the candidate
control barrier function `setCbf` (`root.tex:445`). -/
noncomputable def setCbfGradE {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    EuclideanSpace ℝ (Fin ME) :=
  gradient (fun lE ↦ setCbf FE Fj ε R lE lamj) lamE

theorem setCbfGradE_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    setCbfGradE FE Fj ε R lamE lamj =
      gradient (fun lE ↦ setCbf FE Fj ε R lE lamj) lamE := by rfl

/-- The actual partial gradient $\frac{\partial h_j}{\partial \bm \lambda_j}$ of the candidate
control barrier function `setCbf` (`root.tex:445`). -/
noncomputable def setCbfGradj {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    EuclideanSpace ℝ (Fin Mj) :=
  gradient (fun lj ↦ setCbf FE Fj ε R lamE lj) lamj

theorem setCbfGradj_def {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε R : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    setCbfGradj FE Fj ε R lamE lamj =
      gradient (fun lj ↦ setCbf FE Fj ε R lamE lj) lamj := by rfl

/-- An extended class-$\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$ is continuous on
$\mathbb{R}$, vanishes at $0$, and is strictly increasing on $\mathbb{R}$ (`root.tex:439`). -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α

theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := by rfl

@[simp]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := by rfl

/-- Every extended class-$\mathcal{K}$ function restricts on $[0, \infty)$ to a class-$\mathcal{K}$
function `ODE.IsClassK`. -/
theorem IsExtendedClassK.isClassK {α : ℝ → ℝ} (hα : IsExtendedClassK α) :
    ODE.IsClassK α :=
  ⟨hα.1.continuousOn, hα.2.1, hα.2.2.strictMonoOn (Ici 0)⟩

/-- Left-hand side $\frac{\partial h_j}{\partial \bm \lambda_E}(\bm f(\bm \lambda_E) +
\bm g(\bm \lambda_E)\bm u) + \frac{\partial h_j}{\partial \bm \lambda_j}\dot{\bm \lambda}_j$ of the
expanded CBF derivative inequality (`\label{eq:hdot_expanded}`, `root.tex:445`). -/
noncomputable def cbfLieDerivLHS {ME PE Mj : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (dh_dlamE : EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : EuclideanSpace ℝ (Fin Mj))
    (lamE : EuclideanSpace ℝ (Fin ME))
    (dlamj : EuclideanSpace ℝ (Fin Mj))
    (u : EuclideanSpace ℝ (Fin PE)) : ℝ :=
  inner ℝ dh_dlamE (controlAffineParamField f g lamE u) + inner ℝ dh_dlamj dlamj

theorem cbfLieDerivLHS_def {ME PE Mj : ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (dh_dlamE : EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : EuclideanSpace ℝ (Fin Mj))
    (lamE : EuclideanSpace ℝ (Fin ME))
    (dlamj : EuclideanSpace ℝ (Fin Mj))
    (u : EuclideanSpace ℝ (Fin PE)) :
    cbfLieDerivLHS f g dh_dlamE dh_dlamj lamE dlamj u =
      inner ℝ dh_dlamE (controlAffineParamField f g lamE u) + inner ℝ dh_dlamj dlamj := by rfl

/-- The set $K(\bm \lambda_E, \bm \lambda)$ of feasible safety-preserving control inputs satisfying
all $J$ CBF constraints (`\label{eq:cbf_qp_multiconstraint}`, `root.tex:471-475`). -/
def feasibleSafeControlSet {ME PE J : ℕ} {Mj : Fin J → ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (α : Fin J → ℝ → ℝ)
    (hjVal : Fin J → ℝ)
    (dh_dlamE : Fin J → EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)))
    (lamE : EuclideanSpace ℝ (Fin ME))
    (dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))) :
    Set (EuclideanSpace ℝ (Fin PE)) :=
  {u | ∀ j : Fin J,
    -α j (hjVal j) ≤ cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u}

theorem feasibleSafeControlSet_def {ME PE J : ℕ} {Mj : Fin J → ℕ}
    (f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME))
    (g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ)
    (α : Fin J → ℝ → ℝ)
    (hjVal : Fin J → ℝ)
    (dh_dlamE : Fin J → EuclideanSpace ℝ (Fin ME))
    (dh_dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)))
    (lamE : EuclideanSpace ℝ (Fin ME))
    (dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))) :
    feasibleSafeControlSet f g α hjVal dh_dlamE dh_dlamj lamE dlamj =
      {u | ∀ j : Fin J,
        -α j (hjVal j) ≤ cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u} := by
  rfl

@[simp]
theorem mem_feasibleSafeControlSet_iff {ME PE J : ℕ} {Mj : Fin J → ℕ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {hjVal : Fin J → ℝ}
    {dh_dlamE : Fin J → EuclideanSpace ℝ (Fin ME)}
    {dh_dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {lamE : EuclideanSpace ℝ (Fin ME)}
    {dlamj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {u : EuclideanSpace ℝ (Fin PE)} :
    u ∈ feasibleSafeControlSet f g α hjVal dh_dlamE dh_dlamj lamE dlamj ↔
      ∀ j : Fin J,
        -α j (hjVal j) ≤ cbfLieDerivLHS f g (dh_dlamE j) (dh_dlamj j) lamE (dlamj j) u := by
  rfl

/-- Multi-constraint CBF-QP optimality predicate (`\label{eq:cbf_qp_multiconstraint}`,
`root.tex:459-465`): $\bm u^*$ minimizes $\|\bm u - \bm u_{\mathrm{nom}}\|_2^2$ over
$K(\bm \lambda_E, \bm \lambda)$. -/
def IsSafeControlQPOptimal {PE : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin PE)))
    (uNom uStar : EuclideanSpace ℝ (Fin PE)) : Prop :=
  uStar ∈ K ∧ ∀ u ∈ K, ‖uStar - uNom‖ ^ 2 ≤ ‖u - uNom‖ ^ 2

theorem isSafeControlQPOptimal_def {PE : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin PE)))
    (uNom uStar : EuclideanSpace ℝ (Fin PE)) :
    IsSafeControlQPOptimal K uNom uStar =
      (uStar ∈ K ∧ ∀ u ∈ K, ‖uStar - uNom‖ ^ 2 ≤ ‖u - uNom‖ ^ 2) := by rfl

@[simp]
theorem isSafeControlQPOptimal_iff {PE : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin PE))}
    {uNom uStar : EuclideanSpace ℝ (Fin PE)} :
    IsSafeControlQPOptimal K uNom uStar ↔
      uStar ∈ K ∧ ∀ u ∈ K, ‖uStar - uNom‖ ^ 2 ≤ ‖u - uNom‖ ^ 2 := by rfl

/-- Section IV unicycle input-output linearization output
$\bm y = [x_{c1} + b \cos \theta, x_{c2} + b \sin \theta]^\intercal$ (`root.tex:524`). -/
noncomputable def unicycleLinearizedOutput (b : ℝ) (lamE : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![lamE.ofLp 0 + b * Real.cos (lamE.ofLp 2),
    lamE.ofLp 1 + b * Real.sin (lamE.ofLp 2)]

theorem unicycleLinearizedOutput_def (b : ℝ) (lamE : EuclideanSpace ℝ (Fin 3)) :
    unicycleLinearizedOutput b lamE =
      WithLp.toLp 2 ![lamE.ofLp 0 + b * Real.cos (lamE.ofLp 2),
        lamE.ofLp 1 + b * Real.sin (lamE.ofLp 2)] := by rfl

/-- Section IV unicycle input-output linearization inverse transformation matrix
$T^{-1}(\theta) = \begin{bmatrix} \cos \theta & \sin \theta \\ -\frac{\sin \theta}{b} &
\frac{\cos \theta}{b} \end{bmatrix}$ (`root.tex:526-530`). -/
noncomputable def unicycleTransformInv (b θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ / b, Real.cos θ / b]

theorem unicycleTransformInv_def (b θ : ℝ) :
    unicycleTransformInv b θ =
      !![Real.cos θ, Real.sin θ; -Real.sin θ / b, Real.cos θ / b] := by rfl

/-- Section IV modified control matrix $\tilde{\bm g}(\bm \lambda_E) =
\bm g(\bm \lambda_E) T^{-1}(\theta)$ (`root.tex:537`). -/
noncomputable def unicycleModifiedControlMatrix (b : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 2) ℝ)
    (lamE : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 2) ℝ :=
  g lamE * unicycleTransformInv b (lamE.ofLp 2)

theorem unicycleModifiedControlMatrix_def (b : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 2) ℝ)
    (lamE : EuclideanSpace ℝ (Fin 3)) :
    unicycleModifiedControlMatrix b g lamE =
      g lamE * unicycleTransformInv b (lamE.ofLp 2) := by rfl

/-- Section IV nominal go-to-goal proportional control law
$\bm u_{\mathrm{nom}} = -k_u (\bm x_c - \bm x_{c,\mathrm{goal}})$ (`root.tex:533`). -/
def nominalGoToGoalControl (ku : ℝ)
    (xc xcGoal : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -ku • (xc - xcGoal)

theorem nominalGoToGoalControl_def (ku : ℝ)
    (xc xcGoal : EuclideanSpace ℝ (Fin 2)) :
    nominalGoToGoalControl ku xc xcGoal = -ku • (xc - xcGoal) := by rfl

end Papers.arxiv_2503_12003
