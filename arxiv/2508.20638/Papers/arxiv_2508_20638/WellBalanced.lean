module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_20638.HydrostaticReconstruction

import Mathlib.Tactic.Abel

/-!
# General Well-Balanced Semi-Discrete Framework and Theorem 1 for 1D Blood Flow

Formalization of the well-balanced scheme definitions (discrete stationary solutions, EWB, FEWB,
WB, FWB, well-balanced path-conservative fluctuations, and well-balanced reconstruction operators),
requirements `(R1)`–`(R2)` for Problem `(P)`, the composite well-balanced reconstruction
procedure, the semi-discrete scheme `\eqref{eq:sdmethod2}` and its first- and second-order
reductions, and Theorem 1 (full well-balancedness of `\eqref{eq:sdmethod2}`) from Section 3.1
(`\label{subsec:WB_methods}`), Section 3.3 (`\label{subsec:first-order}`), and Section 3.4
(`\label{subsec:second-order}`) of Ernesto Pimentel-García, Lucas O. Müller, and Carlos Parés,
*High-order fully well-balanced numerical methods for one-dimensional blood flow with discontinuous
properties, friction and gravity* (`arXiv:2508.20638v1`), under standard Lean axioms.

## Main declarations

- **Well-balanced definitions**: `quadCellAverage`, `IsDiscreteStationarySolution`,
  `IsExactlyWellBalanced`, `IsFullyExactlyWellBalanced`, `IsWellBalancedScheme`,
  `IsFullyWellBalancedScheme`, `SatisfiesSolverR1`, `SatisfiesSolverR2`,
  `IsWellBalancedReconstruction`.
- **Composite reconstruction & semi-discrete scheme `\eqref{eq:sdmethod2}` (`(3.16)`)**:
  `wbReconLeft`, `wbReconRight`, `wbReconQuad`, `wbRecon_isWellBalanced`,
  `literalWbReconQuad`, `literalWbReconQuad_not_isWellBalanced`, `wbSemiDiscreteRHS`,
  `wbSemiDiscreteOp`, `wbSemiDiscreteRHS_eq_firstOrder`, `wbSemiDiscreteRHS_eq_secondOrder`.
- **Theorem 1 (well-balancedness of `\eqref{eq:sdmethod2}`, `(3.16)`)**:
  `wbSemiDiscrete_isDiscreteStationarySolution`, `wbSemiDiscrete_isWellBalancedScheme`,
  `wbSemiDiscrete_isFullyWellBalancedScheme`,
  `ghr_wbSemiDiscrete_isDiscreteStationarySolution`,
  `ghr_wbSemiDiscrete_isFullyWellBalancedScheme`,
  `wbSemiDiscrete_discontinuous_arterial_witness`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 3.1 (`\label{subsec:WB_methods}`):
  * Definition 1 (`\label{eq:discrete_stationary}`, `(3.5)`, lines 521–528):
    `IsDiscreteStationarySolution`.
  * Definition 2 (`\label{cell_av}`, `(3.6)`, lines 530–536): `quadCellAverage`,
    `IsExactlyWellBalanced`.
  * Definition 3 (lines 538–540): `IsFullyExactlyWellBalanced`.
  * Definition 4 (lines 545–552): `IsWellBalancedScheme`.
  * Definition 5 (lines 554–556): `IsFullyWellBalancedScheme`.
  * Problem `(P)` requirements `(R1)`–`(R2)` (lines 585–599): `SatisfiesSolverR1`,
    `SatisfiesSolverR2`.
  * Definition 7 (`\label{WBrecop}`, lines 612–618): `IsWellBalancedReconstruction`.
  * Reconstruction procedure (lines 664–693): `wbReconLeft`, `wbReconRight`, `wbReconQuad`,
    `wbRecon_isWellBalanced`, `literalWbReconQuad`, `literalWbReconQuad_not_isWellBalanced`.
  * Semi-discrete scheme `\eqref{eq:sdmethod2}` (`(3.16)`, lines 718–726) and first- and
    second-order reductions `\eqref{eq:semi_discrete_WB1}` (`(3.29)`, line 1004),
    `\eqref{eq:semi_discrete_WB2}` (`(3.31)`, line 1097): `wbSemiDiscreteRHS`,
    `wbSemiDiscreteOp`, `wbSemiDiscreteRHS_eq_firstOrder`, `wbSemiDiscreteRHS_eq_secondOrder`.
  * Theorem 1 (lines 728–756): `wbSemiDiscrete_isDiscreteStationarySolution`,
    `wbSemiDiscrete_isWellBalancedScheme`, `wbSemiDiscrete_isFullyWellBalancedScheme`,
    `ghr_wbSemiDiscrete_isDiscreteStationarySolution`,
    `ghr_wbSemiDiscrete_isFullyWellBalancedScheme`,
    `wbSemiDiscrete_discontinuous_arterial_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

open Real Matrix

/-! ### 1. Well-Balanced Definitions and Solver Requirements `(R1)`–`(R2)` -/

section Definitions

/-- Quadrature approximation `\overline{U}^*_i = \sum_{m=1}^M \beta_m U^*(x_i^m)` to the cell
average of `U^*` on cell `i` (`\label{cell_av}`, `(3.6)`). -/
noncomputable def quadCellAverage {s : ℕ} (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ)
    (UStar : ℝ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  ∑ q : Fin s, β q • UStar (xQuad i q)
theorem quadCellAverage_def {s : ℕ} (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ)
    (UStar : ℝ → Fin 2 → ℝ) (i : ℤ) :
    quadCellAverage β xQuad UStar i = ∑ q : Fin s, β q • UStar (xQuad i q) := rfl

/-- Definition 1 (`\label{eq:discrete_stationary}`, `(3.5)`): a sequence of cell values `{U^*_i}` is
a discrete stationary solution if it is an equilibrium `L(U^*)_i = 0` of the semi-discrete ODE
system for all `i : ℤ`. -/
def IsDiscreteStationarySolution (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (UStar : ℤ → Fin 2 → ℝ) : Prop :=
  ∀ i : ℤ, L UStar i = 0
theorem isDiscreteStationarySolution_def (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (UStar : ℤ → Fin 2 → ℝ) :
    IsDiscreteStationarySolution L UStar = (∀ i : ℤ, L UStar i = 0) := rfl
@[simp, grind =] theorem isDiscreteStationarySolution_iff
    (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ) (UStar : ℤ → Fin 2 → ℝ) :
    IsDiscreteStationarySolution L UStar ↔ ∀ i : ℤ, L UStar i = 0 := Iff.rfl

/-- Definition 2 (`\label{cell_av}`, `(3.6)`): a numerical method `L` is exactly well-balanced
(EWB) for a stationary solution `U^*` if the sequence `{quadCellAverage β xQuad U^* i}` of its
quadrature cell averages is a discrete stationary solution. -/
def IsExactlyWellBalanced {s : ℕ} (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ) (UStar : ℝ → Fin 2 → ℝ) : Prop :=
  IsDiscreteStationarySolution L (quadCellAverage β xQuad UStar)
theorem isExactlyWellBalanced_def {s : ℕ} (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ) (UStar : ℝ → Fin 2 → ℝ) :
    IsExactlyWellBalanced L β xQuad UStar =
      IsDiscreteStationarySolution L (quadCellAverage β xQuad UStar) := rfl
@[simp, grind =] theorem isExactlyWellBalanced_iff {s : ℕ}
    (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ) (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ)
    (UStar : ℝ → Fin 2 → ℝ) :
    IsExactlyWellBalanced L β xQuad UStar ↔
      IsDiscreteStationarySolution L (quadCellAverage β xQuad UStar) := Iff.rfl

/-- Definition 3: a numerical method `L` is fully exactly well-balanced (FEWB) if it is EWB for
every stationary solution `U^*` satisfying `IsStat U^*`. -/
def IsFullyExactlyWellBalanced {s : ℕ} (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ) (IsStat : (ℝ → Fin 2 → ℝ) → Prop) : Prop :=
  ∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar → IsExactlyWellBalanced L β xQuad UStar
theorem isFullyExactlyWellBalanced_def {s : ℕ} (L : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℤ → Fin s → ℝ) (IsStat : (ℝ → Fin 2 → ℝ) → Prop) :
    IsFullyExactlyWellBalanced L β xQuad IsStat =
      (∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar → IsExactlyWellBalanced L β xQuad UStar) := rfl

/-- Definition 4: a family of numerical methods `L dx` is well-balanced (WB) of order `q` for a
stationary solution `U^*` if for every mesh spacing `dx > 0` there exists a discrete stationary
solution `{\widetilde{U}^*_i}` approximating `quadCellAverage β (xQuad dx) U^* i` to order
`O(dx^q)`. -/
def IsWellBalancedScheme {s : ℕ} (L : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ) (UStar : ℝ → Fin 2 → ℝ) (q : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ dx : ℝ, 0 < dx →
    ∃ UtildeStar : ℤ → Fin 2 → ℝ,
      IsDiscreteStationarySolution (L dx) UtildeStar ∧
        ∀ i : ℤ, ‖quadCellAverage β (xQuad dx) UStar i - UtildeStar i‖ ≤ C * dx ^ q
theorem isWellBalancedScheme_def {s : ℕ} (L : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ) (UStar : ℝ → Fin 2 → ℝ) (q : ℕ) :
    IsWellBalancedScheme L β xQuad UStar q =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ dx : ℝ, 0 < dx →
        ∃ UtildeStar : ℤ → Fin 2 → ℝ,
          IsDiscreteStationarySolution (L dx) UtildeStar ∧
            ∀ i : ℤ, ‖quadCellAverage β (xQuad dx) UStar i - UtildeStar i‖ ≤ C * dx ^ q) := rfl

/-- Definition 5: a family of numerical methods `L dx` is fully well-balanced (FWB) of order `q` if
it is WB of order `q` for every stationary solution `U^*` satisfying `IsStat U^*`. -/
def IsFullyWellBalancedScheme {s : ℕ} (L : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ) (IsStat : (ℝ → Fin 2 → ℝ) → Prop)
    (q : ℕ) : Prop :=
  ∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar → IsWellBalancedScheme L β xQuad UStar q
theorem isFullyWellBalancedScheme_def {s : ℕ} (L : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ) (IsStat : (ℝ → Fin 2 → ℝ) → Prop)
    (q : ℕ) :
    IsFullyWellBalancedScheme L β xQuad IsStat q =
      (∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar → IsWellBalancedScheme L β xQuad UStar q) := rfl

/-- Requirement `(R1)` for a numerical solver of Problem `(P)`: re-solving Problem `(P)` from any
computed stationary cell average `\widetilde{U}^*_{j_0}` reproduces the exact same interface and
quadrature approximations across all cells. -/
def SatisfiesSolverR1 {s : ℕ} (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℤ → Fin 2 → ℝ) (UStarQuad : ℤ → Fin s → Fin 2 → ℝ) : Prop :=
  let UtildeStar : ℤ → Fin 2 → ℝ := fun j ↦ ∑ q : Fin s, β q • UStarQuad j q
  ∀ j₀ i : ℤ,
    solvePlus j₀ (UtildeStar j₀) i = UStarPlus i ∧
      solveMinus j₀ (UtildeStar j₀) i = UStarMinus i ∧
      ∀ q : Fin s, solveQuad j₀ (UtildeStar j₀) i q = UStarQuad i q

/-- Requirement `(R2)` for a numerical solver of Problem `(P)`: at every interface `x_{i+1/2}`, if
`\sigma` is continuous (`\sigma^-_{i+1/2} = \sigma^+_{i+1/2}`) then
`W^{*,-}_{i+1/2} = W^{*,+}_{i+1/2}`, and otherwise `(W^{*,-}_{i+1/2}, W^{*,+}_{i+1/2})` satisfies
the admissible contact jump condition `\eqref{dcadm}` (`(2.15)`). -/
def SatisfiesSolverR2 (m n ρ : ℝ) (σMinus σPlus : ℤ → Fin 3 → ℝ)
    (UStarMinus UStarPlus : ℤ → Fin 2 → ℝ) : Prop :=
  ∀ i : ℤ,
    let WMinus := extendState (UStarMinus i) (σMinus i)
    let WPlus := extendState (UStarPlus (i + 1)) (σPlus (i + 1))
    (σMinus i = σPlus (i + 1) → WMinus = WPlus) ∧
      (σMinus i ≠ σPlus (i + 1) → IsAdmissibleContactJump m n ρ WMinus WPlus)

/-- Definition 7 (`\label{WBrecop}`): a reconstruction operator `(PLeft, PQuad, PRight)` is
well-balanced with respect to solver approximations `(UStarPlus, UStarQuad, UStarMinus)` if, when
applied to the numerical stationary cell averages `\widetilde{U}^*_i = \sum_m \beta_m U^{*,m}_i`,
it recovers `U^{*,+}_{i-1/2}`, `U^{*,m}_i`, and `U^{*,-}_{i+1/2}` at every cell `i : ℤ`. -/
def IsWellBalancedReconstruction {s : ℕ} (β : Fin s → ℝ)
    (PLeft PRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℤ → Fin 2 → ℝ) (UStarQuad : ℤ → Fin s → Fin 2 → ℝ) : Prop :=
  let UtildeStar : ℤ → Fin 2 → ℝ := fun i ↦ ∑ q : Fin s, β q • UStarQuad i q
  ∀ i : ℤ,
    PLeft UtildeStar i = UStarPlus i ∧
      PRight UtildeStar i = UStarMinus i ∧
      ∀ q : Fin s, PQuad UtildeStar i q = UStarQuad i q

end Definitions

/-! ### 2. Composite Well-Balanced Reconstruction Procedure -/

section ReconstructionProcedure

/-- Step 3 (left interface `x_{i-1/2}`) of the composite well-balanced reconstruction procedure:
`P_i(x_{i-1/2}) = U^{*,+}_{i,i-1/2} + Q_i(x_{i-1/2})`. -/
noncomputable def wbReconLeft {s : ℕ} (β : Fin s → ℝ)
    (solvePlus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QLeft : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  solvePlus i (U i) i + QLeft (fun j ↦ U j - ∑ q : Fin s, β q • solveQuad i (U i) j q) i
theorem wbReconLeft_def {s : ℕ} (β : Fin s → ℝ)
    (solvePlus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QLeft : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) :
    wbReconLeft β solvePlus solveQuad QLeft U i =
      solvePlus i (U i) i +
        QLeft (fun j ↦ U j - ∑ q : Fin s, β q • solveQuad i (U i) j q) i := rfl

/-- Step 3 (right interface `x_{i+1/2}`) of the composite well-balanced reconstruction procedure:
`P_i(x_{i+1/2}) = U^{*,-}_{i,i+1/2} + Q_i(x_{i+1/2})`. -/
noncomputable def wbReconRight {s : ℕ} (β : Fin s → ℝ)
    (solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  solveMinus i (U i) i + QRight (fun j ↦ U j - ∑ q : Fin s, β q • solveQuad i (U i) j q) i
theorem wbReconRight_def {s : ℕ} (β : Fin s → ℝ)
    (solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) :
    wbReconRight β solveMinus solveQuad QRight U i =
      solveMinus i (U i) i +
        QRight (fun j ↦ U j - ∑ q : Fin s, β q • solveQuad i (U i) j q) i := rfl

/-- Step 3 (quadrature nodes `x_i^m`) of the composite well-balanced reconstruction procedure:
`P_i(x_i^m) = U^{*,m}_{i,i} + Q_i(x_i^m)`. -/
noncomputable def wbReconQuad {s : ℕ} (β : Fin s → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) (q : Fin s) : Fin 2 → ℝ :=
  solveQuad i (U i) i q + QQuad (fun j ↦ U j - ∑ r : Fin s, β r • solveQuad i (U i) j r) i q
theorem wbReconQuad_def {s : ℕ} (β : Fin s → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) (q : Fin s) :
    wbReconQuad β solveQuad QQuad U i q =
      solveQuad i (U i) i q +
        QQuad (fun j ↦ U j - ∑ r : Fin s, β r • solveQuad i (U i) j r) i q := rfl

/-- Literal reading of the printed Step 3 quadrature-point formula (`mainfinal.tex`, line 689),
which replaces the node value `solveQuad i (U i) i q` by the cell average
`\widetilde{U}^*_{i,i} = ∑ r, β r • solveQuad i (U i) i r`. -/
noncomputable def literalWbReconQuad {s : ℕ} (β : Fin s → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) (q : Fin s) : Fin 2 → ℝ :=
  (∑ r : Fin s, β r • solveQuad i (U i) i r) +
    QQuad (fun j ↦ U j - ∑ r : Fin s, β r • solveQuad i (U i) j r) i q
theorem literalWbReconQuad_def {s : ℕ} (β : Fin s → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) (q : Fin s) :
    literalWbReconQuad β solveQuad QQuad U i q =
      (∑ r : Fin s, β r • solveQuad i (U i) i r) +
        QQuad (fun j ↦ U j - ∑ r : Fin s, β r • solveQuad i (U i) j r) i q := rfl

/-- Well-balancedness of the composite reconstruction operator (Subsection 3.1, line 692): if the
local stationary solver satisfies requirement `(R1)` and the standard reconstruction `(QLeft, QQuad,
QRight)` vanishes on the zero fluctuation sequence `V = 0`, then `(wbReconLeft, wbReconQuad,
wbReconRight)` satisfies Definition 7 (`IsWellBalancedReconstruction`). -/
theorem wbRecon_isWellBalanced {s : ℕ} (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QLeft QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℤ → Fin 2 → ℝ) (UStarQuad : ℤ → Fin s → Fin 2 → ℝ)
    (hR1 : SatisfiesSolverR1 β solvePlus solveMinus solveQuad UStarPlus UStarMinus UStarQuad)
    (hQ0 : ∀ i : ℤ, QLeft 0 i = 0 ∧ QRight 0 i = 0 ∧ ∀ q : Fin s, QQuad 0 i q = 0) :
    IsWellBalancedReconstruction β
      (wbReconLeft β solvePlus solveQuad QLeft)
      (wbReconRight β solveMinus solveQuad QRight)
      (wbReconQuad β solveQuad QQuad)
      UStarPlus UStarMinus UStarQuad := by
  intro i
  let UtildeStar : ℤ → Fin 2 → ℝ := fun j ↦ ∑ q : Fin s, β q • UStarQuad j q
  have hfluct :
      (fun j ↦ UtildeStar j - ∑ r : Fin s, β r • solveQuad i (UtildeStar i) j r) = 0 := by
    ext j k
    have hq : ∀ r : Fin s, solveQuad i (UtildeStar i) j r = UStarQuad j r := (hR1 i j).2.2
    simp only [UtildeStar, hq, Pi.sub_apply, Pi.zero_apply, sub_self]
  obtain ⟨hPL, hPM, _⟩ := hR1 i i
  refine ⟨?_, ?_, fun q ↦ ?_⟩
  · rw [wbReconLeft_def, hfluct, hPL, (hQ0 i).1, add_zero]
  · rw [wbReconRight_def, hfluct, hPM, (hQ0 i).2.1, add_zero]
  · rw [wbReconQuad_def, hfluct, (hR1 i i).2.2 q, (hQ0 i).2.2 q, add_zero]

/-- **Counterexample for the printed tilde typo in Step 3 (`mainfinal.tex`, line 689)**: on a
2-point Gauss–Legendre rule (`β = ![1 / 2, 1 / 2]`, distinct nodes `c_0 = 1 / 2 - sqrt 3 / 6`,
`c_1 = 1 / 2 + sqrt 3 / 6`) with a non-constant physical arterial steady state (`m = 1 / 2`,
`n = 0`, `ρ = 1050`, `A(x) = (1 + x / 2)^2`, `q(x) = 0`, `σ(x) = ![100, 1, -100 * (x / 2)]`,
satisfying `totalEnergy = 0` and the stationary PDE identically), using `literalWbReconQuad`
fails `IsWellBalancedReconstruction` even though the exact solver satisfies `(R1)`–`(R2)` and
`wbReconQuad` succeeds (`wbRecon_isWellBalanced`). -/
theorem literalWbReconQuad_not_isWellBalanced :
    let m : ℝ := 1 / 2
    let n : ℝ := 0
    let ρ : ℝ := 1050
    let β : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xQuad : ℤ → Fin 2 → ℝ := fun i r ↦
      (i : ℝ) + if r = 0 then 1 / 2 - Real.sqrt 3 / 6 else 1 / 2 + Real.sqrt 3 / 6
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![100, 1, -100 * (x / 2)]
    let UStar : ℝ → Fin 2 → ℝ := fun x ↦ ![(1 + x / 2) ^ 2, 0]
    let σMinus : ℤ → Fin 3 → ℝ := fun i ↦ σ ((i + 1 : ℤ) : ℝ)
    let σPlus : ℤ → Fin 3 → ℝ := fun i ↦ σ (i : ℝ)
    let UStarPlus : ℤ → Fin 2 → ℝ := fun i ↦ UStar (i : ℝ)
    let UStarMinus : ℤ → Fin 2 → ℝ := fun i ↦ UStar ((i + 1 : ℤ) : ℝ)
    let UStarQuad : ℤ → Fin 2 → Fin 2 → ℝ := fun i r ↦ UStar (xQuad i r)
    let solvePlus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun _ _ j ↦ UStarPlus j
    let solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun _ _ j ↦ UStarMinus j
    let solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → Fin 2 → ℝ := fun _ _ j r ↦ UStarQuad j r
    let QLeft : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun V i ↦ V i
    let QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun V i ↦ V i
    let QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → Fin 2 → ℝ := fun V i _ ↦ V i
    SatisfiesSolverR1 β solvePlus solveMinus solveQuad UStarPlus UStarMinus UStarQuad ∧
      SatisfiesSolverR2 m n ρ σMinus σPlus UStarMinus UStarPlus ∧
      (∀ i : ℤ, QLeft 0 i = 0 ∧ QRight 0 i = 0 ∧ ∀ q : Fin 2, QQuad 0 i q = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        IsPhysicalState (extendState (UStar x) (σ x)) ∧
        totalEnergy m n ρ (extendState (UStar x) (σ x)) = 0) ∧
      ¬ IsWellBalancedReconstruction β
          (wbReconLeft β solvePlus solveQuad QLeft)
          (wbReconRight β solveMinus solveQuad QRight)
          (literalWbReconQuad β solveQuad QQuad)
          UStarPlus UStarMinus UStarQuad := by
  intro m n ρ β xQuad σ UStar σMinus σPlus UStarPlus UStarMinus UStarQuad
    solvePlus solveMinus solveQuad QLeft QRight QQuad
  have hR1 : SatisfiesSolverR1 β solvePlus solveMinus solveQuad UStarPlus UStarMinus UStarQuad :=
    fun _ _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩
  have hR2 : SatisfiesSolverR2 m n ρ σMinus σPlus UStarMinus UStarPlus := by
    intro i
    refine ⟨fun _ ↦ ?_, fun hne ↦ ?_⟩
    · simp only [σMinus, σPlus, UStarMinus, UStarPlus]
    · exfalso; apply hne
      simp only [σMinus, σPlus, Int.cast_add, Int.cast_one]
  have hQ0 : ∀ i : ℤ, QLeft 0 i = 0 ∧ QRight 0 i = 0 ∧ ∀ q : Fin 2, QQuad 0 i q = 0 :=
    fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩
  have hphys_E : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      IsPhysicalState (extendState (UStar x) (σ x)) ∧
      totalEnergy m n ρ (extendState (UStar x) (σ x)) = 0 := by
    intro x hx
    have hpos : 0 < 1 + x / 2 := by linarith [hx.1]
    have hphys : IsPhysicalState (extendState (UStar x) (σ x)) := by
      rw [isPhysicalState_extendState]
      simp only [UStar, σ, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨sq_pos_of_pos hpos, by norm_num, by norm_num⟩
    have hrpow : (((1 + x / 2) ^ 2 / 1) ^ (1 / 2 : ℝ)) = 1 + x / 2 := by
      rw [div_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hpos.le]
    refine ⟨hphys, ?_⟩
    simp only [totalEnergy_def, tubeLaw_def, UStar, σ, extendState_zero, extendState_one,
      extendState_two, extendState_three, extendState_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, m, n, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, Real.rpow_zero]
    rw [hrpow]
    ring
  refine ⟨hR1, hR2, hQ0, hphys_E, fun hwb ↦ ?_⟩
  let UtildeStar : ℤ → Fin 2 → ℝ := fun i ↦ ∑ q : Fin 2, β q • UStarQuad i q
  have hfluct :
      (fun j ↦ UtildeStar j - ∑ r : Fin 2, β r • solveQuad 0 (UtildeStar 0) j r) = 0 := by
    ext j k
    simp only [UtildeStar, solveQuad, Pi.sub_apply, Pi.zero_apply, sub_self]
  have hlit := (hwb 0).2.2 0
  have heq : (∑ r : Fin 2, β r • UStarQuad 0 r) 0 = (UStarQuad 0 0) 0 := by
    have hlit0 : literalWbReconQuad β solveQuad QQuad UtildeStar 0 0 = UStarQuad 0 0 := hlit
    rw [literalWbReconQuad_def, hfluct] at hlit0
    simpa [solveQuad, QQuad] using congrFun hlit0 0
  have h0_val : UStarQuad 0 0 0 = (1 + (1 / 2 - Real.sqrt 3 / 6) / 2) ^ 2 := by
    simp [UStarQuad, UStar, xQuad]
  have h1_val : UStarQuad 0 1 0 = (1 + (1 / 2 + Real.sqrt 3 / 6) / 2) ^ 2 := by
    simp [UStarQuad, UStar, xQuad]
  have hsum_eq : (∑ r : Fin 2, β r • UStarQuad 0 r) 0 =
      (1 / 2 : ℝ) * UStarQuad 0 0 0 + (1 / 2 : ℝ) * UStarQuad 0 1 0 := by
    rw [Fin.sum_univ_two]
    simp [β, smul_eq_mul]
  rw [hsum_eq] at heq
  have h01 : UStarQuad 0 0 0 = UStarQuad 0 1 0 := by linarith
  have hpos_sqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgap : UStarQuad 0 0 0 < UStarQuad 0 1 0 := by
    rw [h0_val, h1_val]
    have hlt : 1 + (1 / 2 - Real.sqrt 3 / 6) / 2 < 1 + (1 / 2 + Real.sqrt 3 / 6) / 2 := by
      linarith
    have hnn : 0 ≤ 1 + (1 / 2 - Real.sqrt 3 / 6) / 2 := by
      have hsq : Real.sqrt 3 < 2 := by
        calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      linarith
    nlinarith
  linarith

end ReconstructionProcedure

/-! ### 3. Semi-Discrete Well-Balanced Scheme `\eqref{eq:sdmethod2}` (`(3.16)`) and Theorem 1 -/

section SemiDiscreteWellBalanced

/-- Right-hand side of the semi-discrete well-balanced finite-volume method `\eqref{eq:sdmethod2}`
(`(3.16)`, `mainfinal.tex`, lines 718–726) at cell `i : ℤ` with mesh spacing `dx`. -/
noncomputable def wbSemiDiscreteRHS {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (WMinus WPlus WStarMinus WStarPlus : ℤ → Fin 5 → ℝ)
    (WQuad WStarQuad : ℤ → Fin s → Fin 5 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  -(1 / dx) •
    (DMinus (WMinus i) (WPlus (i + 1)) + DPlus (WMinus (i - 1)) (WPlus i) +
      bloodFlowFlux m n ρ (WMinus i) - bloodFlowFlux m n ρ (WPlus i) -
      bloodFlowFlux m n ρ (WStarMinus i) + bloodFlowFlux m n ρ (WStarPlus i)) -
    ∑ q : Fin s, β q •
      ((nonconsMatrix m n ρ (WQuad i q) - nonconsMatrix m n ρ (WStarQuad i q)) *ᵥ σ'Quad i q) +
    ∑ q : Fin s, β q •
      (bloodFlowSource ρ γ μ (gQuad i q) (WQuad i q) -
        bloodFlowSource ρ γ μ (gQuad i q) (WStarQuad i q))
theorem wbSemiDiscreteRHS_def {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (WMinus WPlus WStarMinus WStarPlus : ℤ → Fin 5 → ℝ)
    (WQuad WStarQuad : ℤ → Fin s → Fin 5 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (i : ℤ) :
    wbSemiDiscreteRHS m n ρ γ μ dx DMinus DPlus WMinus WPlus WStarMinus WStarPlus
        WQuad WStarQuad σ'Quad gQuad β i =
      -(1 / dx) •
        (DMinus (WMinus i) (WPlus (i + 1)) + DPlus (WMinus (i - 1)) (WPlus i) +
          bloodFlowFlux m n ρ (WMinus i) - bloodFlowFlux m n ρ (WPlus i) -
          bloodFlowFlux m n ρ (WStarMinus i) + bloodFlowFlux m n ρ (WStarPlus i)) -
        ∑ q : Fin s, β q •
          ((nonconsMatrix m n ρ (WQuad i q) - nonconsMatrix m n ρ (WStarQuad i q)) *ᵥ
            σ'Quad i q) +
        ∑ q : Fin s, β q •
          (bloodFlowSource ρ γ μ (gQuad i q) (WQuad i q) -
            bloodFlowSource ρ γ μ (gQuad i q) (WStarQuad i q)) := rfl

/-- Full solver-wired semi-discrete finite-volume operator `\eqref{eq:sdmethod2}` (`(3.16)`,
`mainfinal.tex`, lines 718–726) mapping a cell-average state sequence `U : ℤ → Fin 2 → ℝ` to
`dU_i/dt` without taking any target steady state `U^*` as an input. At each cell `i`, the
reference steady-state values `W^{*,-}_{i,i+1/2}`, `W^{*,+}_{i,i-1/2}`, and `W^{*,m}_{i,i}` are
evaluated from `U i` via `(solveMinus, solvePlus, solveQuad)`, and the reconstructed values
`W^-_{i+1/2}`, `W^+_{i-1/2}`, and `P_i(x_i^m)` are evaluated from `U` via
`(PRight, PLeft, PQuad)`. -/
noncomputable def wbSemiDiscreteOp {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (σMinus σPlus : ℤ → Fin 3 → ℝ) (σQuad : ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (PLeft PRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  wbSemiDiscreteRHS m n ρ γ μ dx DMinus DPlus
    (fun j ↦ extendState (PRight U j) (σMinus j))
    (fun j ↦ extendState (PLeft U j) (σPlus j))
    (fun j ↦ extendState (solveMinus j (U j) j) (σMinus j))
    (fun j ↦ extendState (solvePlus j (U j) j) (σPlus j))
    (fun j q ↦ extendState (PQuad U j q) (σQuad j q))
    (fun j q ↦ extendState (solveQuad j (U j) j q) (σQuad j q))
    σ'Quad gQuad β i
theorem wbSemiDiscreteOp_def {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (σMinus σPlus : ℤ → Fin 3 → ℝ) (σQuad : ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (PLeft PRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) (i : ℤ) :
    wbSemiDiscreteOp m n ρ γ μ dx DMinus DPlus σMinus σPlus σQuad σ'Quad gQuad β
        solvePlus solveMinus solveQuad PLeft PRight PQuad U i =
      wbSemiDiscreteRHS m n ρ γ μ dx DMinus DPlus
        (fun j ↦ extendState (PRight U j) (σMinus j))
        (fun j ↦ extendState (PLeft U j) (σPlus j))
        (fun j ↦ extendState (solveMinus j (U j) j) (σMinus j))
        (fun j ↦ extendState (solvePlus j (U j) j) (σPlus j))
        (fun j q ↦ extendState (PQuad U j q) (σQuad j q))
        (fun j q ↦ extendState (solveQuad j (U j) j q) (σQuad j q))
        σ'Quad gQuad β i := rfl

/-- Reduction `\eqref{eq:semi_discrete_WB1}` (`(3.29)`, Subsection 3.3, line 1004): when
`WMinus = WStarMinus`, `WPlus = WStarPlus`, and `WQuad = WStarQuad` (piecewise-constant
fluctuation reconstruction), `wbSemiDiscreteRHS` simplifies to
`-(1 / dx) • (DMinus_{i+1/2} + DPlus_{i-1/2})`. -/
theorem wbSemiDiscreteRHS_eq_firstOrder {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (WStarMinus WStarPlus : ℤ → Fin 5 → ℝ)
    (WStarQuad : ℤ → Fin s → Fin 5 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (i : ℤ) :
    wbSemiDiscreteRHS m n ρ γ μ dx DMinus DPlus WStarMinus WStarPlus WStarMinus WStarPlus
        WStarQuad WStarQuad σ'Quad gQuad β i =
      -(1 / dx) •
        (DMinus (WStarMinus i) (WStarPlus (i + 1)) +
          DPlus (WStarMinus (i - 1)) (WStarPlus i)) := by
  rw [wbSemiDiscreteRHS_def]
  simp only [sub_self, zero_mulVec, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  congr 1
  abel

/-- Reduction `\eqref{eq:semi_discrete_WB2}` (`(3.31)`, Subsection 3.4, line 1097): when the
midpoint quadrature reconstruction satisfies `WQuad i 0 = WStarQuad i 0` (`s = 1`),
`wbSemiDiscreteRHS` simplifies to the boundary-flux and fluctuation form without volume source
quadrature terms. -/
theorem wbSemiDiscreteRHS_eq_secondOrder (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (WMinus WPlus WStarMinus WStarPlus : ℤ → Fin 5 → ℝ)
    (WStarQuad : ℤ → Fin 1 → Fin 5 → ℝ)
    (σ'Quad : ℤ → Fin 1 → Fin 3 → ℝ) (gQuad : ℤ → Fin 1 → ℝ)
    (β : Fin 1 → ℝ) (i : ℤ) :
    wbSemiDiscreteRHS m n ρ γ μ dx DMinus DPlus WMinus WPlus WStarMinus WStarPlus
        WStarQuad WStarQuad σ'Quad gQuad β i =
      -(1 / dx) •
        (DMinus (WMinus i) (WPlus (i + 1)) + DPlus (WMinus (i - 1)) (WPlus i) +
          bloodFlowFlux m n ρ (WMinus i) - bloodFlowFlux m n ρ (WPlus i) -
          bloodFlowFlux m n ρ (WStarMinus i) + bloodFlowFlux m n ρ (WStarPlus i)) := by
  rw [wbSemiDiscreteRHS_def]
  simp only [sub_self, zero_mulVec, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]

/-- **Theorem 1, Part I (`mainfinal.tex`, lines 728–756)**: Suppose the path-conservative
fluctuations `(DMinus, DPlus)` are diagonally consistent (`\eqref{eq:cons}`, `(3.2)`) and
well-balanced (`IsWellBalancedFluctuation`, `\label{wbpc}`), the numerical solver of Problem `(P)`
satisfies `(R1)` (`SatisfiesSolverR1`) and `(R2)` (`SatisfiesSolverR2`) with physically admissible
interface states, and the reconstruction operator `(PLeft, PQuad, PRight)` is well-balanced
(`IsWellBalancedReconstruction`, `\label{WBrecop}`). Then the numerical stationary cell-average
sequence `\widetilde{U}^*_i = \sum_m \beta_m U^{*,m}_i` is an exact discrete stationary solution of
the solver-wired semi-discrete method `wbSemiDiscreteOp` (`\eqref{eq:sdmethod2}`, `(3.16)`). -/
theorem wbSemiDiscrete_isDiscreteStationarySolution {s : ℕ} (m n ρ γ μ dx : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (σMinus σPlus : ℤ → Fin 3 → ℝ) (σQuad : ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (PLeft PRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℤ → Fin 2 → ℝ) (UStarQuad : ℤ → Fin s → Fin 2 → ℝ)
    (hDcons : IsConsistentFluctuation DMinus DPlus)
    (hDwb : IsWellBalancedFluctuation m n ρ DMinus DPlus)
    (hR1 : SatisfiesSolverR1 β solvePlus solveMinus solveQuad UStarPlus UStarMinus UStarQuad)
    (hR2 : SatisfiesSolverR2 m n ρ σMinus σPlus UStarMinus UStarPlus)
    (hPwb : IsWellBalancedReconstruction β PLeft PRight PQuad UStarPlus UStarMinus UStarQuad)
    (hphysMinus : ∀ i : ℤ, IsPhysicalState (extendState (UStarMinus i) (σMinus i)))
    (hphysPlus : ∀ i : ℤ, IsPhysicalState (extendState (UStarPlus i) (σPlus i))) :
    let UtildeStar : ℤ → Fin 2 → ℝ := fun i ↦ ∑ q : Fin s, β q • UStarQuad i q
    IsDiscreteStationarySolution
      (wbSemiDiscreteOp m n ρ γ μ dx DMinus DPlus σMinus σPlus σQuad σ'Quad gQuad β
        solvePlus solveMinus solveQuad PLeft PRight PQuad)
      UtildeStar := by
  intro UtildeStar i
  have hrec_im1 := hPwb (i - 1)
  have hrec_i := hPwb i
  have hrec_ip1 := hPwb (i + 1)
  have hsol_i := hR1 i i
  have hD_zero : ∀ j : ℤ,
      DMinus (extendState (UStarMinus j) (σMinus j))
        (extendState (UStarPlus (j + 1)) (σPlus (j + 1))) = 0 ∧
      DPlus (extendState (UStarMinus j) (σMinus j))
        (extendState (UStarPlus (j + 1)) (σPlus (j + 1))) = 0 := by
    intro j
    obtain ⟨hcont, hjump⟩ := hR2 j
    by_cases hσ : σMinus j = σPlus (j + 1)
    · rw [← hcont hσ]
      exact hDcons _ (hphysMinus j)
    · exact hDwb _ _ (hphysMinus j) (hphysPlus (j + 1)) (hjump hσ)
  rw [wbSemiDiscreteOp_def, wbSemiDiscreteRHS_def]
  have hWM_im1 : extendState (PRight UtildeStar (i - 1)) (σMinus (i - 1)) =
      extendState (UStarMinus (i - 1)) (σMinus (i - 1)) := by
    dsimp only [UtildeStar]; rw [hrec_im1.2.1]
  have hWP_i : extendState (PLeft UtildeStar i) (σPlus i) =
      extendState (UStarPlus i) (σPlus i) := by
    dsimp only [UtildeStar]; rw [hrec_i.1]
  have hWM_i : extendState (PRight UtildeStar i) (σMinus i) =
      extendState (UStarMinus i) (σMinus i) := by
    dsimp only [UtildeStar]; rw [hrec_i.2.1]
  have hWP_ip1 : extendState (PLeft UtildeStar (i + 1)) (σPlus (i + 1)) =
      extendState (UStarPlus (i + 1)) (σPlus (i + 1)) := by
    dsimp only [UtildeStar]; rw [hrec_ip1.1]
  have hWSM_i : extendState (solveMinus i (UtildeStar i) i) (σMinus i) =
      extendState (UStarMinus i) (σMinus i) := by
    dsimp only [UtildeStar]; rw [hsol_i.2.1]
  have hWSP_i : extendState (solvePlus i (UtildeStar i) i) (σPlus i) =
      extendState (UStarPlus i) (σPlus i) := by
    dsimp only [UtildeStar]; rw [hsol_i.1]
  have hWQ_i : ∀ q : Fin s, extendState (PQuad UtildeStar i q) (σQuad i q) =
      extendState (solveQuad i (UtildeStar i) i q) (σQuad i q) := fun q ↦ by
    dsimp only [UtildeStar]; rw [hrec_i.2.2 q, hsol_i.2.2 q]
  have hDP_im1 := (hD_zero (i - 1)).2
  rw [sub_add_cancel] at hDP_im1
  rw [hWM_im1, hWP_i, hWM_i, hWP_ip1, hWSM_i, hWSP_i, (hD_zero i).1, hDP_im1]
  simp only [hWQ_i, sub_self, zero_mulVec, smul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    zero_add, smul_eq_zero]
  right
  abel

/-- **Theorem 1, Part II (`mainfinal.tex`, lines 728–756)**: For a fixed stationary solution `U^*`,
if the path-conservative fluctuations `(DMinus, DPlus)` are consistent and well-balanced, and the
solver satisfies `(R1)`–`(R2)` with physical interface states, well-balanced reconstruction
`(PLeft, PQuad, PRight)`, and `O(dx^q)` cell-average approximation error, then the solver-wired
semi-discrete method `wbSemiDiscreteOp` (`\eqref{eq:sdmethod2}`, `(3.16)`) is well-balanced of
order `q` (`IsWellBalancedScheme`, Definition 4). -/
theorem wbSemiDiscrete_isWellBalancedScheme {s q : ℕ} (m n ρ γ μ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (σMinus σPlus : ℝ → ℤ → Fin 3 → ℝ) (σQuad : ℝ → ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℝ → ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℝ → ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ)
    (solvePlus solveMinus : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (PLeft PRight : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStar : ℝ → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℝ → ℤ → Fin 2 → ℝ) (UStarQuad : ℝ → ℤ → Fin s → Fin 2 → ℝ)
    (hDcons : IsConsistentFluctuation DMinus DPlus)
    (hDwb : IsWellBalancedFluctuation m n ρ DMinus DPlus)
    (hR1 : ∀ dx : ℝ, 0 < dx → SatisfiesSolverR1 β (solvePlus dx) (solveMinus dx) (solveQuad dx)
      (UStarPlus dx) (UStarMinus dx) (UStarQuad dx))
    (hR2 : ∀ dx : ℝ, 0 < dx → SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx)
      (UStarMinus dx) (UStarPlus dx))
    (hPwb : ∀ dx : ℝ, 0 < dx → IsWellBalancedReconstruction β (PLeft dx) (PRight dx) (PQuad dx)
      (UStarPlus dx) (UStarMinus dx) (UStarQuad dx))
    (hphysMinus : ∀ dx : ℝ, 0 < dx → ∀ i : ℤ,
      IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i)))
    (hphysPlus : ∀ dx : ℝ, 0 < dx → ∀ i : ℤ,
      IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i)))
    {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ dx : ℝ, 0 < dx → ∀ i : ℤ,
      ‖quadCellAverage β (xQuad dx) UStar i - ∑ r : Fin s, β r • UStarQuad dx i r‖ ≤ C * dx ^ q) :
    IsWellBalancedScheme
      (fun dx ↦ wbSemiDiscreteOp m n ρ γ μ dx DMinus DPlus
        (σMinus dx) (σPlus dx) (σQuad dx) (σ'Quad dx) (gQuad dx) β
        (solvePlus dx) (solveMinus dx) (solveQuad dx) (PLeft dx) (PRight dx) (PQuad dx))
      β xQuad UStar q := by
  refine ⟨C, hC, fun dx hdx ↦ ?_⟩
  refine ⟨fun i ↦ ∑ r : Fin s, β r • UStarQuad dx i r, ?_, herr dx hdx⟩
  exact wbSemiDiscrete_isDiscreteStationarySolution m n ρ γ μ dx DMinus DPlus
    (σMinus dx) (σPlus dx) (σQuad dx) (σ'Quad dx) (gQuad dx) β
    (solvePlus dx) (solveMinus dx) (solveQuad dx)
    (PLeft dx) (PRight dx) (PQuad dx) (UStarPlus dx) (UStarMinus dx) (UStarQuad dx)
    hDcons hDwb (hR1 dx hdx) (hR2 dx hdx) (hPwb dx hdx) (hphysMinus dx hdx) (hphysPlus dx hdx)

/-- **Theorem 1, Full FWB Statement (`mainfinal.tex`, lines 728–756)**: Let
`L dx = wbSemiDiscreteOp m n ρ γ μ dx DMinus DPlus ...` be the single `U^*`-independent
semi-discrete method `\eqref{eq:sdmethod2}` (`(3.16)`). If `(DMinus, DPlus)` is consistent and
well-balanced and for every stationary solution `U^*` in `IsStat` the solver produces approximations
`(UStarPlus, UStarMinus, UStarQuad)` satisfying `(R1)`–`(R2)`, physical admissibility,
`IsWellBalancedReconstruction`, and `O(dx^q)` cell-average accuracy, then `L` is fully
well-balanced of order `q` (`IsFullyWellBalancedScheme`, Definition 5). -/
theorem wbSemiDiscrete_isFullyWellBalancedScheme {s q : ℕ} (m n ρ γ μ : ℝ)
    (DMinus DPlus : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 2 → ℝ)
    (σMinus σPlus : ℝ → ℤ → Fin 3 → ℝ) (σQuad : ℝ → ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℝ → ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℝ → ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ)
    (solvePlus solveMinus : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (PLeft PRight : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (PQuad : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (IsStat : (ℝ → Fin 2 → ℝ) → Prop)
    (hDcons : IsConsistentFluctuation DMinus DPlus)
    (hDwb : IsWellBalancedFluctuation m n ρ DMinus DPlus)
    (hStat : ∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar →
      ∃ (UStarPlus UStarMinus : ℝ → ℤ → Fin 2 → ℝ) (UStarQuad : ℝ → ℤ → Fin s → Fin 2 → ℝ)
        (C : ℝ), 0 ≤ C ∧
        (∀ dx : ℝ, 0 < dx →
          SatisfiesSolverR1 β (solvePlus dx) (solveMinus dx) (solveQuad dx)
            (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) ∧
          SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UStarMinus dx) (UStarPlus dx) ∧
          IsWellBalancedReconstruction β (PLeft dx) (PRight dx) (PQuad dx)
            (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i))) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i))) ∧
          ∀ i : ℤ,
            ‖quadCellAverage β (xQuad dx) UStar i - ∑ r : Fin s, β r • UStarQuad dx i r‖ ≤
              C * dx ^ q)) :
    IsFullyWellBalancedScheme
      (fun dx ↦ wbSemiDiscreteOp m n ρ γ μ dx DMinus DPlus
        (σMinus dx) (σPlus dx) (σQuad dx) (σ'Quad dx) (gQuad dx) β
        (solvePlus dx) (solveMinus dx) (solveQuad dx) (PLeft dx) (PRight dx) (PQuad dx))
      β xQuad IsStat q := by
  intro UStar hUStar
  obtain ⟨UStarPlus, UStarMinus, UStarQuad, C, hC, hdx⟩ := hStat UStar hUStar
  exact wbSemiDiscrete_isWellBalancedScheme m n ρ γ μ DMinus DPlus
    σMinus σPlus σQuad σ'Quad gQuad β xQuad
    solvePlus solveMinus solveQuad PLeft PRight PQuad UStar
    UStarPlus UStarMinus UStarQuad hDcons hDwb
    (fun dx h ↦ (hdx dx h).1) (fun dx h ↦ (hdx dx h).2.1)
    (fun dx h ↦ (hdx dx h).2.2.1) (fun dx h ↦ (hdx dx h).2.2.2.1)
    (fun dx h ↦ (hdx dx h).2.2.2.2.1) hC (fun dx h ↦ (hdx dx h).2.2.2.2.2)

/-- Instantiation of Theorem 1 (`wbSemiDiscrete_isDiscreteStationarySolution` paired with
`wbRecon_isWellBalanced`) for the GHR-HLL path-conservative fluctuations `(ghrFluctMinus m n ρ,
ghrFluctPlus m n ρ)` and the composite well-balanced reconstruction `(wbReconLeft, wbReconRight,
wbReconQuad)` inside `wbSemiDiscreteOp`: whenever the local Problem `(P)` solver satisfies
`(R1)`–`(R2)` with physical interface states and the standard fluctuation reconstruction
`(QLeft, QRight, QQuad)` vanishes at `0`, the numerical stationary cell-average sequence
`\widetilde{U}^*_i = \sum_m \beta_m U^{*,m}_i` is an exact discrete stationary solution of
`\eqref{eq:sdmethod2}` (`(3.16)`). -/
theorem ghr_wbSemiDiscrete_isDiscreteStationarySolution {s : ℕ} (m n ρ γ μ dx : ℝ)
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (σMinus σPlus : ℤ → Fin 3 → ℝ) (σQuad : ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℤ → Fin s → ℝ)
    (β : Fin s → ℝ)
    (solvePlus solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QLeft QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (UStarPlus UStarMinus : ℤ → Fin 2 → ℝ) (UStarQuad : ℤ → Fin s → Fin 2 → ℝ)
    (hR1 : SatisfiesSolverR1 β solvePlus solveMinus solveQuad UStarPlus UStarMinus UStarQuad)
    (hR2 : SatisfiesSolverR2 m n ρ σMinus σPlus UStarMinus UStarPlus)
    (hQ0 : ∀ i : ℤ, QLeft 0 i = 0 ∧ QRight 0 i = 0 ∧ ∀ q : Fin s, QQuad 0 i q = 0)
    (hphysMinus : ∀ i : ℤ, IsPhysicalState (extendState (UStarMinus i) (σMinus i)))
    (hphysPlus : ∀ i : ℤ, IsPhysicalState (extendState (UStarPlus i) (σPlus i))) :
    let UtildeStar : ℤ → Fin 2 → ℝ := fun i ↦ ∑ q : Fin s, β q • UStarQuad i q
    IsDiscreteStationarySolution
      (wbSemiDiscreteOp m n ρ γ μ dx (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ)
        σMinus σPlus σQuad σ'Quad gQuad β solvePlus solveMinus solveQuad
        (wbReconLeft β solvePlus solveQuad QLeft)
        (wbReconRight β solveMinus solveQuad QRight)
        (wbReconQuad β solveQuad QQuad))
      UtildeStar :=
  wbSemiDiscrete_isDiscreteStationarySolution m n ρ γ μ dx
    (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ)
    σMinus σPlus σQuad σ'Quad gQuad β
    solvePlus solveMinus solveQuad
    (wbReconLeft β solvePlus solveQuad QLeft)
    (wbReconRight β solveMinus solveQuad QRight)
    (wbReconQuad β solveQuad QQuad)
    UStarPlus UStarMinus UStarQuad
    (ghrFluct_isConsistent hm hn_lo hn_hi hρ)
    (ghrFluct_isWellBalanced hm hn_hi hρ)
    hR1 hR2
    (wbRecon_isWellBalanced β solvePlus solveMinus solveQuad QLeft QRight QQuad
      UStarPlus UStarMinus UStarQuad hR1 hQ0)
    hphysMinus hphysPlus

/-- **GHR-HLL Full Well-Balancedness Theorem (Theorem 1 + GHR-HLL + Composite Reconstruction)**:
for `0 < m`, `-2 < n ≤ 0`, `0 < ρ`, and any zero-preserving standard fluctuation reconstruction
`(QLeft, QRight, QQuad)`, the single `U^*`-independent GHR-HLL solver-wired semi-discrete method
`wbSemiDiscreteOp` is fully well-balanced of order `q` (`IsFullyWellBalancedScheme`, Definition 5)
over any family `IsStat` of stationary solutions for which the local solver satisfies `(R1)`–`(R2)`,
physical admissibility, and `O(dx^q)` quadrature cell-average accuracy. -/
theorem ghr_wbSemiDiscrete_isFullyWellBalancedScheme {s q : ℕ} (m n ρ γ μ : ℝ)
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (σMinus σPlus : ℝ → ℤ → Fin 3 → ℝ) (σQuad : ℝ → ℤ → Fin s → Fin 3 → ℝ)
    (σ'Quad : ℝ → ℤ → Fin s → Fin 3 → ℝ) (gQuad : ℝ → ℤ → Fin s → ℝ)
    (β : Fin s → ℝ) (xQuad : ℝ → ℤ → Fin s → ℝ)
    (solvePlus solveMinus : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (solveQuad : ℝ → ℤ → (Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (QLeft QRight : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ)
    (QQuad : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin s → Fin 2 → ℝ)
    (IsStat : (ℝ → Fin 2 → ℝ) → Prop)
    (hQ0 : ∀ dx : ℝ, 0 < dx →
      ∀ i : ℤ, QLeft dx 0 i = 0 ∧ QRight dx 0 i = 0 ∧ ∀ r : Fin s, QQuad dx 0 i r = 0)
    (hStat : ∀ UStar : ℝ → Fin 2 → ℝ, IsStat UStar →
      ∃ (UStarPlus UStarMinus : ℝ → ℤ → Fin 2 → ℝ) (UStarQuad : ℝ → ℤ → Fin s → Fin 2 → ℝ)
        (C : ℝ), 0 ≤ C ∧
        (∀ dx : ℝ, 0 < dx →
          SatisfiesSolverR1 β (solvePlus dx) (solveMinus dx) (solveQuad dx)
            (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) ∧
          SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UStarMinus dx) (UStarPlus dx) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i))) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i))) ∧
          ∀ i : ℤ,
            ‖quadCellAverage β (xQuad dx) UStar i - ∑ r : Fin s, β r • UStarQuad dx i r‖ ≤
              C * dx ^ q)) :
    IsFullyWellBalancedScheme
      (fun dx ↦ wbSemiDiscreteOp m n ρ γ μ dx (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ)
        (σMinus dx) (σPlus dx) (σQuad dx) (σ'Quad dx) (gQuad dx) β
        (solvePlus dx) (solveMinus dx) (solveQuad dx)
        (wbReconLeft β (solvePlus dx) (solveQuad dx) (QLeft dx))
        (wbReconRight β (solveMinus dx) (solveQuad dx) (QRight dx))
        (wbReconQuad β (solveQuad dx) (QQuad dx)))
      β xQuad IsStat q := by
  refine wbSemiDiscrete_isFullyWellBalancedScheme m n ρ γ μ
    (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ)
    σMinus σPlus σQuad σ'Quad gQuad β xQuad
    solvePlus solveMinus solveQuad
    (fun dx ↦ wbReconLeft β (solvePlus dx) (solveQuad dx) (QLeft dx))
    (fun dx ↦ wbReconRight β (solveMinus dx) (solveQuad dx) (QRight dx))
    (fun dx ↦ wbReconQuad β (solveQuad dx) (QQuad dx))
    IsStat
    (ghrFluct_isConsistent hm hn_lo hn_hi hρ)
    (ghrFluct_isWellBalanced hm hn_hi hρ)
    fun UStar hUStar ↦ ?_
  obtain ⟨UStarPlus, UStarMinus, UStarQuad, C, hC, hdx⟩ := hStat UStar hUStar
  refine ⟨UStarPlus, UStarMinus, UStarQuad, C, hC, fun dx h ↦ ?_⟩
  obtain ⟨hR1, hR2, hpm, hpp, herr⟩ := hdx dx h
  exact ⟨hR1, hR2,
    wbRecon_isWellBalanced β (solvePlus dx) (solveMinus dx) (solveQuad dx)
      (QLeft dx) (QRight dx) (QQuad dx) (UStarPlus dx) (UStarMinus dx) (UStarQuad dx)
      hR1 (hQ0 dx h),
    hpm, hpp, herr⟩

/-- Unconditional non-degenerate joint-hypothesis witness on genuine arterial blood flow
(`m = 1 / 2`, `n = 0`, `ρ = 1050`, `γ = 8`, `μ = 0.0045`, `s = 1`, `β = ![1]`, midpoint
quadrature nodes `xQuad dx i _ = (i : ℝ) * dx + dx / 2`) across a discontinuous arterial
stiffness profile `σ(x) = if x < 0 then ![100, 1, 0] else ![200, 1, 0]` and the non-empty family
`IsStat` of piecewise-constant zero-flow arterial states satisfying `totalEnergy = E₀ > -100`
(including the concrete discontinuous steady state
`UStar(x) = if x < 0 then ![4, 0] else ![9 / 4, 0]`): exhibits a single `UStar`-independent
`L dx = wbSemiDiscreteOp ...` whose interface traces at `x = 0` satisfy `σMinus 1 (-1) ≠ σPlus 1 0`
and `IsAdmissibleContactJump`, whose solver satisfies `(R1)` and `(R2)` with physical interface
states and `IsWellBalancedReconstruction`, for which `UStar` is an exact discrete stationary
solution at `dx = 1`, and for which `L` satisfies `IsFullyWellBalancedScheme L β xQuad IsStat q`
`IsWellBalancedScheme L β xQuad UStar q`) for every `q : ℕ`. -/
theorem wbSemiDiscrete_discontinuous_arterial_witness :
    let m : ℝ := 1 / 2
    let n : ℝ := 0
    let ρ : ℝ := 1050
    let γ : ℝ := 8
    let μ : ℝ := 0.0045
    let β : Fin 1 → ℝ := ![1]
    let xQuad : ℝ → ℤ → Fin 1 → ℝ := fun dx i _ ↦ (i : ℝ) * dx + dx / 2
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ if x < 0 then ![100, 1, 0] else ![200, 1, 0]
    let σMinus : ℝ → ℤ → Fin 3 → ℝ := fun dx i ↦ σ ((i : ℝ) * dx)
    let σPlus : ℝ → ℤ → Fin 3 → ℝ := fun dx i ↦ σ ((i : ℝ) * dx)
    let σQuad : ℝ → ℤ → Fin 1 → Fin 3 → ℝ := fun dx i q ↦ σ (xQuad dx i q)
    let σ'Quad : ℝ → ℤ → Fin 1 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    let gQuad : ℝ → ℤ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let IsStat : (ℝ → Fin 2 → ℝ) → Prop := fun U ↦
      ∃ E₀ : ℝ, -100 < E₀ ∧ ∀ x : ℝ,
        U x = if x < 0 then ![(E₀ / 100 + 1) ^ 2, 0] else ![(E₀ / 200 + 1) ^ 2, 0]
    let UStar : ℝ → Fin 2 → ℝ := fun x ↦ if x < 0 then ![4, 0] else ![9 / 4, 0]
    let UStarPlus : ℝ → ℤ → Fin 2 → ℝ := fun dx i ↦ UStar ((i : ℝ) * dx)
    let UStarMinus : ℝ → ℤ → Fin 2 → ℝ := fun dx i ↦ UStar ((i : ℝ) * dx)
    let UStarQuad : ℝ → ℤ → Fin 1 → Fin 2 → ℝ := fun dx i q ↦ UStar (xQuad dx i q)
    let solvePlus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun i U₀ j ↦
      if (i < 0 ↔ j < 0) then U₀
      else if j < 0 then ![((200 * (Real.sqrt (U₀ 0) - 1)) / 100 + 1) ^ 2, 0]
      else ![((100 * (Real.sqrt (U₀ 0) - 1)) / 200 + 1) ^ 2, 0]
    let solveMinus : ℤ → (Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := solvePlus
    let solveQuad : ℤ → (Fin 2 → ℝ) → ℤ → Fin 1 → Fin 2 → ℝ := fun i U₀ j _ ↦ solvePlus i U₀ j
    let QLeft : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun V i ↦ V i
    let QRight : (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun V i ↦ V i
    let QQuad : (ℤ → Fin 2 → ℝ) → ℤ → Fin 1 → Fin 2 → ℝ := fun V i _ ↦ V i
    let L : ℝ → (ℤ → Fin 2 → ℝ) → ℤ → Fin 2 → ℝ := fun dx ↦
      wbSemiDiscreteOp m n ρ γ μ dx (ghrFluctMinus m n ρ) (ghrFluctPlus m n ρ)
        (σMinus dx) (σPlus dx) (σQuad dx) (σ'Quad dx) (gQuad dx) β
        solvePlus solveMinus solveQuad
        (wbReconLeft β solvePlus solveQuad QLeft)
        (wbReconRight β solveMinus solveQuad QRight)
        (wbReconQuad β solveQuad QQuad)
    IsStat UStar ∧
      σMinus 1 (-1) ≠ σPlus 1 0 ∧
      IsAdmissibleContactJump m n ρ
        (extendState (UStarMinus 1 (-1)) (σMinus 1 (-1)))
        (extendState (UStarPlus 1 0) (σPlus 1 0)) ∧
      (∀ dx : ℝ, 0 < dx →
        SatisfiesSolverR1 β solvePlus solveMinus solveQuad
          (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) ∧
        SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UStarMinus dx) (UStarPlus dx) ∧
        (∀ i : ℤ, IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i))) ∧
        (∀ i : ℤ, IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i))) ∧
        IsWellBalancedReconstruction β
          (wbReconLeft β solvePlus solveQuad QLeft)
          (wbReconRight β solveMinus solveQuad QRight)
          (wbReconQuad β solveQuad QQuad)
          (UStarPlus dx) (UStarMinus dx) (UStarQuad dx)) ∧
      IsDiscreteStationarySolution (L 1) (fun i ↦ ∑ q : Fin 1, β q • UStarQuad 1 i q) ∧
      (∀ q : ℕ, IsFullyWellBalancedScheme L β xQuad IsStat q ∧
        IsWellBalancedScheme L β xQuad UStar q) := by
  intro m n ρ γ μ β xQuad σ σMinus σPlus σQuad σ'Quad gQuad IsStat UStar
    UStarPlus UStarMinus UStarQuad solvePlus solveMinus solveQuad QLeft QRight QQuad L
  have hm : 0 < m := by norm_num [m]
  have hn_lo : -2 < n := by norm_num [n]
  have hn_hi : n ≤ 0 := by norm_num [n]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hmul_lt : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ, (i : ℝ) * dx < 0 ↔ i < 0 := fun hdx i ↦ by
    constructor
    · intro h
      by_contra hle
      rw [not_lt] at hle
      have h0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle
      exact (not_le.mpr h) (mul_nonneg h0 hdx.le)
    · intro hi
      have hlt : (i : ℝ) < 0 := by exact_mod_cast hi
      exact mul_neg_of_neg_of_pos hlt hdx
  have hquad_lt : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ, xQuad dx i 0 < 0 ↔ i < 0 := fun {dx} hdx i ↦ by
    have hmul : (xQuad dx i 0 < 0) ↔ ((i : ℝ) + 1 / 2) * dx < 0 := by
      dsimp only [xQuad]
      rw [show (i : ℝ) * dx + dx / 2 = ((i : ℝ) + 1 / 2) * dx by ring]
    rw [hmul]
    constructor
    · intro h
      by_contra hle
      rw [not_lt] at hle
      have h0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle
      exact (not_le.mpr h) (mul_nonneg (by linarith) hdx.le)
    · intro hi
      have hle : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hi
      exact mul_neg_of_neg_of_pos (by linarith) hdx
  have hσ_eq : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ,
      σMinus dx i = (if i < 0 then ![100, 1, 0] else ![200, 1, 0]) ∧
        σPlus dx i = (if i < 0 then ![100, 1, 0] else ![200, 1, 0]) := fun hdx i ↦ by
    simp only [σMinus, σPlus, σ, hmul_lt hdx i, and_self]
  have hQ0 : ∀ i : ℤ, QLeft 0 i = 0 ∧ QRight 0 i = 0 ∧ ∀ q : Fin 1, QQuad 0 i q = 0 :=
    fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩
  have hStat_hyp : ∀ q : ℕ, ∀ U : ℝ → Fin 2 → ℝ, IsStat U →
      ∃ (UP UM : ℝ → ℤ → Fin 2 → ℝ) (UQ : ℝ → ℤ → Fin 1 → Fin 2 → ℝ) (C : ℝ), 0 ≤ C ∧
        (∀ dx : ℝ, 0 < dx →
          SatisfiesSolverR1 β solvePlus solveMinus solveQuad (UP dx) (UM dx) (UQ dx) ∧
          SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UM dx) (UP dx) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UM dx i) (σMinus dx i))) ∧
          (∀ i : ℤ, IsPhysicalState (extendState (UP dx i) (σPlus dx i))) ∧
          ∀ i : ℤ,
            ‖quadCellAverage β (xQuad dx) U i - ∑ r : Fin 1, β r • UQ dx i r‖ ≤ C * dx ^ q) := by
    rintro q U ⟨E₀, hE₀, hU⟩
    let Al : ℝ := (E₀ / 100 + 1) ^ 2
    let Ar : ℝ := (E₀ / 200 + 1) ^ 2
    have hbl : 0 < E₀ / 100 + 1 := by linarith
    have hbr : 0 < E₀ / 200 + 1 := by linarith
    have hAl_pos : 0 < Al := sq_pos_of_pos hbl
    have hAr_pos : 0 < Ar := sq_pos_of_pos hbr
    have hsqrt_Al : Real.sqrt Al = E₀ / 100 + 1 := Real.sqrt_sq hbl.le
    have hsqrt_Ar : Real.sqrt Ar = E₀ / 200 + 1 := Real.sqrt_sq hbr.le
    have hphys_l : IsPhysicalState (extendState ![Al, 0] ![100, 1, 0]) := by
      rw [isPhysicalState_extendState]
      exact ⟨hAl_pos, by norm_num, by norm_num⟩
    have hphys_r : IsPhysicalState (extendState ![Ar, 0] ![200, 1, 0]) := by
      rw [isPhysicalState_extendState]
      exact ⟨hAr_pos, by norm_num, by norm_num⟩
    have hsub_l : IsSubcritical m n ρ (extendState ![Al, 0] ![100, 1, 0]) := by
      rw [isSubcritical_iff]
      simpa using waveSpeed_pos hm hn_hi hρ hphys_l
    have hsub_r : IsSubcritical m n ρ (extendState ![Ar, 0] ![200, 1, 0]) := by
      rw [isSubcritical_iff]
      simpa using waveSpeed_pos hm hn_hi hρ hphys_r
    have hEl : totalEnergy m n ρ (extendState ![Al, 0] ![100, 1, 0]) = E₀ := by
      simp only [totalEnergy_def, tubeLaw_def, extendState_zero, extendState_one, extendState_two,
        extendState_three, extendState_four, Matrix.cons_val_zero, Matrix.cons_val_one, m, n, ρ,
        div_one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Real.rpow_zero]
      rw [show (![100, 1, 0] : Fin 3 → ℝ) 2 = 0 by norm_num, add_zero, ← Real.sqrt_eq_rpow,
        hsqrt_Al]
      ring
    have hEr : totalEnergy m n ρ (extendState ![Ar, 0] ![200, 1, 0]) = E₀ := by
      simp only [totalEnergy_def, tubeLaw_def, extendState_zero, extendState_one, extendState_two,
        extendState_three, extendState_four, Matrix.cons_val_zero, Matrix.cons_val_one, m, n, ρ,
        div_one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Real.rpow_zero]
      rw [show (![200, 1, 0] : Fin 3 → ℝ) 2 = 0 by norm_num, add_zero, ← Real.sqrt_eq_rpow,
        hsqrt_Ar]
      ring
    have hadm_lr : IsAdmissibleContactJump m n ρ
        (extendState ![Al, 0] ![100, 1, 0]) (extendState ![Ar, 0] ![200, 1, 0]) := by
      rw [isAdmissibleContactJump_iff, isSameRegime_iff]
      exact ⟨by simp, by rw [hEl, hEr], Or.inl ⟨hsub_l, hsub_r⟩⟩
    let UP : ℝ → ℤ → Fin 2 → ℝ := fun dx i ↦ U ((i : ℝ) * dx)
    let UM : ℝ → ℤ → Fin 2 → ℝ := fun dx i ↦ U ((i : ℝ) * dx)
    let UQ : ℝ → ℤ → Fin 1 → Fin 2 → ℝ := fun dx i r ↦ U (xQuad dx i r)
    have hUP_eq : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ,
        UP dx i = (if i < 0 then ![Al, 0] else ![Ar, 0]) ∧
          UM dx i = (if i < 0 then ![Al, 0] else ![Ar, 0]) ∧
          ∀ r : Fin 1, UQ dx i r = (if i < 0 then ![Al, 0] else ![Ar, 0]) := by
      intro dx hdx i
      refine ⟨?_, ?_, fun r ↦ ?_⟩
      · simp only [UP, hU, hmul_lt hdx i, Al, Ar]
      · simp only [UM, hU, hmul_lt hdx i, Al, Ar]
      · rw [Fin.eq_zero r]
        simp only [UQ, hU, hquad_lt hdx i, Al, Ar]
    have hsolve_eq : ∀ j₀ i : ℤ,
        solvePlus j₀ (if j₀ < 0 then ![Al, 0] else ![Ar, 0]) i =
          (if i < 0 then ![Al, 0] else ![Ar, 0]) := fun j₀ i ↦ by
      dsimp only [solvePlus]
      by_cases hj0 : j₀ < 0 <;> by_cases hi : i < 0
      · simp [hj0, hi]
      · simp only [hj0, hi, iff_false, ↓reduceIte, Matrix.cons_val_zero, hsqrt_Al]
        exact congrArg (fun x ↦ ![x, (0 : ℝ)]) (by dsimp only [Ar]; ring)
      · simp only [hj0, hi, false_iff, not_true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
          hsqrt_Ar]
        exact congrArg (fun x ↦ ![x, (0 : ℝ)]) (by dsimp only [Al]; ring)
      · simp [hj0, hi]
    refine ⟨UP, UM, UQ, 0, le_rfl, fun dx hdx ↦ ?_⟩
    have hR1_dx : SatisfiesSolverR1 β solvePlus solveMinus solveQuad (UP dx) (UM dx) (UQ dx) := by
      intro j₀ i
      have havg : (∑ r : Fin 1, β r • UQ dx j₀ r) = if j₀ < 0 then ![Al, 0] else ![Ar, 0] := by
        rw [Fin.sum_univ_one]
        simp only [β, Matrix.cons_val_zero, one_smul, (hUP_eq hdx j₀).2.2 0]
      dsimp only
      rw [havg, (hUP_eq hdx i).2.1, (hUP_eq hdx i).1]
      exact ⟨hsolve_eq j₀ i, hsolve_eq j₀ i, fun r ↦ by
        rw [(hUP_eq hdx i).2.2 r]; exact hsolve_eq j₀ i⟩
    have hR2_dx : SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UM dx) (UP dx) := by
      intro i
      rw [(hσ_eq hdx i).1, (hσ_eq hdx (i + 1)).2, (hUP_eq hdx i).2.1, (hUP_eq hdx (i + 1)).1]
      rcases lt_trichotomy i (-1) with hlt | heq | hgt
      · have hi : i < 0 := by omega
        have hi1 : i + 1 < 0 := by omega
        simp [hi, hi1]
      · subst heq
        have hi : (-1 : ℤ) < 0 := by omega
        have hi1 : ¬ ((-1 : ℤ) + 1 < 0) := by omega
        simp only [hi, hi1, ↓reduceIte]
        refine ⟨fun h ↦ ?_, fun _ ↦ hadm_lr⟩
        exfalso
        have h0 := congrFun h 0
        norm_num at h0
      · have hi : ¬ (i < 0) := by omega
        have hi1 : ¬ (i + 1 < 0) := by omega
        simp [hi, hi1]
    have hpm_dx : ∀ i : ℤ, IsPhysicalState (extendState (UM dx i) (σMinus dx i)) := fun i ↦ by
      rw [(hUP_eq hdx i).2.1, (hσ_eq hdx i).1]
      by_cases hi : i < 0
      · simpa only [hi, ↓reduceIte] using hphys_l
      · simpa only [hi, ↓reduceIte] using hphys_r
    have hpp_dx : ∀ i : ℤ, IsPhysicalState (extendState (UP dx i) (σPlus dx i)) := fun i ↦ by
      rw [(hUP_eq hdx i).1, (hσ_eq hdx i).2]
      by_cases hi : i < 0
      · simpa only [hi, ↓reduceIte] using hphys_l
      · simpa only [hi, ↓reduceIte] using hphys_r
    refine ⟨hR1_dx, hR2_dx, hpm_dx, hpp_dx, fun i ↦ ?_⟩
    have havg_eq : quadCellAverage β (xQuad dx) U i - ∑ r : Fin 1, β r • UQ dx i r = 0 := by
      rw [quadCellAverage_def]
      exact sub_self _
    rw [havg_eq, norm_zero, zero_mul]
  have hUStar_mem : IsStat UStar := ⟨100, by norm_num, fun x ↦ by
    dsimp only [UStar]
    norm_num⟩
  have hσ_ne : σMinus 1 (-1) ≠ σPlus 1 0 := by
    intro heq
    have h0 := congrFun heq 0
    simp [σMinus, σPlus, σ] at h0
  have hUP_eq100 : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ,
      UStarPlus dx i = (if i < 0 then ![4, 0] else ![9 / 4, 0]) ∧
        UStarMinus dx i = (if i < 0 then ![4, 0] else ![9 / 4, 0]) ∧
        ∀ r : Fin 1, UStarQuad dx i r = (if i < 0 then ![4, 0] else ![9 / 4, 0]) := by
    intro dx hdx i
    refine ⟨?_, ?_, fun r ↦ ?_⟩
    · simp only [UStarPlus, UStar, hmul_lt hdx i]
    · simp only [UStarMinus, UStar, hmul_lt hdx i]
    · rw [Fin.eq_zero r]
      simp only [UStarQuad, UStar, hquad_lt hdx i]
  have hphys_l100 : IsPhysicalState (extendState ![4, 0] ![100, 1, 0]) := by
    rw [isPhysicalState_extendState]; norm_num
  have hphys_r100 : IsPhysicalState (extendState ![9 / 4, 0] ![200, 1, 0]) := by
    rw [isPhysicalState_extendState]; norm_num
  have hR1_fn : ∀ {dx : ℝ}, 0 < dx →
      SatisfiesSolverR1 β solvePlus solveMinus solveQuad
        (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) := by
    intro dx hdx j₀ i
    have havg : (∑ r : Fin 1, β r • UStarQuad dx j₀ r) =
        if j₀ < 0 then ![4, 0] else ![9 / 4, 0] := by
      rw [Fin.sum_univ_one]
      simp only [β, Matrix.cons_val_zero, one_smul, (hUP_eq100 hdx j₀).2.2 0]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs : ∀ a b : ℤ,
        solvePlus a (if a < 0 then ![4, 0] else ![9 / 4, 0]) b =
          if b < 0 then ![4, 0] else ![9 / 4, 0] := fun a b ↦ by
      dsimp only [solvePlus]
      by_cases ha : a < 0 <;> by_cases hb : b < 0
      · simp [ha, hb]
      · simp only [ha, hb, iff_false, ↓reduceIte, Matrix.cons_val_zero, h4]
        norm_num
      · simp only [ha, hb, false_iff, not_true_eq_false, ↓reduceIte, Matrix.cons_val_zero, h94]
        norm_num
      · simp [ha, hb]
    dsimp only
    rw [havg, (hUP_eq100 hdx i).1, (hUP_eq100 hdx i).2.1]
    exact ⟨hs j₀ i, hs j₀ i, fun r ↦ by rw [(hUP_eq100 hdx i).2.2 r]; exact hs j₀ i⟩
  have hadm_100 : IsAdmissibleContactJump m n ρ
      (extendState ![4, 0] ![100, 1, 0]) (extendState ![9 / 4, 0] ![200, 1, 0]) := by
    have hE1 : totalEnergy m n ρ (extendState ![4, 0] ![100, 1, 0]) = 100 := by
      have h4 : ((4 : ℝ) ^ (1 / 2 : ℝ)) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [totalEnergy_def, tubeLaw_def, extendState_zero, extendState_one, extendState_two,
        extendState_three, extendState_four, Matrix.cons_val_zero, Matrix.cons_val_one, m, n, ρ,
        div_one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Real.rpow_zero]
      rw [h4]; norm_num
    have hE2 : totalEnergy m n ρ (extendState ![9 / 4, 0] ![200, 1, 0]) = 100 := by
      have h94 : ((9 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 3 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      simp only [totalEnergy_def, tubeLaw_def, extendState_zero, extendState_one, extendState_two,
        extendState_three, extendState_four, Matrix.cons_val_zero, Matrix.cons_val_one, m, n, ρ,
        div_one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Real.rpow_zero]
      rw [h94]; norm_num
    have hsub1 : IsSubcritical m n ρ (extendState ![4, 0] ![100, 1, 0]) := by
      rw [isSubcritical_iff]; simpa using waveSpeed_pos hm hn_hi hρ hphys_l100
    have hsub2 : IsSubcritical m n ρ (extendState ![9 / 4, 0] ![200, 1, 0]) := by
      rw [isSubcritical_iff]; simpa using waveSpeed_pos hm hn_hi hρ hphys_r100
    rw [isAdmissibleContactJump_iff, isSameRegime_iff]
    exact ⟨by simp, by rw [hE1, hE2], Or.inl ⟨hsub1, hsub2⟩⟩
  have hR2_fn : ∀ {dx : ℝ}, 0 < dx →
      SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UStarMinus dx) (UStarPlus dx) := by
    intro dx hdx i
    rw [(hσ_eq hdx i).1, (hσ_eq hdx (i + 1)).2, (hUP_eq100 hdx i).2.1, (hUP_eq100 hdx (i + 1)).1]
    rcases lt_trichotomy i (-1) with hlt | heq | hgt
    · have hi : i < 0 := by omega
      have hi1 : i + 1 < 0 := by omega
      simp [hi, hi1]
    · subst heq
      have hi : (-1 : ℤ) < 0 := by omega
      have hi1 : ¬ ((-1 : ℤ) + 1 < 0) := by omega
      simp only [hi, hi1, ↓reduceIte]
      refine ⟨fun h ↦ ?_, fun _ ↦ hadm_100⟩
      exfalso; have h0 := congrFun h 0; norm_num at h0
    · have hi : ¬ (i < 0) := by omega
      have hi1 : ¬ (i + 1 < 0) := by omega
      simp [hi, hi1]
  have hadm_0 : IsAdmissibleContactJump m n ρ
      (extendState (UStarMinus 1 (-1)) (σMinus 1 (-1)))
      (extendState (UStarPlus 1 0) (σPlus 1 0)) :=
    (hR2_fn one_pos (-1)).2 hσ_ne
  have hpm_fn : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ,
      IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i)) := fun hdx i ↦ by
    rw [(hUP_eq100 hdx i).2.1, (hσ_eq hdx i).1]
    by_cases hi : i < 0
    · simpa only [hi, ↓reduceIte] using hphys_l100
    · simpa only [hi, ↓reduceIte] using hphys_r100
  have hpp_fn : ∀ {dx : ℝ}, 0 < dx → ∀ i : ℤ,
      IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i)) := fun hdx i ↦ by
    rw [(hUP_eq100 hdx i).1, (hσ_eq hdx i).2]
    by_cases hi : i < 0
    · simpa only [hi, ↓reduceIte] using hphys_l100
    · simpa only [hi, ↓reduceIte] using hphys_r100
  have hbundle : ∀ dx : ℝ, 0 < dx →
      SatisfiesSolverR1 β solvePlus solveMinus solveQuad
        (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) ∧
      SatisfiesSolverR2 m n ρ (σMinus dx) (σPlus dx) (UStarMinus dx) (UStarPlus dx) ∧
      (∀ i : ℤ, IsPhysicalState (extendState (UStarMinus dx i) (σMinus dx i))) ∧
      (∀ i : ℤ, IsPhysicalState (extendState (UStarPlus dx i) (σPlus dx i))) ∧
      IsWellBalancedReconstruction β
        (wbReconLeft β solvePlus solveQuad QLeft)
        (wbReconRight β solveMinus solveQuad QRight)
        (wbReconQuad β solveQuad QQuad)
        (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) := fun dx hdx ↦
    ⟨hR1_fn hdx, hR2_fn hdx, hpm_fn hdx, hpp_fn hdx,
      wbRecon_isWellBalanced β solvePlus solveMinus solveQuad QLeft QRight QQuad
        (UStarPlus dx) (UStarMinus dx) (UStarQuad dx) (hR1_fn hdx) hQ0⟩
  have hstat1 := ghr_wbSemiDiscrete_isDiscreteStationarySolution m n ρ γ μ 1 hm hn_lo hn_hi hρ
    (σMinus 1) (σPlus 1) (σQuad 1) (σ'Quad 1) (gQuad 1) β
    solvePlus solveMinus solveQuad QLeft QRight QQuad
    (UStarPlus 1) (UStarMinus 1) (UStarQuad 1)
    (hR1_fn one_pos) (hR2_fn one_pos) hQ0 (hpm_fn one_pos) (hpp_fn one_pos)
  refine ⟨hUStar_mem, hσ_ne, hadm_0, hbundle, hstat1, fun q ↦ ?_⟩
  have hfwb_q : IsFullyWellBalancedScheme L β xQuad IsStat q :=
    ghr_wbSemiDiscrete_isFullyWellBalancedScheme m n ρ γ μ hm hn_lo hn_hi hρ
      σMinus σPlus σQuad σ'Quad gQuad β xQuad
      (fun _ ↦ solvePlus) (fun _ ↦ solveMinus) (fun _ ↦ solveQuad)
      (fun _ ↦ QLeft) (fun _ ↦ QRight) (fun _ ↦ QQuad)
      IsStat (fun _ _ ↦ hQ0) (hStat_hyp q)
  exact ⟨hfwb_q, hfwb_q UStar hUStar_mem⟩

end SemiDiscreteWellBalanced

end Papers.arxiv_2508_20638
