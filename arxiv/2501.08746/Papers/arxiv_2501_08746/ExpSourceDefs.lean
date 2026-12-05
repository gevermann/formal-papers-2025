module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.Defs

/-!
# Exponential-Source Problem `(P_4)` and Parametric Formulas (`arXiv:2501.08746`)

This module defines the logarithmic coordinate and dependent-variable transformations (11)–(12),
their inverses (16)–(17), the exponential-source problem predicates `(P_4)` (13a)–(13e), and the
parametric explicit solution formulas (16)–(18) (`main.tex:416-570`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real

namespace Papers.arxiv_2501_08746

/-! ### Exponential-Source Coordinate and Dependent-Variable Transformations -/

/-- Spatial coordinate transformation `y = ln(1 + m * x) / m` in (11)
(`\label{transf theta}`, `main.tex:419`). -/
def expSourceCoordY (m x : ℝ) : ℝ := Real.log (1 + m * x) / m

theorem expSourceCoordY_def (m : ℝ) :
    expSourceCoordY m = fun x ↦ Real.log (1 + m * x) / m := by rfl

theorem expSourceCoordY_apply (m x : ℝ) :
    expSourceCoordY m x = Real.log (1 + m * x) / m := by rfl

/-- Inverse spatial coordinate transformation `x = (exp(m * y) - 1) / m` in (14) and (16)
(`\label{Psix}`, `\label{transf psi}`, `main.tex:445, 498`). -/
def expSourceCoordX (m y : ℝ) : ℝ := (Real.exp (m * y) - 1) / m

theorem expSourceCoordX_def (m : ℝ) :
    expSourceCoordX m = fun y ↦ (Real.exp (m * y) - 1) / m := by rfl

theorem expSourceCoordX_apply (m y : ℝ) :
    expSourceCoordX m y = (Real.exp (m * y) - 1) / m := by rfl

/-- Dependent variable transformation `θ(y, t) = (1 + m * x) * Ψ(x, t)` with
`x = (exp(m * y) - 1) / m` in (11) (`\label{transf theta}`, `main.tex:419`). -/
def expSourceTransformTheta (m : ℝ) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  (1 + m * expSourceCoordX m y) * Ψ (expSourceCoordX m y) t

theorem expSourceTransformTheta_def (m : ℝ) (Ψ : ℝ → ℝ → ℝ) :
    expSourceTransformTheta m Ψ =
      fun y t ↦ (1 + m * expSourceCoordX m y) * Ψ (expSourceCoordX m y) t := by rfl

theorem expSourceTransformTheta_apply (m : ℝ) (Ψ : ℝ → ℝ → ℝ) (y t : ℝ) :
    expSourceTransformTheta m Ψ y t =
      (1 + m * expSourceCoordX m y) * Ψ (expSourceCoordX m y) t := by rfl

/-- Moving boundary transformation `Y_i(t) = ln(1 + m * X_i(t)) / m` in (12)
(`\label{transf Y0Y1}`, `main.tex:422`). -/
def expSourceBoundaryY (m : ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (1 + m * X t) / m

theorem expSourceBoundaryY_def (m : ℝ) (X : ℝ → ℝ) :
    expSourceBoundaryY m X = fun t ↦ Real.log (1 + m * X t) / m := by rfl

theorem expSourceBoundaryY_apply (m : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    expSourceBoundaryY m X t = Real.log (1 + m * X t) / m := by rfl

/-- Inverse dependent variable transformation `Ψ(x, t) = exp(-m * y) * θ(y, t)` with
`y = ln(1 + m * x) / m` in (16) (`\label{transf psi}`, `main.tex:498`). -/
def inverseExpSourcePsi (m : ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-m * expSourceCoordY m x) * θ (expSourceCoordY m x) t

theorem inverseExpSourcePsi_def (m : ℝ) (θ : ℝ → ℝ → ℝ) :
    inverseExpSourcePsi m θ =
      fun x t ↦ Real.exp (-m * expSourceCoordY m x) * θ (expSourceCoordY m x) t := by rfl

theorem inverseExpSourcePsi_apply (m : ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    inverseExpSourcePsi m θ x t =
      Real.exp (-m * expSourceCoordY m x) * θ (expSourceCoordY m x) t := by rfl

/-- Inverse moving boundary transformation `X_i(t) = (exp(m * Y_i(t)) - 1) / m` in (17)
(`\label{transf X0X1}`, `main.tex:501`). -/
def inverseExpSourceBoundaryX (m : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.exp (m * Y t) - 1) / m

theorem inverseExpSourceBoundaryX_def (m : ℝ) (Y : ℝ → ℝ) :
    inverseExpSourceBoundaryX m Y = fun t ↦ (Real.exp (m * Y t) - 1) / m := by rfl

theorem inverseExpSourceBoundaryX_apply (m : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    inverseExpSourceBoundaryX m Y t = (Real.exp (m * Y t) - 1) / m := by rfl

/-- The auxiliary boundary integral `I_0(t)` defined by (14) (`\label{I0}`, `main.tex:436`). -/
def expSourceIntegralI0 (σ m : ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ τ in (0 : ℝ)..t,
    Real.exp (m * Y₀ τ) *
      (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
        (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3)

theorem expSourceIntegralI0_def (σ m : ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ : ℝ → ℝ) :
    expSourceIntegralI0 σ m θ Y₀ =
      fun t ↦ -∫ τ in (0 : ℝ)..t,
        Real.exp (m * Y₀ τ) *
          (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
            (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3) := by rfl

theorem expSourceIntegralI0_apply (σ m : ℝ) (θ : ℝ → ℝ → ℝ) (Y₀ : ℝ → ℝ) (t : ℝ) :
    expSourceIntegralI0 σ m θ Y₀ t =
      -∫ τ in (0 : ℝ)..t,
        Real.exp (m * Y₀ τ) *
          (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
            (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3) := by rfl

/-- The auxiliary boundary integral `I_1(t)` defined by (15) (`\label{I1}`, `main.tex:437`). -/
def expSourceIntegralI1 (σ m : ℝ) (L w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    Real.exp (m * Y₁ τ) *
      ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w_m τ / (2 * L τ) - 1) -
        (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3)

theorem expSourceIntegralI1_def (σ m : ℝ) (L w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₁ : ℝ → ℝ) :
    expSourceIntegralI1 σ m L w_m θ Y₁ =
      fun t ↦ ∫ τ in (0 : ℝ)..t,
        Real.exp (m * Y₁ τ) *
          ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w_m τ / (2 * L τ) - 1) -
            (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3) := by rfl

theorem expSourceIntegralI1_apply (σ m : ℝ) (L w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₁ : ℝ → ℝ) (t : ℝ) :
    expSourceIntegralI1 σ m L w_m θ Y₁ t =
      ∫ τ in (0 : ℝ)..t,
        Real.exp (m * Y₁ τ) *
          ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w_m τ / (2 * L τ) - 1) -
            (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3) := by rfl

/-! ### Exponential-Source Problem `(P_4)` (`main.tex:425-438`) -/

/-- Core solution predicate for `(P_4)` (13a)–(13e) parameterized by initial boundary shifts
`(c₀, c₁)` and right-hand log term `rhsLog`, enforcing domain positivity, non-vanishing `θ`,
logarithm positivity, classical regularity, and integrability. -/
def IsProblemP4Core (c₀ c₁ σ m : ℝ) (L w_m rhsLog : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → Y₀ t < Y₁ t) ∧
  (∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → θ y t ≠ 0) ∧
  IsClassicalReciprocalRegOn θ (reciprocalDomain Y₀ Y₁) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun η ↦ θ η t) (Y₀ t) ∧
    DifferentiableAt ℝ (fun η ↦ θ η t) (Y₁ t)) ∧
  (∀ y t, 0 < t → Y₀ t < y → y < Y₁ t →
    partialTime θ y t =
      -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y t -
        m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y t +
        σ * Real.exp (m * y)) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ Real.exp (m * Y₁ τ) *
      ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w_m τ / (2 * L τ) - 1) -
        (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3)) volume 0 t ∧
    0 < 1 + m * (c₁ + expSourceIntegralI1 σ m L w_m θ Y₁ t) ∧
    Y₁ t = Real.log (1 + m * (c₁ + expSourceIntegralI1 σ m L w_m θ Y₁ t)) / m) ∧
  (∀ t, 0 < t →
    θ (Y₁ t) t =
      Real.exp (m * Y₁ t) *
        (-(2 / σ) * (deriv w_m t / w_m t) +
          (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)) volume 0 t ∧
    (∫ τ in (0 : ℝ)..t,
      (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ))) = rhsLog t) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ Real.exp (m * Y₀ τ) *
      (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
        (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3)) volume 0 t ∧
    0 < 1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t) ∧
    Y₀ t = Real.log (1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t)) / m)

theorem isProblemP4Core_iff {c₀ c₁ σ m : ℝ} {L w_m rhsLog : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4Core c₀ c₁ σ m L w_m rhsLog θ Y₀ Y₁ ↔
      (∀ t, 0 < t → Y₀ t < Y₁ t) ∧
      (∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → θ y t ≠ 0) ∧
      IsClassicalReciprocalRegOn θ (reciprocalDomain Y₀ Y₁) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun η ↦ θ η t) (Y₀ t) ∧
        DifferentiableAt ℝ (fun η ↦ θ η t) (Y₁ t)) ∧
      (∀ y t, 0 < t → Y₀ t < y → y < Y₁ t →
        partialTime θ y t =
          -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y t -
            m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y t +
            σ * Real.exp (m * y)) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ Real.exp (m * Y₁ τ) *
          ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w_m τ / (2 * L τ) - 1) -
            (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3)) volume 0 t ∧
        0 < 1 + m * (c₁ + expSourceIntegralI1 σ m L w_m θ Y₁ t) ∧
        Y₁ t = Real.log (1 + m * (c₁ + expSourceIntegralI1 σ m L w_m θ Y₁ t)) / m) ∧
      (∀ t, 0 < t →
        θ (Y₁ t) t =
          Real.exp (m * Y₁ t) *
            (-(2 / σ) * (deriv w_m t / w_m t) +
              (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
          σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)) volume 0 t ∧
        (∫ τ in (0 : ℝ)..t,
          (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
            σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ))) = rhsLog t) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ Real.exp (m * Y₀ τ) *
          (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
            (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3)) volume 0 t ∧
        0 < 1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t) ∧
        Y₀ t = Real.log (1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t)) / m) := Iff.rfl

/-- Solution predicate for `(P_4)` (13a)–(13e) with initial boundary constants `(c₀, c₁)` and
repaired right-hand side `ln(v(t) / w_m(0))` in (13d). -/
def IsProblemP4SolutionWithInit (c₀ c₁ σ m : ℝ) (L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4Core c₀ c₁ σ m L w_m (fun t ↦ Real.log (v t / w_m 0)) θ Y₀ Y₁

theorem isProblemP4SolutionWithInit_iff {c₀ c₁ σ m : ℝ} {L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4SolutionWithInit c₀ c₁ σ m L v w_m θ Y₀ Y₁ ↔
      IsProblemP4Core c₀ c₁ σ m L w_m (fun t ↦ Real.log (v t / w_m 0)) θ Y₀ Y₁ := Iff.rfl

/-- Solution predicate for problem `(P_4)` (13a)–(13e) (`main.tex:425-438`) with zero initial
boundaries `c₀ = c₁ = 0` and repaired right-hand side `ln(v(t) / w_m(0))` in (13d). -/
def IsProblemP4Solution (σ m : ℝ) (L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4Core 0 0 σ m L w_m (fun t ↦ Real.log (v t / w_m 0)) θ Y₀ Y₁

theorem isProblemP4Solution_iff {σ m : ℝ} {L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ↔
      IsProblemP4Core 0 0 σ m L w_m (fun t ↦ Real.log (v t / w_m 0)) θ Y₀ Y₁ := Iff.rfl

/-- Solution predicate for problem `(P_4)` with the literal printed right-hand side
`ln(2 * v(t) / (σ * w_m(0)))` in (13d) (`\label{P4-4}`, `main.tex:430`). -/
def IsProblemP4PrintedSolution (σ m : ℝ) (L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4Core 0 0 σ m L w_m (fun t ↦ Real.log (2 * v t / (σ * w_m 0))) θ Y₀ Y₁

theorem isProblemP4PrintedSolution_iff {σ m : ℝ} {L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4PrintedSolution σ m L v w_m θ Y₀ Y₁ ↔
      IsProblemP4Core 0 0 σ m L w_m (fun t ↦ Real.log (2 * v t / (σ * w_m 0))) θ Y₀ Y₁ :=
  Iff.rfl

/-! ### Parametric Explicit Solution Formulas (16)–(18) (`\label{sol}`, `main.tex:547-569`) -/

/-- Parametric expression `Ψ(x, t) = -(σ / 2) * w^2 / (w_{zz} w - w_z^2)` (`main.tex:561`). -/
def parametricPsiFromW (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  -(σ / 2) * (w z t) ^ 2 / (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2)

theorem parametricPsiFromW_def (σ : ℝ) (w : ℝ → ℝ → ℝ) :
    parametricPsiFromW σ w =
      fun z t ↦ -(σ / 2) * (w z t) ^ 2 /
        (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) := by rfl

theorem parametricPsiFromW_apply (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    parametricPsiFromW σ w z t =
      -(σ / 2) * (w z t) ^ 2 /
        (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) := by rfl

/-- Parametric explicit solution `θ(y, t)` in (16) and (19) (`\label{sol_1}`,
`main.tex:550, 605`). -/
def parametricThetaFromW (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (m * partialSpace w z t * w z t - (σ / 2) * (w z t) ^ 2) /
    (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2)

theorem parametricThetaFromW_def (σ m : ℝ) (w : ℝ → ℝ → ℝ) :
    parametricThetaFromW σ m w =
      fun z t ↦ (m * partialSpace w z t * w z t - (σ / 2) * (w z t) ^ 2) /
        (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) := by rfl

theorem parametricThetaFromW_apply (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    parametricThetaFromW σ m w z t =
      (m * partialSpace w z t * w z t - (σ / 2) * (w z t) ^ 2) /
        (partialSpace2 w z t * w z t - (partialSpace w z t) ^ 2) := by rfl

/-- Parametric spatial coordinate `y(z, t) = (1 / m) * ln(1 - 2 m w_z / (σ w))` in (17) and (20)
(`\label{sol_2}`, `main.tex:554, 609`). -/
def parametricYFromW (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (1 / m) * Real.log (1 - 2 * m * partialSpace w z t / (σ * w z t))

theorem parametricYFromW_def (σ m : ℝ) (w : ℝ → ℝ → ℝ) :
    parametricYFromW σ m w =
      fun z t ↦ (1 / m) * Real.log (1 - 2 * m * partialSpace w z t / (σ * w z t)) := by rfl

theorem parametricYFromW_apply (σ m : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    parametricYFromW σ m w z t =
      (1 / m) * Real.log (1 - 2 * m * partialSpace w z t / (σ * w z t)) := by rfl

/-- Left free boundary `Y_0(t)` in (18) (`\label{sol_3}`, `main.tex:556, 611`). -/
def parametricY0FromW (σ m : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  parametricYFromW σ m w 0 t

theorem parametricY0FromW_def (σ m : ℝ) (w : ℝ → ℝ → ℝ) :
    parametricY0FromW σ m w = fun t ↦ parametricYFromW σ m w 0 t := by rfl

theorem parametricY0FromW_apply (σ m : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    parametricY0FromW σ m w t = parametricYFromW σ m w 0 t := by rfl

/-- Right free boundary `Y_1(t)` in (18) (`\label{sol_3}`, `main.tex:556, 611`). -/
def parametricY1FromW (σ m : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  parametricYFromW σ m w (s t) t

theorem parametricY1FromW_def (σ m : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    parametricY1FromW σ m w s = fun t ↦ parametricYFromW σ m w (s t) t := by rfl

theorem parametricY1FromW_apply (σ m : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    parametricY1FromW σ m w s t = parametricYFromW σ m w (s t) t := by rfl

end Papers.arxiv_2501_08746
