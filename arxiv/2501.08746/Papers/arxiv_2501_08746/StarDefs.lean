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

public import Papers.arxiv_2501_08746.ExpSourceDefs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Definitions for Robin-Neumann Problems, Similarity Solutions, and Appendix (`arXiv:2501.08746`)

This module defines the Robin-Neumann moving boundary problem predicates `(P_1^*)`–`(P_4^*)`
(Section 2.2, `main.tex:572-595`), the Section 3 similarity data, ODEs, and explicit formulas
(`main.tex:637-794`), and the Appendix solitonic evolution predicates (`main.tex:804-830`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real

namespace Papers.arxiv_2501_08746

/-! ### Section 2.2: Robin-Neumann Problems `(P_1^*)`, `(P_2^*)`, `(P_3^*)`, `(P_4^*)` -/

/-- Solution predicate for the Robin-Neumann Stefan problem `(P_1^*)` (`main.tex:573-579`),
replacing (1d) by `(1d)^*`: `w_z(0, t) = h(t) * (ε * w(0, t) - v(t))`. -/
def IsProblemP1StarSolution (ε : ℝ) (h L v w_m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < s t) ∧
  (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
  IsClassicalHeatRegOn w (movingDomain s) ∧
  (∀ z t, 0 < t → 0 < z → z < s t → partialSpace2 w z t = partialTime w z t) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ w ξ t) (s t) ∧ partialSpace w (s t) t = -L t * deriv s t) ∧
  (∀ t, 0 < t → w (s t) t = w_m t) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ w ξ t) 0 ∧
    partialSpace w 0 t = h t * (ε * w 0 t - v t)) ∧
  s 0 = 0

theorem isProblemP1StarSolution_iff {ε : ℝ} {h L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsProblemP1StarSolution ε h L v w_m w s ↔
      (∀ t, 0 < t → 0 < s t) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
      IsClassicalHeatRegOn w (movingDomain s) ∧
      (∀ z t, 0 < t → 0 < z → z < s t → partialSpace2 w z t = partialTime w z t) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ w ξ t) (s t) ∧ partialSpace w (s t) t = -L t * deriv s t) ∧
      (∀ t, 0 < t → w (s t) t = w_m t) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ w ξ t) 0 ∧
        partialSpace w 0 t = h t * (ε * w 0 t - v t)) ∧
      s 0 = 0 := Iff.rfl

/-- Solution predicate for the Robin-Neumann Burgers problem `(P_2^*)` (`main.tex:581-595`),
replacing (3d) by `(2d)^*` (`\label{convectiva_P2}`). -/
def IsProblemP2StarSolution (ε σ : ℝ) (h L v w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < s t) ∧
  (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
  IsClassicalHeatRegOn x (movingDomain s) ∧
  (∀ z t, 0 < t → 0 < z → z < s t →
    partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t) ∧
  (∀ t, 0 < t → x (s t) t = (2 / σ) * (L t / w_m t) * deriv s t) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ x ξ t) (s t) ∧
    partialSpace x (s t) t =
      -(2 / σ) * (deriv w_m t / w_m t) +
        (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t)) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) ∧
    h t * v t =
      (h t * ε + (σ / 2) * x 0 t) * w_m t *
        Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t)) ∧
  s 0 = 0

theorem isProblemP2StarSolution_iff {ε σ : ℝ} {h L v w_m : ℝ → ℝ}
    {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsProblemP2StarSolution ε σ h L v w_m x s ↔
      (∀ t, 0 < t → 0 < s t) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
      IsClassicalHeatRegOn x (movingDomain s) ∧
      (∀ z t, 0 < t → 0 < z → z < s t →
        partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t) ∧
      (∀ t, 0 < t → x (s t) t = (2 / σ) * (L t / w_m t) * deriv s t) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ x ξ t) (s t) ∧
        partialSpace x (s t) t =
          -(2 / σ) * (deriv w_m t / w_m t) +
            (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t)) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) ∧
        h t * v t =
          (h t * ε + (σ / 2) * x 0 t) * w_m t *
            Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t)) ∧
      s 0 = 0 := Iff.rfl

/-- Solution predicate for `(P_3^*)` (`main.tex:586-595`) with initial boundary shifts `(c₀, c₁)`
in (8b) and (8e). -/
def IsProblemP3StarSolutionWithInit (c₀ c₁ ε σ : ℝ) (h L v w_m : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → X₀ t < X₁ t) ∧
  (∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0) ∧
  IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₀ t) ∧
    DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₁ t)) ∧
  (∀ x t, 0 < t → X₀ t < x → x < X₁ t →
    partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
    X₁ t = c₁ + ∫ τ in (0 : ℝ)..t,
      ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3)) ∧
  (∀ t, 0 < t →
    Ψ (X₁ t) t =
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
      volume 0 t ∧
    h t * v t =
      (h t * ε + (σ / 2) * X₀ t) * w_m 0 *
        Real.exp (∫ τ in (0 : ℝ)..t,
          ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
      σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
    X₀ t = c₀ + ∫ τ in (0 : ℝ)..t,
      (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
        σ * X₀ τ / Ψ (X₀ τ) τ))

theorem isProblemP3StarSolutionWithInit_iff {c₀ c₁ ε σ : ℝ} {h L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3StarSolutionWithInit c₀ c₁ ε σ h L v w_m Ψ X₀ X₁ ↔
      (∀ t, 0 < t → X₀ t < X₁ t) ∧
      (∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0) ∧
      IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₀ t) ∧
        DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₁ t)) ∧
      (∀ x t, 0 < t → X₀ t < x → x < X₁ t →
        partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
          partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
        X₁ t = c₁ + ∫ τ in (0 : ℝ)..t,
          ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
            partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3)) ∧
      (∀ t, 0 < t →
        Ψ (X₁ t) t =
          (-(2 / σ) * (deriv w_m t / w_m t) +
            (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
          volume 0 t ∧
        h t * v t =
          (h t * ε + (σ / 2) * X₀ t) * w_m 0 *
            Real.exp (∫ τ in (0 : ℝ)..t,
              ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
          σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
        X₀ t = c₀ + ∫ τ in (0 : ℝ)..t,
          (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
            σ * X₀ τ / Ψ (X₀ τ) τ)) := Iff.rfl

/-- Solution predicate for `(P_3^*)` (`main.tex:586-595`), replacing (8d) by `(8d)^*`. -/
def IsProblemP3StarSolution (ε σ : ℝ) (h L v w_m : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  IsProblemP3StarSolutionWithInit 0 0 ε σ h L v w_m Ψ X₀ X₁

theorem isProblemP3StarSolution_iff {ε σ : ℝ} {h L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3StarSolution ε σ h L v w_m Ψ X₀ X₁ ↔
      IsProblemP3StarSolutionWithInit 0 0 ε σ h L v w_m Ψ X₀ X₁ := Iff.rfl

/-- Core predicate for `(P_4^*)` (`main.tex:591-595`) parameterized by initial shifts `(c₀, c₁)`
and the boundary factor `expArg` inside `(13d)^*` (to distinguish the consistent `τ` variable
from the literal printed `t` typo at `main.tex:592`). -/
def IsProblemP4StarCore (c₀ c₁ ε σ m : ℝ) (h L v w_m : ℝ → ℝ)
    (expArg : (ℝ → ℝ) → ℝ → ℝ → ℝ)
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
    IntervalIntegrable (fun τ ↦ σ ^ 2 * (Real.exp (m * expArg Y₀ t τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)) volume 0 t ∧
    h t * v t =
      (h t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) * w_m 0 *
        Real.exp (∫ τ in (0 : ℝ)..t,
          (σ ^ 2 * (Real.exp (m * expArg Y₀ t τ) - 1) ^ 2 / (4 * m ^ 2) -
            σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)))) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ Real.exp (m * Y₀ τ) *
      (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
        (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3)) volume 0 t ∧
    0 < 1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t) ∧
    Y₀ t = Real.log (1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t)) / m)

theorem isProblemP4StarCore_iff {c₀ c₁ ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {expArg : (ℝ → ℝ) → ℝ → ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4StarCore c₀ c₁ ε σ m h L v w_m expArg θ Y₀ Y₁ ↔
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
        IntervalIntegrable (fun τ ↦
          σ ^ 2 * (Real.exp (m * expArg Y₀ t τ) - 1) ^ 2 / (4 * m ^ 2) -
            σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)) volume 0 t ∧
        h t * v t =
          (h t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) * w_m 0 *
            Real.exp (∫ τ in (0 : ℝ)..t,
              (σ ^ 2 * (Real.exp (m * expArg Y₀ t τ) - 1) ^ 2 / (4 * m ^ 2) -
                σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)))) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ Real.exp (m * Y₀ τ) *
          (σ * (Real.exp (m * Y₀ τ) - 1) / (m * θ (Y₀ τ) τ) +
            (partialSpace θ (Y₀ τ) τ - m * θ (Y₀ τ) τ) / (θ (Y₀ τ) τ) ^ 3)) volume 0 t ∧
        0 < 1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t) ∧
        Y₀ t = Real.log (1 + m * (c₀ + expSourceIntegralI0 σ m θ Y₀ t)) / m) := Iff.rfl

/-- Solution predicate for `(P_4^*)` with initial boundary shifts `(c₀, c₁)`. -/
def IsProblemP4StarSolutionWithInit (c₀ c₁ ε σ m : ℝ) (h L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4StarCore c₀ c₁ ε σ m h L v w_m (fun Y _ τ ↦ Y τ) θ Y₀ Y₁

theorem isProblemP4StarSolutionWithInit_iff {c₀ c₁ ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4StarSolutionWithInit c₀ c₁ ε σ m h L v w_m θ Y₀ Y₁ ↔
      IsProblemP4StarCore c₀ c₁ ε σ m h L v w_m (fun Y _ τ ↦ Y τ) θ Y₀ Y₁ := Iff.rfl

/-- Solution predicate for `(P_4^*)` (`main.tex:591-595`), replacing (13d) by `(13d)^*` with the
consistent integration variable `τ`. -/
def IsProblemP4StarSolution (ε σ m : ℝ) (h L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4StarCore 0 0 ε σ m h L v w_m (fun Y _ τ ↦ Y τ) θ Y₀ Y₁

theorem isProblemP4StarSolution_iff {ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4StarSolution ε σ m h L v w_m θ Y₀ Y₁ ↔
      IsProblemP4StarCore 0 0 ε σ m h L v w_m (fun Y _ τ ↦ Y τ) θ Y₀ Y₁ := Iff.rfl

/-- Literal printed predicate for `(P_4^*)` at `main.tex:592`, where the integrand inside
`∫_0^t ... dτ` evaluates `exp(m Y₀(t)) - 1` at the outer variable `t`. -/
def IsProblemP4StarPrintedSolution (ε σ m : ℝ) (h L v w_m : ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ) : Prop :=
  IsProblemP4StarCore 0 0 ε σ m h L v w_m (fun Y t _ ↦ Y t) θ Y₀ Y₁

theorem isProblemP4StarPrintedSolution_iff {ε σ m : ℝ} {h L v w_m : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ} {Y₀ Y₁ : ℝ → ℝ} :
    IsProblemP4StarPrintedSolution ε σ m h L v w_m θ Y₀ Y₁ ↔
      IsProblemP4StarCore 0 0 ε σ m h L v w_m (fun Y t _ ↦ Y t) θ Y₀ Y₁ := Iff.rfl

/-! ### Section 3: Similarity Reductions and Explicit Solutions (`main.tex:637-793`) -/

/-- Particular latent-heat function `L(t) = L_0 * √t` in (20) (`\label{p_cond}`, `main.tex:642`). -/
def specialLatentHeat (L₀ t : ℝ) : ℝ := L₀ * Real.sqrt t

theorem specialLatentHeat_def (L₀ : ℝ) :
    specialLatentHeat L₀ = fun t ↦ L₀ * Real.sqrt t := by rfl

theorem specialLatentHeat_apply (L₀ t : ℝ) :
    specialLatentHeat L₀ t = L₀ * Real.sqrt t := by rfl

/-- Particular fixed-face function `v(t) = 2 * v_0 * √t` in (20) (`main.tex:642`). -/
def specialFixedFaceTemp (v₀ t : ℝ) : ℝ := 2 * v₀ * Real.sqrt t

theorem specialFixedFaceTemp_def (v₀ : ℝ) :
    specialFixedFaceTemp v₀ = fun t ↦ 2 * v₀ * Real.sqrt t := by rfl

theorem specialFixedFaceTemp_apply (v₀ t : ℝ) :
    specialFixedFaceTemp v₀ t = 2 * v₀ * Real.sqrt t := by rfl

/-- Particular heat-transfer coefficient `h(t) = h_0 / √t` in (20) (`main.tex:642`). -/
def specialHeatTransfer (h₀ t : ℝ) : ℝ := h₀ / Real.sqrt t

theorem specialHeatTransfer_def (h₀ : ℝ) :
    specialHeatTransfer h₀ = fun t ↦ h₀ / Real.sqrt t := by rfl

theorem specialHeatTransfer_apply (h₀ t : ℝ) :
    specialHeatTransfer h₀ t = h₀ / Real.sqrt t := by rfl

/-- Particular phase-change temperature `w_m(t) = 2 * w_{m_0} * √t` in (20) (`main.tex:642`). -/
def specialMeltingTemp (w_m₀ t : ℝ) : ℝ := 2 * w_m₀ * Real.sqrt t

theorem specialMeltingTemp_def (w_m₀ : ℝ) :
    specialMeltingTemp w_m₀ = fun t ↦ 2 * w_m₀ * Real.sqrt t := by rfl

theorem specialMeltingTemp_apply (w_m₀ t : ℝ) :
    specialMeltingTemp w_m₀ t = 2 * w_m₀ * Real.sqrt t := by rfl

/-- Similarity variable `η(z, t) = z / (2 * √t)` in (23) (`\label{T-t}`, `main.tex:673`). -/
def similarityEta (z t : ℝ) : ℝ := z / (2 * Real.sqrt t)

theorem similarityEta_def :
    similarityEta = fun z t ↦ z / (2 * Real.sqrt t) := by rfl

theorem similarityEta_apply (z t : ℝ) :
    similarityEta z t = z / (2 * Real.sqrt t) := by rfl

/-- First fundamental solution `Φ(η) = exp(-η^2) + √π * η * erf(η)` of the similarity ODE
`T''(η) + 2 * η * T'(η) - 2 * T(η) = 0` (`\label{T_sol}`, `main.tex:706`). -/
def similarityBasisPhi (η : ℝ) : ℝ :=
  Real.exp (-η ^ 2) + Real.sqrt Real.pi * η * erf η

theorem similarityBasisPhi_def :
    similarityBasisPhi = fun η ↦ Real.exp (-η ^ 2) + Real.sqrt Real.pi * η * erf η := by rfl

theorem similarityBasisPhi_apply (η : ℝ) :
    similarityBasisPhi η = Real.exp (-η ^ 2) + Real.sqrt Real.pi * η * erf η := by rfl

/-- General solution `T(η) = A * Φ(η) + B * η` of the similarity ODE (`\label{T_sol}`,
`\label{T_sol_CD}`, `main.tex:706, 764`). -/
def similarityFuncT (A B η : ℝ) : ℝ := A * similarityBasisPhi η + B * η

theorem similarityFuncT_def (A B : ℝ) :
    similarityFuncT A B = fun η ↦ A * similarityBasisPhi η + B * η := by rfl

theorem similarityFuncT_apply (A B η : ℝ) :
    similarityFuncT A B η = A * similarityBasisPhi η + B * η := by rfl

/-- Solution predicate for the Dirichlet similarity ODE boundary-value problem (25a)–(25d)
(`\label{T-dir-prob}`, `main.tex:696-702`). -/
def IsDirichletSimilarityODESolution (L₀ v₀ w_m₀ : ℝ) (T : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧
  (∀ η, 0 < η → η < γ → deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0) ∧
  deriv T γ = -L₀ * γ ∧
  T γ = w_m₀ ∧
  T 0 = v₀

theorem isDirichletSimilarityODESolution_iff {L₀ v₀ w_m₀ : ℝ} {T : ℝ → ℝ} {γ : ℝ} :
    IsDirichletSimilarityODESolution L₀ v₀ w_m₀ T γ ↔
      0 < γ ∧
      (∀ η, 0 < η → η < γ → deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0) ∧
      deriv T γ = -L₀ * γ ∧
      T γ = w_m₀ ∧
      T 0 = v₀ := Iff.rfl

/-- Left-hand side `G(γ) = v_0 * exp(-γ^2)` of (27) (`\label{gamma}`, `main.tex:665, 712`). -/
def dirichletGammaG (v₀ γ : ℝ) : ℝ := v₀ * Real.exp (-γ ^ 2)

theorem dirichletGammaG_def (v₀ : ℝ) :
    dirichletGammaG v₀ = fun γ ↦ v₀ * Real.exp (-γ ^ 2) := by rfl

theorem dirichletGammaG_apply (v₀ γ : ℝ) :
    dirichletGammaG v₀ γ = v₀ * Real.exp (-γ ^ 2) := by rfl

/-- Right-hand side `F(γ) = L_0 * γ^2 + w_{m_0}` of (27) (`\label{gamma}`, `main.tex:665, 712`). -/
def dirichletGammaF (L₀ w_m₀ γ : ℝ) : ℝ := L₀ * γ ^ 2 + w_m₀

theorem dirichletGammaF_def (L₀ w_m₀ : ℝ) :
    dirichletGammaF L₀ w_m₀ = fun γ ↦ L₀ * γ ^ 2 + w_m₀ := by rfl

theorem dirichletGammaF_apply (L₀ w_m₀ γ : ℝ) :
    dirichletGammaF L₀ w_m₀ γ = L₀ * γ ^ 2 + w_m₀ := by rfl

/-- Explicit temperature field `w(z, t)` of the Dirichlet similarity solution (`\label{w_solution}`,
`main.tex:661`). -/
def dirichletSimilarityW (v₀ L₀ γ z t : ℝ) : ℝ :=
  2 * v₀ * Real.sqrt t * Real.exp (-z ^ 2 / (4 * t)) +
    v₀ * z * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) -
    L₀ * z * γ -
    v₀ * z * Real.sqrt Real.pi * erf γ

theorem dirichletSimilarityW_def (v₀ L₀ γ : ℝ) :
    dirichletSimilarityW v₀ L₀ γ =
      fun z t ↦
        2 * v₀ * Real.sqrt t * Real.exp (-z ^ 2 / (4 * t)) +
          v₀ * z * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) -
          L₀ * z * γ -
          v₀ * z * Real.sqrt Real.pi * erf γ := by rfl

theorem dirichletSimilarityW_apply (v₀ L₀ γ z t : ℝ) :
    dirichletSimilarityW v₀ L₀ γ z t =
      2 * v₀ * Real.sqrt t * Real.exp (-z ^ 2 / (4 * t)) +
        v₀ * z * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) -
        L₀ * z * γ -
        v₀ * z * Real.sqrt Real.pi * erf γ := by rfl

/-- Explicit free boundary `s(t) = 2 * γ * √t` (`\label{frontera_p_solution}`, `main.tex:662`). -/
def dirichletSimilarityS (γ t : ℝ) : ℝ := 2 * γ * Real.sqrt t

theorem dirichletSimilarityS_def (γ : ℝ) :
    dirichletSimilarityS γ = fun t ↦ 2 * γ * Real.sqrt t := by rfl

theorem dirichletSimilarityS_apply (γ t : ℝ) :
    dirichletSimilarityS γ t = 2 * γ * Real.sqrt t := by rfl

/-- Solution predicate for the Robin-Neumann similarity ODE problem (28a)–(28d)
(`main.tex:754-761`). -/
def IsRobinNeumannSimilarityODESolution (ε L₀ v₀ h₀ w_m₀ : ℝ) (T : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧
  (∀ η, 0 < η → η < γ → deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0) ∧
  deriv T γ = -L₀ * γ ∧
  T γ = w_m₀ ∧
  deriv T 0 = 2 * h₀ * (ε * T 0 - v₀)

theorem isRobinNeumannSimilarityODESolution_iff
    {ε L₀ v₀ h₀ w_m₀ : ℝ} {T : ℝ → ℝ} {γ : ℝ} :
    IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ T γ ↔
      0 < γ ∧
      (∀ η, 0 < η → η < γ → deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0) ∧
      deriv T γ = -L₀ * γ ∧
      T γ = w_m₀ ∧
      deriv T 0 = 2 * h₀ * (ε * T 0 - v₀) := Iff.rfl

/-- Left-hand side `G(γ) = (2 v_0 h_0 - L_0 γ) exp(-γ^2)` of (30) (`\label{gamma_convec}`,
`main.tex:749, 773`). -/
def robinNeumannGammaG (v₀ h₀ L₀ γ : ℝ) : ℝ :=
  (2 * v₀ * h₀ - L₀ * γ) * Real.exp (-γ ^ 2)

theorem robinNeumannGammaG_def (v₀ h₀ L₀ : ℝ) :
    robinNeumannGammaG v₀ h₀ L₀ = fun γ ↦ (2 * v₀ * h₀ - L₀ * γ) * Real.exp (-γ ^ 2) := by rfl

theorem robinNeumannGammaG_apply (v₀ h₀ L₀ γ : ℝ) :
    robinNeumannGammaG v₀ h₀ L₀ γ = (2 * v₀ * h₀ - L₀ * γ) * Real.exp (-γ ^ 2) := by rfl

/-- Right-hand side `F(γ) = (w_{m_0} + L_0 γ^2)(√π erf(γ) + 2 h_0 ε)` of (30)
(`main.tex:749, 773`). -/
def robinNeumannGammaF (w_m₀ L₀ h₀ ε γ : ℝ) : ℝ :=
  (w_m₀ + L₀ * γ ^ 2) * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)

theorem robinNeumannGammaF_def (w_m₀ L₀ h₀ ε : ℝ) :
    robinNeumannGammaF w_m₀ L₀ h₀ ε =
      fun γ ↦ (w_m₀ + L₀ * γ ^ 2) * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

theorem robinNeumannGammaF_apply (w_m₀ L₀ h₀ ε γ : ℝ) :
    robinNeumannGammaF w_m₀ L₀ h₀ ε γ =
      (w_m₀ + L₀ * γ ^ 2) * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

/-- Coefficient `C` in the proof of Theorem 3.3 (`main.tex:768`). -/
def robinNeumannCoeffC (v₀ h₀ L₀ ε γ : ℝ) : ℝ :=
  (2 * h₀ * v₀ - L₀ * γ) / (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)

theorem robinNeumannCoeffC_def (v₀ h₀ L₀ ε : ℝ) :
    robinNeumannCoeffC v₀ h₀ L₀ ε =
      fun γ ↦ (2 * h₀ * v₀ - L₀ * γ) / (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

theorem robinNeumannCoeffC_apply (v₀ h₀ L₀ ε γ : ℝ) :
    robinNeumannCoeffC v₀ h₀ L₀ ε γ =
      (2 * h₀ * v₀ - L₀ * γ) / (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

/-- Coefficient `D` in the proof of Theorem 3.3 (`main.tex:768`). -/
def robinNeumannCoeffD (v₀ h₀ L₀ ε γ : ℝ) : ℝ :=
  -(2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
    (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)

theorem robinNeumannCoeffD_def (v₀ h₀ L₀ ε : ℝ) :
    robinNeumannCoeffD v₀ h₀ L₀ ε =
      fun γ ↦ -(2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
        (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

theorem robinNeumannCoeffD_apply (v₀ h₀ L₀ ε γ : ℝ) :
    robinNeumannCoeffD v₀ h₀ L₀ ε γ =
      -(2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
        (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by rfl

/-- Explicit temperature field `w^ε(z, t)` of the Robin-Neumann similarity solution
(`\label{w_conv_solution}`, `main.tex:745`). -/
def robinNeumannSimilarityW (v₀ h₀ L₀ ε γ z t : ℝ) : ℝ :=
  (2 * Real.sqrt t * (2 * h₀ * v₀ - L₀ * γ) /
      (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) *
    (Real.exp (-z ^ 2 / (4 * t)) +
      (z * Real.sqrt Real.pi / (2 * Real.sqrt t)) * erf (z / (2 * Real.sqrt t))) -
  z * ((2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
      (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε))

theorem robinNeumannSimilarityW_def (v₀ h₀ L₀ ε γ : ℝ) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ =
      fun z t ↦
        (2 * Real.sqrt t * (2 * h₀ * v₀ - L₀ * γ) /
            (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) *
          (Real.exp (-z ^ 2 / (4 * t)) +
            (z * Real.sqrt Real.pi / (2 * Real.sqrt t)) * erf (z / (2 * Real.sqrt t))) -
        z * ((2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
            (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) := by rfl

theorem robinNeumannSimilarityW_apply (v₀ h₀ L₀ ε γ z t : ℝ) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t =
      (2 * Real.sqrt t * (2 * h₀ * v₀ - L₀ * γ) /
          (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) *
        (Real.exp (-z ^ 2 / (4 * t)) +
          (z * Real.sqrt Real.pi / (2 * Real.sqrt t)) * erf (z / (2 * Real.sqrt t))) -
      z * ((2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
          (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) := by rfl

/-- Explicit free boundary `s^ε(t) = 2 * γ^ε * √t` (`\label{frontera_p_conv_solution}`,
`main.tex:746`). -/
def robinNeumannSimilarityS (γ t : ℝ) : ℝ := 2 * γ * Real.sqrt t

theorem robinNeumannSimilarityS_def (γ : ℝ) :
    robinNeumannSimilarityS γ = fun t ↦ 2 * γ * Real.sqrt t := by rfl

theorem robinNeumannSimilarityS_apply (γ t : ℝ) :
    robinNeumannSimilarityS γ t = 2 * γ * Real.sqrt t := by rfl

/-! ### Appendix: Canonical Solitonic Reciprocal Reduction (`main.tex:804-830`) -/

/-- The third-order nonlinear evolution equation with exponential source term (A1)
(`\label{a1}`, `main.tex:808`). -/
def IsSolitonicSourceEqA1 (α β m : ℝ) (Ψ : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  partialTime Ψ x t =
    (1 / 2) * (partialSpace3 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) x t -
      partialSpace (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) x t) +
    α * Real.exp (m * x) + β * Real.exp (-m * x)

theorem isSolitonicSourceEqA1_iff {α β m : ℝ} {Ψ : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsSolitonicSourceEqA1 α β m Ψ x t ↔
      partialTime Ψ x t =
        (1 / 2) * (partialSpace3 (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) x t -
          partialSpace (fun ξ τ ↦ (Ψ ξ τ) ^ (-2 : ℤ)) x t) +
        α * Real.exp (m * x) + β * Real.exp (-m * x) := Iff.rfl

/-- The reciprocal system (A4) (`main.tex:820`) for `x(y, t)` and `ρ(y, t)`. -/
def IsSolitonicReciprocalSystemA4 (α β m : ℝ) (x ρ : ℝ → ℝ → ℝ) (y t : ℝ) : Prop :=
  partialSpace x y t = ρ y t ∧
  partialTime x y t =
    -partialSpace2 ρ y t + (1 / 2) * (ρ y t) ^ 3 -
      ρ y t * ((α / m) * Real.exp (m * x y t) - (β / m) * Real.exp (-m * x y t))

theorem isSolitonicReciprocalSystemA4_iff {α β m : ℝ} {x ρ : ℝ → ℝ → ℝ} {y t : ℝ} :
    IsSolitonicReciprocalSystemA4 α β m x ρ y t ↔
      partialSpace x y t = ρ y t ∧
      partialTime x y t =
        -partialSpace2 ρ y t + (1 / 2) * (ρ y t) ^ 3 -
          ρ y t * ((α / m) * Real.exp (m * x y t) - (β / m) * Real.exp (-m * x y t)) := Iff.rfl

/-- The time-reversed (`t ↦ -t`) third-order evolution equation (A5) (`main.tex:824`). -/
def IsSolitonicM2KdVEqA5 (α β m : ℝ) (x : ℝ → ℝ → ℝ) (y t : ℝ) : Prop :=
  partialTime x y t =
    partialSpace3 x y t - (1 / 2) * (partialSpace x y t) ^ 3 +
      partialSpace x y t * ((α / m) * Real.exp (m * x y t) - (β / m) * Real.exp (-m * x y t))

theorem isSolitonicM2KdVEqA5_iff {α β m : ℝ} {x : ℝ → ℝ → ℝ} {y t : ℝ} :
    IsSolitonicM2KdVEqA5 α β m x y t ↔
      partialTime x y t =
        partialSpace3 x y t - (1 / 2) * (partialSpace x y t) ^ 3 +
          partialSpace x y t *
            ((α / m) * Real.exp (m * x y t) - (β / m) * Real.exp (-m * x y t)) := Iff.rfl

/-- The canonical defocusing mKdV equation `v_t = v_{yyy} - (3 / 2) * v^2 * v_y` for
`v = x_y` (`main.tex:829`). -/
def IsCanonicalMKdVEq (v : ℝ → ℝ → ℝ) (y t : ℝ) : Prop :=
  partialTime v y t = partialSpace3 v y t - (3 / 2) * (v y t) ^ 2 * partialSpace v y t

theorem isCanonicalMKdVEq_iff {v : ℝ → ℝ → ℝ} {y t : ℝ} :
    IsCanonicalMKdVEq v y t ↔
      partialTime v y t =
        partialSpace3 v y t - (3 / 2) * (v y t) ^ 2 * partialSpace v y t := Iff.rfl

end Papers.arxiv_2501_08746
