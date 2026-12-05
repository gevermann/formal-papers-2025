module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2502_19878.PlantAndPKPD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulse Modulation Conditions, Piecewise-Affine Laws, and Switching Manifolds

This module formalizes the composite frequency and amplitude modulation functions, standing
regularity and monotonicity conditions **C1--C3**, saturated piecewise-affine modulation laws,
and concentration-space switching manifolds from Sections II, III, IV, V, and VI of Medvedev,
Proskurnikov, and Zhusubaliyev (`arXiv:2502.19878v1`), together with formal counterexamples and
repaired theorems for two statement discrepancies in Sections IV and V.

## Main declarations

- **Composite modulation and conditions C1--C3**:
  - `Papers.«arxiv-2502.19878».compositeModulation`,
    `Papers.«arxiv-2502.19878».IsMonotoneOnNonneg`,
    `Papers.«arxiv-2502.19878».IsContinuousMonotoneModulation`,
    `Papers.«arxiv-2502.19878».IsNegativeFeedbackModulation`,
    `Papers.«arxiv-2502.19878».IsBoundedPositiveModulation`,
    `Papers.«arxiv-2502.19878».IsBoundedModulationPair`,
    `Papers.«arxiv-2502.19878».IsNegativeFeedbackModulation.isMonotoneOnNonneg`.
- **Saturated piecewise-affine modulation and Section IV continuity vs. corner regularity**:
  - `Papers.«arxiv-2502.19878».pwaPhi`, `Papers.«arxiv-2502.19878».pwaF`,
    `Papers.«arxiv-2502.19878».pwaPhi_eq_max_min`,
    `Papers.«arxiv-2502.19878».pwaF_eq_max_min`,
    `Papers.«arxiv-2502.19878».continuous_pwaPhi`,
    `Papers.«arxiv-2502.19878».continuous_pwaF`,
    `Papers.«arxiv-2502.19878».antitone_pwaPhi`,
    `Papers.«arxiv-2502.19878».monotone_pwaF`,
    `Papers.«arxiv-2502.19878».pwa_hill_modulation_conditions`.
  - Section IV nominal design constants (`designPhi1`, `designPhi2`, `designF1`, `designF2`,
    `designK1`, `designK2`, `designK3`, `designK4`, `designCompositePhi`, `designCompositeF`) and
    `Papers.«arxiv-2502.19878».design_modulation_c1_c2_c3`.
  - Lipschitz continuity, piecewise derivatives, unsaturated chain rule, and corner
    non-differentiability: `Papers.«arxiv-2502.19878».lipschitzWith_pwaPhi`,
    `Papers.«arxiv-2502.19878».lipschitzWith_pwaF`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaPhi_unsaturated`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaF_unsaturated`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaPhi_lower_sat`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaPhi_upper_sat`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaF_lower_sat`,
    `Papers.«arxiv-2502.19878».hasDerivAt_pwaF_upper_sat`,
    `Papers.«arxiv-2502.19878».hasDerivAt_compositeModulation_pwaPhi`,
    `Papers.«arxiv-2502.19878».hasDerivAt_compositeModulation_pwaF`,
    `Papers.«arxiv-2502.19878».not_differentiableAt_pwaPhi_left_corner`,
    `Papers.«arxiv-2502.19878».not_differentiableAt_pwaPhi_right_corner`,
    `Papers.«arxiv-2502.19878».not_differentiableAt_pwaF_left_corner`,
    `Papers.«arxiv-2502.19878».not_differentiableAt_pwaF_right_corner`.
- **Switching manifolds and Section V piecewise branch formulas**:
  - `Papers.«arxiv-2502.19878».switchingRadicand`,
    `Papers.«arxiv-2502.19878».switchingThreshold`, and Section V/VI bifurcation parameters
    (`bifPhi1`, `bifPhi2`, `bifF1`, `bifF2`, `bifK1`, `bifK2`, `bifK3`, `bifK4`).
  - Repaired piecewise switching characterizations:
    `Papers.«arxiv-2502.19878».pwaPhi_hillOutput_single_sat`,
    `Papers.«arxiv-2502.19878».pwaPhi_hillOutput_double_sat`,
    `Papers.«arxiv-2502.19878».pwaF_hillOutput_upper_sat`,
    `Papers.«arxiv-2502.19878».pwaF_hillOutput_double_sat`.
  - Section V parameter witnesses refuting the literal branch formula for `F(x₃)`:
    `Papers.«arxiv-2502.19878».switchingRadicand_bif_F_left_neg`,
    `Papers.«arxiv-2502.19878».switchingRadicand_bif_Phi_right_neg`,
    `Papers.«arxiv-2502.19878».bif_F_gt_bifK3_gt_bifF1`,
    `Papers.«arxiv-2502.19878».bif_Phi_lt_bifK1_lt_bifPhi2`,
    `Papers.«arxiv-2502.19878».three_lt_bif_cRF`,
    `Papers.«arxiv-2502.19878».bif_F_at_one_eq_bifF2`,
    `Papers.«arxiv-2502.19878».bif_cLPhi_lt_twenty`,
    `Papers.«arxiv-2502.19878».bif_F_at_twenty_mem_Ioo`.

## Source correspondence

- `EMBC25.tex`, Sections II and III:
  - Composite modulation (lines 133--135) and conditions **C1--C3** (`\label{eq:mod_bounds}`,
    lines 193--200): `compositeModulation`, `IsMonotoneOnNonneg`,
    `IsContinuousMonotoneModulation`, `IsNegativeFeedbackModulation`,
    `IsBoundedPositiveModulation`, `IsBoundedModulationPair`.
- `EMBC25.tex`, Section `\label{sec:design}`:
  - `\label{eq:affine_Phi}`, `\label{eq:affine_F}` (lines 274--286): `pwaPhi`, `pwaF`,
    `pwaPhi_eq_max_min`, `pwaF_eq_max_min`, `continuous_pwaPhi`, `continuous_pwaF`,
    `pwa_hill_modulation_conditions`, `design_modulation_c1_c2_c3`, `lipschitzWith_pwaPhi`,
    `lipschitzWith_pwaF`, `not_differentiableAt_pwaPhi_left_corner`,
    `not_differentiableAt_pwaPhi_right_corner`, `not_differentiableAt_pwaF_left_corner`,
    `not_differentiableAt_pwaF_right_corner`.
  - `\label{eq:F_prime_Phi_prime}` and nominal design parameters (lines 312--336):
    `hasDerivAt_compositeModulation_pwaPhi`, `hasDerivAt_compositeModulation_pwaF`,
    `deriv_compositeModulation_pwaPhi`, `deriv_compositeModulation_pwaF`, `designPhi1`,
    `designPhi2`, `designF1`, `designF2`, `designK1`, `designK2`, `designK3`, `designK4`.
- `EMBC25.tex`, Section V and Figure `\label{f11}` (lines 384--420,
  484--486, 553): `switchingRadicand`, `switchingThreshold`, `bifPhi1`, `bifPhi2`, `bifF1`,
  `bifF2`, `bifK1`, `bifK2`, `bifK3`, `bifK4`, `pwaPhi_hillOutput_single_sat`,
  `pwaPhi_hillOutput_double_sat`, `pwaF_hillOutput_upper_sat`, `pwaF_hillOutput_double_sat`.

## Formalization notes

1. **Continuity vs. piecewise smoothness of `(19)`--`(20)` (Section IV, line 286)**:
   Line 286 remarks that `"modulation functions \eqref{eq:affine_Phi}, \eqref{eq:affine_F} are not
   continuous, i.e. do not comply with {\bf C1}"`. Because the affine segment matches `Φ₁`
   (resp. `F₁`) and `Φ₂` (resp. `F₂`) at the saturation boundaries whenever `Φ₁ ≤ Φ₂` (resp.
   `F₁ ≤ F₂`), both `pwaPhi` and `pwaF` are globally continuous and Lipschitz on `ℝ`, and their
   Hill compositions satisfy **all three** conditions **C1**, **C2**, and **C3** on `[0, ∞)` — in
   particular on the Section IV nominal design parameters (`design_modulation_c1_c2_c3`). What
   fails at the two saturation kinks `(Φᵢ - k₁) / k₂` and `(Fᵢ - k₃) / k₄` (when `Φ₁ < Φ₂`,
   `k₂ ≠ 0`, `F₁ < F₂`, `k₄ ≠ 0`) is **differentiability** (`C¹` smoothness), causing derivative
   jumps across switching manifolds (`not_differentiableAt_pwaPhi_left_corner`, etc.).
2. **Branch order, negative radicands, and threshold typo in `F(x₃)` (Section V, lines 397--420)**:
   Because `k₄ > 0` and the Hill function `φ(x₃)` strictly decreases on `[0, ∞)`, the unsaturated
   expression `k₄ φ(x₃) + k₃` strictly *decreases* with `x₃`, so `F(x₃)` saturates at `F₂` (not
   `F₁`) for small `x₃ ≤ c_R^F` and (when `k₃ < F₁`) at `F₁` (not `F₂`) for large `x₃ ≥ c_L^F >
   c_R^F`; moreover line 405 prints `x_{3,n} > c_R^Φ` instead of `c_L^F`. On the Section V /
   Figure 5 parameters (`k₃ = 294.7817 > 150 = F₁`, `k₁ = 40.87311 < 50 = Φ₂`), the radicands of
   `c_L^F` and `c_R^Φ` are strictly negative (`switchingRadicand_bif_F_left_neg`,
   `switchingRadicand_bif_Phi_right_neg`), at `x₃ = 1 ∈ (0, c_R^F)` the true composite modulation
   equals `F₂ = 400 ≠ 150 = F₁` (`bif_F_at_one_eq_bifF2`), and at `x₃ = 20 > c_L^Φ` it lies
   strictly inside `(F₁, F₂)` rather than equaling `F₂` (`bif_F_at_twenty_mem_Ioo`). Both single-
   and double-saturation regimes are proved in repaired form (`pwaPhi_hillOutput_single_sat`,
   `pwaPhi_hillOutput_double_sat`, `pwaF_hillOutput_upper_sat`, `pwaF_hillOutput_double_sat`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Composite modulation and conditions C1--C3 -/

/-- Composition `barM ∘ φ` expressing a pulse-modulation law in terms of the linear output `ȳ`
via the static Wiener readout `y = φ(ȳ)`. -/
def compositeModulation (barM φ : ℝ → ℝ) : ℝ → ℝ :=
  barM ∘ φ

/-- Definitional expansion of `compositeModulation`. -/
theorem compositeModulation_def (barM φ : ℝ → ℝ) :
    compositeModulation barM φ = barM ∘ φ :=
  rfl

@[simp, grind =]
theorem compositeModulation_apply (barM φ : ℝ → ℝ) (z : ℝ) :
    compositeModulation barM φ z = barM (φ z) :=
  rfl

/-- A real function `g` is monotonic (either non-decreasing or non-increasing) on `[0, ∞)`. -/
def IsMonotoneOnNonneg (g : ℝ → ℝ) : Prop :=
  MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0)

/-- Definitional expansion of `IsMonotoneOnNonneg`. -/
theorem isMonotoneOnNonneg_def (g : ℝ → ℝ) :
    IsMonotoneOnNonneg g ↔ MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0) :=
  Iff.rfl

@[simp, grind =]
theorem isMonotoneOnNonneg_iff {g : ℝ → ℝ} :
    IsMonotoneOnNonneg g ↔ MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0) :=
  Iff.rfl

/-- Standing condition **C1**: both composite modulation functions `F` and `Φ` are continuous and
monotonic on `[0, ∞)`. -/
def IsContinuousMonotoneModulation (F Φ : ℝ → ℝ) : Prop :=
  ContinuousOn F (Set.Ici 0) ∧ ContinuousOn Φ (Set.Ici 0) ∧
    IsMonotoneOnNonneg F ∧ IsMonotoneOnNonneg Φ

/-- Definitional expansion of `IsContinuousMonotoneModulation`. -/
theorem isContinuousMonotoneModulation_def (F Φ : ℝ → ℝ) :
    IsContinuousMonotoneModulation F Φ ↔
      ContinuousOn F (Set.Ici 0) ∧ ContinuousOn Φ (Set.Ici 0) ∧
        IsMonotoneOnNonneg F ∧ IsMonotoneOnNonneg Φ :=
  Iff.rfl

@[simp, grind =]
theorem isContinuousMonotoneModulation_iff {F Φ : ℝ → ℝ} :
    IsContinuousMonotoneModulation F Φ ↔
      ContinuousOn F (Set.Ici 0) ∧ ContinuousOn Φ (Set.Ici 0) ∧
        IsMonotoneOnNonneg F ∧ IsMonotoneOnNonneg Φ :=
  Iff.rfl

/-- Standing condition **C2** (negative-feedback polarity): on `[0, ∞)`, the amplitude modulation
`F` is non-increasing (`AntitoneOn`) and the frequency/interval modulation `Φ` is non-decreasing
(`MonotoneOn`). -/
def IsNegativeFeedbackModulation (F Φ : ℝ → ℝ) : Prop :=
  AntitoneOn F (Set.Ici 0) ∧ MonotoneOn Φ (Set.Ici 0)

/-- Definitional expansion of `IsNegativeFeedbackModulation`. -/
theorem isNegativeFeedbackModulation_def (F Φ : ℝ → ℝ) :
    IsNegativeFeedbackModulation F Φ ↔
      AntitoneOn F (Set.Ici 0) ∧ MonotoneOn Φ (Set.Ici 0) :=
  Iff.rfl

@[simp, grind =]
theorem isNegativeFeedbackModulation_iff {F Φ : ℝ → ℝ} :
    IsNegativeFeedbackModulation F Φ ↔
      AntitoneOn F (Set.Ici 0) ∧ MonotoneOn Φ (Set.Ici 0) :=
  Iff.rfl

/-- Negative-feedback polarity (**C2**) implies monotonicity on `[0, ∞)` for both `F` and `Φ`. -/
theorem IsNegativeFeedbackModulation.isMonotoneOnNonneg {F Φ : ℝ → ℝ}
    (h : IsNegativeFeedbackModulation F Φ) :
    IsMonotoneOnNonneg F ∧ IsMonotoneOnNonneg Φ :=
  ⟨Or.inr h.1, Or.inl h.2⟩

/-- Combining continuity on `[0, ∞)` with **C2** yields **C1**. -/
theorem IsNegativeFeedbackModulation.isContinuousMonotoneModulation {F Φ : ℝ → ℝ}
    (h : IsNegativeFeedbackModulation F Φ)
    (hF : ContinuousOn F (Set.Ici 0)) (hΦ : ContinuousOn Φ (Set.Ici 0)) :
    IsContinuousMonotoneModulation F Φ :=
  ⟨hF, hΦ, Or.inr h.1, Or.inl h.2⟩

/-- Standing condition **C3** with explicit positive lower and upper bounds
`0 < Φ₁ ≤ Φ(z) ≤ Φ₂` and `0 < F₁ ≤ F(z) ≤ F₂` on `[0, ∞)`. -/
def IsBoundedPositiveModulation (F Φ : ℝ → ℝ) (F₁ F₂ Φ₁ Φ₂ : ℝ) : Prop :=
  0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
    (∀ z ≥ 0, Φ₁ ≤ Φ z ∧ Φ z ≤ Φ₂) ∧ (∀ z ≥ 0, F₁ ≤ F z ∧ F z ≤ F₂)

/-- Definitional expansion of `IsBoundedPositiveModulation`. -/
theorem isBoundedPositiveModulation_def (F Φ : ℝ → ℝ) (F₁ F₂ Φ₁ Φ₂ : ℝ) :
    IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ ↔
      0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
        (∀ z ≥ 0, Φ₁ ≤ Φ z ∧ Φ z ≤ Φ₂) ∧ (∀ z ≥ 0, F₁ ≤ F z ∧ F z ≤ F₂) :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedPositiveModulation_iff {F Φ : ℝ → ℝ} {F₁ F₂ Φ₁ Φ₂ : ℝ} :
    IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ ↔
      0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
        (∀ z ≥ 0, Φ₁ ≤ Φ z ∧ Φ z ≤ Φ₂) ∧ (∀ z ≥ 0, F₁ ≤ F z ∧ F z ≤ F₂) :=
  Iff.rfl

/-- Existential form of standing condition **C3**: `F` and `Φ` admit strictly positive lower and
finite upper bounds on `[0, ∞)`. -/
def IsBoundedModulationPair (F Φ : ℝ → ℝ) : Prop :=
  ∃ F₁ F₂ Φ₁ Φ₂, IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂

/-- Definitional expansion of `IsBoundedModulationPair`. -/
theorem isBoundedModulationPair_def (F Φ : ℝ → ℝ) :
    IsBoundedModulationPair F Φ ↔
      ∃ F₁ F₂ Φ₁ Φ₂, IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedModulationPair_iff {F Φ : ℝ → ℝ} :
    IsBoundedModulationPair F Φ ↔
      ∃ F₁ F₂ Φ₁ Φ₂, IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ :=
  Iff.rfl

/-- Package explicit **C3** bounds into `IsBoundedModulationPair`. -/
theorem IsBoundedPositiveModulation.isBoundedModulationPair {F Φ : ℝ → ℝ} {F₁ F₂ Φ₁ Φ₂ : ℝ}
    (h : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) :
    IsBoundedModulationPair F Φ :=
  ⟨F₁, F₂, Φ₁, Φ₂, h⟩

/-- Under **C3**, both `Φ z` and `F z` are strictly positive for every `z ≥ 0`. -/
theorem IsBoundedPositiveModulation.pos_of_nonneg {F Φ : ℝ → ℝ} {F₁ F₂ Φ₁ Φ₂ : ℝ}
    (h : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂) {z : ℝ} (hz : 0 ≤ z) :
    0 < Φ z ∧ 0 < F z :=
  ⟨h.1.trans_le (h.2.2.2.2.1 z hz).1, h.2.2.1.trans_le (h.2.2.2.2.2 z hz).1⟩

/-! ### 2. Saturated piecewise-affine modulation and Section IV regularity analysis -/

/-- Saturated piecewise-affine frequency modulation function `pwaPhi Φ₁ Φ₂ k₁ k₂ ξ`, defined
verbatim from the three-branch saturation law `(19)`. -/
noncomputable def pwaPhi (Φ₁ Φ₂ k₁ k₂ ξ : ℝ) : ℝ :=
  if Φ₂ < k₂ * ξ + k₁ then Φ₂
  else if Φ₁ ≤ k₂ * ξ + k₁ ∧ k₂ * ξ + k₁ ≤ Φ₂ then k₂ * ξ + k₁
  else Φ₁

/-- Definitional expansion of `pwaPhi`. -/
theorem pwaPhi_def (Φ₁ Φ₂ k₁ k₂ ξ : ℝ) :
    pwaPhi Φ₁ Φ₂ k₁ k₂ ξ =
      if Φ₂ < k₂ * ξ + k₁ then Φ₂
      else if Φ₁ ≤ k₂ * ξ + k₁ ∧ k₂ * ξ + k₁ ≤ Φ₂ then k₂ * ξ + k₁
      else Φ₁ :=
  rfl

/-- Saturated piecewise-affine amplitude modulation function `pwaF F₁ F₂ k₃ k₄ ξ`, defined
verbatim from the three-branch saturation law `(20)`. -/
noncomputable def pwaF (F₁ F₂ k₃ k₄ ξ : ℝ) : ℝ :=
  if k₄ * ξ + k₃ < F₁ then F₁
  else if F₁ ≤ k₄ * ξ + k₃ ∧ k₄ * ξ + k₃ ≤ F₂ then k₄ * ξ + k₃
  else F₂

/-- Definitional expansion of `pwaF`. -/
theorem pwaF_def (F₁ F₂ k₃ k₄ ξ : ℝ) :
    pwaF F₁ F₂ k₃ k₄ ξ =
      if k₄ * ξ + k₃ < F₁ then F₁
      else if F₁ ≤ k₄ * ξ + k₃ ∧ k₄ * ξ + k₃ ≤ F₂ then k₄ * ξ + k₃
      else F₂ :=
  rfl

private noncomputable def clampAffine (b₁ b₂ offset slope ξ : ℝ) : ℝ :=
  max b₁ (min b₂ (slope * ξ + offset))

/-- Whenever `Φ₁ ≤ Φ₂`, `pwaPhi Φ₁ Φ₂ k₁ k₂ ξ` coincides with the lattice clamp
`max Φ₁ (min Φ₂ (k₂ * ξ + k₁))`. -/
theorem pwaPhi_eq_max_min {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ ξ : ℝ) :
    pwaPhi Φ₁ Φ₂ k₁ k₂ ξ = max Φ₁ (min Φ₂ (k₂ * ξ + k₁)) := by
  rw [pwaPhi_def]
  split_ifs with h1 h2
  · rw [min_eq_left h1.le, max_eq_right hΦ]
  · rw [min_eq_right h2.2, max_eq_right h2.1]
  · have h1' : k₂ * ξ + k₁ ≤ Φ₂ := not_lt.mp h1
    have h2' : k₂ * ξ + k₁ < Φ₁ := not_le.mp fun hle ↦ h2 ⟨hle, h1'⟩
    rw [min_eq_right h1', max_eq_left h2'.le]

/-- Whenever `F₁ ≤ F₂`, `pwaF F₁ F₂ k₃ k₄ ξ` coincides with the lattice clamp
`max F₁ (min F₂ (k₄ * ξ + k₃))`. -/
theorem pwaF_eq_max_min {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ ξ : ℝ) :
    pwaF F₁ F₂ k₃ k₄ ξ = max F₁ (min F₂ (k₄ * ξ + k₃)) := by
  rw [pwaF_def]
  split_ifs with h1 h2
  · rw [min_eq_right (h1.le.trans hF), max_eq_left h1.le]
  · rw [min_eq_right h2.2, max_eq_right h2.1]
  · have h1' : F₁ ≤ k₄ * ξ + k₃ := not_lt.mp h1
    have h2' : F₂ < k₄ * ξ + k₃ := not_le.mp fun hle ↦ h2 ⟨h1', hle⟩
    rw [min_eq_left h2'.le, max_eq_right hF]

private lemma pwaPhi_eq_clampAffine {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ : ℝ) :
    pwaPhi Φ₁ Φ₂ k₁ k₂ = clampAffine Φ₁ Φ₂ k₁ k₂ := by
  funext ξ
  exact pwaPhi_eq_max_min hΦ k₁ k₂ ξ

private lemma pwaF_eq_clampAffine {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ : ℝ) :
    pwaF F₁ F₂ k₃ k₄ = clampAffine F₁ F₂ k₃ k₄ := by
  funext ξ
  exact pwaF_eq_max_min hF k₃ k₄ ξ

private lemma clampAffine_mem_Icc {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (offset slope ξ : ℝ) :
    b₁ ≤ clampAffine b₁ b₂ offset slope ξ ∧ clampAffine b₁ b₂ offset slope ξ ≤ b₂ :=
  ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩

/-- Pointwise saturation bounds `Φ₁ ≤ pwaPhi Φ₁ Φ₂ k₁ k₂ ξ ≤ Φ₂` when `Φ₁ ≤ Φ₂`. -/
theorem pwaPhi_mem_Icc {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ ξ : ℝ) :
    Φ₁ ≤ pwaPhi Φ₁ Φ₂ k₁ k₂ ξ ∧ pwaPhi Φ₁ Φ₂ k₁ k₂ ξ ≤ Φ₂ := by
  rw [pwaPhi_eq_clampAffine hΦ]
  exact clampAffine_mem_Icc hΦ k₁ k₂ ξ

/-- Pointwise saturation bounds `F₁ ≤ pwaF F₁ F₂ k₃ k₄ ξ ≤ F₂` when `F₁ ≤ F₂`. -/
theorem pwaF_mem_Icc {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ ξ : ℝ) :
    F₁ ≤ pwaF F₁ F₂ k₃ k₄ ξ ∧ pwaF F₁ F₂ k₃ k₄ ξ ≤ F₂ := by
  rw [pwaF_eq_clampAffine hF]
  exact clampAffine_mem_Icc hF k₃ k₄ ξ

private lemma continuous_clampAffine (b₁ b₂ offset slope : ℝ) :
    Continuous (clampAffine b₁ b₂ offset slope) :=
  continuous_const.max
    (continuous_const.min ((continuous_const.mul continuous_id).add continuous_const))

/-- For `Φ₁ ≤ Φ₂`, the saturated piecewise-affine function `pwaPhi Φ₁ Φ₂ k₁ k₂` is globally
continuous on `ℝ` (refuting the literal non-continuity remark on line 286). -/
theorem continuous_pwaPhi {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ : ℝ) :
    Continuous (pwaPhi Φ₁ Φ₂ k₁ k₂) := by
  rw [pwaPhi_eq_clampAffine hΦ]
  exact continuous_clampAffine Φ₁ Φ₂ k₁ k₂

/-- For `F₁ ≤ F₂`, the saturated piecewise-affine function `pwaF F₁ F₂ k₃ k₄` is globally
continuous on `ℝ` (refuting the literal non-continuity remark on line 286). -/
theorem continuous_pwaF {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ : ℝ) :
    Continuous (pwaF F₁ F₂ k₃ k₄) := by
  rw [pwaF_eq_clampAffine hF]
  exact continuous_clampAffine F₁ F₂ k₃ k₄

/-- When `Φ₁ ≤ Φ₂` and `k₂ ≤ 0`, `pwaPhi Φ₁ Φ₂ k₁ k₂` is globally non-increasing (`Antitone`). -/
theorem antitone_pwaPhi {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≤ 0) :
    Antitone (pwaPhi Φ₁ Φ₂ k₁ k₂) := by
  rw [pwaPhi_eq_clampAffine hΦ]
  intro x y hxy
  exact max_le_max_left Φ₁ (min_le_min_left Φ₂
    (add_le_add_left (mul_le_mul_of_nonpos_left hxy hk₂) k₁))

/-- When `F₁ ≤ F₂` and `0 ≤ k₄`, `pwaF F₁ F₂ k₃ k₄` is globally non-decreasing (`Monotone`). -/
theorem monotone_pwaF {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ : ℝ) {k₄ : ℝ} (hk₄ : 0 ≤ k₄) :
    Monotone (pwaF F₁ F₂ k₃ k₄) := by
  rw [pwaF_eq_clampAffine hF]
  intro x y hxy
  exact max_le_max_left F₁ (min_le_min_left F₂
    (add_le_add_left (mul_le_mul_of_nonneg_left hxy hk₄) k₃))

/-- **Compliance of saturated piecewise-affine Hill modulation with C1, C2, and C3**: for any
`0 < c50`, `0 < γ`, `0 < Φ₁ ≤ Φ₂`, `0 < F₁ ≤ F₂`, `k₂ ≤ 0`, and `0 ≤ k₄`, the composite modulation
pair `F = pwaF F₁ F₂ k₃ k₄ ∘ hillOutput c50 γ` and `Φ = pwaPhi Φ₁ Φ₂ k₁ k₂ ∘ hillOutput c50 γ`
satisfies **all three** standing conditions **C1**, **C2**, and **C3** on `[0, ∞)`. -/
theorem pwa_hill_modulation_conditions {c50 γ Φ₁ Φ₂ F₁ F₂ : ℝ} (k₁ : ℝ) {k₂ : ℝ}
    (k₃ : ℝ) {k₄ : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ)
    (hΦ₁ : 0 < Φ₁) (hΦ : Φ₁ ≤ Φ₂) (hF₁ : 0 < F₁) (hF : F₁ ≤ F₂)
    (hk₂ : k₂ ≤ 0) (hk₄ : 0 ≤ k₄) :
    IsContinuousMonotoneModulation
        (compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ))
        (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ)) ∧
      IsNegativeFeedbackModulation
        (compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ))
        (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ)) ∧
      IsBoundedPositiveModulation
        (compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ))
        (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ))
        F₁ F₂ Φ₁ Φ₂ := by
  have hHill_anti : AntitoneOn (hillOutput c50 γ) (Set.Ici 0) :=
    (strictAntiOn_hillOutput hc50 hγ).antitoneOn
  have hHill_cont : ContinuousOn (hillOutput c50 γ) (Set.Ici 0) :=
    continuousOn_hillOutput hc50 hγ
  have hF_cont : ContinuousOn
      (compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ)) (Set.Ici 0) :=
    (continuous_pwaF hF k₃ k₄).comp_continuousOn hHill_cont
  have hΦ_cont : ContinuousOn
      (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ)) (Set.Ici 0) :=
    (continuous_pwaPhi hΦ k₁ k₂).comp_continuousOn hHill_cont
  have hc2 : IsNegativeFeedbackModulation
      (compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ))
      (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ)) :=
    ⟨(monotone_pwaF hF k₃ hk₄).comp_antitoneOn hHill_anti,
      (antitone_pwaPhi hΦ k₁ hk₂).comp_antitoneOn hHill_anti⟩
  refine ⟨hc2.isContinuousMonotoneModulation hF_cont hΦ_cont, hc2,
    hΦ₁, hΦ, hF₁, hF, fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · exact pwaPhi_mem_Icc hΦ k₁ k₂ (hillOutput c50 γ z)
  · exact pwaF_mem_Icc hF k₃ k₄ (hillOutput c50 γ z)

/-- Section IV nominal lower interval bound `Φ₁ = 11` (`min`). -/
def designPhi1 : ℝ := 11

/-- Section IV nominal upper interval bound `Φ₂ = 50` (`min`). -/
def designPhi2 : ℝ := 50

/-- Section IV nominal lower bolus bound `F₁ = 150` (`μg/kg`). -/
def designF1 : ℝ := 150

/-- Section IV nominal upper bolus bound `F₂ = 400` (`μg/kg`). -/
def designF2 : ℝ := 400

/-- Section IV nominal frequency-modulation intercept `k₁ = 21.5133`. -/
noncomputable def designK1 : ℝ := 215133 / 10000

/-- Section IV nominal frequency-modulation slope `k₂ = -0.7119`. -/
noncomputable def designK2 : ℝ := -7119 / 10000

/-- Section IV nominal amplitude-modulation intercept `k₃ = 299.2173`. -/
noncomputable def designK3 : ℝ := 2992173 / 10000

/-- Section IV nominal amplitude-modulation slope `k₄ = 0.3682`. -/
noncomputable def designK4 : ℝ := 3682 / 10000

theorem designPhi1_def : designPhi1 = 11 := rfl
theorem designPhi2_def : designPhi2 = 50 := rfl
theorem designF1_def : designF1 = 150 := rfl
theorem designF2_def : designF2 = 400 := rfl
theorem designK1_def : designK1 = 215133 / 10000 := rfl
theorem designK2_def : designK2 = -7119 / 10000 := rfl
theorem designK3_def : designK3 = 2992173 / 10000 := rfl
theorem designK4_def : designK4 = 3682 / 10000 := rfl

/-- Section IV nominal composite frequency modulation `Φ = pwaPhi ∘ nmbHillOutput gammaBar`. -/
noncomputable def designCompositePhi : ℝ → ℝ :=
  compositeModulation (pwaPhi designPhi1 designPhi2 designK1 designK2) (nmbHillOutput gammaBar)

/-- Section IV nominal composite amplitude modulation `F = pwaF ∘ nmbHillOutput gammaBar`. -/
noncomputable def designCompositeF : ℝ → ℝ :=
  compositeModulation (pwaF designF1 designF2 designK3 designK4) (nmbHillOutput gammaBar)

theorem designCompositePhi_def :
    designCompositePhi =
      compositeModulation (pwaPhi designPhi1 designPhi2 designK1 designK2)
        (nmbHillOutput gammaBar) :=
  rfl

theorem designCompositeF_def :
    designCompositeF =
      compositeModulation (pwaF designF1 designF2 designK3 designK4)
        (nmbHillOutput gammaBar) :=
  rfl

@[simp, grind =]
theorem designCompositePhi_apply (z : ℝ) :
    designCompositePhi z =
      pwaPhi designPhi1 designPhi2 designK1 designK2 (nmbHillOutput gammaBar z) :=
  rfl

@[simp, grind =]
theorem designCompositeF_apply (z : ℝ) :
    designCompositeF z =
      pwaF designF1 designF2 designK3 designK4 (nmbHillOutput gammaBar z) :=
  rfl

/-- **Standing-assumption witness for Section IV (line 286)**: on the paper's actual nominal
atracurium controller parameters, both piecewise-affine functions `pwaPhi` and `pwaF` are globally
continuous on `ℝ`, and `(designCompositeF, designCompositePhi)` satisfies **C1**, **C2**, and
**C3** on `[0, ∞)`. -/
theorem design_modulation_c1_c2_c3 :
    Continuous (pwaPhi designPhi1 designPhi2 designK1 designK2) ∧
      Continuous (pwaF designF1 designF2 designK3 designK4) ∧
      IsContinuousMonotoneModulation designCompositeF designCompositePhi ∧
      IsNegativeFeedbackModulation designCompositeF designCompositePhi ∧
      IsBoundedPositiveModulation designCompositeF designCompositePhi
        designF1 designF2 designPhi1 designPhi2 := by
  have hΦ : designPhi1 ≤ designPhi2 := by norm_num [designPhi1, designPhi2]
  have hF : designF1 ≤ designF2 := by norm_num [designF1, designF2]
  refine ⟨continuous_pwaPhi hΦ designK1 designK2, continuous_pwaF hF designK3 designK4, ?_⟩
  have hnmb : nmbHillOutput gammaBar = hillOutput nmbC50 gammaBar :=
    funext (nmbHillOutput_def gammaBar)
  rw [designCompositeF_def, designCompositePhi_def, hnmb]
  exact pwa_hill_modulation_conditions designK1 designK3 nmbC50_pos gammaBar_pos
    (by norm_num [designPhi1]) hΦ (by norm_num [designF1]) hF
    (by norm_num [designK2]) (by norm_num [designK4])

/-! ### 3. Repaired Section IV statement: Lipschitz continuity, chain rule, and corner kinks -/

private lemma lipschitzWith_clampAffine (b₁ b₂ offset slope : ℝ) :
    LipschitzWith ‖slope‖₊ (clampAffine b₁ b₂ offset slope) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [coe_nnNorm, Real.norm_eq_abs]
  simp only [clampAffine, Real.dist_eq]
  have hmax : ∀ a u v : ℝ, |max a u - max a v| ≤ |u - v| := fun a u v ↦ by
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hmin : ∀ a u v : ℝ, |min a u - min a v| ≤ |u - v| := fun a u v ↦ by
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  calc |max b₁ (min b₂ (slope * x + offset)) - max b₁ (min b₂ (slope * y + offset))|
      ≤ |min b₂ (slope * x + offset) - min b₂ (slope * y + offset)| := hmax _ _ _
    _ ≤ |(slope * x + offset) - (slope * y + offset)| := hmin _ _ _
    _ = |slope * (x - y)| := by ring_nf
    _ = |slope| * |x - y| := abs_mul slope (x - y)

/-- `pwaPhi Φ₁ Φ₂ k₁ k₂` is globally `‖k₂‖₊`-Lipschitz whenever `Φ₁ ≤ Φ₂`. -/
theorem lipschitzWith_pwaPhi {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ : ℝ) :
    LipschitzWith ‖k₂‖₊ (pwaPhi Φ₁ Φ₂ k₁ k₂) := by
  rw [pwaPhi_eq_clampAffine hΦ]
  exact lipschitzWith_clampAffine Φ₁ Φ₂ k₁ k₂

/-- `pwaF F₁ F₂ k₃ k₄` is globally `‖k₄‖₊`-Lipschitz whenever `F₁ ≤ F₂`. -/
theorem lipschitzWith_pwaF {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ : ℝ) :
    LipschitzWith ‖k₄‖₊ (pwaF F₁ F₂ k₃ k₄) := by
  rw [pwaF_eq_clampAffine hF]
  exact lipschitzWith_clampAffine F₁ F₂ k₃ k₄

private lemma hasDerivAt_clampAffine_unsaturated {b₁ b₂ offset slope ξ : ℝ}
    (h₁ : b₁ < slope * ξ + offset) (h₂ : slope * ξ + offset < b₂) :
    HasDerivAt (clampAffine b₁ b₂ offset slope) slope ξ := by
  have hcont : Continuous (fun u : ℝ ↦ slope * u + offset) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hopen : IsOpen {u : ℝ | b₁ < slope * u + offset ∧ slope * u + offset < b₂} :=
    (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have heq : clampAffine b₁ b₂ offset slope =ᶠ[𝓝 ξ] fun u : ℝ ↦ slope * u + offset := by
    filter_upwards [hopen.mem_nhds ⟨h₁, h₂⟩] with u ⟨hu₁, hu₂⟩
    simp [clampAffine, min_eq_right hu₂.le, max_eq_right hu₁.le]
  have haff : HasDerivAt (fun u : ℝ ↦ slope * u + offset) slope ξ := by
    simpa [mul_one, add_zero] using ((hasDerivAt_id ξ).const_mul slope).add_const offset
  exact haff.congr_of_eventuallyEq heq

private lemma hasDerivAt_clampAffine_lower_sat {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    {offset slope ξ : ℝ} (h : slope * ξ + offset < b₁) :
    HasDerivAt (clampAffine b₁ b₂ offset slope) 0 ξ := by
  have hcont : Continuous (fun u : ℝ ↦ slope * u + offset) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hopen : IsOpen {u : ℝ | slope * u + offset < b₁} := isOpen_lt hcont continuous_const
  have heq : clampAffine b₁ b₂ offset slope =ᶠ[𝓝 ξ] fun _ : ℝ ↦ b₁ := by
    filter_upwards [hopen.mem_nhds h] with u hu
    have hu' : slope * u + offset < b₁ := hu
    simp [clampAffine, min_eq_right (hu'.le.trans hb), max_eq_left hu'.le]
  exact (hasDerivAt_const ξ b₁).congr_of_eventuallyEq heq

private lemma hasDerivAt_clampAffine_upper_sat {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    {offset slope ξ : ℝ} (h : b₂ < slope * ξ + offset) :
    HasDerivAt (clampAffine b₁ b₂ offset slope) 0 ξ := by
  have hcont : Continuous (fun u : ℝ ↦ slope * u + offset) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hopen : IsOpen {u : ℝ | b₂ < slope * u + offset} := isOpen_lt continuous_const hcont
  have heq : clampAffine b₁ b₂ offset slope =ᶠ[𝓝 ξ] fun _ : ℝ ↦ b₂ := by
    filter_upwards [hopen.mem_nhds h] with u hu
    have hu' : b₂ < slope * u + offset := hu
    simp [clampAffine, min_eq_left hu'.le, max_eq_right hb]
  exact (hasDerivAt_const ξ b₂).congr_of_eventuallyEq heq

/-- On the open unsaturated region `{ξ | Φ₁ < k₂ * ξ + k₁ ∧ k₂ * ξ + k₁ < Φ₂}`,
`pwaPhi Φ₁ Φ₂ k₁ k₂` is differentiable with derivative `k₂`. -/
theorem hasDerivAt_pwaPhi_unsaturated {Φ₁ Φ₂ k₁ k₂ ξ : ℝ}
    (h₁ : Φ₁ < k₂ * ξ + k₁) (h₂ : k₂ * ξ + k₁ < Φ₂) :
    HasDerivAt (pwaPhi Φ₁ Φ₂ k₁ k₂) k₂ ξ := by
  rw [pwaPhi_eq_clampAffine (h₁.trans h₂).le]
  exact hasDerivAt_clampAffine_unsaturated h₁ h₂

/-- On the open unsaturated region `{ξ | F₁ < k₄ * ξ + k₃ ∧ k₄ * ξ + k₃ < F₂}`,
`pwaF F₁ F₂ k₃ k₄` is differentiable with derivative `k₄`. -/
theorem hasDerivAt_pwaF_unsaturated {F₁ F₂ k₃ k₄ ξ : ℝ}
    (h₁ : F₁ < k₄ * ξ + k₃) (h₂ : k₄ * ξ + k₃ < F₂) :
    HasDerivAt (pwaF F₁ F₂ k₃ k₄) k₄ ξ := by
  rw [pwaF_eq_clampAffine (h₁.trans h₂).le]
  exact hasDerivAt_clampAffine_unsaturated h₁ h₂

/-- On the open lower-saturation ray `k₂ * ξ + k₁ < Φ₁` (with `Φ₁ ≤ Φ₂`), `pwaPhi Φ₁ Φ₂ k₁ k₂`
has derivative `0`. -/
theorem hasDerivAt_pwaPhi_lower_sat {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) {k₁ k₂ ξ : ℝ}
    (h : k₂ * ξ + k₁ < Φ₁) :
    HasDerivAt (pwaPhi Φ₁ Φ₂ k₁ k₂) 0 ξ := by
  rw [pwaPhi_eq_clampAffine hΦ]
  exact hasDerivAt_clampAffine_lower_sat hΦ h

/-- On the open upper-saturation ray `Φ₂ < k₂ * ξ + k₁` (with `Φ₁ ≤ Φ₂`), `pwaPhi Φ₁ Φ₂ k₁ k₂`
has derivative `0`. -/
theorem hasDerivAt_pwaPhi_upper_sat {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) {k₁ k₂ ξ : ℝ}
    (h : Φ₂ < k₂ * ξ + k₁) :
    HasDerivAt (pwaPhi Φ₁ Φ₂ k₁ k₂) 0 ξ := by
  rw [pwaPhi_eq_clampAffine hΦ]
  exact hasDerivAt_clampAffine_upper_sat hΦ h

/-- On the open lower-saturation ray `k₄ * ξ + k₃ < F₁` (with `F₁ ≤ F₂`), `pwaF F₁ F₂ k₃ k₄`
has derivative `0`. -/
theorem hasDerivAt_pwaF_lower_sat {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) {k₃ k₄ ξ : ℝ}
    (h : k₄ * ξ + k₃ < F₁) :
    HasDerivAt (pwaF F₁ F₂ k₃ k₄) 0 ξ := by
  rw [pwaF_eq_clampAffine hF]
  exact hasDerivAt_clampAffine_lower_sat hF h

/-- On the open upper-saturation ray `F₂ < k₄ * ξ + k₃` (with `F₁ ≤ F₂`), `pwaF F₁ F₂ k₃ k₄`
has derivative `0`. -/
theorem hasDerivAt_pwaF_upper_sat {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) {k₃ k₄ ξ : ℝ}
    (h : F₂ < k₄ * ξ + k₃) :
    HasDerivAt (pwaF F₁ F₂ k₃ k₄) 0 ξ := by
  rw [pwaF_eq_clampAffine hF]
  exact hasDerivAt_clampAffine_upper_sat hF h

/-- Chain-rule derivative `Φ'(ȳ₀) = k₂ φ'(ȳ₀)` on the open unsaturated interval. -/
theorem hasDerivAt_compositeModulation_pwaPhi {Φ₁ Φ₂ k₁ k₂ : ℝ} {φ : ℝ → ℝ} {yBar φ' : ℝ}
    (hφ : HasDerivAt φ φ' yBar)
    (h₁ : Φ₁ < k₂ * φ yBar + k₁) (h₂ : k₂ * φ yBar + k₁ < Φ₂) :
    HasDerivAt (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) φ) (k₂ * φ') yBar :=
  (hasDerivAt_pwaPhi_unsaturated h₁ h₂).comp yBar hφ

/-- `deriv` form of `Φ'(ȳ₀) = k₂ φ'(ȳ₀)` outside saturation. -/
theorem deriv_compositeModulation_pwaPhi {Φ₁ Φ₂ k₁ k₂ : ℝ} {φ : ℝ → ℝ} {yBar : ℝ}
    (hφ : DifferentiableAt ℝ φ yBar)
    (h₁ : Φ₁ < k₂ * φ yBar + k₁) (h₂ : k₂ * φ yBar + k₁ < Φ₂) :
    deriv (compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) φ) yBar = k₂ * deriv φ yBar :=
  (hasDerivAt_compositeModulation_pwaPhi hφ.hasDerivAt h₁ h₂).deriv

/-- Chain-rule derivative `F'(ȳ₀) = k₄ φ'(ȳ₀)` on the open unsaturated interval. -/
theorem hasDerivAt_compositeModulation_pwaF {F₁ F₂ k₃ k₄ : ℝ} {φ : ℝ → ℝ} {yBar φ' : ℝ}
    (hφ : HasDerivAt φ φ' yBar)
    (h₁ : F₁ < k₄ * φ yBar + k₃) (h₂ : k₄ * φ yBar + k₃ < F₂) :
    HasDerivAt (compositeModulation (pwaF F₁ F₂ k₃ k₄) φ) (k₄ * φ') yBar :=
  (hasDerivAt_pwaF_unsaturated h₁ h₂).comp yBar hφ

/-- `deriv` form of `F'(ȳ₀) = k₄ φ'(ȳ₀)` outside saturation. -/
theorem deriv_compositeModulation_pwaF {F₁ F₂ k₃ k₄ : ℝ} {φ : ℝ → ℝ} {yBar : ℝ}
    (hφ : DifferentiableAt ℝ φ yBar)
    (h₁ : F₁ < k₄ * φ yBar + k₃) (h₂ : k₄ * φ yBar + k₃ < F₂) :
    deriv (compositeModulation (pwaF F₁ F₂ k₃ k₄) φ) yBar = k₄ * deriv φ yBar :=
  (hasDerivAt_compositeModulation_pwaF hφ.hasDerivAt h₁ h₂).deriv

private lemma not_differentiableAt_clampAffine_left {b₁ b₂ : ℝ} (hb : b₁ < b₂) (offset : ℝ)
    {slope : ℝ} (hslope : slope ≠ 0) :
    ¬ DifferentiableAt ℝ (clampAffine b₁ b₂ offset slope) ((b₁ - offset) / slope) := by
  intro hd
  set x₀ : ℝ := (b₁ - offset) / slope
  set L : ℝ := deriv (clampAffine b₁ b₂ offset slope) x₀
  have hL : HasDerivAt (clampAffine b₁ b₂ offset slope) L x₀ := hd.hasDerivAt
  let φPos : ℝ → ℝ := fun t ↦ x₀ + t * slope⁻¹
  let φNeg : ℝ → ℝ := fun t ↦ x₀ + t * (-slope⁻¹)
  have hφPos : HasDerivAt φPos slope⁻¹ 0 := by
    simpa [φPos, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).mul_const slope⁻¹).const_add x₀
  have hφNeg : HasDerivAt φNeg (-slope⁻¹) 0 := by
    simpa [φNeg, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (-slope⁻¹)).const_add x₀
  have hgPos : HasDerivAt (clampAffine b₁ b₂ offset slope ∘ φPos) (L * slope⁻¹) 0 := by
    have h0 : φPos 0 = x₀ := by simp [φPos]
    exact (h0 ▸ hL).comp (0 : ℝ) hφPos
  have hgNeg : HasDerivAt (clampAffine b₁ b₂ offset slope ∘ φNeg) (L * (-slope⁻¹)) 0 := by
    have h0 : φNeg 0 = x₀ := by simp [φNeg]
    exact (h0 ▸ hL).comp (0 : ℝ) hφNeg
  have hx₀ : slope * x₀ + offset = b₁ := by
    dsimp [x₀]
    rw [mul_div_cancel₀ _ hslope, sub_add_cancel]
  have haffPos : ∀ t : ℝ, slope * φPos t + offset = b₁ + t := fun t ↦ by
    calc slope * (x₀ + t * slope⁻¹) + offset
        = (slope * x₀ + offset) + t * (slope * slope⁻¹) := by ring
      _ = b₁ + t := by rw [hx₀, mul_inv_cancel₀ hslope, mul_one]
  have haffNeg : ∀ t : ℝ, slope * φNeg t + offset = b₁ - t := fun t ↦ by
    calc slope * (x₀ + t * (-slope⁻¹)) + offset
        = (slope * x₀ + offset) - t * (slope * slope⁻¹) := by ring
      _ = b₁ - t := by rw [hx₀, mul_inv_cancel₀ hslope, mul_one]
  have hval0Pos : clampAffine b₁ b₂ offset slope (φPos 0) = b₁ := by
    simp [clampAffine, haffPos, min_eq_right hb.le]
  have hval0Neg : clampAffine b₁ b₂ offset slope (φNeg 0) = b₁ := by
    simp [clampAffine, haffNeg, min_eq_right hb.le]
  have hslopePos : Tendsto (fun t : ℝ ↦
      t⁻¹ • ((clampAffine b₁ b₂ offset slope ∘ φPos) (0 + t) -
        (clampAffine b₁ b₂ offset slope ∘ φPos) 0)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ⟨ht0, htb⟩
    have hbt2 : b₁ + t ≤ b₂ := by linarith
    have hbt1 : b₁ ≤ b₁ + t := by linarith
    have hgt : clampAffine b₁ b₂ offset slope (φPos t) = b₁ + t := by
      simp [clampAffine, haffPos, min_eq_right hbt2, max_eq_right hbt1]
    simp only [Function.comp_apply, zero_add, hgt, hval0Pos, add_sub_cancel_left, smul_eq_mul]
    exact (inv_mul_cancel₀ ht0.ne').symm
  have hslopeNeg : Tendsto (fun t : ℝ ↦
      t⁻¹ • ((clampAffine b₁ b₂ offset slope ∘ φNeg) (0 + t) -
        (clampAffine b₁ b₂ offset slope ∘ φNeg) 0)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    have hbt1 : b₁ - t ≤ b₁ := by linarith
    have hgt : clampAffine b₁ b₂ offset slope (φNeg t) = b₁ := by
      simp [clampAffine, haffNeg, min_eq_right (hbt1.trans hb.le), max_eq_left hbt1]
    simp only [Function.comp_apply, zero_add, hgt, hval0Neg, sub_self, smul_zero]
  have h1 : L * slope⁻¹ = 1 :=
    tendsto_nhds_unique hgPos.tendsto_slope_zero_right hslopePos
  have h0 : L * (-slope⁻¹) = 0 :=
    tendsto_nhds_unique hgNeg.tendsto_slope_zero_right hslopeNeg
  linarith

private lemma not_differentiableAt_clampAffine_right {b₁ b₂ : ℝ} (hb : b₁ < b₂) (offset : ℝ)
    {slope : ℝ} (hslope : slope ≠ 0) :
    ¬ DifferentiableAt ℝ (clampAffine b₁ b₂ offset slope) ((b₂ - offset) / slope) := by
  intro hd
  have hsym : (fun ξ : ℝ ↦ -clampAffine b₁ b₂ offset slope ξ) =
      clampAffine (-b₂) (-b₁) (-offset) (-slope) := by
    funext ξ
    simp only [clampAffine, max_def, min_def]
    split_ifs <;> linarith
  have hpt : ((-b₂) - (-offset)) / (-slope) = (b₂ - offset) / slope := by
    rw [show (-b₂) - (-offset) = -(b₂ - offset) by ring, neg_div_neg_eq]
  have hd_neg : DifferentiableAt ℝ (clampAffine (-b₂) (-b₁) (-offset) (-slope))
      (((-b₂) - (-offset)) / (-slope)) := by
    rw [← hsym, hpt]
    exact hd.neg
  exact not_differentiableAt_clampAffine_left (neg_lt_neg hb) (-offset)
    (neg_ne_zero.mpr hslope) hd_neg

/-- **Corner non-differentiability of `pwaPhi` (left saturation kink)**: for `Φ₁ < Φ₂` and
`k₂ ≠ 0`, `pwaPhi Φ₁ Φ₂ k₁ k₂` is not differentiable at `(Φ₁ - k₁) / k₂`. -/
theorem not_differentiableAt_pwaPhi_left_corner {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ < Φ₂) (k₁ : ℝ)
    {k₂ : ℝ} (hk₂ : k₂ ≠ 0) :
    ¬ DifferentiableAt ℝ (pwaPhi Φ₁ Φ₂ k₁ k₂) ((Φ₁ - k₁) / k₂) := by
  rw [pwaPhi_eq_clampAffine hΦ.le]
  exact not_differentiableAt_clampAffine_left hΦ k₁ hk₂

/-- **Corner non-differentiability of `pwaPhi` (right saturation kink)**: for `Φ₁ < Φ₂` and
`k₂ ≠ 0`, `pwaPhi Φ₁ Φ₂ k₁ k₂` is not differentiable at `(Φ₂ - k₁) / k₂`. -/
theorem not_differentiableAt_pwaPhi_right_corner {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ < Φ₂) (k₁ : ℝ)
    {k₂ : ℝ} (hk₂ : k₂ ≠ 0) :
    ¬ DifferentiableAt ℝ (pwaPhi Φ₁ Φ₂ k₁ k₂) ((Φ₂ - k₁) / k₂) := by
  rw [pwaPhi_eq_clampAffine hΦ.le]
  exact not_differentiableAt_clampAffine_right hΦ k₁ hk₂

/-- **Corner non-differentiability of `pwaF` (left saturation kink)**: for `F₁ < F₂` and `k₄ ≠ 0`,
`pwaF F₁ F₂ k₃ k₄` is not differentiable at `(F₁ - k₃) / k₄`. -/
theorem not_differentiableAt_pwaF_left_corner {F₁ F₂ : ℝ} (hF : F₁ < F₂) (k₃ : ℝ)
    {k₄ : ℝ} (hk₄ : k₄ ≠ 0) :
    ¬ DifferentiableAt ℝ (pwaF F₁ F₂ k₃ k₄) ((F₁ - k₃) / k₄) := by
  rw [pwaF_eq_clampAffine hF.le]
  exact not_differentiableAt_clampAffine_left hF k₃ hk₄

/-- **Corner non-differentiability of `pwaF` (right saturation kink)**: for `F₁ < F₂` and
`k₄ ≠ 0`, `pwaF F₁ F₂ k₃ k₄` is not differentiable at `(F₂ - k₃) / k₄`. -/
theorem not_differentiableAt_pwaF_right_corner {F₁ F₂ : ℝ} (hF : F₁ < F₂) (k₃ : ℝ)
    {k₄ : ℝ} (hk₄ : k₄ ≠ 0) :
    ¬ DifferentiableAt ℝ (pwaF F₁ F₂ k₃ k₄) ((F₂ - k₃) / k₄) := by
  rw [pwaF_eq_clampAffine hF.le]
  exact not_differentiableAt_clampAffine_right hF k₃ hk₄

/-! ### 4. Switching manifolds, repaired piecewise formulas, and Section V disproof -/

/-- Algebraic radicand `100 * slope / (bound - offset) - 1` appearing inside the `(1 / γ)`-power
switching manifold formulas of Section V (lines 415--420). -/
noncomputable def switchingRadicand (slope bound offset : ℝ) : ℝ :=
  100 * slope / (bound - offset) - 1

/-- Definitional expansion of `switchingRadicand`. -/
theorem switchingRadicand_def (slope bound offset : ℝ) :
    switchingRadicand slope bound offset = 100 * slope / (bound - offset) - 1 :=
  rfl

/-- Switching concentration threshold `c50 * (switchingRadicand slope bound offset) ^ (1 / γ)` at
which the unsaturated Hill-affine expression `slope * hillOutput c50 γ x₃ + offset` crosses
`bound`. -/
noncomputable def switchingThreshold (c50 γ slope bound offset : ℝ) : ℝ :=
  c50 * (switchingRadicand slope bound offset) ^ (1 / γ)

/-- Definitional expansion of `switchingThreshold`. -/
theorem switchingThreshold_def (c50 γ slope bound offset : ℝ) :
    switchingThreshold c50 γ slope bound offset =
      c50 * (switchingRadicand slope bound offset) ^ (1 / γ) :=
  rfl

private lemma hillAffine_eq_div (c50 γ slope offset x₃ : ℝ) :
    slope * hillOutput c50 γ x₃ + offset =
      100 * c50 ^ γ * slope / (c50 ^ γ + x₃ ^ γ) + offset := by
  rw [hillOutput_def]
  ring

private lemma switchingRadicand_pos_of_neg_slope {slope bound offset : ℝ}
    (h1 : 100 * slope + offset < bound) (h2 : bound < offset) :
    0 < switchingRadicand slope bound offset := by
  have hden : bound - offset < 0 := sub_neg.mpr h2
  have hnum : 100 * slope + offset - bound < 0 := by linarith
  have heq : switchingRadicand slope bound offset =
      (100 * slope + offset - bound) / (bound - offset) := by
    rw [switchingRadicand_def, div_sub_one hden.ne]
    ring
  rw [heq]
  exact div_pos_of_neg_of_neg hnum hden

private lemma switchingRadicand_pos_of_pos_slope {slope bound offset : ℝ}
    (h1 : offset < bound) (h2 : bound < 100 * slope + offset) :
    0 < switchingRadicand slope bound offset := by
  have hden : 0 < bound - offset := sub_pos.mpr h1
  have hnum : 0 < 100 * slope + offset - bound := by linarith
  have heq : switchingRadicand slope bound offset =
      (100 * slope + offset - bound) / (bound - offset) := by
    rw [switchingRadicand_def, div_sub_one hden.ne']
    ring
  rw [heq]
  exact div_pos hnum hden

private lemma eval_hillAffine_switchingThreshold {c50 γ slope bound offset : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ) (hbo : bound ≠ offset)
    (hrad : 0 < switchingRadicand slope bound offset) :
    0 < switchingThreshold c50 γ slope bound offset ∧
      slope * hillOutput c50 γ (switchingThreshold c50 γ slope bound offset) + offset = bound := by
  set r : ℝ := switchingRadicand slope bound offset
  set c : ℝ := switchingThreshold c50 γ slope bound offset
  have hc_pos : 0 < c := mul_pos hc50 (Real.rpow_pos_of_pos hrad (1 / γ))
  refine ⟨hc_pos, ?_⟩
  have hc_pow : c ^ γ = c50 ^ γ * r := by
    dsimp [c, switchingThreshold]
    rw [Real.mul_rpow hc50.le (Real.rpow_nonneg hrad.le _), ← Real.rpow_mul hrad.le,
      one_div_mul_cancel hγ.ne', Real.rpow_one]
  have h1r_eq : 1 + r = 100 * slope / (bound - offset) := by
    dsimp [r, switchingRadicand]
    ring
  have h1r_pos : 0 < 1 + r := by linarith
  have hc50_pos : 0 < c50 ^ γ := Real.rpow_pos_of_pos hc50 γ
  have hden_eq : c50 ^ γ + c ^ γ = c50 ^ γ * (100 * slope / (bound - offset)) := by
    rw [hc_pow, ← h1r_eq]
    ring
  have hden_ne : c50 ^ γ + c ^ γ ≠ 0 := by
    rw [hc_pow]
    have hpos : 0 < c50 ^ γ * (1 + r) := mul_pos hc50_pos h1r_pos
    linarith
  have hbo_sub : bound - offset ≠ 0 := sub_ne_zero.mpr hbo
  have hquot : 100 * c50 ^ γ * slope / (c50 ^ γ + c ^ γ) = bound - offset := by
    rw [div_eq_iff hden_ne, hden_eq]
    calc 100 * c50 ^ γ * slope
        = c50 ^ γ * ((bound - offset) * (100 * slope / (bound - offset))) := by
          rw [mul_div_cancel₀ _ hbo_sub]; ring
      _ = (bound - offset) * (c50 ^ γ * (100 * slope / (bound - offset))) := by ring
  rw [hillAffine_eq_div, hquot, sub_add_cancel]

private lemma strictMonoOn_hillAffine_of_neg {c50 γ slope : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ)
    (hslope : slope < 0) (offset : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ slope * hillOutput c50 γ x + offset) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hlt := strictAntiOn_hillOutput hc50 hγ hx hy hxy
  linarith [mul_lt_mul_of_neg_left hlt hslope]

private lemma strictAntiOn_hillAffine_of_pos {c50 γ slope : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ)
    (hslope : 0 < slope) (offset : ℝ) :
    StrictAntiOn (fun x : ℝ ↦ slope * hillOutput c50 γ x + offset) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hlt := strictAntiOn_hillOutput hc50 hγ hx hy hxy
  linarith [mul_lt_mul_of_pos_left hlt hslope]

/-- **Repaired single-saturation switching formula for `Φ(x₃)`** (`100 * k₂ + k₁ < Φ₁ < k₁ ≤ Φ₂`,
covering both Section IV and Sections V--VI): `0 < c_L^Φ`, `Φ(x₃) = Φ₁` on `[0, c_L^Φ]`, and
`Φ(x₃) = 100 * c50^γ * k₂ / (c50^γ + x₃^γ) + k₁` for all `x₃ ≥ c_L^Φ`. -/
theorem pwaPhi_hillOutput_single_sat {c50 γ Φ₁ Φ₂ k₁ k₂ : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ) (hΦ : Φ₁ < Φ₂) (hk₂ : k₂ < 0)
    (hlow : 100 * k₂ + k₁ < Φ₁) (hmid : Φ₁ < k₁) (hhigh : k₁ ≤ Φ₂) :
    let cL := switchingThreshold c50 γ k₂ Φ₁ k₁
    0 < cL ∧
      (∀ x₃ ∈ Set.Icc 0 cL, pwaPhi Φ₁ Φ₂ k₁ k₂ (hillOutput c50 γ x₃) = Φ₁) ∧
      (∀ x₃ ≥ cL, pwaPhi Φ₁ Φ₂ k₁ k₂ (hillOutput c50 γ x₃) =
        100 * c50 ^ γ * k₂ / (c50 ^ γ + x₃ ^ γ) + k₁) := by
  dsimp only
  set cL := switchingThreshold c50 γ k₂ Φ₁ k₁
  obtain ⟨hcL_pos, hcL_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ hmid.ne
    (switchingRadicand_pos_of_neg_slope hlow hmid)
  have hmono := strictMonoOn_hillAffine_of_neg hc50 hγ hk₂ k₁
  have hlt_top : ∀ x₃ : ℝ, 0 ≤ x₃ → k₂ * hillOutput c50 γ x₃ + k₁ < Φ₂ := fun x₃ hx₃ ↦ by
    have hpos := hillOutput_pos hc50 γ hx₃
    linarith [mul_neg_of_neg_of_pos hk₂ hpos]
  refine ⟨hcL_pos, fun x₃ ⟨hx₀, hxc⟩ ↦ ?_, fun x₃ hcx ↦ ?_⟩
  · have hle : k₂ * hillOutput c50 γ x₃ + k₁ ≤ Φ₁ := by
      rw [← hcL_eval]
      exact hmono.monotoneOn hx₀ hcL_pos.le hxc
    rw [pwaPhi_eq_max_min hΦ.le, min_eq_right (hle.trans hΦ.le), max_eq_left hle]
  · have hx₀ : 0 ≤ x₃ := hcL_pos.le.trans hcx
    have hge : Φ₁ ≤ k₂ * hillOutput c50 γ x₃ + k₁ := by
      rw [← hcL_eval]
      exact hmono.monotoneOn hcL_pos.le hx₀ hcx
    rw [pwaPhi_eq_max_min hΦ.le, min_eq_right (hlt_top x₃ hx₀).le, max_eq_right hge,
      hillAffine_eq_div]

/-- **Repaired double-saturation switching formula for `Φ(x₃)`** (`100 * k₂ + k₁ < Φ₁ < Φ₂ < k₁`):
`0 < c_L^Φ < c_R^Φ`, with `Φ(x₃) = Φ₁` on `[0, c_L^Φ]`, unsaturated Hill-affine formula on
`[c_L^Φ, c_R^Φ]`, and `Φ(x₃) = Φ₂` on `[c_R^Φ, ∞)`. -/
theorem pwaPhi_hillOutput_double_sat {c50 γ Φ₁ Φ₂ k₁ k₂ : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ) (hΦ : Φ₁ < Φ₂) (hk₂ : k₂ < 0)
    (hlow : 100 * k₂ + k₁ < Φ₁) (hhigh : Φ₂ < k₁) :
    let cL := switchingThreshold c50 γ k₂ Φ₁ k₁
    let cR := switchingThreshold c50 γ k₂ Φ₂ k₁
    0 < cL ∧ cL < cR ∧
      (∀ x₃ ∈ Set.Icc 0 cL, pwaPhi Φ₁ Φ₂ k₁ k₂ (hillOutput c50 γ x₃) = Φ₁) ∧
      (∀ x₃ ∈ Set.Icc cL cR, pwaPhi Φ₁ Φ₂ k₁ k₂ (hillOutput c50 γ x₃) =
        100 * c50 ^ γ * k₂ / (c50 ^ γ + x₃ ^ γ) + k₁) ∧
      (∀ x₃ ≥ cR, pwaPhi Φ₁ Φ₂ k₁ k₂ (hillOutput c50 γ x₃) = Φ₂) := by
  dsimp only
  set cL := switchingThreshold c50 γ k₂ Φ₁ k₁
  set cR := switchingThreshold c50 γ k₂ Φ₂ k₁
  obtain ⟨hcL_pos, hcL_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ (hΦ.trans hhigh).ne
    (switchingRadicand_pos_of_neg_slope hlow (hΦ.trans hhigh))
  obtain ⟨hcR_pos, hcR_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ hhigh.ne
    (switchingRadicand_pos_of_neg_slope (hlow.trans hΦ) hhigh)
  have hmono := strictMonoOn_hillAffine_of_neg hc50 hγ hk₂ k₁
  have hcLR : cL < cR := (hmono.lt_iff_lt hcL_pos.le hcR_pos.le).mp (by linarith)
  refine ⟨hcL_pos, hcLR, fun x₃ ⟨hx₀, hxc⟩ ↦ ?_, fun x₃ ⟨hxL, hxR⟩ ↦ ?_, fun x₃ hxR ↦ ?_⟩
  · have hle : k₂ * hillOutput c50 γ x₃ + k₁ ≤ Φ₁ := by
      rw [← hcL_eval]
      exact hmono.monotoneOn hx₀ hcL_pos.le hxc
    rw [pwaPhi_eq_max_min hΦ.le, min_eq_right (hle.trans hΦ.le), max_eq_left hle]
  · have hx₀ : 0 ≤ x₃ := hcL_pos.le.trans hxL
    have hge : Φ₁ ≤ k₂ * hillOutput c50 γ x₃ + k₁ := by
      rw [← hcL_eval]
      exact hmono.monotoneOn hcL_pos.le hx₀ hxL
    have hle : k₂ * hillOutput c50 γ x₃ + k₁ ≤ Φ₂ := by
      rw [← hcR_eval]
      exact hmono.monotoneOn hx₀ hcR_pos.le hxR
    rw [pwaPhi_eq_max_min hΦ.le, min_eq_right hle, max_eq_right hge, hillAffine_eq_div]
  · have hx₀ : 0 ≤ x₃ := hcR_pos.le.trans hxR
    have hge : Φ₂ ≤ k₂ * hillOutput c50 γ x₃ + k₁ := by
      rw [← hcR_eval]
      exact hmono.monotoneOn hcR_pos.le hx₀ hxR
    rw [pwaPhi_eq_max_min hΦ.le, min_eq_left hge, max_eq_right hΦ.le]

/-- **Repaired upper-saturation-only switching formula for `F(x₃)`** (`F₁ ≤ k₃ < F₂ < 100 * k₄ +
k₃`, covering Sections V--VI): `0 < c_R^F`, `F(x₃) = F₂` on `[0, c_R^F]`, and
`F(x₃) = 100 * c50^γ * k₄ / (c50^γ + x₃^γ) + k₃` for all `x₃ ≥ c_R^F`. -/
theorem pwaF_hillOutput_upper_sat {c50 γ F₁ F₂ k₃ k₄ : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ) (hF : F₁ < F₂) (hk₄ : 0 < k₄)
    (hlow : F₁ ≤ k₃) (hmid : k₃ < F₂) (hhigh : F₂ < 100 * k₄ + k₃) :
    let cR := switchingThreshold c50 γ k₄ F₂ k₃
    0 < cR ∧
      (∀ x₃ ∈ Set.Icc 0 cR, pwaF F₁ F₂ k₃ k₄ (hillOutput c50 γ x₃) = F₂) ∧
      (∀ x₃ ≥ cR, pwaF F₁ F₂ k₃ k₄ (hillOutput c50 γ x₃) =
        100 * c50 ^ γ * k₄ / (c50 ^ γ + x₃ ^ γ) + k₃) := by
  dsimp only
  set cR := switchingThreshold c50 γ k₄ F₂ k₃
  obtain ⟨hcR_pos, hcR_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ hmid.ne'
    (switchingRadicand_pos_of_pos_slope hmid hhigh)
  have hanti := strictAntiOn_hillAffine_of_pos hc50 hγ hk₄ k₃
  have hgt_bot : ∀ x₃ : ℝ, 0 ≤ x₃ → F₁ < k₄ * hillOutput c50 γ x₃ + k₃ := fun x₃ hx₃ ↦ by
    have hpos := hillOutput_pos hc50 γ hx₃
    linarith [mul_pos hk₄ hpos]
  refine ⟨hcR_pos, fun x₃ ⟨hx₀, hxc⟩ ↦ ?_, fun x₃ hcx ↦ ?_⟩
  · have hge : F₂ ≤ k₄ * hillOutput c50 γ x₃ + k₃ := by
      rw [← hcR_eval]
      exact hanti.antitoneOn hx₀ hcR_pos.le hxc
    rw [pwaF_eq_max_min hF.le, min_eq_left hge, max_eq_right hF.le]
  · have hx₀ : 0 ≤ x₃ := hcR_pos.le.trans hcx
    have hle : k₄ * hillOutput c50 γ x₃ + k₃ ≤ F₂ := by
      rw [← hcR_eval]
      exact hanti.antitoneOn hcR_pos.le hx₀ hcx
    rw [pwaF_eq_max_min hF.le, min_eq_right hle, max_eq_right (hgt_bot x₃ hx₀).le,
      hillAffine_eq_div]

/-- **Repaired double-saturation switching formula for `F(x₃)`** (`k₃ < F₁ < F₂ < 100 * k₄ + k₃`):
`0 < c_R^F < c_L^F`, with `F(x₃) = F₂` on `[0, c_R^F]`, unsaturated Hill-affine formula on
`[c_R^F, c_L^F]`, and `F(x₃) = F₁` on `[c_L^F, ∞)` (reversing the `F₁ ↔ F₂` branch order and
correcting `c_R^Φ` to `c_L^F` in lines 397--406). -/
theorem pwaF_hillOutput_double_sat {c50 γ F₁ F₂ k₃ k₄ : ℝ}
    (hc50 : 0 < c50) (hγ : 0 < γ) (hF : F₁ < F₂) (hk₄ : 0 < k₄)
    (hlow : k₃ < F₁) (hhigh : F₂ < 100 * k₄ + k₃) :
    let cR := switchingThreshold c50 γ k₄ F₂ k₃
    let cL := switchingThreshold c50 γ k₄ F₁ k₃
    0 < cR ∧ cR < cL ∧
      (∀ x₃ ∈ Set.Icc 0 cR, pwaF F₁ F₂ k₃ k₄ (hillOutput c50 γ x₃) = F₂) ∧
      (∀ x₃ ∈ Set.Icc cR cL, pwaF F₁ F₂ k₃ k₄ (hillOutput c50 γ x₃) =
        100 * c50 ^ γ * k₄ / (c50 ^ γ + x₃ ^ γ) + k₃) ∧
      (∀ x₃ ≥ cL, pwaF F₁ F₂ k₃ k₄ (hillOutput c50 γ x₃) = F₁) := by
  dsimp only
  set cR := switchingThreshold c50 γ k₄ F₂ k₃
  set cL := switchingThreshold c50 γ k₄ F₁ k₃
  obtain ⟨hcR_pos, hcR_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ (hlow.trans hF).ne'
    (switchingRadicand_pos_of_pos_slope (hlow.trans hF) hhigh)
  obtain ⟨hcL_pos, hcL_eval⟩ := eval_hillAffine_switchingThreshold hc50 hγ hlow.ne'
    (switchingRadicand_pos_of_pos_slope hlow (hF.trans hhigh))
  have hanti := strictAntiOn_hillAffine_of_pos hc50 hγ hk₄ k₃
  have hcRL : cR < cL := (hanti.lt_iff_gt hcL_pos.le hcR_pos.le).mp (by linarith)
  refine ⟨hcR_pos, hcRL, fun x₃ ⟨hx₀, hxc⟩ ↦ ?_, fun x₃ ⟨hxR, hxL⟩ ↦ ?_, fun x₃ hxL ↦ ?_⟩
  · have hge : F₂ ≤ k₄ * hillOutput c50 γ x₃ + k₃ := by
      rw [← hcR_eval]
      exact hanti.antitoneOn hx₀ hcR_pos.le hxc
    rw [pwaF_eq_max_min hF.le, min_eq_left hge, max_eq_right hF.le]
  · have hx₀ : 0 ≤ x₃ := hcR_pos.le.trans hxR
    have hle : k₄ * hillOutput c50 γ x₃ + k₃ ≤ F₂ := by
      rw [← hcR_eval]
      exact hanti.antitoneOn hcR_pos.le hx₀ hxR
    have hge : F₁ ≤ k₄ * hillOutput c50 γ x₃ + k₃ := by
      rw [← hcL_eval]
      exact hanti.antitoneOn hx₀ hcL_pos.le hxL
    rw [pwaF_eq_max_min hF.le, min_eq_right hle, max_eq_right hge, hillAffine_eq_div]
  · have hx₀ : 0 ≤ x₃ := hcL_pos.le.trans hxL
    have hle : k₄ * hillOutput c50 γ x₃ + k₃ ≤ F₁ := by
      rw [← hcL_eval]
      exact hanti.antitoneOn hcL_pos.le hx₀ hxL
    rw [pwaF_eq_max_min hF.le, min_eq_right (hle.trans hF.le), max_eq_left hle]

/-! ### 5. Section V / Figure 5 parameter constants and disproof of literal `F(x₃)` branches -/

/-- Section V / VI bifurcation lower interval bound `Φ₁ = 5` (`min`). -/
def bifPhi1 : ℝ := 5

/-- Section V / VI bifurcation upper interval bound `Φ₂ = 50` (`min`). -/
def bifPhi2 : ℝ := 50

/-- Section V / VI bifurcation lower bolus bound `F₁ = 150` (`μg/kg`). -/
def bifF1 : ℝ := 150

/-- Section V / VI bifurcation upper bolus bound `F₂ = 400` (`μg/kg`). -/
def bifF2 : ℝ := 400

/-- Section V / Figure 5 frequency-modulation intercept `k₁ = 40.87311`. -/
noncomputable def bifK1 : ℝ := 4087311 / 100000

/-- Section V / Figure 5 frequency-modulation slope `k₂ = -9.819844`. -/
noncomputable def bifK2 : ℝ := -9819844 / 1000000

/-- Section V / Figure 5 amplitude-modulation intercept `k₃ = 294.7817`. -/
noncomputable def bifK3 : ℝ := 2947817 / 10000

/-- Section V / Figure 5 amplitude-modulation slope `k₄ = 2.45496`. -/
noncomputable def bifK4 : ℝ := 245496 / 100000

theorem bifPhi1_def : bifPhi1 = 5 := rfl
theorem bifPhi2_def : bifPhi2 = 50 := rfl
theorem bifF1_def : bifF1 = 150 := rfl
theorem bifF2_def : bifF2 = 400 := rfl
theorem bifK1_def : bifK1 = 4087311 / 100000 := rfl
theorem bifK2_def : bifK2 = -9819844 / 1000000 := rfl
theorem bifK3_def : bifK3 = 2947817 / 10000 := rfl
theorem bifK4_def : bifK4 = 245496 / 100000 := rfl

/-- On the Section V / Figure 5 parameters, the radicand `100 * k₄ / (F₁ - k₃) - 1` of `c_L^F` is
strictly negative (`< 0`), so `c_L^F` is not a positive real saturation root at `F₁`. -/
theorem switchingRadicand_bif_F_left_neg :
    switchingRadicand bifK4 bifF1 bifK3 < 0 := by
  norm_num [switchingRadicand, bifK4, bifF1, bifK3]

/-- On the Section V / Figure 5 parameters, the radicand `100 * k₂ / (Φ₂ - k₁) - 1` of `c_R^Φ` is
strictly negative (`< 0`), so `c_R^Φ` is not a positive real saturation root at `Φ₂`. -/
theorem switchingRadicand_bif_Phi_right_neg :
    switchingRadicand bifK2 bifPhi2 bifK1 < 0 := by
  norm_num [switchingRadicand, bifK2, bifPhi2, bifK1]

/-- For every `x₃ ≥ 0`, the Section V composite amplitude modulation satisfies
`bifF1 = 150 < bifK3 = 294.7817 < F(x₃)`, so `F(x₃)` never saturates at `bifF1`. -/
theorem bif_F_gt_bifK3_gt_bifF1 {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    bifF1 < bifK3 ∧ bifK3 < pwaF bifF1 bifF2 bifK3 bifK4 (nmbHillOutput gammaBar x₃) := by
  have hF13 : bifF1 < bifK3 := by norm_num [bifF1, bifK3]
  have hK32 : bifK3 < bifF2 := by norm_num [bifK3, bifF2]
  have hF12 : bifF1 ≤ bifF2 := (hF13.trans hK32).le
  refine ⟨hF13, ?_⟩
  rw [pwaF_eq_max_min hF12, nmbHillOutput_def]
  have hpos : 0 < bifK4 * hillOutput nmbC50 gammaBar x₃ :=
    mul_pos (by norm_num [bifK4]) (hillOutput_pos nmbC50_pos gammaBar hx₃)
  have hmin : bifK3 < min bifF2 (bifK4 * hillOutput nmbC50 gammaBar x₃ + bifK3) :=
    lt_min hK32 (by linarith)
  exact hmin.trans_le (le_max_right _ _)

/-- For every `x₃ ≥ 0`, the Section V composite frequency modulation satisfies
`Φ(x₃) < bifK1 = 40.87311 < 50 = bifPhi2`, so `Φ(x₃)` never saturates at `bifPhi2`. -/
theorem bif_Phi_lt_bifK1_lt_bifPhi2 {x₃ : ℝ} (hx₃ : 0 ≤ x₃) :
    pwaPhi bifPhi1 bifPhi2 bifK1 bifK2 (nmbHillOutput gammaBar x₃) < bifK1 ∧
      bifK1 < bifPhi2 := by
  have hP1K : bifPhi1 < bifK1 := by norm_num [bifPhi1, bifK1]
  have hKP2 : bifK1 < bifPhi2 := by norm_num [bifK1, bifPhi2]
  have hP12 : bifPhi1 ≤ bifPhi2 := (hP1K.trans hKP2).le
  refine ⟨?_, hKP2⟩
  rw [pwaPhi_eq_max_min hP12, nmbHillOutput_def]
  have hneg : bifK2 * hillOutput nmbC50 gammaBar x₃ < 0 :=
    mul_neg_of_neg_of_pos (by norm_num [bifK2]) (hillOutput_pos nmbC50_pos gammaBar hx₃)
  exact max_lt hP1K ((min_le_right _ _).trans_lt (by linarith))

/-- On the Section V / Figure 5 parameters, the upper amplitude-saturation threshold `c_R^F`
satisfies `3 < c_R^F` (in particular `0 < c_R^F`). -/
theorem three_lt_bif_cRF :
    3 < switchingThreshold nmbC50 gammaBar bifK4 bifF2 bifK3 := by
  rw [switchingThreshold_def]
  have hr1 : 1 < switchingRadicand bifK4 bifF2 bifK3 := by
    norm_num [switchingRadicand, bifK4, bifF2, bifK3]
  have hγpos : 0 < 1 / gammaBar := one_div_pos.mpr gammaBar_pos
  have hpow : 1 < (switchingRadicand bifK4 bifF2 bifK3) ^ (1 / gammaBar) :=
    Real.one_lt_rpow hr1 hγpos
  have hc50_gt : (3 : ℝ) < nmbC50 := by norm_num [nmbC50_def]
  nlinarith

private lemma bif_cRF_lt_seven :
    switchingThreshold nmbC50 gammaBar bifK4 bifF2 bifK3 < 7 := by
  rw [switchingThreshold_def]
  have hr1 : 1 ≤ switchingRadicand bifK4 bifF2 bifK3 := by
    norm_num [switchingRadicand, bifK4, bifF2, bifK3]
  have hr4 : switchingRadicand bifK4 bifF2 bifK3 < 4 := by
    norm_num [switchingRadicand, bifK4, bifF2, bifK3]
  have hγpos : 0 < 1 / gammaBar := one_div_pos.mpr gammaBar_pos
  have hγhalf : 1 / gammaBar < 1 / 2 := by
    rw [gammaBar_def]
    norm_num
  have hpow1 : (switchingRadicand bifK4 bifF2 bifK3) ^ (1 / gammaBar) < 4 ^ (1 / gammaBar) :=
    Real.rpow_lt_rpow (by linarith) hr4 hγpos
  have hpow2 : (4 : ℝ) ^ (1 / gammaBar) < (4 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγhalf
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc50_lt : nmbC50 < 7 / 2 := by norm_num [nmbC50_def]
  have hpow_pos : 0 < (switchingRadicand bifK4 bifF2 bifK3) ^ (1 / gammaBar) :=
    Real.rpow_pos_of_pos (by linarith) _
  nlinarith [nmbC50_pos]

/-- **Counterexample at `x₃ = 1 ∈ (0, c_R^F)` to the literal Section V branch formula**: at `x₃ = 1`
the true Section V composite amplitude modulation equals `bifF2 = 400`, NOT `bifF1 = 150`. -/
theorem bif_F_at_one_eq_bifF2 :
    (1 : ℝ) ∈ Set.Ioo 0 (switchingThreshold nmbC50 gammaBar bifK4 bifF2 bifK3) ∧
      pwaF bifF1 bifF2 bifK3 bifK4 (nmbHillOutput gammaBar 1) = bifF2 ∧
      pwaF bifF1 bifF2 bifK3 bifK4 (nmbHillOutput gammaBar 1) ≠ bifF1 := by
  have hcR : (1 : ℝ) < switchingThreshold nmbC50 gammaBar bifK4 bifF2 bifK3 := by
    linarith [three_lt_bif_cRF]
  obtain ⟨_, hupper, _⟩ := pwaF_hillOutput_upper_sat
    (F₁ := bifF1) (F₂ := bifF2) (k₃ := bifK3) (k₄ := bifK4)
    nmbC50_pos gammaBar_pos
    (by norm_num [bifF1, bifF2]) (by norm_num [bifK4])
    (by norm_num [bifF1, bifK3]) (by norm_num [bifK3, bifF2])
    (by norm_num [bifF2, bifK4, bifK3])
  have heval : pwaF bifF1 bifF2 bifK3 bifK4 (nmbHillOutput gammaBar 1) = bifF2 := by
    rw [nmbHillOutput_def]
    exact hupper 1 ⟨by norm_num, hcR.le⟩
  refine ⟨⟨by norm_num, hcR⟩, heval, ?_⟩
  rw [heval]
  norm_num [bifF1, bifF2]

/-- On the Section V / Figure 5 parameters, the lower frequency-saturation threshold `c_L^Φ`
satisfies `0 < c_L^Φ < 20`. -/
theorem bif_cLPhi_lt_twenty :
    0 < switchingThreshold nmbC50 gammaBar bifK2 bifPhi1 bifK1 ∧
      switchingThreshold nmbC50 gammaBar bifK2 bifPhi1 bifK1 < 20 := by
  have hr1 : 1 < switchingRadicand bifK2 bifPhi1 bifK1 := by
    norm_num [switchingRadicand, bifK2, bifPhi1, bifK1]
  have hr36 : switchingRadicand bifK2 bifPhi1 bifK1 < 36 := by
    norm_num [switchingRadicand, bifK2, bifPhi1, bifK1]
  have hγpos : 0 < 1 / gammaBar := one_div_pos.mpr gammaBar_pos
  have hγhalf : 1 / gammaBar < 1 / 2 := by
    rw [gammaBar_def]
    norm_num
  have hpos : 0 < switchingThreshold nmbC50 gammaBar bifK2 bifPhi1 bifK1 :=
    mul_pos nmbC50_pos (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨hpos, ?_⟩
  rw [switchingThreshold_def]
  have hpow1 : (switchingRadicand bifK2 bifPhi1 bifK1) ^ (1 / gammaBar) < 36 ^ (1 / gammaBar) :=
    Real.rpow_lt_rpow (by linarith) hr36 hγpos
  have hpow2 : (36 : ℝ) ^ (1 / gammaBar) < (36 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγhalf
  have h36 : (36 : ℝ) ^ (1 / 2 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc50_eq : nmbC50 * 6 < 20 := by norm_num [nmbC50_def]
  nlinarith [nmbC50_pos]

/-- **Counterexample at `x₃ = 20 > c_L^Φ` to line 405**: at `x₃ = 20`, the Section V composite
amplitude modulation lies strictly inside `(bifF1, bifF2) = (150, 400)` rather than equaling
`bifF2 = 400`. -/
theorem bif_F_at_twenty_mem_Ioo :
    switchingThreshold nmbC50 gammaBar bifK2 bifPhi1 bifK1 < 20 ∧
      pwaF bifF1 bifF2 bifK3 bifK4 (nmbHillOutput gammaBar 20) ∈ Set.Ioo bifF1 bifF2 := by
  refine ⟨bif_cLPhi_lt_twenty.2, ?_, ?_⟩
  · have hgt := bif_F_gt_bifK3_gt_bifF1 (x₃ := 20) (by norm_num)
    exact hgt.1.trans hgt.2
  · set cR := switchingThreshold nmbC50 gammaBar bifK4 bifF2 bifK3
    have hcR20 : cR < 20 := by linarith [bif_cRF_lt_seven]
    have hcR_pos : 0 < cR := by linarith [three_lt_bif_cRF]
    have hmid : bifK3 < bifF2 := by norm_num [bifK3, bifF2]
    have hhigh : bifF2 < 100 * bifK4 + bifK3 := by norm_num [bifF2, bifK4, bifK3]
    obtain ⟨_, hcR_eval⟩ := eval_hillAffine_switchingThreshold nmbC50_pos gammaBar_pos hmid.ne'
      (switchingRadicand_pos_of_pos_slope hmid hhigh)
    have hanti := strictAntiOn_hillAffine_of_pos nmbC50_pos gammaBar_pos
      (by norm_num [bifK4] : (0 : ℝ) < bifK4) bifK3
    have hlt_F2 : bifK4 * hillOutput nmbC50 gammaBar 20 + bifK3 < bifF2 := by
      rw [← hcR_eval]
      exact hanti hcR_pos.le (by norm_num) hcR20
    have hF12 : bifF1 ≤ bifF2 := by norm_num [bifF1, bifF2]
    have hF1lt : bifF1 < bifF2 := by norm_num [bifF1, bifF2]
    rw [pwaF_eq_max_min hF12, nmbHillOutput_def]
    exact max_lt hF1lt ((min_le_right _ _).trans_lt hlt_F2)

end Papers.arxiv_2502_19878
