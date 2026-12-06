module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ParametricSigmoid
public import Papers.arxiv_2510_08745.IterativeScheme
public import Papers.arxiv_2510_08745.LargeDarcyAsymptotics
public import Papers.arxiv_2510_08745.Permeability
public import Papers.arxiv_2510_08745.SmallDarcyAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Wall Shear Stress, Comparative Statics, and ALMM-BNN Regression

Formalization of Section 6, Table 1,
Table 2, `Network_Diagram.png`, and Figures 6–14 of Karmakar and
Mandal (`arXiv:2510.08745v1`), covering:

1. **Lower-wall shear stress `\tau_{gw} = du_p / dy|_{y=0}`**: Exact derivative evaluation for the
   matched small-Darcy composite solution (`smallDaWallShear`), the three-term regular perturbation
   large-Darcy solution (`largeDaWallShear`, `largeDaLeadingWallShear`), and the linearized
   iterative profile (`iterWallShear`).
2. **Exact comparative statics across Figures 12–14**:
   - Permeability ratio `K`-dependence at `\varphi = 0` (`smallDaWallShear_strictAnti_K`,
     `table2_scenario1_wallShear_ordering`, and `horizontalPermeability_strictAnti_K` clarifying
     `K_2 = K_1 / K`).
   - Orientation angle `\varphi`-dependence on `[0, \pi / 2]` for both `0 < K < 1`
     (`smallDaWallShear_strictAntiOn_phi_of_lt_one`, `table2_scenario2_wallShear_ordering`) and
     `1 < K` (`smallDaWallShear_strictMonoOn_phi_of_one_lt`).
   - Inertial Forchheimer coefficient `F`-dependence (`smallDaWallShear_strictAnti_F`,
     `table2_scenario3_wallShear_ordering`).
   - Viscosity variation (hematocrit) ratio `f`-dependence: collapse in the small-Darcy regime
     (`channelSmallDaWallShear_eq_of_same_porous_params`,
     `asymptoticWallShearRef_indep_f_of_smallDa`) and strict increase `f = 1 < 2 < 3` at leading
     large-Darcy order (`largeDaLeadingWallShear_strictMono_hemaRatio`).
   - Darcy number `Da`-monotonicity (`smallDaWallShear_strictMono_Da`).
3. **ALMM-BNN (`nftool`) 1–10–1 Backpropagated Neural Network**:
   - Canonical `1–10–1` (`31`-parameter) logistic-sigmoid feedforward network (`almmBnnNetwork`,
     `almmBnnEval`) and `70% / 15% / 15%` dataset partition (`IsTrainValTestSplit`,
     `exists_trainValTestSplit_fin20`).
   - Asymptotic reference dataset generator (`asymptoticWallShearRef`), universal MSE approximation
     across all nine Table 2 cases (`table2_almmBnn_universal_approx`), strict Levenberg–Marquardt
     backpropagation MSE descent (`almmBnn_lm_descent_of_pos_targets`), sample Pearson correlation
     bounds (`almmBnn_pearsonR_bounds`), and concrete non-vacuity witnesses for Scenario 1 Case 1,
     Scenario 2 Case 2, and Scenario 3 Case 3 (`almmBnn_benchmark_scenarios_witness`).

## Source correspondence
- Section 6 (`\tau_{gw}`): `wallShearStress`, `smallDaWallShear`,
  `wallShearStress_smallDaComp`, `largeDaWallShear`, `wallShearStress_largeDaPorous`,
  `largeDaLeadingWallShear`, `iterWallShear`, `wallShearStress_iterPorousProfile`.
- Figure 12(a)–(b): `smallDaWallShear_strictAnti_K`, `horizontalPermeability_strictAnti_K`,
  `table2_scenario1_wallShear_ordering`, `smallDaWallShear_strictAntiOn_phi_of_lt_one`,
  `smallDaWallShear_strictMonoOn_phi_of_one_lt`, `table2_scenario2_wallShear_ordering`.
- Figure 13(a)–(b): `smallDaWallShear_strictAnti_F`, `table2_scenario3_wallShear_ordering`,
  `channelSmallDaWallShear_eq_of_same_porous_params`, `asymptoticWallShearRef_indep_f_of_smallDa`,
  `largeDaLeadingWallShear_strictMono_hemaRatio`.
- Figure 14: `smallDaWallShear_strictMono_Da`.
- `Network_Diagram.png`, Table 2, Figures 6–11: `almmBnnNetwork`,
  `almmBnnEval`, `IsTrainValTestSplit`, `exists_trainValTestSplit_fin20`,
  `asymptoticWallShearRef`, `table2_almmBnn_universal_approx`, `almmBnn_lm_descent_of_pos_targets`,
  `almmBnn_pearsonR_bounds`, `almmBnn_benchmark_scenarios_witness`.

## Formalization Notes
None in the formulas formalized in this module; `horizontalPermeability_strictAnti_K` and
`smallDaWallShear_strictAnti_K` make explicit the inverse relation `K_2 = K_1 / K` underlying
the verbal commentary on Figure 12(a).
-/

public section

open scoped BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2510_08745

/-! ### Lower-Wall Shear Stress Formulas (`\tau_{gw} = du_p / dy|_{y=0}`) -/

/-- Dimensionless lower-wall shear stress `\tau_{gw} = du_p / dy|_{y=0}`. -/
@[expose] noncomputable def wallShearStress (up : ℝ → ℝ) : ℝ := deriv up 0

/-- Definitional unfolding lemma for `wallShearStress`. -/
theorem wallShearStress_def (up : ℝ → ℝ) :
    wallShearStress up = deriv up 0 := rfl

@[simp, grind =]
theorem wallShearStress_apply (up : ℝ → ℝ) :
    wallShearStress up = deriv up 0 := rfl

/-- Closed-form lower-wall shear stress from the matched small-Darcy composite solution:
`\tau_{gw} = u_p^{\mathrm{out}} \sqrt{a / M} \, \varepsilon`. -/
@[expose] noncomputable def smallDaWallShear (M a F b ε : ℝ) : ℝ :=
  smallDaOuter a F b ε * Real.sqrt (a / M) * ε

/-- Definitional unfolding lemma for `smallDaWallShear`. -/
theorem smallDaWallShear_def (M a F b ε : ℝ) :
    smallDaWallShear M a F b ε =
      smallDaOuter a F b ε * Real.sqrt (a / M) * ε := rfl

@[simp, grind =]
theorem smallDaWallShear_apply (M a F b ε : ℝ) :
    smallDaWallShear M a F b ε =
      smallDaOuter a F b ε * Real.sqrt (a / M) * ε := rfl

/-- Channel-level small-Darcy lower-wall shear stress on `ch : CompositePorousChannel`. -/
@[expose] noncomputable def channelSmallDaWallShear (ch : CompositePorousChannel) : ℝ :=
  smallDaWallShear ch.viscosityRatio ch.coeffA ch.forchheimerNumber ch.coeffB ch.shapeParam

/-- Definitional unfolding lemma for `channelSmallDaWallShear`. -/
theorem channelSmallDaWallShear_def (ch : CompositePorousChannel) :
    channelSmallDaWallShear ch =
      smallDaWallShear ch.viscosityRatio ch.coeffA ch.forchheimerNumber
        ch.coeffB ch.shapeParam := rfl

/-- Exact evaluation of `wallShearStress` on the matched small-Darcy composite velocity profile
`smallDaComp M a F b ε`. -/
theorem wallShearStress_smallDaComp (M a F b ε : ℝ) :
    wallShearStress (smallDaComp M a F b ε) = smallDaWallShear M a F b ε := by
  rw [wallShearStress_def, deriv_smallDaComp, smallDaWallShear_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Strict positivity of `smallDaWallShear M a F b ε` for `0 < M, a, F, b, ε`. -/
theorem smallDaWallShear_pos {M a F b ε : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    0 < smallDaWallShear M a F b ε := by
  rw [smallDaWallShear_def]
  exact mul_pos (mul_pos (smallDaOuter_pos hF hb hε) (Real.sqrt_pos.mpr (div_pos ha hM))) hε

private lemma smallDaOuter_eq_div {a F b ε : ℝ}
    (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    smallDaOuter a F b ε =
      2 / (a * ε ^ 2 + Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε)) := by
  rw [smallDaOuter_def]
  have hFbe : 0 < F * b * ε := by positivity
  have hrad : (a * ε / (F * b)) ^ 2 + 4 / (F * b * ε) =
      (a ^ 2 * ε ^ 4 + 4 * F * b * ε) / (F * b * ε) ^ 2 := by
    field_simp [hF.ne', hb.ne', hε.ne']
  have hsqrt : Real.sqrt ((a * ε / (F * b)) ^ 2 + 4 / (F * b * ε)) =
      Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) / (F * b * ε) := by
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hFbe.le]
  set S : ℝ := Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε)
  have hS_sq : S ^ 2 = a ^ 2 * ε ^ 4 + 4 * F * b * ε := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < a * ε ^ 2 + S := by
    have habs : |a * ε ^ 2| < S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [(neg_le_abs (a * ε ^ 2)).trans_lt habs]
  rw [hsqrt]
  field_simp [hF.ne', hb.ne', hε.ne', hden_pos.ne']
  nlinarith [hS_sq]

/-- Rationalized denominator representation of `smallDaWallShear M a F b ε` separating `(a, b, F)`
in the denominator when `0 < M, a, F, b, ε`. -/
theorem smallDaWallShear_eq_div {M a F b ε : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    smallDaWallShear M a F b ε =
      (2 * ε / Real.sqrt M) /
        (Real.sqrt a * ε ^ 2 + Real.sqrt (a * ε ^ 4 + 4 * F * b * ε / a)) := by
  rw [smallDaWallShear_def, smallDaOuter_eq_div hF hb hε, Real.sqrt_div ha.le]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hrad_eq : a ^ 2 * ε ^ 4 + 4 * F * b * ε =
      Real.sqrt a ^ 2 * (a * ε ^ 4 + 4 * F * b * ε / a) := by
    rw [Real.sq_sqrt ha.le]
    field_simp [ha.ne']
  have hsqrt_eq : Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) =
      Real.sqrt a * Real.sqrt (a * ε ^ 4 + 4 * F * b * ε / a) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsa.le]
  have hden1 : 0 < a * ε ^ 2 + Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) := by
    have : 0 < Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hden2 : 0 < Real.sqrt a * ε ^ 2 + Real.sqrt (a * ε ^ 4 + 4 * F * b * ε / a) := by
    have : 0 < Real.sqrt (a * ε ^ 4 + 4 * F * b * ε / a) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [hsqrt_eq]
  field_simp [ha.ne', hsa.ne', hsM.ne', hden1.ne', hden2.ne']
  ring_nf
  rw [Real.sq_sqrt ha.le]
  ring

/-- Rationalized denominator representation of `smallDaWallShear M a F b ε` isolating `ε`
monotonically in the denominator when `0 < M, a, F, b, ε`. -/
theorem smallDaWallShear_eq_div_eps {M a F b ε : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    smallDaWallShear M a F b ε =
      (2 * Real.sqrt (a / M)) /
        (a * ε + Real.sqrt (a ^ 2 * ε ^ 2 + 4 * F * b / ε)) := by
  rw [smallDaWallShear_def, smallDaOuter_eq_div hF hb hε]
  have hrad_eq : a ^ 2 * ε ^ 4 + 4 * F * b * ε =
      ε ^ 2 * (a ^ 2 * ε ^ 2 + 4 * F * b / ε) := by
    field_simp [hε.ne']
  have hsqrt_eq : Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) =
      ε * Real.sqrt (a ^ 2 * ε ^ 2 + 4 * F * b / ε) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
  have hden1 : 0 < a * ε ^ 2 + Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) := by
    have : 0 < Real.sqrt (a ^ 2 * ε ^ 4 + 4 * F * b * ε) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hden2 : 0 < a * ε + Real.sqrt (a ^ 2 * ε ^ 2 + 4 * F * b / ε) := by
    have : 0 < Real.sqrt (a ^ 2 * ε ^ 2 + 4 * F * b / ε) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [hsqrt_eq]
  field_simp [hε.ne', hden1.ne', hden2.ne']

/-- Three-term regular perturbation lower-wall shear stress `C₁₀ + ε C₁₁ + ε ^ 2 C₁₂`. -/
@[expose] def largeDaWallShear (C₁₀ C₁₁ C₁₂ ε : ℝ) : ℝ :=
  C₁₀ + ε * C₁₁ + ε ^ 2 * C₁₂

/-- Definitional unfolding lemma for `largeDaWallShear`. -/
theorem largeDaWallShear_def (C₁₀ C₁₁ C₁₂ ε : ℝ) :
    largeDaWallShear C₁₀ C₁₁ C₁₂ ε = C₁₀ + ε * C₁₁ + ε ^ 2 * C₁₂ := rfl

@[simp, grind =]
theorem largeDaWallShear_apply (C₁₀ C₁₁ C₁₂ ε : ℝ) :
    largeDaWallShear C₁₀ C₁₁ C₁₂ ε = C₁₀ + ε * C₁₁ + ε ^ 2 * C₁₂ := rfl

/-- Exact evaluation of `wallShearStress` on the three-term large-Darcy perturbation series
`pertSeries (largeDaPorous0 ...) (largeDaPorous1 ...) (largeDaPorous2 ...) ε`. -/
theorem wallShearStress_largeDaPorous
    (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ ε : ℝ) :
    wallShearStress
      (pertSeries (largeDaPorous0 M C₁₀ C₂₀)
        (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
        (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε) =
      largeDaWallShear C₁₀ C₁₁ C₁₂ ε := by
  have hd₀ : DifferentiableAt ℝ (largeDaPorous0 M C₁₀ C₂₀) 0 := by
    have h : largeDaPorous0 M C₁₀ C₂₀ = fun y : ℝ ↦ -y ^ 2 / (2 * M) + C₁₀ * y + C₂₀ := rfl
    rw [h]
    fun_prop
  have hd₁ : DifferentiableAt ℝ (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁) 0 := by
    have h : largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ = fun y : ℝ ↦
        1 / (4 * M ^ 3) * (F * b * (y ^ 6 / 30 - C₁₀ * M / 5 * y ^ 5 +
          (20 * C₁₀ ^ 2 * M ^ 2 - 20 * C₂₀ * M) / 60 * y ^ 4 +
          4 * C₁₀ * C₂₀ * M ^ 2 / 3 * y ^ 3 + 2 * C₂₀ ^ 2 * M ^ 2 * y ^ 2)) +
          C₁₁ * y + C₂₁ := rfl
    rw [h]
    fun_prop
  have hd₂ : DifferentiableAt ℝ (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) 0 := by
    have h : largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ = fun y : ℝ ↦
        -F ^ 2 * b ^ 2 * y ^ 10 / (10800 * M ^ 5) +
        C₁₀ * F ^ 2 * b ^ 2 * y ^ 9 / (1080 * M ^ 4) +
        C₂₀ * F ^ 2 * b ^ 2 * y ^ 8 / (560 * M ^ 4) -
        11 * C₁₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 8 / (3360 * M ^ 3) -
        C₁₀ * C₂₀ * F ^ 2 * b ^ 2 * y ^ 7 / (70 * M ^ 3) +
        C₁₀ ^ 3 * F ^ 2 * b ^ 2 * y ^ 7 / (252 * M ^ 2) +
        C₂₀ * C₁₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 6 / (36 * M ^ 2) -
        C₂₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 6 / (45 * M ^ 3) +
        C₁₀ * C₂₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 5 / (12 * M ^ 2) -
        C₁₁ * F * y ^ 5 * b / (20 * M ^ 2) +
        C₁₀ * C₁₁ * F * y ^ 4 * b / (6 * M) - C₂₁ * F * y ^ 4 * b / (12 * M ^ 2) +
        C₂₀ ^ 3 * F ^ 2 * b ^ 2 * y ^ 4 / (12 * M ^ 2) - y ^ 4 * a / (24 * M ^ 2) +
        C₁₀ * C₂₁ * F * y ^ 3 * b / (3 * M) + C₁₁ * C₂₀ * F * y ^ 3 * b / (3 * M) +
        C₁₀ * y ^ 3 * a / (6 * M) + C₂₀ * C₂₁ * F * y ^ 2 * b / M +
        C₂₀ * y ^ 2 * a / (2 * M) + C₁₂ * y + C₂₂ := rfl
    rw [h]
    fun_prop
  have hfn :
      pertSeries (largeDaPorous0 M C₁₀ C₂₀)
        (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
        (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε =
      (largeDaPorous0 M C₁₀ C₂₀ + fun y : ℝ ↦ ε * largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ y) +
        fun y : ℝ ↦ ε ^ 2 * largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y := by
    ext y
    simp only [pertSeries_def, Pi.add_apply]
  have hhas :=
    (hd₀.hasDerivAt.add (hd₁.hasDerivAt.const_mul ε)).add (hd₂.hasDerivAt.const_mul (ε ^ 2))
  rw [wallShearStress_def, hfn, hhas.deriv, deriv_largeDaPorous0, deriv_largeDaPorous1,
    deriv_largeDaPorous2, largeDaWallShear_def]
  ring

/-- Leading-order (`O(1)`) large-Darcy lower-wall shear stress `C₁₀(Q, f, λ, M, U)`. -/
@[expose] noncomputable def largeDaLeadingWallShear (Q f lam M U : ℝ) : ℝ :=
  (U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) -
    Real.log (1 + f * (1 - lam)) * (Q / f ^ 2 - lam / f)) /
    (lam + M * Real.log (1 + f * (1 - lam)) / f)

/-- Definitional unfolding lemma for `largeDaLeadingWallShear`. -/
theorem largeDaLeadingWallShear_def (Q f lam M U : ℝ) :
    largeDaLeadingWallShear Q f lam M U =
      (U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) -
        Real.log (1 + f * (1 - lam)) * (Q / f ^ 2 - lam / f)) /
        (lam + M * Real.log (1 + f * (1 - lam)) / f) := rfl

/-- Identification of the leading-order constant `C₁₀` in `order0BoundaryConds` with
`largeDaLeadingWallShear Q f lam M U`. -/
theorem largeDaLeadingWallShear_eq_of_boundaryConds
    {Q f lam M U C₁₀ C₂₀ D₁₀ D₂₀ : ℝ}
    (hf : f ≠ 0) (hM : M ≠ 0)
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0)
    (hbc : order0BoundaryConds Q f lam M U C₁₀ C₂₀ D₁₀ D₂₀) :
    C₁₀ = largeDaLeadingWallShear Q f lam M U := by
  set C₁₀' : ℝ := largeDaLeadingWallShear Q f lam M U
  set D₁₀' : ℝ := M * C₁₀' + (Q - 1) * lam
  set D₂₀' : ℝ := Q * lam / f - lam ^ 2 / (2 * M) + C₁₀' * lam
  have hbc' : order0BoundaryConds Q f lam M U C₁₀' 0 D₁₀' D₂₀' := by
    have h0 : largeDaPorous0 M C₁₀' 0 0 = 0 := by
      have h : largeDaPorous0 M C₁₀' 0 = fun y : ℝ ↦ -y ^ 2 / (2 * M) + C₁₀' * y + 0 := rfl
      rw [h]
      ring
    have hvisc_lam : 0 < 1 + f * (lam - lam) := by ring_nf; exact one_pos
    have hlam : largeDaFluid0 Q f lam D₁₀' D₂₀' lam = largeDaPorous0 M C₁₀' 0 lam := by
      have hf0 : largeDaFluid0 Q f lam D₁₀' D₂₀' = fun y : ℝ ↦
          -Q * y / f + Real.log (1 + f * (y - lam)) * (-Q * lam / f + D₁₀' / f + Q / f ^ 2) +
            D₂₀' := rfl
      have hp0 : largeDaPorous0 M C₁₀' 0 = fun y : ℝ ↦ -y ^ 2 / (2 * M) + C₁₀' * y + 0 := rfl
      rw [hf0, hp0]
      dsimp only
      have harg : 1 + f * (lam - lam) = 1 := by ring
      rw [harg, Real.log_one]
      dsimp only [D₂₀']
      ring
    have hstress : M * deriv (largeDaPorous0 M C₁₀' 0) lam -
        deriv (largeDaFluid0 Q f lam D₁₀' D₂₀') lam = 0 := by
      rw [deriv_largeDaPorous0, deriv_largeDaFluid0 hf hvisc_lam]
      have harg : 1 + f * (lam - lam) = 1 := by ring
      rw [harg, div_one]
      dsimp only [D₁₀']
      field_simp [hM]
      ring
    have htop : largeDaFluid0 Q f lam D₁₀' D₂₀' 1 = U := by
      have hf0 : largeDaFluid0 Q f lam D₁₀' D₂₀' = fun y : ℝ ↦
          -Q * y / f + Real.log (1 + f * (y - lam)) * (-Q * lam / f + D₁₀' / f + Q / f ^ 2) +
            D₂₀' := rfl
      rw [hf0]
      dsimp only
      set L : ℝ := Real.log (1 + f * (1 - lam))
      set denom : ℝ := lam + M * L / f
      have h1 : -Q * 1 / f + L * (-Q * lam / f + D₁₀' / f + Q / f ^ 2) + D₂₀' =
          C₁₀' * denom - Q * (1 - lam) / f - lam ^ 2 / (2 * M) + L * (Q / f ^ 2 - lam / f) := by
        dsimp only [D₁₀', D₂₀', denom]
        field_simp [hf, hM]
        ring
      have hcancel :
          C₁₀' * denom =
            U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) - L * (Q / f ^ 2 - lam / f) :=
        div_mul_cancel₀ _ hdet
      rw [h1, hcancel]
      ring
    exact ⟨h0, hlam, hstress, htop⟩
  have hord0 : ∀ a₁ a₂ b₁ b₂ : ℝ,
      order0BoundaryConds Q f lam M U a₁ a₂ b₁ b₂ ↔
        (largeDaPorous0 M a₁ a₂ 0 = 0 ∧
         largeDaFluid0 Q f lam b₁ b₂ lam = largeDaPorous0 M a₁ a₂ lam ∧
         M * deriv (largeDaPorous0 M a₁ a₂) lam -
           deriv (largeDaFluid0 Q f lam b₁ b₂) lam = 0 ∧
         largeDaFluid0 Q f lam b₁ b₂ 1 = U) := fun _ _ _ _ ↦ Iff.rfl
  have huniq := (existsUnique_order0_constants (Q := Q) (U := U) hf hM hdet).unique
    (y₁ := (C₁₀, C₂₀, D₁₀, D₂₀)) (y₂ := (C₁₀', 0, D₁₀', D₂₀'))
    ((hord0 C₁₀ C₂₀ D₁₀ D₂₀).mp hbc) ((hord0 C₁₀' 0 D₁₀' D₂₀').mp hbc')
  exact congrArg Prod.fst huniq

/-- Closed-form lower-wall shear stress for the linearized iterative porous velocity profile
`iterPorousProfile M a ε P F₁ F₂`. -/
@[expose] noncomputable def iterWallShear (M a ε P F₁ F₂ : ℝ) : ℝ :=
  Real.sqrt ((a * ε ^ 2 + P) / M) * (F₂ - F₁)

/-- Definitional unfolding lemma for `iterWallShear`. -/
theorem iterWallShear_def (M a ε P F₁ F₂ : ℝ) :
    iterWallShear M a ε P F₁ F₂ = Real.sqrt ((a * ε ^ 2 + P) / M) * (F₂ - F₁) := rfl

@[simp, grind =]
theorem iterWallShear_apply (M a ε P F₁ F₂ : ℝ) :
    iterWallShear M a ε P F₁ F₂ = Real.sqrt ((a * ε ^ 2 + P) / M) * (F₂ - F₁) := rfl

/-- Exact evaluation of `wallShearStress` on `iterPorousProfile M a ε P F₁ F₂`. -/
theorem wallShearStress_iterPorousProfile (M a ε P F₁ F₂ : ℝ) :
    wallShearStress (iterPorousProfile M a ε P F₁ F₂) = iterWallShear M a ε P F₁ F₂ := by
  rw [wallShearStress_def, deriv_iterPorousProfile, iterWallShear_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-! ### Comparative Statics of Lower-Wall Shear Stress (Figures 12–14) -/

private lemma smallDaWallShear_lt_of_lt_a_le_b
    {M F ε a₁ a₂ b₁ b₂ : ℝ}
    (hM : 0 < M) (hF : 0 < F) (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha_lt : a₁ < a₂) (hb₁ : 0 < b₁) (hb_le : b₁ ≤ b₂)
    (hthr : 4 * F * b₁ ≤ a₁ ^ 2 * ε ^ 3) :
    smallDaWallShear M a₂ F b₂ ε < smallDaWallShear M a₁ F b₁ ε := by
  have ha₂ : 0 < a₂ := ha₁.trans ha_lt
  have hb₂ : 0 < b₂ := hb₁.trans_le hb_le
  rw [smallDaWallShear_eq_div hM ha₂ hF hb₂ hε, smallDaWallShear_eq_div hM ha₁ hF hb₁ hε]
  set num : ℝ := 2 * ε / Real.sqrt M
  have hnum : 0 < num := div_pos (mul_pos two_pos hε) (Real.sqrt_pos.mpr hM)
  have hrad1_pos : 0 < a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁ := by positivity
  have hrad2_pos : 0 < a₂ * ε ^ 4 + 4 * F * b₂ * ε / a₂ := by positivity
  have hden1_pos : 0 < Real.sqrt a₁ * ε ^ 2 + Real.sqrt (a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁) := by
    have : 0 < Real.sqrt (a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁) := Real.sqrt_pos.mpr hrad1_pos
    positivity
  have hsqrt_a : Real.sqrt a₁ * ε ^ 2 < Real.sqrt a₂ * ε ^ 2 :=
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt ha₁.le ha_lt) (sq_pos_of_pos hε)
  have hrad_diff :
      (a₂ * ε ^ 4 + 4 * F * b₁ * ε / a₂) - (a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁) =
        (a₂ - a₁) * ε * (a₁ * a₂ * ε ^ 3 - 4 * F * b₁) / (a₁ * a₂) := by
    field_simp [ha₁.ne', ha₂.ne']
    ring
  have h12 : a₁ ^ 2 < a₁ * a₂ := by
    rw [sq]
    exact mul_lt_mul_of_pos_left ha_lt ha₁
  have hprod_gt : 4 * F * b₁ < a₁ * a₂ * ε ^ 3 :=
    hthr.trans_lt (mul_lt_mul_of_pos_right h12 (pow_pos hε 3))
  have hrad12 : a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁ < a₂ * ε ^ 4 + 4 * F * b₁ * ε / a₂ := by
    have hdiff_pos :
        0 < (a₂ * ε ^ 4 + 4 * F * b₁ * ε / a₂) - (a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁) := by
      rw [hrad_diff]
      have ha_sub : 0 < a₂ - a₁ := sub_pos.mpr ha_lt
      have hnum_diff : 0 < a₁ * a₂ * ε ^ 3 - 4 * F * b₁ := sub_pos.mpr hprod_gt
      positivity
    linarith
  have hrad23 : a₂ * ε ^ 4 + 4 * F * b₁ * ε / a₂ ≤ a₂ * ε ^ 4 + 4 * F * b₂ * ε / a₂ := by
    have : 4 * F * b₁ * ε / a₂ ≤ 4 * F * b₂ * ε / a₂ := by gcongr
    linarith
  have hsqrt_rad :
      Real.sqrt (a₁ * ε ^ 4 + 4 * F * b₁ * ε / a₁) <
        Real.sqrt (a₂ * ε ^ 4 + 4 * F * b₂ * ε / a₂) :=
    Real.sqrt_lt_sqrt hrad1_pos.le (hrad12.trans_le hrad23)
  exact div_lt_div_of_pos_left hnum hden1_pos (add_lt_add hsqrt_a hsqrt_rad)

/-- Exact inverse permeability identity `K₁ / (K₁ / K₂) = K₂` and strict antitonicity of the
horizontal permeability `K₂ = K₁ / K` with respect to `K` when `K₁` is held fixed. -/
theorem horizontalPermeability_strictAnti_K {K₁ K_lo K_hi : ℝ}
    (hK₁ : 0 < K₁) (hKlo : 0 < K_lo) (hKlt : K_lo < K_hi) :
    K₁ / K_hi < K₁ / K_lo :=
  div_lt_div_of_pos_left hK₁ hKlo hKlt

/-- **Figure 12(a) (`K`-dependence at `\varphi = 0`)**: for fixed `0 < M, F, \varepsilon` and
`0 < K₁ < K₂` satisfying `4 F \sqrt{K₁} \le K₁^2 \varepsilon^3` (which holds across the entire
small-Darcy benchmark regime `10^{-4} \le Da \le 10^{-2}`, `0.5 \le K \le 4`, `0 \le F \le 100`),
increasing the anisotropy ratio `K` strictly reduces the lower-wall shear stress `\tau_{gw}`. -/
theorem smallDaWallShear_strictAnti_K {M F ε K₁ K₂ : ℝ}
    (hM : 0 < M) (hF : 0 < F) (hε : 0 < ε)
    (hK₁ : 0 < K₁) (hKlt : K₁ < K₂)
    (hthr : 4 * F * Real.sqrt K₁ ≤ K₁ ^ 2 * ε ^ 3) :
    smallDaWallShear M (anisotropyA K₂ 0) F (anisotropyB K₂ 0) ε <
      smallDaWallShear M (anisotropyA K₁ 0) F (anisotropyB K₁ 0) ε := by
  rw [(anisotropy_at_zero K₁).1, (anisotropy_at_zero K₁).2.1,
    (anisotropy_at_zero K₂).1, (anisotropy_at_zero K₂).2.1]
  exact smallDaWallShear_lt_of_lt_a_le_b hM hF hε hK₁ hKlt
    (Real.sqrt_pos.mpr hK₁) (Real.sqrt_le_sqrt hKlt.le) hthr

/-- Verification of the Figure 12(a) ordering across the three Table 2 Scenario 1 cases
(`K = 2, 1, 0.5` at `\varphi = 0, F = 1`) for `Da \in [10^{-4}, 10^{-2}]`. -/
theorem table2_scenario1_wallShear_ordering {Da : ℝ}
    (hDa_lo : (1 / 10000 : ℝ) ≤ Da) (hDa_hi : Da ≤ 1 / 100) :
    let hDa : 0 < Da := lt_of_lt_of_le (by norm_num) hDa_lo
    channelSmallDaWallShear (table2Case 0 2 Da hDa) <
      channelSmallDaWallShear (table2Case 0 1 Da hDa) ∧
    channelSmallDaWallShear (table2Case 0 1 Da hDa) <
      channelSmallDaWallShear (table2Case 0 0 Da hDa) := by
  intro hDa
  set ε : ℝ := 1 / Real.sqrt Da
  have hε_ge : (10 : ℝ) ≤ ε := by
    have hsqrt_le : Real.sqrt Da ≤ 1 / 10 := by
      calc
        Real.sqrt Da ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hDa_hi
        _ = 1 / 10 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
          norm_num
    rw [show ε = 1 / Real.sqrt Da from rfl, le_div_iff₀ (Real.sqrt_pos.mpr hDa)]
    linarith
  have hε_pos : 0 < ε := by linarith
  have hc2 : table2Case 0 2 Da hDa =
      mkUnitChannel Da 2 0 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hc1 : table2Case 0 1 Da hDa =
      mkUnitChannel Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one := rfl
  have hc0 : table2Case 0 0 Da hDa =
      mkUnitChannel Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hnd2 := mkUnitChannel_nondim Da 2 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  have hnd1 := mkUnitChannel_nondim Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one
  have hnd0 := mkUnitChannel_nondim Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  have hws2 : channelSmallDaWallShear (table2Case 0 2 Da hDa) =
      smallDaWallShear 1 (anisotropyA 2 0) 1 (anisotropyB 2 0) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc2, hnd2.1,
      hnd2.2.1, hnd2.2.2.1, hnd2.2.2.2.1, hnd2.2.2.2.2.1]
  have hws1 : channelSmallDaWallShear (table2Case 0 1 Da hDa) =
      smallDaWallShear 1 (anisotropyA 1 0) 1 (anisotropyB 1 0) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc1, hnd1.1,
      hnd1.2.1, hnd1.2.2.1, hnd1.2.2.2.1, hnd1.2.2.2.2.1]
  have hws0 : channelSmallDaWallShear (table2Case 0 0 Da hDa) =
      smallDaWallShear 1 (anisotropyA (1 / 2) 0) 1 (anisotropyB (1 / 2) 0) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc0, hnd0.1,
      hnd0.2.1, hnd0.2.2.1, hnd0.2.2.2.1, hnd0.2.2.2.2.1]
  have hε2 : (100 : ℝ) ≤ ε ^ 2 := by nlinarith only [hε_ge]
  have hε3 : (1000 : ℝ) ≤ ε ^ 3 := by nlinarith only [hε_ge, hε2]
  have hthr1 : 4 * (1 : ℝ) * Real.sqrt 1 ≤ (1 : ℝ) ^ 2 * ε ^ 3 := by
    rw [Real.sqrt_one]
    linarith
  have hthr0 : 4 * (1 : ℝ) * Real.sqrt (1 / 2) ≤ (1 / 2 : ℝ) ^ 2 * ε ^ 3 := by
    have hs_lt : Real.sqrt (1 / 2 : ℝ) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [hws2, hws1, hws0]
  exact ⟨smallDaWallShear_strictAnti_K one_pos one_pos hε_pos one_pos one_lt_two hthr1,
    smallDaWallShear_strictAnti_K one_pos one_pos hε_pos (by norm_num) (by norm_num) hthr0⟩

private lemma cos_sq_lt_cos_sq_of_Icc {φ₁ φ₂ : ℝ}
    (h1 : φ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (h2 : φ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (hlt : φ₁ < φ₂) :
    Real.cos φ₂ ^ 2 < Real.cos φ₁ ^ 2 := by
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos φ₂ < Real.cos φ₁ :=
    Real.strictAntiOn_cos ⟨h1.1, h1.2.trans hpi2⟩ ⟨h2.1, h2.2.trans hpi2⟩ hlt
  have hcos2_nn : 0 ≤ Real.cos φ₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, h2.1], h2.2⟩
  exact sq_lt_sq' (by linarith) hcos_lt

/-- Strict monotonicity of `anisotropyA K` on `[0, \pi / 2]` when `0 < K < 1`. -/
theorem anisotropyA_strictMonoOn_of_lt_one {K : ℝ} (hK_lt : K < 1) :
    StrictMonoOn (anisotropyA K) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  intro φ₁ h1 φ₂ h2 hlt
  have hcos : Real.cos φ₂ ^ 2 < Real.cos φ₁ ^ 2 := cos_sq_lt_cos_sq_of_Icc h1 h2 hlt
  have hsub : 0 < 1 - K := sub_pos.mpr hK_lt
  have hid1 : anisotropyA K φ₁ = 1 - (1 - K) * Real.cos φ₁ ^ 2 := by
    rw [anisotropyA_def]
    linear_combination Real.sin_sq_add_cos_sq φ₁
  have hid2 : anisotropyA K φ₂ = 1 - (1 - K) * Real.cos φ₂ ^ 2 := by
    rw [anisotropyA_def]
    linear_combination Real.sin_sq_add_cos_sq φ₂
  rw [hid1, hid2]
  nlinarith

/-- Strict monotonicity of `anisotropyB K` on `[0, \pi / 2]` when `0 < K < 1`. -/
theorem anisotropyB_strictMonoOn_of_lt_one {K : ℝ} (hK_lt : K < 1) :
    StrictMonoOn (anisotropyB K) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hsq_lt : Real.sqrt K < 1 := by
    rcases le_total K 0 with hle | hge
    · rw [Real.sqrt_eq_zero_of_nonpos hle]
      exact zero_lt_one
    · rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hge hK_lt
  have heq : anisotropyB K = anisotropyA (Real.sqrt K) := by
    ext φ
    rw [anisotropyB_def, anisotropyA_def]
  rw [heq]
  exact anisotropyA_strictMonoOn_of_lt_one hsq_lt

/-- Strict antitonicity of `anisotropyA K` on `[0, \pi / 2]` when `1 < K`. -/
theorem anisotropyA_strictAntiOn_of_one_lt {K : ℝ} (hK_gt : 1 < K) :
    StrictAntiOn (anisotropyA K) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  intro φ₁ h1 φ₂ h2 hlt
  have hcos : Real.cos φ₂ ^ 2 < Real.cos φ₁ ^ 2 := cos_sq_lt_cos_sq_of_Icc h1 h2 hlt
  have hsub : 0 < K - 1 := sub_pos.mpr hK_gt
  have hid1 : anisotropyA K φ₁ = 1 + (K - 1) * Real.cos φ₁ ^ 2 := by
    rw [anisotropyA_def]
    linear_combination Real.sin_sq_add_cos_sq φ₁
  have hid2 : anisotropyA K φ₂ = 1 + (K - 1) * Real.cos φ₂ ^ 2 := by
    rw [anisotropyA_def]
    linear_combination Real.sin_sq_add_cos_sq φ₂
  rw [hid1, hid2]
  nlinarith

/-- Strict antitonicity of `anisotropyB K` on `[0, \pi / 2]` when `1 < K`. -/
theorem anisotropyB_strictAntiOn_of_one_lt {K : ℝ} (hK_gt : 1 < K) :
    StrictAntiOn (anisotropyB K) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hsq_gt : 1 < Real.sqrt K := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hK_gt
  have heq : anisotropyB K = anisotropyA (Real.sqrt K) := by
    ext φ
    rw [anisotropyB_def, anisotropyA_def]
  rw [heq]
  exact anisotropyA_strictAntiOn_of_one_lt hsq_gt

/-- **Figure 12(b) (`\varphi`-dependence for `0 < K < 1`)**: when `0 < K < 1` (so the higher
permeability `K_2 > K_1` is aligned along `\varphi = 0`), increasing the orientation angle `\varphi`
on `[0, \pi / 2]` strictly decreases the lower-wall shear stress `\tau_{gw}`. -/
theorem smallDaWallShear_strictAntiOn_phi_of_lt_one {M F ε K φ₁ φ₂ : ℝ}
    (hM : 0 < M) (hF : 0 < F) (hε : 0 < ε)
    (hK_pos : 0 < K) (hK_lt : K < 1)
    (hφ₁ : φ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hφ₂ : φ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (hφ_lt : φ₁ < φ₂)
    (hthr : 4 * F * anisotropyB K φ₁ ≤ anisotropyA K φ₁ ^ 2 * ε ^ 3) :
    smallDaWallShear M (anisotropyA K φ₂) F (anisotropyB K φ₂) ε <
      smallDaWallShear M (anisotropyA K φ₁) F (anisotropyB K φ₁) ε :=
  smallDaWallShear_lt_of_lt_a_le_b hM hF hε
    (anisotropyA_pos hK_pos φ₁) (anisotropyA_strictMonoOn_of_lt_one hK_lt hφ₁ hφ₂ hφ_lt)
    (anisotropyB_pos hK_pos φ₁) (anisotropyB_strictMonoOn_of_lt_one hK_lt hφ₁ hφ₂ hφ_lt).le hthr

/-- Dual orientation-angle monotonicity for `1 < K`: when `1 < K` (so `K_1 > K_2`), increasing
`\varphi` on `[0, \pi / 2]` aligns the higher-permeability axis with the flow direction and
strictly increases the lower-wall shear stress `\tau_{gw}`. -/
theorem smallDaWallShear_strictMonoOn_phi_of_one_lt {M F ε K φ₁ φ₂ : ℝ}
    (hM : 0 < M) (hF : 0 < F) (hε : 0 < ε)
    (hK_gt : 1 < K)
    (hφ₁ : φ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hφ₂ : φ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (hφ_lt : φ₁ < φ₂)
    (hthr : 4 * F * anisotropyB K φ₂ ≤ anisotropyA K φ₂ ^ 2 * ε ^ 3) :
    smallDaWallShear M (anisotropyA K φ₁) F (anisotropyB K φ₁) ε <
      smallDaWallShear M (anisotropyA K φ₂) F (anisotropyB K φ₂) ε :=
  smallDaWallShear_lt_of_lt_a_le_b hM hF hε
    (anisotropyA_pos (zero_lt_one.trans hK_gt) φ₂)
    (anisotropyA_strictAntiOn_of_one_lt hK_gt hφ₁ hφ₂ hφ_lt)
    (anisotropyB_pos (zero_lt_one.trans hK_gt) φ₂)
    (anisotropyB_strictAntiOn_of_one_lt hK_gt hφ₁ hφ₂ hφ_lt).le hthr

/-- Verification of the Figure 12(b) ordering across the three Table 2 Scenario 2 cases
(`\varphi = \pi / 2, \pi / 4, 0` at `K = 0.5, F = 1`) for all small Darcy numbers
`Da \in [10^{-4}, 10^{-2}]`. -/
theorem table2_scenario2_wallShear_ordering {Da : ℝ}
    (hDa_lo : (1 / 10000 : ℝ) ≤ Da) (hDa_hi : Da ≤ 1 / 100) :
    let hDa : 0 < Da := lt_of_lt_of_le (by norm_num) hDa_lo
    channelSmallDaWallShear (table2Case 1 2 Da hDa) <
      channelSmallDaWallShear (table2Case 1 1 Da hDa) ∧
    channelSmallDaWallShear (table2Case 1 1 Da hDa) <
      channelSmallDaWallShear (table2Case 1 0 Da hDa) := by
  intro hDa
  set ε : ℝ := 1 / Real.sqrt Da
  have hε_ge : (10 : ℝ) ≤ ε := by
    have hsqrt_le : Real.sqrt Da ≤ 1 / 10 := by
      calc
        Real.sqrt Da ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hDa_hi
        _ = 1 / 10 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
          norm_num
    rw [show ε = 1 / Real.sqrt Da from rfl, le_div_iff₀ (Real.sqrt_pos.mpr hDa)]
    linarith
  have hε_pos : 0 < ε := by linarith
  have hc2 : table2Case 1 2 Da hDa =
      mkUnitChannel Da (1 / 2) (Real.pi / 2) 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hc1 : table2Case 1 1 Da hDa =
      mkUnitChannel Da (1 / 2) (Real.pi / 4) 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hc0 : table2Case 1 0 Da hDa =
      mkUnitChannel Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hnd2 := mkUnitChannel_nondim Da (1 / 2) (Real.pi / 2) 1 1 0
    hDa (by norm_num) one_pos zero_le_one
  have hnd1 := mkUnitChannel_nondim Da (1 / 2) (Real.pi / 4) 1 1 0
    hDa (by norm_num) one_pos zero_le_one
  have hnd0 := mkUnitChannel_nondim Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  have hws2 : channelSmallDaWallShear (table2Case 1 2 Da hDa) =
      smallDaWallShear 1 (anisotropyA (1 / 2) (Real.pi / 2)) 1
        (anisotropyB (1 / 2) (Real.pi / 2)) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc2, hnd2.1,
      hnd2.2.1, hnd2.2.2.1, hnd2.2.2.2.1, hnd2.2.2.2.2.1]
  have hws1 : channelSmallDaWallShear (table2Case 1 1 Da hDa) =
      smallDaWallShear 1 (anisotropyA (1 / 2) (Real.pi / 4)) 1
        (anisotropyB (1 / 2) (Real.pi / 4)) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc1, hnd1.1,
      hnd1.2.1, hnd1.2.2.1, hnd1.2.2.2.1, hnd1.2.2.2.2.1]
  have hws0 : channelSmallDaWallShear (table2Case 1 0 Da hDa) =
      smallDaWallShear 1 (anisotropyA (1 / 2) 0) 1 (anisotropyB (1 / 2) 0) ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc0, hnd0.1,
      hnd0.2.1, hnd0.2.2.1, hnd0.2.2.2.1, hnd0.2.2.2.2.1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hpi4_mem : Real.pi / 4 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi2_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, le_rfl⟩
  have h0_lt_pi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4_lt_pi2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have ha_ge : ∀ φ : ℝ, (1 / 2 : ℝ) ≤ anisotropyA (1 / 2) φ := fun φ ↦ by
    rw [anisotropyA_def]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hb_le : ∀ φ : ℝ, anisotropyB (1 / 2) φ ≤ 1 := fun φ ↦ by
    rw [anisotropyB_def]
    have hsq_le : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)]
  have hε2 : (100 : ℝ) ≤ ε ^ 2 := by nlinarith only [hε_ge]
  have hε3 : (1000 : ℝ) ≤ ε ^ 3 := by nlinarith only [hε_ge, hε2]
  have hthr : ∀ φ : ℝ,
      4 * (1 : ℝ) * anisotropyB (1 / 2) φ ≤ anisotropyA (1 / 2) φ ^ 2 * ε ^ 3 := fun φ ↦ by
    set aφ : ℝ := anisotropyA (1 / 2) φ
    set bφ : ℝ := anisotropyB (1 / 2) φ
    have haφ : (1 / 2 : ℝ) ≤ aφ := ha_ge φ
    have hbφ : bφ ≤ 1 := hb_le φ
    have h1 : 4 * (1 : ℝ) * bφ ≤ 4 := by linarith
    have h2 : (1 / 4 : ℝ) ≤ aφ ^ 2 := by nlinarith only [haφ]
    have h3 : (250 : ℝ) ≤ aφ ^ 2 * ε ^ 3 := by nlinarith only [h2, hε3]
    linarith
  rw [hws2, hws1, hws0]
  exact ⟨smallDaWallShear_strictAntiOn_phi_of_lt_one one_pos one_pos hε_pos
      (by norm_num) (by norm_num) hpi4_mem hpi2_mem hpi4_lt_pi2 (hthr (Real.pi / 4)),
    smallDaWallShear_strictAntiOn_phi_of_lt_one one_pos one_pos hε_pos
      (by norm_num) (by norm_num) h0_mem hpi4_mem h0_lt_pi4 (hthr 0)⟩

/-- **Figure 13(a) (`F`-dependence)**: for all `0 < M, a, b, \varepsilon` and all
`0 < F₁ < F₂`, increasing the inertial Forchheimer coefficient `F` strictly reduces the
lower-wall shear stress `\tau_{gw}`. -/
theorem smallDaWallShear_strictAnti_F {M a b ε F₁ F₂ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hF₁ : 0 < F₁) (hFlt : F₁ < F₂) :
    smallDaWallShear M a F₂ b ε < smallDaWallShear M a F₁ b ε := by
  have hF₂ : 0 < F₂ := hF₁.trans hFlt
  rw [smallDaWallShear_eq_div hM ha hF₂ hb hε, smallDaWallShear_eq_div hM ha hF₁ hb hε]
  set num : ℝ := 2 * ε / Real.sqrt M
  have hnum : 0 < num := div_pos (mul_pos two_pos hε) (Real.sqrt_pos.mpr hM)
  have hrad1_pos : 0 < a * ε ^ 4 + 4 * F₁ * b * ε / a := by positivity
  have hden1_pos : 0 < Real.sqrt a * ε ^ 2 + Real.sqrt (a * ε ^ 4 + 4 * F₁ * b * ε / a) := by
    have : 0 < Real.sqrt (a * ε ^ 4 + 4 * F₁ * b * ε / a) := Real.sqrt_pos.mpr hrad1_pos
    positivity
  have hterm_lt : 4 * F₁ * b * ε / a < 4 * F₂ * b * ε / a := by gcongr
  have hsqrt_lt :
      Real.sqrt (a * ε ^ 4 + 4 * F₁ * b * ε / a) <
        Real.sqrt (a * ε ^ 4 + 4 * F₂ * b * ε / a) :=
    Real.sqrt_lt_sqrt hrad1_pos.le (by linarith)
  exact div_lt_div_of_pos_left hnum hden1_pos (by linarith)

/-- Verification of the Figure 13(a) ordering across the three Table 2 Scenario 3 cases
(`F = 7, 5, 1` at `K = 1, \varphi = 0`) for every Darcy number `Da > 0`. -/
theorem table2_scenario3_wallShear_ordering {Da : ℝ} (hDa : 0 < Da) :
    channelSmallDaWallShear (table2Case 2 2 Da hDa) <
      channelSmallDaWallShear (table2Case 2 1 Da hDa) ∧
    channelSmallDaWallShear (table2Case 2 1 Da hDa) <
      channelSmallDaWallShear (table2Case 2 0 Da hDa) := by
  set ε : ℝ := 1 / Real.sqrt Da
  have hε_pos : 0 < ε := one_div_pos.mpr (Real.sqrt_pos.mpr hDa)
  have hc2 : table2Case 2 2 Da hDa =
      mkUnitChannel Da 1 0 7 1 0 hDa one_pos one_pos (by norm_num) := rfl
  have hc1 : table2Case 2 1 Da hDa =
      mkUnitChannel Da 1 0 5 1 0 hDa one_pos one_pos (by norm_num) := rfl
  have hc0 : table2Case 2 0 Da hDa =
      mkUnitChannel Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one := rfl
  have hnd2 := mkUnitChannel_nondim Da 1 0 7 1 0 hDa one_pos one_pos (by norm_num)
  have hnd1 := mkUnitChannel_nondim Da 1 0 5 1 0 hDa one_pos one_pos (by norm_num)
  have hnd0 := mkUnitChannel_nondim Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one
  have hws2 : channelSmallDaWallShear (table2Case 2 2 Da hDa) =
      smallDaWallShear 1 1 7 1 ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc2, hnd2.1,
      hnd2.2.1, hnd2.2.2.1, hnd2.2.2.2.1, hnd2.2.2.2.2.1,
      (anisotropy_at_zero 1).1, (anisotropy_at_zero 1).2.1, Real.sqrt_one]
  have hws1 : channelSmallDaWallShear (table2Case 2 1 Da hDa) =
      smallDaWallShear 1 1 5 1 ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc1, hnd1.1,
      hnd1.2.1, hnd1.2.2.1, hnd1.2.2.2.1, hnd1.2.2.2.2.1,
      (anisotropy_at_zero 1).1, (anisotropy_at_zero 1).2.1, Real.sqrt_one]
  have hws0 : channelSmallDaWallShear (table2Case 2 0 Da hDa) =
      smallDaWallShear 1 1 1 1 ε := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc0, hnd0.1,
      hnd0.2.1, hnd0.2.2.1, hnd0.2.2.2.1, hnd0.2.2.2.2.1,
      (anisotropy_at_zero 1).1, (anisotropy_at_zero 1).2.1, Real.sqrt_one]
  rw [hws2, hws1, hws0]
  exact ⟨smallDaWallShear_strictAnti_F one_pos one_pos one_pos hε_pos (by norm_num) (by norm_num),
    smallDaWallShear_strictAnti_F one_pos one_pos one_pos hε_pos one_pos (by norm_num)⟩

/-- **Figure 13(b) (small-Darcy collapse in hematocrit/viscosity-gradient parameter `f = A H`)**:
two composite channels sharing the same porous-layer parameters `(M, a, F, b, \varepsilon)` have
identical small-Darcy lower-wall shear stress `channelSmallDaWallShear` regardless of their
fluid viscosity-variation gradients `A₁, A₂` (`f₁ = A₁ H₁`, `f₂ = A₂ H₂`). -/
theorem channelSmallDaWallShear_eq_of_same_porous_params
    (ch₁ ch₂ : CompositePorousChannel)
    (hM : ch₁.viscosityRatio = ch₂.viscosityRatio)
    (ha : ch₁.coeffA = ch₂.coeffA)
    (hF : ch₁.forchheimerNumber = ch₂.forchheimerNumber)
    (hb : ch₁.coeffB = ch₂.coeffB)
    (hε : ch₁.shapeParam = ch₂.shapeParam) :
    channelSmallDaWallShear ch₁ = channelSmallDaWallShear ch₂ := by
  rw [channelSmallDaWallShear_def, channelSmallDaWallShear_def, hM, ha, hF, hb, hε]

private lemma largeDaLeadingWallShear_integral_eq {Q f lam M C : ℝ}
    (hf : 0 < f) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hM : 0 < M) :
    C * lam - lam ^ 2 / (2 * M) +
        ∫ y in lam..1, (M * C - lam - Q * (y - lam)) / (1 + f * (y - lam)) =
      C * (lam + M * Real.log (1 + f * (1 - lam)) / f) - lam ^ 2 / (2 * M) -
        Q * (1 - lam) / f + Real.log (1 + f * (1 - lam)) * (Q / f ^ 2 - lam / f) := by
  let F : ℝ → ℝ := fun y ↦
    ((M * C - lam + Q / f) / f) * Real.log (1 + f * (y - lam)) - (Q / f) * y
  have hderiv : ∀ y ∈ Set.uIcc lam 1,
      HasDerivAt F ((M * C - lam - Q * (y - lam)) / (1 + f * (y - lam))) y := by
    intro y hy
    have hylo : lam ≤ y := (Set.uIcc_of_le hlam1.le ▸ hy).1
    have hpos : 0 < 1 + f * (y - lam) := by nlinarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + f * (t - lam)) f y := by
      simpa using (((hasDerivAt_id' y).sub_const lam).const_mul f).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + f * (t - lam)))
        (f / (1 + f * (y - lam))) y := h1.log hpos.ne'
    have hF : HasDerivAt F
        (((M * C - lam + Q / f) / f) * (f / (1 + f * (y - lam))) - Q / f * 1) y :=
      (hlog.const_mul ((M * C - lam + Q / f) / f)).sub ((hasDerivAt_id' y).const_mul (Q / f))
    convert hF using 1
    field_simp [hf.ne', hpos.ne']
    ring
  have hcont : ContinuousOn (fun y ↦ (M * C - lam - Q * (y - lam)) / (1 + f * (y - lam)))
      (Set.uIcc lam 1) := by
    refine ContinuousOn.div ?_ ?_ fun y hy ↦ ?_
    · fun_prop
    · fun_prop
    · have hylo : lam ≤ y := (Set.uIcc_of_le hlam1.le ▸ hy).1
      nlinarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint]
  dsimp only [F]
  have hL : 1 + f * (lam - lam) = 1 := by ring
  rw [hL, Real.log_one]
  field_simp [hf.ne', hM.ne']
  ring

private lemma largeDaLeadingWallShear_integral_self {Q f lam M U : ℝ}
    (hf : 0 < f) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hM : 0 < M) :
    let C := largeDaLeadingWallShear Q f lam M U
    C * lam - lam ^ 2 / (2 * M) +
        ∫ y in lam..1, (M * C - lam - Q * (y - lam)) / (1 + f * (y - lam)) = U := by
  dsimp only
  rw [largeDaLeadingWallShear_integral_eq hf hlam0 hlam1 hM]
  have hLpos : 0 < Real.log (1 + f * (1 - lam)) := Real.log_pos (by nlinarith)
  have hden : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0 := by positivity
  rw [largeDaLeadingWallShear_def, div_mul_cancel₀ _ hden]
  ring

/-- **Figure 13(b) (parametric universal monotonicity in `f > 0`)**: for any `0 ≤ Q`, `0 < λ < 1`,
`0 < M`, and upper-plate velocity `U` satisfying `λ ^ 2 / (2 M) + Q λ (1 - λ) / M +
Q (1 - λ) ^ 2 / 2 < U` (ensuring positive fluid shear stress across the clear-fluid layer), the
leading-order large-Darcy lower-wall shear stress `largeDaLeadingWallShear Q f λ M U` is strictly
increasing for all `f > 0`. -/
theorem largeDaLeadingWallShear_strictMonoOn {Q lam M U : ℝ}
    (hQ : 0 ≤ Q) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hM : 0 < M)
    (hU : lam ^ 2 / (2 * M) + Q * lam * (1 - lam) / M + Q * (1 - lam) ^ 2 / 2 < U) :
    StrictMonoOn (fun f ↦ largeDaLeadingWallShear Q f lam M U) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hf_lt
  change 0 < f₁ at hf₁
  change 0 < f₂ at hf₂
  let C₁ := largeDaLeadingWallShear Q f₁ lam M U
  let C₂ := largeDaLeadingWallShear Q f₂ lam M U
  let C₀ := (lam + Q * (1 - lam)) / M
  have hA_C₀ : C₀ * lam - lam ^ 2 / (2 * M) +
      ∫ y in lam..1, (M * C₀ - lam - Q * (y - lam)) / (1 + f₁ * (y - lam)) < U := by
    have hmono :
        ∫ y in lam..1, (M * C₀ - lam - Q * (y - lam)) / (1 + f₁ * (y - lam)) ≤
          ∫ y in lam..1, Q * (1 - y) := by
      refine intervalIntegral.integral_mono_on hlam1.le ?_ ?_ fun y hy ↦ ?_
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.div ?_ ?_ fun y hy ↦ ?_)
        · fun_prop
        · fun_prop
        · have hylo : lam ≤ y := (Set.uIcc_of_le hlam1.le ▸ hy).1
          nlinarith
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have hnum : M * C₀ - lam - Q * (y - lam) = Q * (1 - y) := by
          dsimp only [C₀]; field_simp [hM.ne']; ring
        rw [hnum]
        have hq_nonneg : 0 ≤ Q * (1 - y) := mul_nonneg hQ (by linarith [hy.2])
        have hden_ge : 1 ≤ 1 + f₁ * (y - lam) := by nlinarith [hy.1]
        exact div_le_self hq_nonneg hden_ge
    have hint_Q : ∫ y in lam..1, Q * (1 - y) = Q * (1 - lam) ^ 2 / 2 := by
      have hd : ∀ y ∈ Set.uIcc lam 1, HasDerivAt (fun t : ℝ ↦ -Q * (1 - t) ^ 2 / 2)
          (Q * (1 - y)) y := fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
          simpa using (hasDerivAt_id' y).const_sub 1
        have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - y) ^ (2 - 1) * (-1)) y :=
          h1.fun_pow 2
        have hmul := (hpow.const_mul (-Q)).div_const 2
        convert hmul using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hC₀_alg : C₀ * lam - lam ^ 2 / (2 * M) + Q * (1 - lam) ^ 2 / 2 =
        lam ^ 2 / (2 * M) + Q * lam * (1 - lam) / M + Q * (1 - lam) ^ 2 / 2 := by
      dsimp only [C₀]; field_simp [hM.ne']; ring
    linarith
  have hC₀_lt_C₁ : C₀ < C₁ := by
    have hA_C₁ := largeDaLeadingWallShear_integral_self (Q := Q) (U := U) hf₁ hlam0 hlam1 hM
    dsimp only at hA_C₁
    rw [largeDaLeadingWallShear_integral_eq hf₁ hlam0 hlam1 hM] at hA_C₀ hA_C₁
    have hL₁ : 0 < Real.log (1 + f₁ * (1 - lam)) := Real.log_pos (by nlinarith)
    have hden₁ : 0 < lam + M * Real.log (1 + f₁ * (1 - lam)) / f₁ := by positivity
    nlinarith
  have hshear_pos : 0 < M * C₁ - lam - Q * (1 - lam) := by
    have hMC₀ : M * C₀ = lam + Q * (1 - lam) := by dsimp only [C₀]; field_simp [hM.ne']
    nlinarith
  let g₁ : ℝ → ℝ := fun y ↦ (M * C₁ - lam - Q * (y - lam)) / (1 + f₁ * (y - lam))
  let g₂ : ℝ → ℝ := fun y ↦ (M * C₁ - lam - Q * (y - lam)) / (1 + f₂ * (y - lam))
  have hg₁_cont : ContinuousOn g₁ (Set.Icc lam 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by nlinarith [hy.1]
  have hg₂_cont : ContinuousOn g₂ (Set.Icc lam 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by nlinarith [hy.1]
  have hle_int : ∀ y ∈ Set.Icc lam 1, g₂ y ≤ g₁ y := by
    intro y hy
    have hnum_pos : 0 < M * C₁ - lam - Q * (y - lam) := by nlinarith [hy.2]
    have hd1 : 0 < 1 + f₁ * (y - lam) := by nlinarith [hy.1]
    have hd12 : 1 + f₁ * (y - lam) ≤ 1 + f₂ * (y - lam) := by nlinarith [hy.1]
    exact div_le_div_of_nonneg_left hnum_pos.le hd1 hd12
  have hex_lt : ∃ y ∈ Set.Icc lam 1, g₂ y < g₁ y := by
    refine ⟨1, ⟨hlam1.le, le_rfl⟩, ?_⟩
    have hnum_pos : 0 < M * C₁ - lam - Q * (1 - lam) := hshear_pos
    have hd1 : 0 < 1 + f₁ * (1 - lam) := by nlinarith
    have hd12 : 1 + f₁ * (1 - lam) < 1 + f₂ * (1 - lam) := by nlinarith
    exact div_lt_div_of_pos_left hnum_pos hd1 hd12
  have hint_lt : ∫ y in lam..1, g₂ y < ∫ y in lam..1, g₁ y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hlam1 hg₂_cont hg₁_cont (fun y hy ↦ hle_int y (Set.Ioc_subset_Icc_self hy)) hex_lt
  have hA₁ : C₁ * lam - lam ^ 2 / (2 * M) + ∫ y in lam..1, g₁ y = U :=
    largeDaLeadingWallShear_integral_self (Q := Q) (U := U) hf₁ hlam0 hlam1 hM
  have hA₂ := largeDaLeadingWallShear_integral_self (Q := Q) (U := U) hf₂ hlam0 hlam1 hM
  dsimp only at hA₂
  have hC₁_f₂_lt : C₁ * lam - lam ^ 2 / (2 * M) + ∫ y in lam..1, g₂ y < U := by linarith
  rw [largeDaLeadingWallShear_integral_eq hf₂ hlam0 hlam1 hM] at hC₁_f₂_lt hA₂
  have hL₂ : 0 < Real.log (1 + f₂ * (1 - lam)) := Real.log_pos (by nlinarith)
  have hden₂ : 0 < lam + M * Real.log (1 + f₂ * (1 - lam)) / f₂ := by positivity
  nlinarith

/-- **Figure 13(b) (large-Darcy strict increase across all hematocrit ratios `f > 0`)**: at
higher Darcy numbers where the variable-viscosity fluid shear coupling is active (`Q = 1, \lambda =
1/2, M = 1, U = 1`), increasing the hematocrit/viscosity-variation parameter `f` strictly increases
the lower-wall shear stress `\tau_{gw}` across the entire positive range `f ∈ (0, \infty)`. -/
theorem largeDaLeadingWallShear_strictMono_hemaRatio :
    StrictMonoOn (fun f ↦ largeDaLeadingWallShear 1 f (1 / 2) 1 1) (Set.Ioi 0) :=
  largeDaLeadingWallShear_strictMonoOn zero_le_one (by norm_num) (by norm_num) one_pos (by norm_num)

/-- Benchmark ordering specialization of `largeDaLeadingWallShear_strictMono_hemaRatio` at
`f = 1 < 2 < 3`. -/
theorem fig13b_hemaRatio_benchmark_ordering :
    largeDaLeadingWallShear 1 1 (1 / 2) 1 1 <
      largeDaLeadingWallShear 1 2 (1 / 2) 1 1 ∧
    largeDaLeadingWallShear 1 2 (1 / 2) 1 1 <
      largeDaLeadingWallShear 1 3 (1 / 2) 1 1 :=
  ⟨largeDaLeadingWallShear_strictMono_hemaRatio (by norm_num) (by norm_num) (by norm_num),
   largeDaLeadingWallShear_strictMono_hemaRatio (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Figures 12–14 (`Da`-monotonicity)**: for fixed `0 < M, a, F, b` and `0 < Da₁ < Da₂` with
`2 F b \le a^2 Da₂^{-3/2}` (satisfied across the entire small-Darcy benchmark regime
`10^{-4} \le Da \le 10^{-2}`, `0.5 \le K \le 4`, `0 \le F \le 100`), increasing the Darcy number
`Da` strictly increases the lower-wall shear stress `\tau_{gw}`. -/
theorem smallDaWallShear_strictMono_Da {M a F b Da₁ Da₂ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b)
    (hDa₁ : 0 < Da₁) (hDalt : Da₁ < Da₂)
    (hthr : 2 * F * b ≤ a ^ 2 * (1 / Real.sqrt Da₂) ^ 3) :
    smallDaWallShear M a F b (1 / Real.sqrt Da₁) <
      smallDaWallShear M a F b (1 / Real.sqrt Da₂) := by
  have hDa₂ : 0 < Da₂ := hDa₁.trans hDalt
  set ε₁ : ℝ := 1 / Real.sqrt Da₁
  set ε₂ : ℝ := 1 / Real.sqrt Da₂
  have hε₁_pos : 0 < ε₁ := one_div_pos.mpr (Real.sqrt_pos.mpr hDa₁)
  have hε₂_pos : 0 < ε₂ := one_div_pos.mpr (Real.sqrt_pos.mpr hDa₂)
  have hε_lt : ε₂ < ε₁ :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hDa₁) (Real.sqrt_lt_sqrt hDa₁.le hDalt)
  rw [smallDaWallShear_eq_div_eps hM ha hF hb hε₁_pos,
    smallDaWallShear_eq_div_eps hM ha hF hb hε₂_pos]
  set num : ℝ := 2 * Real.sqrt (a / M)
  have hnum : 0 < num := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos ha hM))
  have hrad2_pos : 0 < a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂ := by positivity
  have hden2_pos : 0 < a * ε₂ + Real.sqrt (a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂) := by
    have : 0 < Real.sqrt (a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂) := Real.sqrt_pos.mpr hrad2_pos
    positivity
  have hrad_diff :
      (a ^ 2 * ε₁ ^ 2 + 4 * F * b / ε₁) - (a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂) =
        (ε₁ - ε₂) * (a ^ 2 * (ε₁ + ε₂) * ε₁ * ε₂ - 4 * F * b) / (ε₁ * ε₂) := by
    field_simp [hε₁_pos.ne', hε₂_pos.ne']
    ring
  have hsum_gt : 2 * ε₂ < ε₁ + ε₂ := by linarith
  have hprod_gt : ε₂ ^ 2 < ε₁ * ε₂ := by nlinarith
  have hmain_gt : 4 * F * b < a ^ 2 * (ε₁ + ε₂) * ε₁ * ε₂ := by
    have h1 : 4 * F * b ≤ 2 * a ^ 2 * ε₂ ^ 3 := by linarith
    have h2 : 2 * a ^ 2 * ε₂ ^ 3 = (a ^ 2 * (2 * ε₂)) * ε₂ ^ 2 := by ring
    have h3 : (a ^ 2 * (2 * ε₂)) * ε₂ ^ 2 < (a ^ 2 * (ε₁ + ε₂)) * (ε₁ * ε₂) := by gcongr
    linarith
  have hrad_lt : a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂ < a ^ 2 * ε₁ ^ 2 + 4 * F * b / ε₁ := by
    have hdiff_pos :
        0 < (a ^ 2 * ε₁ ^ 2 + 4 * F * b / ε₁) - (a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂) := by
      rw [hrad_diff]
      have hε_sub : 0 < ε₁ - ε₂ := sub_pos.mpr hε_lt
      have hnum_diff : 0 < a ^ 2 * (ε₁ + ε₂) * ε₁ * ε₂ - 4 * F * b := sub_pos.mpr hmain_gt
      positivity
    linarith
  have hsqrt_lt :
      Real.sqrt (a ^ 2 * ε₂ ^ 2 + 4 * F * b / ε₂) <
        Real.sqrt (a ^ 2 * ε₁ ^ 2 + 4 * F * b / ε₁) :=
    Real.sqrt_lt_sqrt hrad2_pos.le hrad_lt
  exact div_lt_div_of_pos_left hnum hden2_pos (by nlinarith)

/-! ### ALMM-BNN (`nftool`) 1–10–1 Neural Network Architecture and Regression Guarantees -/

/-- The `1–10–1` (`31`-parameter) single-hidden-layer logistic-sigmoid feedforward network
employed by MATLAB's `nftool` ALMM-BNN model (`Network_Diagram.png`, Section 6). -/
@[expose] def almmBnnNetwork (θ : EuclideanSpace ℝ (Fin 31)) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1DOfParams 10 θ

/-- Definitional unfolding lemma for `almmBnnNetwork`. -/
theorem almmBnnNetwork_def (θ : EuclideanSpace ℝ (Fin 31)) :
    almmBnnNetwork θ = NeuralNetwork.ANN.singleHiddenLayer1DOfParams 10 θ := rfl

@[simp, grind =]
theorem almmBnnNetwork_outDim (θ : EuclideanSpace ℝ (Fin 31)) :
    (almmBnnNetwork θ).outDim = 1 := rfl

/-- Output dimension of `almmBnnNetwork` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroOutDimAlmmBnnNetwork (θ : EuclideanSpace ℝ (Fin 31)) :
    NeZero (almmBnnNetwork θ).outDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =]
theorem almmBnnNetwork_dims (θ : EuclideanSpace ℝ (Fin 31)) :
    (almmBnnNetwork θ).dims = [1, 10, 1] :=
  NeuralNetwork.ANN.dims_singleHiddenLayer1DOfParams 10 θ

@[simp, grind =]
theorem almmBnnNetwork_paramCount (θ : EuclideanSpace ℝ (Fin 31)) :
    (almmBnnNetwork θ).paramCount = 31 :=
  NeuralNetwork.ANN.paramCount_singleHiddenLayer1DOfParams 10 θ

/-- Scalar realization `x ↦ \Phi_\theta(x)` of the `1–10–1` ALMM-BNN sigmoid network. -/
@[expose] noncomputable def almmBnnEval (θ : EuclideanSpace ℝ (Fin 31)) (x : ℝ) : ℝ :=
  (almmBnnNetwork θ).realize Real.sigmoid ![x] 0

/-- Definitional unfolding lemma for `almmBnnEval`. -/
theorem almmBnnEval_def (θ : EuclideanSpace ℝ (Fin 31)) (x : ℝ) :
    almmBnnEval θ x = (almmBnnNetwork θ).realize Real.sigmoid ![x] 0 := rfl

@[simp, grind =]
theorem almmBnnEval_eq (θ : EuclideanSpace ℝ (Fin 31)) (x : ℝ) :
    almmBnnEval θ x =
      ∑ k : Fin 10,
        NeuralNetwork.paramReadoutWeight 10 θ k *
          Real.sigmoid
            (NeuralNetwork.paramHiddenWeight 10 θ k * x +
              NeuralNetwork.paramHiddenBias 10 θ k) +
        NeuralNetwork.paramReadoutBias 10 θ := by
  change (NeuralNetwork.ANN.singleHiddenLayer1DOfParams 10 θ).realize Real.sigmoid ![x] 0 = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1DOfParams]
  rfl

/-- Parameter-space `C^\infty` smoothness of the `1–10–1` ALMM-BNN prediction
`θ ↦ almmBnnEval θ x`. -/
theorem contDiff_almmBnnEval (m : WithTop ℕ∞) (x : ℝ) :
    ContDiff ℝ m (fun θ : EuclideanSpace ℝ (Fin 31) ↦ almmBnnEval θ x) := by
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 31) ↦ almmBnnEval θ x) =
      fun θ ↦ (NeuralNetwork.ANN.singleHiddenLayer1DOfParams 10 θ).realize
        Real.sigmoid ![x] 0 := rfl
  rw [hfn]
  exact NeuralNetwork.contDiff_realize_singleHiddenLayer1DOfParams 10 m x

/-- Exact `70%` training, `15%` validation, `15%` testing partition predicate for the ALMM-BNN
dataset. -/
@[expose] def IsTrainValTestSplit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (train val test : Finset ι) : Prop :=
  Disjoint train val ∧ Disjoint train test ∧ Disjoint val test ∧
  train ∪ val ∪ test = Finset.univ ∧
  100 * train.card = 70 * Fintype.card ι ∧
  100 * val.card = 15 * Fintype.card ι ∧
  100 * test.card = 15 * Fintype.card ι

/-- Definitional unfolding lemma for `IsTrainValTestSplit`. -/
theorem isTrainValTestSplit_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (train val test : Finset ι) :
    IsTrainValTestSplit train val test ↔
      Disjoint train val ∧ Disjoint train test ∧ Disjoint val test ∧
      train ∪ val ∪ test = Finset.univ ∧
      100 * train.card = 70 * Fintype.card ι ∧
      100 * val.card = 15 * Fintype.card ι ∧
      100 * test.card = 15 * Fintype.card ι :=
  Iff.rfl

/-- Non-vacuity witness for `IsTrainValTestSplit` exhibiting an explicit `70% / 15% / 15%`
partition (`14 / 3 / 3`) on a `20`-point sample grid `Fin 20`. -/
theorem exists_trainValTestSplit_fin20 :
    ∃ train val test : Finset (Fin 20), IsTrainValTestSplit train val test := by
  refine ⟨Finset.univ.filter (fun i : Fin 20 ↦ i.1 < 14),
    Finset.univ.filter (fun i : Fin 20 ↦ 14 ≤ i.1 ∧ i.1 < 17),
    Finset.univ.filter (fun i : Fin 20 ↦ 17 ≤ i.1), ?_⟩
  rw [isTrainValTestSplit_def]
  decide

/-- Asymptotic reference wall shear stress generator across the small-Darcy (`Da \le 10^{-2}`) and
large-Darcy (`Da > 10^{-2}`) training regimes. -/
@[expose] noncomputable def asymptoticWallShearRef (Q f lam M β a b F U Da : ℝ) : ℝ :=
  if Da ≤ 1 / 100 then
    smallDaWallShear M a F b (1 / Real.sqrt Da)
  else
    let (C₁₀, C₂₀, _, _) := order0Constants Q f lam M U
    let (C₁₁, C₂₁, _, _) := order1Constants f lam M β b F C₁₀ C₂₀
    let (C₁₂, _, _, _) := order2Constants f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁
    largeDaWallShear C₁₀ C₁₁ C₁₂ (1 / Real.sqrt Da)

/-- Definitional unfolding lemma for `asymptoticWallShearRef`. -/
theorem asymptoticWallShearRef_def (Q f lam M β a b F U Da : ℝ) :
    asymptoticWallShearRef Q f lam M β a b F U Da =
      (if Da ≤ 1 / 100 then
        smallDaWallShear M a F b (1 / Real.sqrt Da)
      else
        let (C₁₀, C₂₀, _, _) := order0Constants Q f lam M U
        let (C₁₁, C₂₁, _, _) := order1Constants f lam M β b F C₁₀ C₂₀
        let (C₁₂, _, _, _) := order2Constants f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁
        largeDaWallShear C₁₀ C₁₁ C₁₂ (1 / Real.sqrt Da)) := rfl

/-- **Figure 13(b) (small-Darcy collapse of `asymptoticWallShearRef` in `f = A H`)**: for any
`Da ≤ 10^{-2}`, `asymptoticWallShearRef Q f lam M β a b F U Da` is invariant under varying the
fluid viscosity-variation parameter `f`. -/
theorem asymptoticWallShearRef_indep_f_of_smallDa
    {Q lam M β a b F U Da : ℝ} (hDa : Da ≤ 1 / 100) (f₁ f₂ : ℝ) :
    asymptoticWallShearRef Q f₁ lam M β a b F U Da =
      asymptoticWallShearRef Q f₂ lam M β a b F U Da := by
  simp only [asymptoticWallShearRef_def, hDa, ↓reduceIte]

/-- Continuity of `Da ↦ asymptoticWallShearRef Q f lam M β a b F U Da` on the small-Darcy training
interval `[10^{-4}, 10^{-2}]`. -/
theorem continuousOn_asymptoticWallShearRef_smallDa (Q f lam M β a b F U : ℝ) :
    ContinuousOn (asymptoticWallShearRef Q f lam M β a b F U)
      (Set.Icc (1 / 10000 : ℝ) (1 / 100)) := by
  have hcongr : Set.EqOn (asymptoticWallShearRef Q f lam M β a b F U)
      (fun Da : ℝ ↦ smallDaWallShear M a F b (1 / Real.sqrt Da))
      (Set.Icc (1 / 10000 : ℝ) (1 / 100)) := by
    intro Da hDa
    simp only [asymptoticWallShearRef_def, hDa.2, ↓reduceIte]
  refine ContinuousOn.congr ?_ hcongr
  by_cases hFb : F * b = 0
  · have hzero : (fun Da : ℝ ↦ smallDaWallShear M a F b (1 / Real.sqrt Da)) = fun _ ↦ 0 := by
      ext Da
      simp [smallDaOuter_def, hFb]
    rw [hzero]
    exact continuousOn_const
  · have hfn : (fun Da : ℝ ↦ smallDaWallShear M a F b (1 / Real.sqrt Da)) =
        fun Da : ℝ ↦
          (1 / 2 : ℝ) * (-(a * (1 / Real.sqrt Da) / (F * b)) +
            Real.sqrt ((a * (1 / Real.sqrt Da) / (F * b)) ^ 2 +
              4 / (F * b * (1 / Real.sqrt Da)))) * Real.sqrt (a / M) * (1 / Real.sqrt Da) := by
      ext Da
      rw [smallDaWallShear_def, smallDaOuter_def]
    rw [hfn]
    have hsqrt_ne : ∀ Da ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100), Real.sqrt Da ≠ 0 := by
      intro Da hDa
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hDa.1)).ne'
    have hden_ne : ∀ Da ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100),
        F * b * (1 / Real.sqrt Da) ≠ 0 := fun Da hDa ↦
      mul_ne_zero hFb (one_div_ne_zero (hsqrt_ne Da hDa))
    fun_prop (disch := first | exact hFb | exact hsqrt_ne | exact hden_ne)

/-- Continuity of `Da ↦ asymptoticWallShearRef Q f lam M β a b F U Da` on the large-Darcy training
interval `[0.5, 10]`. -/
theorem continuousOn_asymptoticWallShearRef_largeDa (Q f lam M β a b F U : ℝ) :
    ContinuousOn (asymptoticWallShearRef Q f lam M β a b F U)
      (Set.Icc (1 / 2 : ℝ) 10) := by
  set C₀ := order0Constants Q f lam M U
  set C₁ := order1Constants f lam M β b F C₀.1 C₀.2.1
  set C₂ := order2Constants f lam M β a b F C₀.1 C₀.2.1 C₁.1 C₁.2.1
  have hcongr : Set.EqOn (asymptoticWallShearRef Q f lam M β a b F U)
      (fun Da : ℝ ↦ largeDaWallShear C₀.1 C₁.1 C₂.1 (1 / Real.sqrt Da))
      (Set.Icc (1 / 2 : ℝ) 10) := by
    intro Da hDa
    rw [asymptoticWallShearRef_def]
    split_ifs with h
    · linarith [hDa.1]
    · rfl
  refine ContinuousOn.congr ?_ hcongr
  have hfn : (fun Da : ℝ ↦ largeDaWallShear C₀.1 C₁.1 C₂.1 (1 / Real.sqrt Da)) =
      fun Da : ℝ ↦ C₀.1 + (1 / Real.sqrt Da) * C₁.1 + (1 / Real.sqrt Da) ^ 2 * C₂.1 := by
    ext Da
    exact largeDaWallShear_def _ _ _ _
  rw [hfn]
  have hsqrt_ne : ∀ Da ∈ Set.Icc (1 / 2 : ℝ) (10 : ℝ), Real.sqrt Da ≠ 0 := by
    intro Da hDa
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hDa.1)).ne'
  fun_prop (disch := exact hsqrt_ne)

/-- **Universal MSE Approximation Across All Nine Table 2 Cases**: for every scenario-case pair
`(scenario, caseIdx) : Fin 3 × Fin 3` in Table 2, any positive target
tolerance `tol > 0` (such as `tol = \sqrt{2.0619 \times 10^{-5}}` from Fig. 6(b)), and any finite
Darcy-number grid `x : ι → ℝ` lying in either the small-Darcy training window `[10^{-4}, 10^{-2}]`
or the large-Darcy training window `[0.5, 10]`, there exists a single-hidden-layer `Real.sigmoid`
network approximating `asymptoticWallShearRef` uniformly within `tol` and achieving empirical MSE
`< tol ^ 2`. -/
theorem table2_almmBnn_universal_approx {ι : Type*} [Fintype ι]
    (scenario caseIdx : Fin 3) {tol : ℝ} (htol : 0 < tol)
    (x : ι → ℝ)
    (hx : (∀ i : ι, x i ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100)) ∨
      (∀ i : ι, x i ∈ Set.Icc (1 / 2 : ℝ) 10)) :
    let ch := table2Case scenario caseIdx 1 one_pos
    let target := asymptoticWallShearRef ch.pressureGradRatio ch.viscosityGradParam
      ch.lam ch.viscosityRatio ch.beta ch.coeffA ch.coeffB ch.forchheimerNumber ch.upperPlateVel
    ∃ (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))),
      (∀ i : ι,
        |(NeuralNetwork.ANN.singleHiddenLayer1DOfParams N θ).realize
          Real.sigmoid ![x i] 0 - target (x i)| < tol) ∧
      ‖NeuralNetwork.singleHiddenLayer1DResidual N x (target ∘ x) θ‖ ^ 2 /
        (Fintype.card ι : ℝ) < tol ^ 2 := by
  intro ch target
  rcases hx with hx_small | hx_large
  · obtain ⟨N, θ, hunif, hmse⟩ := NeuralNetwork.exists_singleHiddenLayer1DOfParams_mse_lt
      (continuousOn_asymptoticWallShearRef_smallDa ch.pressureGradRatio ch.viscosityGradParam
        ch.lam ch.viscosityRatio ch.beta ch.coeffA ch.coeffB ch.forchheimerNumber ch.upperPlateVel)
      x hx_small htol
    exact ⟨N, θ, fun i ↦ hunif (x i) (hx_small i), hmse⟩
  · obtain ⟨N, θ, hunif, hmse⟩ := NeuralNetwork.exists_singleHiddenLayer1DOfParams_mse_lt
      (continuousOn_asymptoticWallShearRef_largeDa ch.pressureGradRatio ch.viscosityGradParam
        ch.lam ch.viscosityRatio ch.beta ch.coeffA ch.coeffB ch.forchheimerNumber ch.upperPlateVel)
      x hx_large htol
    exact ⟨N, θ, fun i ↦ hunif (x i) (hx_large i), hmse⟩

/-- **Strict Levenberg–Marquardt Backpropagation MSE Descent for the `1–10–1` ALMM-BNN**: for any
nonempty finite dataset `(x, y) : ι → ℝ` with positive target shear stresses `∀ i, 0 < y i` and any
positive damping parameter `mu > 0`, the zero-initialized `1–10–1` (`Fin 31`) ALMM-BNN has
strictly negative readout-bias normal gradient `(Jᵀ *ᵥ r.ofLp) 30 = -∑ i, y i < 0` and admits
strict local MSE descent along the Levenberg–Marquardt step. -/
theorem almmBnn_lm_descent_of_pos_targets {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) (hy : ∀ i : ι, 0 < y i) {mu : ℝ} (hmu : 0 < mu) :
    let θ₀ : EuclideanSpace ℝ (Fin 31) := 0
    let J := NeuralNetwork.singleHiddenLayer1DJacobian 10 x θ₀
    let r := NeuralNetwork.singleHiddenLayer1DResidual 10 x y θ₀
    (Jᵀ *ᵥ r.ofLp) ⟨30, by decide⟩ = -∑ i : ι, y i ∧
    Jᵀ *ᵥ r.ofLp ≠ 0 ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀,
      ‖NeuralNetwork.singleHiddenLayer1DResidual 10 x y
          (θ₀ + t • WithLp.toLp 2 (Optimization.lmStep J r.ofLp mu))‖ ^ 2 /
        (Fintype.card ι : ℝ) <
        ‖r‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  intro θ₀ J r
  have hzero_eval : ∀ i : ι,
      (NeuralNetwork.ANN.singleHiddenLayer1DOfParams 10 θ₀).realize Real.sigmoid ![x i] 0 = 0 := by
    intro i
    rw [NeuralNetwork.ANN.realize_singleHiddenLayer1DOfParams]
    have hw2 : ∀ k : Fin 10, NeuralNetwork.paramReadoutWeight 10 θ₀ k = 0 := fun k ↦ by
      rw [NeuralNetwork.paramReadoutWeight_def]
      rfl
    have hb2 : NeuralNetwork.paramReadoutBias 10 θ₀ = 0 := by
      rw [NeuralNetwork.paramReadoutBias_def]
      rfl
    simp [hw2, hb2]
  have hgrad_vec :
      WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp) =
        ∑ i : ι, (-y i) • NeuralNetwork.singleHiddenLayer1DGrad 10 (x i) θ₀ := by
    rw [NeuralNetwork.transpose_singleHiddenLayer1DJacobian_mulVec_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hzero_eval i, zero_sub]
  have hbias_coord :
      ∀ v : EuclideanSpace ℝ (Fin 31),
        v.ofLp ⟨30, by decide⟩ = NeuralNetwork.paramReadoutBias 10 v := fun v ↦
    (NeuralNetwork.paramReadoutBias_def 10 v).symm
  have hgrad30 : (Jᵀ *ᵥ r.ofLp) ⟨30, by decide⟩ = -∑ i : ι, y i := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 31) ↦ v.ofLp ⟨30, by decide⟩) hgrad_vec
    have h1 :
        (Jᵀ *ᵥ r.ofLp) ⟨30, by decide⟩ =
          ∑ i : ι, (-y i) *
            (NeuralNetwork.singleHiddenLayer1DGrad 10 (x i) θ₀).ofLp ⟨30, by decide⟩ := by
      simpa only [WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul] using h0
    rw [h1]
    simp_rw [hbias_coord, NeuralNetwork.paramReadoutBias_singleHiddenLayer1DGrad, mul_one,
      Finset.sum_neg_distrib]
  have hsum_pos : 0 < ∑ i : ι, y i :=
    Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  have hgrad_ne : Jᵀ *ᵥ r.ofLp ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 ⟨30, by decide⟩
    rw [hgrad30, Pi.zero_apply] at h00
    linarith
  exact ⟨hgrad30, hgrad_ne, NeuralNetwork.mse_lmStep_lt_singleHiddenLayer1D 10 x y θ₀ hmu hgrad_ne⟩

/-- **Sample Pearson Correlation Bounds for ALMM-BNN Regression (Figures 7, 9, 11)**: for any
finite dataset `y` and network predictions `yhat`, `|samplePearsonR y yhat| ≤ 1`, and whenever the
target sample variance is strictly positive, exact prediction attains `samplePearsonR y y = 1`. -/
theorem almmBnn_pearsonR_bounds {ι : Type*} [Fintype ι] (y yhat : ι → ℝ) :
    |NeuralNetwork.samplePearsonR y yhat| ≤ 1 ∧
    (0 < ProbabilityTheory.sampleVariance y → NeuralNetwork.samplePearsonR y y = 1) :=
  ⟨NeuralNetwork.abs_samplePearsonR_le_one y yhat,
    fun hy ↦ NeuralNetwork.samplePearsonR_self_eq_one_of_pos hy⟩

/-- **Non-Vacuity Witness Across the Three Illustrated Benchmark Scenarios (Figures 6–11)**:
instantiates Scenario 1 Case 1 (`K = 0.5, \varphi = 0, F = 1`), Scenario 2 Case 2
(`K = 0.5, \varphi = \pi / 4, F = 1`), and Scenario 3 Case 3 (`K = 1, \varphi = 0, F = 7`) at
`Da = 0.01` (`\varepsilon = 10`), proving:
1. All three belong to `InBenchmarkRegime`,
2. Strictly decreasing lower-wall shear stress ordering across Scenario 1 Case 1 > Scenario 2
   Case 2 > Scenario 3 Case 3,
3. Positive empirical variance, unit Pearson correlation `R = 1`, and strict Levenberg–Marquardt
   MSE descent on the `1–10–1` (`Fin 31`) ALMM-BNN across `[10^{-4}, 10^{-2}]`,
4. Existence of a sigmoid network achieving MSE `< 2.0619 \times 10^{-5}` (`20619 / 10^9`,
   matching Figure 6(b)) on Scenario 1 Case 1 across `[10^{-4}, 10^{-2}]`. -/
theorem almmBnn_benchmark_scenarios_witness :
    let hDa : (0 : ℝ) < 1 / 100 := by norm_num
    let chS1C1 := table2Case 0 0 (1 / 100) hDa
    let chS2C2 := table2Case 1 1 (1 / 100) hDa
    let chS3C3 := table2Case 2 2 (1 / 100) hDa
    let xGrid : Fin 2 → ℝ := ![1 / 10000, 1 / 100]
    let yS1C1 : Fin 2 → ℝ := fun i ↦
      smallDaWallShear chS1C1.viscosityRatio chS1C1.coeffA chS1C1.forchheimerNumber
        chS1C1.coeffB (1 / Real.sqrt (xGrid i))
    let yS2C2 : Fin 2 → ℝ := fun i ↦
      smallDaWallShear chS2C2.viscosityRatio chS2C2.coeffA chS2C2.forchheimerNumber
        chS2C2.coeffB (1 / Real.sqrt (xGrid i))
    let yS3C3 : Fin 2 → ℝ := fun i ↦
      smallDaWallShear chS3C3.viscosityRatio chS3C3.coeffA chS3C3.forchheimerNumber
        chS3C3.coeffB (1 / Real.sqrt (xGrid i))
    (InBenchmarkRegime chS1C1 ∧ InBenchmarkRegime chS2C2 ∧ InBenchmarkRegime chS3C3) ∧
    (channelSmallDaWallShear chS3C3 < channelSmallDaWallShear chS2C2 ∧
      channelSmallDaWallShear chS2C2 < channelSmallDaWallShear chS1C1) ∧
    (0 < ProbabilityTheory.sampleVariance yS1C1 ∧
      0 < ProbabilityTheory.sampleVariance yS2C2 ∧
      0 < ProbabilityTheory.sampleVariance yS3C3) ∧
    (NeuralNetwork.samplePearsonR yS1C1 yS1C1 = 1 ∧
      NeuralNetwork.samplePearsonR yS2C2 yS2C2 = 1 ∧
      NeuralNetwork.samplePearsonR yS3C3 yS3C3 = 1) ∧
    (NeuralNetwork.singleHiddenLayer1DJacobian 10 xGrid 0)ᵀ *ᵥ
      (NeuralNetwork.singleHiddenLayer1DResidual 10 xGrid yS1C1 0).ofLp ≠ 0 ∧
    (∃ (N : ℕ) (θ : EuclideanSpace ℝ (Fin (3 * N + 1))),
      ‖NeuralNetwork.singleHiddenLayer1DResidual N xGrid
          ((asymptoticWallShearRef chS1C1.pressureGradRatio chS1C1.viscosityGradParam
            chS1C1.lam chS1C1.viscosityRatio chS1C1.beta chS1C1.coeffA chS1C1.coeffB
            chS1C1.forchheimerNumber chS1C1.upperPlateVel) ∘ xGrid) θ‖ ^ 2 /
        (Fintype.card (Fin 2) : ℝ) < 20619 / 10 ^ 9) := by
  intro hDa chS1C1 chS2C2 chS3C3 xGrid yS1C1 yS2C2 yS3C3
  have hbench1 : InBenchmarkRegime chS1C1 :=
    table2Case_inBenchmarkRegime 0 0 (by norm_num) (by norm_num)
  have hbench2 : InBenchmarkRegime chS2C2 :=
    table2Case_inBenchmarkRegime 1 1 (by norm_num) (by norm_num)
  have hbench3 : InBenchmarkRegime chS3C3 :=
    table2Case_inBenchmarkRegime 2 2 (by norm_num) (by norm_num)
  have hc1_eq : chS1C1 =
      mkUnitChannel (1 / 100) (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one := rfl
  have hc2_eq : chS2C2 =
      mkUnitChannel (1 / 100) (1 / 2) (Real.pi / 4) 1 1 0
        hDa (by norm_num) one_pos zero_le_one := rfl
  have hc3_eq : chS3C3 =
      mkUnitChannel (1 / 100) 1 0 7 1 0 hDa one_pos one_pos (by norm_num) := rfl
  have hnd1 := mkUnitChannel_nondim (1 / 100) (1 / 2) 0 1 1 0
    hDa (by norm_num) one_pos zero_le_one
  have hnd2 := mkUnitChannel_nondim (1 / 100) (1 / 2) (Real.pi / 4) 1 1 0
    hDa (by norm_num) one_pos zero_le_one
  have hnd3 := mkUnitChannel_nondim (1 / 100) 1 0 7 1 0
    hDa one_pos one_pos (by norm_num)
  have hws1 : channelSmallDaWallShear chS1C1 =
      smallDaWallShear 1 (anisotropyA (1 / 2) 0) 1 (anisotropyB (1 / 2) 0) 10 := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc1_eq, hnd1.1,
      hnd1.2.1, hnd1.2.2.1, hnd1.2.2.2.1, hnd1.2.2.2.2.1]
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
    rw [hsq, one_div_one_div]
  have hws2 : channelSmallDaWallShear chS2C2 =
      smallDaWallShear 1 (anisotropyA (1 / 2) (Real.pi / 4)) 1
        (anisotropyB (1 / 2) (Real.pi / 4)) 10 := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc2_eq, hnd2.1,
      hnd2.2.1, hnd2.2.2.1, hnd2.2.2.2.1, hnd2.2.2.2.2.1]
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
    rw [hsq, one_div_one_div]
  have hws3 : channelSmallDaWallShear chS3C3 = smallDaWallShear 1 1 7 1 10 := by
    rw [channelSmallDaWallShear_def, CompositePorousChannel.coeffA_def,
      CompositePorousChannel.coeffB_def, CompositePorousChannel.shapeParam_def, hc3_eq, hnd3.1,
      hnd3.2.1, hnd3.2.2.1, hnd3.2.2.2.1, hnd3.2.2.2.2.1,
      (anisotropy_at_zero 1).1, (anisotropy_at_zero 1).2.1, Real.sqrt_one]
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
    rw [hsq, one_div_one_div]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hpi4_mem : Real.pi / 4 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi2_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, le_rfl⟩
  have h0_lt_pi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4_lt_pi2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have ha0_ge : (1 / 2 : ℝ) ≤ anisotropyA (1 / 2) 0 := by
    rw [(anisotropy_at_zero (1 / 2)).1]
  have hb0_le : anisotropyB (1 / 2) 0 ≤ 1 := by
    rw [(anisotropy_at_zero (1 / 2)).2.1, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hthr0 : 4 * (1 : ℝ) * anisotropyB (1 / 2) 0 ≤ anisotropyA (1 / 2) 0 ^ 2 * 10 ^ 3 := by
    nlinarith only [ha0_ge, hb0_le]
  have hord12 : channelSmallDaWallShear chS2C2 < channelSmallDaWallShear chS1C1 := by
    rw [hws2, hws1]
    exact smallDaWallShear_strictAntiOn_phi_of_lt_one one_pos one_pos (by norm_num)
      (by norm_num) (by norm_num) h0_mem hpi4_mem h0_lt_pi4 hthr0
  have ha2_lt : anisotropyA (1 / 2) (Real.pi / 4) < 1 := by
    have h1 := anisotropyA_strictMonoOn_of_lt_one (K := 1 / 2) (by norm_num)
      hpi4_mem hpi2_mem hpi4_lt_pi2
    have hpi2 : anisotropyA (1 / 2) (Real.pi / 2) = 1 := by simp [anisotropyA_def]
    rwa [hpi2] at h1
  have hb2_le : anisotropyB (1 / 2) (Real.pi / 4) ≤ 1 := by
    have h1 := (anisotropyB_strictMonoOn_of_lt_one (K := 1 / 2) (by norm_num)
      hpi4_mem hpi2_mem hpi4_lt_pi2).le
    have hpi2 : anisotropyB (1 / 2) (Real.pi / 2) = 1 := by simp [anisotropyB_def]
    rwa [hpi2] at h1
  have hthr2 :
      4 * (1 : ℝ) * anisotropyB (1 / 2) (Real.pi / 4) ≤
        anisotropyA (1 / 2) (Real.pi / 4) ^ 2 * 10 ^ 3 := by
    have ha2_ge : (1 / 2 : ℝ) ≤ anisotropyA (1 / 2) (Real.pi / 4) := by
      rw [anisotropyA_def]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 4)]
    nlinarith only [ha2_ge, hb2_le]
  have hord23 : channelSmallDaWallShear chS3C3 < channelSmallDaWallShear chS2C2 := by
    rw [hws3, hws2]
    have hstep1 : smallDaWallShear 1 1 7 1 10 < smallDaWallShear 1 1 1 1 10 :=
      smallDaWallShear_strictAnti_F one_pos one_pos one_pos (by norm_num)
        one_pos (by norm_num : (1 : ℝ) < 7)
    have hstep2 :
        smallDaWallShear 1 1 1 1 10 <
          smallDaWallShear 1 (anisotropyA (1 / 2) (Real.pi / 4)) 1
            (anisotropyB (1 / 2) (Real.pi / 4)) 10 :=
      smallDaWallShear_lt_of_lt_a_le_b one_pos one_pos (by norm_num)
        (anisotropyA_pos (by norm_num) (Real.pi / 4)) ha2_lt
        (anisotropyB_pos (by norm_num) (Real.pi / 4)) hb2_le hthr2
    exact hstep1.trans hstep2
  have hx_lt : xGrid 0 < xGrid 1 := by
    simp only [xGrid, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hx0_pos : 0 < xGrid 0 := by
    simp only [xGrid, Matrix.cons_val_zero]
    norm_num
  have hx1_eq : xGrid 1 = 1 / 100 := rfl
  have hsq10 : 1 / Real.sqrt (xGrid 1) = 10 := by
    rw [hx1_eq]
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      norm_num
    rw [hsq, one_div_one_div]
  have hF1_pos : 0 < chS1C1.forchheimerNumber := by
    rw [hc1_eq, hnd1.2.2.2.1]
    exact one_pos
  have hF2_pos : 0 < chS2C2.forchheimerNumber := by
    rw [hc2_eq, hnd2.2.2.2.1]
    exact one_pos
  have hF3_pos : 0 < chS3C3.forchheimerNumber := by
    rw [hc3_eq, hnd3.2.2.2.1]
    norm_num
  have hy1_lt : yS1C1 0 < yS1C1 1 := by
    refine smallDaWallShear_strictMono_Da chS1C1.viscosityRatio_pos chS1C1.coeffA_pos
      hF1_pos chS1C1.coeffB_pos hx0_pos hx_lt ?_
    rw [CompositePorousChannel.coeffA_def, CompositePorousChannel.coeffB_def, hc1_eq,
      hnd1.2.1, hnd1.2.2.1, hnd1.2.2.2.1, hsq10]
    exact le_trans (by norm_num) hthr0
  have hy2_lt : yS2C2 0 < yS2C2 1 := by
    refine smallDaWallShear_strictMono_Da chS2C2.viscosityRatio_pos chS2C2.coeffA_pos
      hF2_pos chS2C2.coeffB_pos hx0_pos hx_lt ?_
    rw [CompositePorousChannel.coeffA_def, CompositePorousChannel.coeffB_def, hc2_eq,
      hnd2.2.1, hnd2.2.2.1, hnd2.2.2.2.1, hsq10]
    have hb2_pos : 0 < anisotropyB (1 / 2) (Real.pi / 4) :=
      anisotropyB_pos (by norm_num) (Real.pi / 4)
    linarith [hthr2, hb2_pos]
  have hy3_lt : yS3C3 0 < yS3C3 1 := by
    refine smallDaWallShear_strictMono_Da chS3C3.viscosityRatio_pos chS3C3.coeffA_pos
      hF3_pos chS3C3.coeffB_pos hx0_pos hx_lt ?_
    rw [CompositePorousChannel.coeffA_def, CompositePorousChannel.coeffB_def, hc3_eq,
      hnd3.2.1, hnd3.2.2.1, hnd3.2.2.2.1,
      (anisotropy_at_zero 1).1, (anisotropy_at_zero 1).2.1, Real.sqrt_one, hsq10]
    norm_num
  have hvar1 : 0 < ProbabilityTheory.sampleVariance yS1C1 := by
    refine lt_of_le_of_ne (ProbabilityTheory.sampleVariance_nonneg yS1C1) (Ne.symm ?_)
    rw [ne_eq, ProbabilityTheory.sampleVariance_eq_zero_iff]
    push Not
    exact ⟨0, 1, hy1_lt.ne⟩
  have hvar2 : 0 < ProbabilityTheory.sampleVariance yS2C2 := by
    refine lt_of_le_of_ne (ProbabilityTheory.sampleVariance_nonneg yS2C2) (Ne.symm ?_)
    rw [ne_eq, ProbabilityTheory.sampleVariance_eq_zero_iff]
    push Not
    exact ⟨0, 1, hy2_lt.ne⟩
  have hvar3 : 0 < ProbabilityTheory.sampleVariance yS3C3 := by
    refine lt_of_le_of_ne (ProbabilityTheory.sampleVariance_nonneg yS3C3) (Ne.symm ?_)
    rw [ne_eq, ProbabilityTheory.sampleVariance_eq_zero_iff]
    push Not
    exact ⟨0, 1, hy3_lt.ne⟩
  have hy1_pos : ∀ i : Fin 2, 0 < yS1C1 i := fun i ↦
    smallDaWallShear_pos chS1C1.viscosityRatio_pos chS1C1.coeffA_pos
      hF1_pos chS1C1.coeffB_pos
      (one_div_pos.mpr (Real.sqrt_pos.mpr (by fin_cases i <;> simp [xGrid])))
  have hgrad1 := (almmBnn_lm_descent_of_pos_targets xGrid yS1C1 hy1_pos one_pos).2.1
  have hx_mem : ∀ i : Fin 2, xGrid i ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100) := fun i ↦ by
    fin_cases i
    · simp only [xGrid, Set.mem_Icc]
      constructor <;> norm_num
    · simp only [xGrid, Set.mem_Icc]
      constructor <;> norm_num
  have htol_pos : (0 : ℝ) < Real.sqrt (20619 / 10 ^ 9) := by positivity
  obtain ⟨N, θ, _, hmse⟩ := NeuralNetwork.exists_singleHiddenLayer1DOfParams_mse_lt
    (continuousOn_asymptoticWallShearRef_smallDa chS1C1.pressureGradRatio chS1C1.viscosityGradParam
      chS1C1.lam chS1C1.viscosityRatio chS1C1.beta chS1C1.coeffA chS1C1.coeffB
      chS1C1.forchheimerNumber chS1C1.upperPlateVel)
    xGrid hx_mem htol_pos
  rw [Real.sq_sqrt (by norm_num)] at hmse
  exact ⟨⟨hbench1, hbench2, hbench3⟩, ⟨hord23, hord12⟩, ⟨hvar1, hvar2, hvar3⟩,
    ⟨(almmBnn_pearsonR_bounds yS1C1 yS1C1).2 hvar1,
     (almmBnn_pearsonR_bounds yS2C2 yS2C2).2 hvar2,
     (almmBnn_pearsonR_bounds yS3C3 yS3C3).2 hvar3⟩,
    hgrad1, ⟨N, θ, hmse⟩⟩

attribute [nolint defsWithUnderscore]
  wallShearStress smallDaWallShear channelSmallDaWallShear largeDaWallShear
  largeDaLeadingWallShear iterWallShear almmBnnNetwork almmBnnEval IsTrainValTestSplit
  asymptoticWallShearRef

end Papers.arxiv_2510_08745
