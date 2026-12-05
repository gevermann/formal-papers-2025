module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Logistic Initial Profiles and Benchmark Problem Data

This module formalizes, under standard Lean axioms, the smooth logistic-step initial profile
construction and the four scalar one-dimensional PDE benchmark configurations from the Appendix of
Samuel Auroy and Pavlos Protopapas, *One-Shot Transfer Learning for Nonlinear PDEs with
Perturbative PINNs* (`arXiv:2511.11137v1`).

## Main declarations

* `Papers.«arxiv-2511.11137».logisticStepUp`, `Papers.«arxiv-2511.11137».logisticStepDown`:
  upward and downward logistic step building blocks `(1 + \exp(\mp κ (x - a)))⁻¹`, together with
  strict `(0, 1)` range bounds, partition-of-unity identity, `C^k` / real-analytic regularity
  (`ContDiff ℝ k` for every `k : WithTop ℕ∞`), center monotonicity, and sharp `κ → ∞` limits.
* `Papers.«arxiv-2511.11137».kppTargetStep`: target three-plateau discontinuous initial profile
  equal to `1` on `(-∞, 1 / 2)`, `7 / 10` on `(1, 3 / 2)`, and `0` elsewhere.
* `Papers.«arxiv-2511.11137».printedKppInitialProfile`,
  `Papers.«arxiv-2511.11137».printedKppInitialProfile20`: parametric and `κ = 20` forms of the
  printed initial profile formula, together with disproof theorems
  `printedKppInitialProfile_gt_seven_tenths_of_gt`, `erratum_printedKppInitialProfile20_at_two`,
  and `erratum_tendsto_printedKppInitialProfile_right_tail`.
* `Papers.«arxiv-2511.11137».kppInitialProfile`, `Papers.«arxiv-2511.11137».kppInitialProfile20`:
  repaired smooth initial profile replacing `+` by `-` before the `x - 3 / 2` upward logistic
  step, with global smoothness (`contDiff_kppInitialProfile`), strict `(0, 1)` range bounds
  (`kppInitialProfile_pos`, `kppInitialProfile_lt_one`), quantitative right-endpoint decay
  (`kppInitialProfile20_at_two_lt`), and sharp four-region convergence to `kppTargetStep`
  (`tendsto_kppInitialProfile_kppTargetStep`).
* `Papers.«arxiv-2511.11137».PDEInstanceData` and the four benchmark configurations
  `kppFirstExampleData`, `kppBigN1Data`, `kppBigN2Data`, `kppVariousData`, with verified
  perturbative parameter bounds `0 < eps ∧ eps < 1` and `ContDiff ℝ ⊤` smoothness of initial,
  boundary, and uncurried forcing data.

## Source correspondence

* Appendix Subsection "Equations used" (`arXiv:2511.11137v1`, lines 244–250): smooth logistic
  approximation `h(x)` and its target discontinuous step function on `(-∞, 0.5)` and `(1, 1.5)`.
* Appendix Table `\label{table: equations}` (`arXiv:2511.11137v1`, lines 251–264): perturbation
  parameters, initial conditions, left/right Dirichlet boundary conditions at `x = 0` and `x = 2`,
  and spatiotemporal forcing terms corresponding to `\label{fig:1st example}`,
  `\label{fig:big n1}`, `\label{fig:big n2}`, and `\label{fig:various}`.

## Formalization notes

* In Appendix Subsection "Equations used" (`arXiv:2511.11137v1`, line 247), the displayed formula
  writes `h(x) = (1 + e^{20(x - 0.5)})⁻¹ + 0.7 ((1 + e^{-20(x - 1)})⁻¹ + (1 + e^{-20(x - 1.5)})⁻¹)`
  with a `+` sign between the two upward logistic terms, while lines 248–249 specify that `h(x)`
  approximates the discontinuous function equal to `1` for `x < 0.5`, `0.7` for `1 < x < 1.5`, and
  `0` elsewhere (matching the homogeneous right boundary condition `ψ(t, 2) = 0`). With the printed
  `+` sign, `printedKppInitialProfile κ x > 7 / 10` for all `κ > 0` and `x > 3 / 2`, evaluates
  above `139 / 100` at `κ = 20, x = 2`, and converges to `7 / 5` rather than `0` as `κ → ∞` on
  `(3 / 2, ∞)`. Subtracting the `x - 3 / 2` upward logistic step (`kppInitialProfile`) cancels the
  `(1, 3 / 2)` pulse on `(3 / 2, ∞)`, keeps values strictly inside `(0, 1)`, gives
  `kppInitialProfile20 2 < 1 / 1000`, and converges pointwise to `kppTargetStep x` for all
  `x ∉ {1 / 2, 1, 3 / 2}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11137

/-! ### 1. Logistic Step Building Blocks -/

/-- Smooth upward logistic step centered at `a` with steepness parameter `κ`, defined by
`1 / (1 + \exp(-κ * (x - a)))`. -/
def logisticStepUp (κ a x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-κ * (x - a)))

/-- Function-level unfolding of `logisticStepUp`. -/
theorem logisticStepUp_def (κ a : ℝ) :
    logisticStepUp κ a = fun x ↦ 1 / (1 + Real.exp (-κ * (x - a))) :=
  rfl

@[simp, grind =]
theorem logisticStepUp_apply (κ a x : ℝ) :
    logisticStepUp κ a x = 1 / (1 + Real.exp (-κ * (x - a))) :=
  rfl

/-- Smooth downward logistic step centered at `a` with steepness parameter `κ`, defined by
`1 / (1 + \exp(κ * (x - a)))`. -/
def logisticStepDown (κ a x : ℝ) : ℝ :=
  1 / (1 + Real.exp (κ * (x - a)))

/-- Function-level unfolding of `logisticStepDown`. -/
theorem logisticStepDown_def (κ a : ℝ) :
    logisticStepDown κ a = fun x ↦ 1 / (1 + Real.exp (κ * (x - a))) :=
  rfl

@[simp, grind =]
theorem logisticStepDown_apply (κ a x : ℝ) :
    logisticStepDown κ a x = 1 / (1 + Real.exp (κ * (x - a))) :=
  rfl

/-- Swapping the center `a` and evaluation point `x` converts an upward logistic step into a
downward logistic step. -/
theorem logisticStepUp_eq_logisticStepDown_swap (κ a x : ℝ) :
    logisticStepUp κ a x = logisticStepDown κ x a := by
  have harg : -κ * (x - a) = κ * (a - x) := by ring
  rw [logisticStepUp_apply, logisticStepDown_apply, harg]

/-- Every upward logistic step takes strictly positive values. -/
theorem logisticStepUp_pos (κ a x : ℝ) : 0 < logisticStepUp κ a x := by
  rw [logisticStepUp_apply]
  positivity

/-- Every upward logistic step is strictly bounded above by `1`. -/
theorem logisticStepUp_lt_one (κ a x : ℝ) : logisticStepUp κ a x < 1 := by
  rw [logisticStepUp_apply, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-κ * (x - a))]

/-- Every downward logistic step takes strictly positive values. -/
theorem logisticStepDown_pos (κ a x : ℝ) : 0 < logisticStepDown κ a x := by
  rw [logisticStepDown_apply]
  positivity

/-- Every downward logistic step is strictly bounded above by `1`. -/
theorem logisticStepDown_lt_one (κ a x : ℝ) : logisticStepDown κ a x < 1 := by
  rw [logisticStepDown_apply, div_lt_one (by positivity)]
  linarith [Real.exp_pos (κ * (x - a))]

/-- At the transition center `x = a`, the upward logistic step equals `1 / 2`. -/
theorem logisticStepUp_center (κ a : ℝ) : logisticStepUp κ a a = 1 / 2 := by
  rw [logisticStepUp_apply, sub_self, mul_zero, Real.exp_zero]
  norm_num

/-- At the transition center `x = a`, the downward logistic step equals `1 / 2`. -/
theorem logisticStepDown_center (κ a : ℝ) : logisticStepDown κ a a = 1 / 2 := by
  rw [logisticStepDown_apply, sub_self, mul_zero, Real.exp_zero]
  norm_num

/-- Complementary downward and upward logistic steps centered at `a` sum identically to `1`. -/
theorem logisticStepDown_add_logisticStepUp_eq_one (κ a x : ℝ) :
    logisticStepDown κ a x + logisticStepUp κ a x = 1 := by
  rw [logisticStepDown_apply, logisticStepUp_apply]
  have hneg : -κ * (x - a) = -(κ * (x - a)) := by ring
  rw [hneg, Real.exp_neg]
  have he : 0 < Real.exp (κ * (x - a)) := Real.exp_pos _
  have h1 : 1 + Real.exp (κ * (x - a)) ≠ 0 := by positivity
  have h2 : 1 + (Real.exp (κ * (x - a)))⁻¹ ≠ 0 := by positivity
  have h3 : Real.exp (κ * (x - a)) ≠ 0 := he.ne'
  field_simp
  ring

/-- For positive steepness `κ > 0`, shifting the transition center `a` rightward strictly decreases
`logisticStepUp κ a x` at every point `x`. -/
theorem logisticStepUp_strictAnti_center {κ a b : ℝ} (hκ : 0 < κ) (hab : a < b) (x : ℝ) :
    logisticStepUp κ b x < logisticStepUp κ a x := by
  rw [logisticStepUp_apply, logisticStepUp_apply]
  have hexp : Real.exp (-κ * (x - a)) < Real.exp (-κ * (x - b)) :=
    Real.exp_strictMono (by nlinarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`, including `C^∞` and real-analyticity `⊤`) of
`logisticStepUp κ a`. -/
theorem contDiff_logisticStepUp (κ a : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (logisticStepUp κ a) := by
  rw [logisticStepUp_def]
  refine contDiff_const.div ?_ (fun x ↦ by positivity)
  exact contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`, including `C^∞` and real-analyticity `⊤`) of
`logisticStepDown κ a`. -/
theorem contDiff_logisticStepDown (κ a : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (logisticStepDown κ a) := by
  rw [logisticStepDown_def]
  refine contDiff_const.div ?_ (fun x ↦ by positivity)
  exact contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)

/-- To the right of the center (`a < x`), `logisticStepUp κ a x → 1` as `κ → ∞`. -/
theorem tendsto_logisticStepUp_atTop_of_gt {a x : ℝ} (h : a < x) :
    Filter.Tendsto (fun κ ↦ logisticStepUp κ a x) Filter.atTop (nhds 1) := by
  have hlin : Filter.Tendsto (fun κ : ℝ ↦ -κ * (x - a)) Filter.atTop Filter.atBot := by
    have hpos : Filter.Tendsto (fun κ : ℝ ↦ κ * (x - a)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (sub_pos.mpr h) Filter.tendsto_id
    have hneg := Filter.tendsto_neg_atTop_atBot.comp hpos
    exact hneg.congr (fun κ ↦ by simp only [Function.comp_apply]; ring)
  have hexp : Filter.Tendsto (fun κ : ℝ ↦ Real.exp (-κ * (x - a))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr hlin
  have hden : Filter.Tendsto (fun κ : ℝ ↦ 1 + Real.exp (-κ * (x - a))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hdiv : Filter.Tendsto (fun κ : ℝ ↦ 1 / (1 + Real.exp (-κ * (x - a))))
      Filter.atTop (nhds (1 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- To the right of the center (`a < x`), `logisticStepDown κ a x → 0` as `κ → ∞`. -/
theorem tendsto_logisticStepDown_atTop_of_gt {a x : ℝ} (h : a < x) :
    Filter.Tendsto (fun κ ↦ logisticStepDown κ a x) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun κ ↦ 1 - logisticStepUp κ a x) Filter.atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_logisticStepUp_atTop_of_gt h)
  rw [sub_self] at hsub
  refine hsub.congr (fun κ ↦ ?_)
  linarith [logisticStepDown_add_logisticStepUp_eq_one κ a x]

/-- To the left of the center (`x < a`), `logisticStepUp κ a x → 0` as `κ → ∞`. -/
theorem tendsto_logisticStepUp_atTop_of_lt {a x : ℝ} (h : x < a) :
    Filter.Tendsto (fun κ ↦ logisticStepUp κ a x) Filter.atTop (nhds 0) := by
  exact (tendsto_logisticStepDown_atTop_of_gt h).congr
    (fun κ ↦ (logisticStepUp_eq_logisticStepDown_swap κ a x).symm)

/-- To the left of the center (`x < a`), `logisticStepDown κ a x → 1` as `κ → ∞`. -/
theorem tendsto_logisticStepDown_atTop_of_lt {a x : ℝ} (h : x < a) :
    Filter.Tendsto (fun κ ↦ logisticStepDown κ a x) Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun κ ↦ 1 - logisticStepUp κ a x) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_logisticStepUp_atTop_of_lt h)
  rw [sub_zero] at hsub
  refine hsub.congr (fun κ ↦ ?_)
  linarith [logisticStepDown_add_logisticStepUp_eq_one κ a x]

/-! ### 2. Target Three-Plateau Discontinuous Step Profile -/

/-- Target discontinuous three-plateau initial profile equal to `1` for `x < 1 / 2`,
`7 / 10` for `1 < x < 3 / 2`, and `0` elsewhere. -/
def kppTargetStep (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 else if 1 < x ∧ x < 3 / 2 then 7 / 10 else 0

/-- Pointwise unfolding of `kppTargetStep`. -/
theorem kppTargetStep_def (x : ℝ) :
    kppTargetStep x = if x < 1 / 2 then 1 else if 1 < x ∧ x < 3 / 2 then 7 / 10 else 0 :=
  rfl

/-- Evaluation of `kppTargetStep` on the left plateau `(-∞, 1 / 2)`. -/
@[grind =]
theorem kppTargetStep_of_lt_half {x : ℝ} (hx : x < 1 / 2) : kppTargetStep x = 1 := by
  rw [kppTargetStep_def]
  split_ifs
  rfl

@[simp]
theorem kppTargetStep_of_lt_inv_two {x : ℝ} (hx : x < 2⁻¹) : kppTargetStep x = 1 :=
  kppTargetStep_of_lt_half (by simpa only [one_div] using hx)

/-- Evaluation of `kppTargetStep` on the intermediate zero plateau `[1 / 2, 1]`. -/
@[grind =]
theorem kppTargetStep_of_mem_Icc_half_one {x : ℝ} (hx : 1 / 2 ≤ x ∧ x ≤ 1) :
    kppTargetStep x = 0 := by
  rw [kppTargetStep_def]
  split_ifs with h1 h2
  · linarith [hx.1]
  · linarith [hx.2, h2.1]
  · rfl

@[simp]
theorem kppTargetStep_of_mem_Icc_inv_two_one {x : ℝ} (hx : 2⁻¹ ≤ x ∧ x ≤ 1) :
    kppTargetStep x = 0 :=
  kppTargetStep_of_mem_Icc_half_one (by simpa only [one_div] using hx)

/-- Evaluation of `kppTargetStep` on `[1 / 2, 1]` with separate inequality hypotheses. -/
theorem kppTargetStep_of_Icc_half_one {x : ℝ} (hx₁ : 1 / 2 ≤ x) (hx₂ : x ≤ 1) :
    kppTargetStep x = 0 :=
  kppTargetStep_of_mem_Icc_half_one ⟨hx₁, hx₂⟩

/-- Evaluation of `kppTargetStep` on the middle pulse `(1, 3 / 2)`. -/
@[simp, grind =]
theorem kppTargetStep_of_mem_Ioo_one_three_halves {x : ℝ} (hx : 1 < x ∧ x < 3 / 2) :
    kppTargetStep x = 7 / 10 := by
  rw [kppTargetStep_def]
  split_ifs with h1
  · linarith [hx.1]
  · rfl

/-- Evaluation of `kppTargetStep` on `(1, 3 / 2)` with separate inequality hypotheses. -/
theorem kppTargetStep_of_Ioo_one_three_halves {x : ℝ} (hx₁ : 1 < x) (hx₂ : x < 3 / 2) :
    kppTargetStep x = 7 / 10 :=
  kppTargetStep_of_mem_Ioo_one_three_halves ⟨hx₁, hx₂⟩

/-- Evaluation of `kppTargetStep` on the right zero plateau `[3 / 2, ∞)`. -/
@[simp, grind =]
theorem kppTargetStep_of_ge_three_halves {x : ℝ} (hx : 3 / 2 ≤ x) :
    kppTargetStep x = 0 := by
  rw [kppTargetStep_def]
  split_ifs with h1 h2
  · linarith
  · linarith [h2.2]
  · rfl

/-- `kppTargetStep` is everywhere nonnegative. -/
theorem kppTargetStep_nonneg (x : ℝ) : 0 ≤ kppTargetStep x := by
  rw [kppTargetStep_def]
  split_ifs <;> norm_num

/-- `kppTargetStep` is everywhere bounded above by `1`. -/
theorem kppTargetStep_le_one (x : ℝ) : kppTargetStep x ≤ 1 := by
  rw [kppTargetStep_def]
  split_ifs <;> norm_num

/-! ### 3. Printed vs. Repaired Smooth Initial Profile and Discrepancy Analysis -/

/-- Parametric form of the printed initial profile with `+` before both upward logistic steps:
`1 / (1 + \exp(κ (x - 1 / 2))) + (7 / 10) * (1 / (1 + \exp(-κ (x - 1))) +
1 / (1 + \exp(-κ (x - 3 / 2))))`. -/
def printedKppInitialProfile (κ x : ℝ) : ℝ :=
  1 / (1 + Real.exp (κ * (x - 1 / 2))) +
    (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) + 1 / (1 + Real.exp (-κ * (x - 3 / 2))))

/-- Function-level unfolding of `printedKppInitialProfile`. -/
theorem printedKppInitialProfile_def (κ : ℝ) :
    printedKppInitialProfile κ = fun x ↦
      1 / (1 + Real.exp (κ * (x - 1 / 2))) +
        (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) +
          1 / (1 + Real.exp (-κ * (x - 3 / 2)))) :=
  rfl

@[simp, grind =]
theorem printedKppInitialProfile_apply (κ x : ℝ) :
    printedKppInitialProfile κ x =
      1 / (1 + Real.exp (κ * (x - 1 / 2))) +
        (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) +
          1 / (1 + Real.exp (-κ * (x - 3 / 2)))) :=
  rfl

/-- Representation of `printedKppInitialProfile` in terms of `logisticStepDown` and
`logisticStepUp`. -/
theorem printedKppInitialProfile_eq_logistic (κ x : ℝ) :
    printedKppInitialProfile κ x =
      logisticStepDown κ (1 / 2) x +
        (7 / 10) * (logisticStepUp κ 1 x + logisticStepUp κ (3 / 2) x) :=
  rfl

/-- Printed initial profile specialized at steepness `κ = 20`. -/
def printedKppInitialProfile20 (x : ℝ) : ℝ :=
  printedKppInitialProfile 20 x

/-- Function-level unfolding of `printedKppInitialProfile20`. -/
theorem printedKppInitialProfile20_def :
    printedKppInitialProfile20 = printedKppInitialProfile 20 :=
  rfl

@[simp, grind =]
theorem printedKppInitialProfile20_apply (x : ℝ) :
    printedKppInitialProfile20 x = printedKppInitialProfile 20 x :=
  rfl

/-- Repaired parametric smooth initial profile replacing `+` by `-` before the `x - 3 / 2`
upward logistic step so that the middle pulse returns to `0` on `(3 / 2, ∞)`:
`1 / (1 + \exp(κ (x - 1 / 2))) + (7 / 10) * (1 / (1 + \exp(-κ (x - 1))) -
1 / (1 + \exp(-κ (x - 3 / 2))))`. -/
def kppInitialProfile (κ x : ℝ) : ℝ :=
  1 / (1 + Real.exp (κ * (x - 1 / 2))) +
    (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) - 1 / (1 + Real.exp (-κ * (x - 3 / 2))))

/-- Function-level unfolding of `kppInitialProfile`. -/
theorem kppInitialProfile_def (κ : ℝ) :
    kppInitialProfile κ = fun x ↦
      1 / (1 + Real.exp (κ * (x - 1 / 2))) +
        (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) -
          1 / (1 + Real.exp (-κ * (x - 3 / 2)))) :=
  rfl

@[simp, grind =]
theorem kppInitialProfile_apply (κ x : ℝ) :
    kppInitialProfile κ x =
      1 / (1 + Real.exp (κ * (x - 1 / 2))) +
        (7 / 10) * (1 / (1 + Real.exp (-κ * (x - 1))) -
          1 / (1 + Real.exp (-κ * (x - 3 / 2)))) :=
  rfl

/-- Representation of `kppInitialProfile` in terms of `logisticStepDown` and `logisticStepUp`. -/
theorem kppInitialProfile_eq_logistic (κ x : ℝ) :
    kppInitialProfile κ x =
      logisticStepDown κ (1 / 2) x +
        (7 / 10) * (logisticStepUp κ 1 x - logisticStepUp κ (3 / 2) x) :=
  rfl

/-- Repaired smooth initial profile specialized at steepness `κ = 20`. -/
def kppInitialProfile20 (x : ℝ) : ℝ :=
  kppInitialProfile 20 x

/-- Function-level unfolding of `kppInitialProfile20`. -/
theorem kppInitialProfile20_def :
    kppInitialProfile20 = kppInitialProfile 20 :=
  rfl

@[simp, grind =]
theorem kppInitialProfile20_apply (x : ℝ) :
    kppInitialProfile20 x = kppInitialProfile 20 x :=
  rfl

/-- Exact algebraic difference between the printed and repaired smooth initial profiles. -/
theorem printedKppInitialProfile_sub_kppInitialProfile (κ x : ℝ) :
    printedKppInitialProfile κ x - kppInitialProfile κ x =
      (7 / 5) * logisticStepUp κ (3 / 2) x := by
  rw [printedKppInitialProfile_eq_logistic, kppInitialProfile_eq_logistic]
  ring

private lemma two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
  rwa [← Real.exp_nat_mul, mul_one] at hp

private lemma exp_neg_ten_le : Real.exp (-10) ≤ 1 / 1024 := by
  have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
    have hp := two_pow_le_exp_nat 10
    norm_num at hp
    exact hp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h10

private lemma exp_thirty_ge : (4096 : ℝ) ≤ Real.exp 30 := by
  have h12 : (4096 : ℝ) ≤ Real.exp 12 := by
    have hp := two_pow_le_exp_nat 12
    norm_num at hp
    exact hp
  exact h12.trans (Real.exp_le_exp.mpr (by norm_num))

/-- For every positive steepness `κ > 0` and every `x > 3 / 2`, the printed `+` formula strictly
exceeds `7 / 10` instead of decaying toward `0`. -/
theorem printedKppInitialProfile_gt_seven_tenths_of_gt {κ x : ℝ} (hκ : 0 < κ) (hx : 3 / 2 < x) :
    7 / 10 < printedKppInitialProfile κ x := by
  rw [printedKppInitialProfile_apply]
  have hd : 0 < 1 / (1 + Real.exp (κ * (x - 1 / 2))) := by positivity
  have he1 : Real.exp (-κ * (x - 1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he2 : Real.exp (-κ * (x - 3 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hu1 : 1 / 2 < 1 / (1 + Real.exp (-κ * (x - 1))) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hu2 : 1 / 2 < 1 / (1 + Real.exp (-κ * (x - 3 / 2))) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-- At the right boundary `x = 2` with `κ = 20`, the printed initial profile evaluates strictly
above `139 / 100`, incompatible with both the `0` target plateau and the homogeneous right
Dirichlet condition `ψ(t, 2) = 0`. -/
theorem erratum_printedKppInitialProfile20_at_two :
    139 / 100 < printedKppInitialProfile20 2 := by
  rw [printedKppInitialProfile20_apply, printedKppInitialProfile_apply]
  have hd : 0 < 1 / (1 + Real.exp (20 * (2 - 1 / 2))) := by positivity
  have harg1 : -20 * ((2 : ℝ) - 1) = -20 := by norm_num
  have harg2 : -20 * ((2 : ℝ) - 3 / 2) = -10 := by norm_num
  rw [harg1, harg2]
  have he10 : Real.exp (-10) ≤ 1 / 1024 := exp_neg_ten_le
  have he20 : Real.exp (-20) ≤ 1 / 1024 :=
    (Real.exp_le_exp.mpr (by norm_num : (-20 : ℝ) ≤ -10)).trans he10
  have hu1 : 1024 / 1025 ≤ 1 / (1 + Real.exp (-20)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu2 : 1024 / 1025 ≤ 1 / (1 + Real.exp (-10)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- On the right tail `x > 3 / 2`, the printed formula converges to `7 / 5` rather than `0` as
`κ → ∞`. -/
theorem erratum_tendsto_printedKppInitialProfile_right_tail {x : ℝ} (hx : 3 / 2 < x) :
    Filter.Tendsto (fun κ ↦ printedKppInitialProfile κ x) Filter.atTop (nhds (7 / 5)) := by
  have hd : Filter.Tendsto (fun κ ↦ logisticStepDown κ (1 / 2) x) Filter.atTop (nhds 0) :=
    tendsto_logisticStepDown_atTop_of_gt (by linarith)
  have hu1 : Filter.Tendsto (fun κ ↦ logisticStepUp κ 1 x) Filter.atTop (nhds 1) :=
    tendsto_logisticStepUp_atTop_of_gt (by linarith)
  have hu2 : Filter.Tendsto (fun κ ↦ logisticStepUp κ (3 / 2) x) Filter.atTop (nhds 1) :=
    tendsto_logisticStepUp_atTop_of_gt hx
  have hcomb := hd.add ((hu1.add hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (1 + 1) = 7 / 5 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (printedKppInitialProfile_eq_logistic κ x).symm)

/-- On the right tail `x > 3 / 2`, the asymptotic limit `7 / 5` of the printed profile differs from
both `0` and `kppTargetStep x`. -/
theorem erratum_printedKppInitialProfile_limit_ne_target {x : ℝ} (hx : 3 / 2 < x) :
    (7 / 5 : ℝ) ≠ 0 ∧ (7 / 5 : ℝ) ≠ kppTargetStep x := by
  rw [kppTargetStep_of_ge_three_halves hx.le]
  norm_num

/-! ### 4. Smoothness, `(0, 1)` Range Bounds, and Sharp Four-Region Limits of `kppInitialProfile` -/

/-- The repaired profile `kppInitialProfile κ` is `C^k` for every `k : WithTop ℕ∞` (hence `C^∞`
and real-analytic) for every parameter `κ : ℝ`. -/
theorem contDiff_kppInitialProfile (κ : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (kppInitialProfile κ) := by
  have hfun : kppInitialProfile κ = fun x ↦
      logisticStepDown κ (1 / 2) x +
        (7 / 10) * (logisticStepUp κ 1 x - logisticStepUp κ (3 / 2) x) :=
    rfl
  rw [hfun]
  exact (contDiff_logisticStepDown κ (1 / 2) k).add
    (contDiff_const.mul ((contDiff_logisticStepUp κ 1 k).sub (contDiff_logisticStepUp κ (3 / 2) k)))

/-- `kppInitialProfile20` is `C^k` for every `k : WithTop ℕ∞` (including `k = ⊤`). -/
theorem contDiff_kppInitialProfile20 (k : WithTop ℕ∞) :
    ContDiff ℝ k kppInitialProfile20 :=
  contDiff_kppInitialProfile 20 k

/-- For every `κ > 0` and every `x : ℝ`, the repaired initial profile is strictly positive. -/
theorem kppInitialProfile_pos {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    0 < kppInitialProfile κ x := by
  rw [kppInitialProfile_eq_logistic]
  have hd : 0 < logisticStepDown κ (1 / 2) x := logisticStepDown_pos κ (1 / 2) x
  have hanti : logisticStepUp κ (3 / 2) x < logisticStepUp κ 1 x :=
    logisticStepUp_strictAnti_center hκ (by norm_num) x
  linarith

/-- For every `κ > 0` and every `x : ℝ`, the repaired initial profile is strictly bounded above
by `1`. -/
theorem kppInitialProfile_lt_one {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    kppInitialProfile κ x < 1 := by
  rw [kppInitialProfile_eq_logistic]
  have hu3 : 0 < logisticStepUp κ (3 / 2) x := logisticStepUp_pos κ (3 / 2) x
  have hanti : logisticStepUp κ 1 x < logisticStepUp κ (1 / 2) x :=
    logisticStepUp_strictAnti_center hκ (by norm_num) x
  have hu0 : 0 < logisticStepUp κ (1 / 2) x := logisticStepUp_pos κ (1 / 2) x
  have hpart : logisticStepDown κ (1 / 2) x + logisticStepUp κ (1 / 2) x = 1 :=
    logisticStepDown_add_logisticStepUp_eq_one κ (1 / 2) x
  linarith

/-- `kppInitialProfile20` takes values strictly inside `(0, 1)` at every `x : ℝ`. -/
theorem kppInitialProfile20_pos_and_lt_one (x : ℝ) :
    0 < kppInitialProfile20 x ∧ kppInitialProfile20 x < 1 :=
  ⟨kppInitialProfile_pos (by norm_num) x, kppInitialProfile_lt_one (by norm_num) x⟩

/-- Quantitative right-boundary decay of the repaired `κ = 20` profile at `x = 2`:
`kppInitialProfile20 2 < 1 / 1000`. -/
theorem kppInitialProfile20_at_two_lt : kppInitialProfile20 2 < 1 / 1000 := by
  rw [kppInitialProfile20_apply, kppInitialProfile_eq_logistic]
  have harg0 : (20 : ℝ) * (2 - 1 / 2) = 30 := by norm_num
  have hd : logisticStepDown 20 (1 / 2) 2 ≤ 1 / 4097 := by
    rw [logisticStepDown_apply, harg0]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_thirty_ge])
  have hu1 : logisticStepUp 20 1 2 < 1 := logisticStepUp_lt_one 20 1 2
  have harg2 : (-20 : ℝ) * (2 - 3 / 2) = -10 := by norm_num
  have hu2 : 1024 / 1025 ≤ logisticStepUp 20 (3 / 2) 2 := by
    rw [logisticStepUp_apply, harg2, le_div_iff₀ (by positivity)]
    linarith [exp_neg_ten_le]
  linarith

/-- On `(-∞, 1 / 2)`, `kppInitialProfile κ x → 1` as `κ → ∞`. -/
theorem tendsto_kppInitialProfile_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ x) Filter.atTop (nhds 1) := by
  have hd := tendsto_logisticStepDown_atTop_of_lt hx
  have hu1 := tendsto_logisticStepUp_atTop_of_lt (a := 1) (x := x) (by linarith)
  have hu2 := tendsto_logisticStepUp_atTop_of_lt (a := 3 / 2) (x := x) (by linarith)
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (1 : ℝ) + (7 / 10) * (0 - 0) = 1 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ x).symm)

/-- On `(1 / 2, 1)`, `kppInitialProfile κ x → 0` as `κ → ∞`. -/
theorem tendsto_kppInitialProfile_of_Ioo_half_one {x : ℝ} (hx₁ : 1 / 2 < x) (hx₂ : x < 1) :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ x) Filter.atTop (nhds 0) := by
  have hd := tendsto_logisticStepDown_atTop_of_gt hx₁
  have hu1 := tendsto_logisticStepUp_atTop_of_lt hx₂
  have hu2 := tendsto_logisticStepUp_atTop_of_lt (a := 3 / 2) (x := x) (by linarith)
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (0 - 0) = 0 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ x).symm)

/-- On `(1, 3 / 2)`, `kppInitialProfile κ x → 7 / 10` as `κ → ∞`. -/
theorem tendsto_kppInitialProfile_of_Ioo_one_three_halves {x : ℝ}
    (hx₁ : 1 < x) (hx₂ : x < 3 / 2) :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ x) Filter.atTop (nhds (7 / 10)) := by
  have hd := tendsto_logisticStepDown_atTop_of_gt (a := 1 / 2) (x := x) (by linarith)
  have hu1 := tendsto_logisticStepUp_atTop_of_gt hx₁
  have hu2 := tendsto_logisticStepUp_atTop_of_lt hx₂
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (1 - 0) = 7 / 10 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ x).symm)

/-- On `(3 / 2, ∞)`, `kppInitialProfile κ x → 0` as `κ → ∞`. -/
theorem tendsto_kppInitialProfile_of_gt_three_halves {x : ℝ} (hx : 3 / 2 < x) :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ x) Filter.atTop (nhds 0) := by
  have hd := tendsto_logisticStepDown_atTop_of_gt (a := 1 / 2) (x := x) (by linarith)
  have hu1 := tendsto_logisticStepUp_atTop_of_gt (a := 1) (x := x) (by linarith)
  have hu2 := tendsto_logisticStepUp_atTop_of_gt hx
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (1 - 1) = 0 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ x).symm)

/-- Pointwise convergence of the repaired smooth initial profile `kppInitialProfile κ x` to the
target three-plateau step profile `kppTargetStep x` as `κ → ∞` at every continuity point
`x ∉ {1 / 2, 1, 3 / 2}`. -/
theorem tendsto_kppInitialProfile_kppTargetStep {x : ℝ}
    (hx₁ : x ≠ 1 / 2) (hx₂ : x ≠ 1) (hx₃ : x ≠ 3 / 2) :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ x) Filter.atTop (nhds (kppTargetStep x)) := by
  rcases lt_trichotomy x (1 / 2) with hlt₁ | rfl | hgt₁
  · rw [kppTargetStep_of_lt_half hlt₁]
    exact tendsto_kppInitialProfile_of_lt_half hlt₁
  · exact absurd rfl hx₁
  · rcases lt_trichotomy x 1 with hlt₂ | rfl | hgt₂
    · rw [kppTargetStep_of_Icc_half_one hgt₁.le hlt₂.le]
      exact tendsto_kppInitialProfile_of_Ioo_half_one hgt₁ hlt₂
    · exact absurd rfl hx₂
    · rcases lt_trichotomy x (3 / 2) with hlt₃ | rfl | hgt₃
      · rw [kppTargetStep_of_Ioo_one_three_halves hgt₂ hlt₃]
        exact tendsto_kppInitialProfile_of_Ioo_one_three_halves hgt₂ hlt₃
      · exact absurd rfl hx₃
      · rw [kppTargetStep_of_ge_three_halves hgt₃.le]
        exact tendsto_kppInitialProfile_of_gt_three_halves hgt₃

/-- At the first jump point `x = 1 / 2`, `kppInitialProfile κ (1 / 2) → 1 / 2` as `κ → ∞`
(showing sharpness of `x ≠ 1 / 2` in `tendsto_kppInitialProfile_kppTargetStep`). -/
theorem tendsto_kppInitialProfile_at_half :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ (1 / 2)) Filter.atTop (nhds (1 / 2)) := by
  have hd : Filter.Tendsto (fun κ : ℝ ↦ logisticStepDown κ (1 / 2) (1 / 2))
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.congr (fun κ ↦ (logisticStepDown_center κ (1 / 2)).symm)
  have hu1 := tendsto_logisticStepUp_atTop_of_lt (a := 1) (x := 1 / 2) (by norm_num)
  have hu2 := tendsto_logisticStepUp_atTop_of_lt (a := 3 / 2) (x := 1 / 2) (by norm_num)
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (1 / 2 : ℝ) + (7 / 10) * (0 - 0) = 1 / 2 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ (1 / 2)).symm)

/-- At the second jump point `x = 1`, `kppInitialProfile κ 1 → 7 / 20` as `κ → ∞`
(showing sharpness of `x ≠ 1` in `tendsto_kppInitialProfile_kppTargetStep`). -/
theorem tendsto_kppInitialProfile_at_one :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ 1) Filter.atTop (nhds (7 / 20)) := by
  have hd := tendsto_logisticStepDown_atTop_of_gt (a := 1 / 2) (x := 1) (by norm_num)
  have hu1 : Filter.Tendsto (fun κ : ℝ ↦ logisticStepUp κ 1 1) Filter.atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.congr (fun κ ↦ (logisticStepUp_center κ 1).symm)
  have hu2 := tendsto_logisticStepUp_atTop_of_lt (a := 3 / 2) (x := 1) (by norm_num)
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (1 / 2 - 0) = 7 / 20 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ 1).symm)

/-- At the third jump point `x = 3 / 2`, `kppInitialProfile κ (3 / 2) → 7 / 20` as `κ → ∞`
(showing sharpness of `x ≠ 3 / 2` in `tendsto_kppInitialProfile_kppTargetStep`). -/
theorem tendsto_kppInitialProfile_at_three_halves :
    Filter.Tendsto (fun κ ↦ kppInitialProfile κ (3 / 2)) Filter.atTop (nhds (7 / 20)) := by
  have hd := tendsto_logisticStepDown_atTop_of_gt (a := 1 / 2) (x := 3 / 2) (by norm_num)
  have hu1 := tendsto_logisticStepUp_atTop_of_gt (a := 1) (x := 3 / 2) (by norm_num)
  have hu2 : Filter.Tendsto (fun κ : ℝ ↦ logisticStepUp κ (3 / 2) (3 / 2))
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.congr (fun κ ↦ (logisticStepUp_center κ (3 / 2)).symm)
  have hcomb := hd.add ((hu1.sub hu2).const_mul (7 / 10 : ℝ))
  have hval : (0 : ℝ) + (7 / 10) * (1 - 1 / 2) = 7 / 20 := by norm_num
  rw [hval] at hcomb
  exact hcomb.congr (fun κ ↦ (kppInitialProfile_eq_logistic κ (3 / 2)).symm)

/-! ### 5. Benchmark Boundary, Initial, and Forcing Configurations -/

/-- Perturbation strength, spatial initial profile, left and right Dirichlet boundary profiles,
and spatiotemporal forcing term specifying a scalar one-dimensional evolution PDE instance with
spatial coordinate `x` and temporal coordinate `t`. -/
@[ext]
structure PDEInstanceData where
  /-- Perturbation parameter `ε`. -/
  eps : ℝ
  /-- Initial condition `x ↦ u(x, 0)`. -/
  ic : ℝ → ℝ
  /-- Left Dirichlet boundary condition `t ↦ u(0, t)`. -/
  bcLeft : ℝ → ℝ
  /-- Right Dirichlet boundary condition `t ↦ u(2, t)`. -/
  bcRight : ℝ → ℝ
  /-- Spatiotemporal forcing function `(x, t) ↦ f(x, t)`. -/
  forcing : ℝ → ℝ → ℝ

/-- First KPP–Fisher benchmark configuration (`ε = 1 / 2`, smooth logistic initial profile
`kppInitialProfile20`, constant boundary values `1` and `0`, zero forcing). -/
def kppFirstExampleData : PDEInstanceData where
  eps := 1 / 2
  ic := kppInitialProfile20
  bcLeft := fun _ ↦ 1
  bcRight := fun _ ↦ 0
  forcing := fun _ _ ↦ 0

@[simp, grind =] theorem kppFirstExampleData_eps : kppFirstExampleData.eps = 1 / 2 := rfl
@[simp, grind =] theorem kppFirstExampleData_ic :
    kppFirstExampleData.ic = kppInitialProfile20 := rfl
@[simp, grind =] theorem kppFirstExampleData_bcLeft :
    kppFirstExampleData.bcLeft = fun _ ↦ 1 := rfl
@[simp, grind =] theorem kppFirstExampleData_bcRight :
    kppFirstExampleData.bcRight = fun _ ↦ 0 := rfl
@[simp, grind =] theorem kppFirstExampleData_forcing :
    kppFirstExampleData.forcing = fun _ _ ↦ 0 := rfl

/-- Second KPP–Fisher benchmark configuration (large `n₁` regime, `ε = 1 / 10`, smooth logistic
initial profile `kppInitialProfile20`, constant boundary values `1` and `0`, zero forcing). -/
def kppBigN1Data : PDEInstanceData where
  eps := 1 / 10
  ic := kppInitialProfile20
  bcLeft := fun _ ↦ 1
  bcRight := fun _ ↦ 0
  forcing := fun _ _ ↦ 0

@[simp, grind =] theorem kppBigN1Data_eps : kppBigN1Data.eps = 1 / 10 := rfl
@[simp, grind =] theorem kppBigN1Data_ic : kppBigN1Data.ic = kppInitialProfile20 := rfl
@[simp, grind =] theorem kppBigN1Data_bcLeft : kppBigN1Data.bcLeft = fun _ ↦ 1 := rfl
@[simp, grind =] theorem kppBigN1Data_bcRight : kppBigN1Data.bcRight = fun _ ↦ 0 := rfl
@[simp, grind =] theorem kppBigN1Data_forcing : kppBigN1Data.forcing = fun _ _ ↦ 0 := rfl

/-- Third KPP–Fisher benchmark configuration (large `n₂` regime, `ε = 1 / 10`, smooth logistic
initial profile `kppInitialProfile20`, constant boundary values `1` and `0`, zero forcing). -/
def kppBigN2Data : PDEInstanceData where
  eps := 1 / 10
  ic := kppInitialProfile20
  bcLeft := fun _ ↦ 1
  bcRight := fun _ ↦ 0
  forcing := fun _ _ ↦ 0

@[simp, grind =] theorem kppBigN2Data_eps : kppBigN2Data.eps = 1 / 10 := rfl
@[simp, grind =] theorem kppBigN2Data_ic : kppBigN2Data.ic = kppInitialProfile20 := rfl
@[simp, grind =] theorem kppBigN2Data_bcLeft : kppBigN2Data.bcLeft = fun _ ↦ 1 := rfl
@[simp, grind =] theorem kppBigN2Data_bcRight : kppBigN2Data.bcRight = fun _ ↦ 0 := rfl
@[simp, grind =] theorem kppBigN2Data_forcing : kppBigN2Data.forcing = fun _ _ ↦ 0 := rfl

/-- Fourth KPP–Fisher benchmark configuration with oscillatory initial data
`1 + (1 / 2) * x * \sin(2πx)`, time-varying boundary conditions `\exp(-t)` and `1 + \sin t`,
nonzero forcing `\sin(2t)\cos(3x)`, and perturbation strength `ε = 3 / 10`. -/
def kppVariousData : PDEInstanceData where
  eps := 3 / 10
  ic := fun x ↦ 1 + (1 / 2) * x * Real.sin (2 * Real.pi * x)
  bcLeft := fun t ↦ Real.exp (-t)
  bcRight := fun t ↦ 1 + Real.sin t
  forcing := fun x t ↦ Real.sin (2 * t) * Real.cos (3 * x)

@[simp, grind =] theorem kppVariousData_eps : kppVariousData.eps = 3 / 10 := rfl
@[simp, grind =] theorem kppVariousData_ic :
    kppVariousData.ic = fun x ↦ 1 + (1 / 2) * x * Real.sin (2 * Real.pi * x) := rfl
@[simp, grind =] theorem kppVariousData_bcLeft :
    kppVariousData.bcLeft = fun t ↦ Real.exp (-t) := rfl
@[simp, grind =] theorem kppVariousData_bcRight :
    kppVariousData.bcRight = fun t ↦ 1 + Real.sin t := rfl
@[simp, grind =] theorem kppVariousData_forcing :
    kppVariousData.forcing = fun x t ↦ Real.sin (2 * t) * Real.cos (3 * x) := rfl

/-- Perturbation parameter bounds `0 < ε < 1` for `kppFirstExampleData`. -/
theorem kppFirstExampleData_eps_mem_Ioo :
    0 < kppFirstExampleData.eps ∧ kppFirstExampleData.eps < 1 := by
  rw [kppFirstExampleData_eps]
  norm_num

/-- Smoothness (`ContDiff ℝ ⊤`) of `ic`, `bcLeft`, `bcRight`, and `Function.uncurry forcing`
for `kppFirstExampleData`. -/
theorem kppFirstExampleData_smooth :
    ContDiff ℝ ⊤ kppFirstExampleData.ic ∧
      ContDiff ℝ ⊤ kppFirstExampleData.bcLeft ∧
      ContDiff ℝ ⊤ kppFirstExampleData.bcRight ∧
      ContDiff ℝ ⊤ (Function.uncurry kppFirstExampleData.forcing) :=
  ⟨contDiff_kppInitialProfile20 ⊤, contDiff_const, contDiff_const, contDiff_const⟩

/-- Perturbation parameter bounds `0 < ε < 1` for `kppBigN1Data`. -/
theorem kppBigN1Data_eps_mem_Ioo :
    0 < kppBigN1Data.eps ∧ kppBigN1Data.eps < 1 := by
  rw [kppBigN1Data_eps]
  norm_num

/-- Smoothness (`ContDiff ℝ ⊤`) of `ic`, `bcLeft`, `bcRight`, and `Function.uncurry forcing`
for `kppBigN1Data`. -/
theorem kppBigN1Data_smooth :
    ContDiff ℝ ⊤ kppBigN1Data.ic ∧
      ContDiff ℝ ⊤ kppBigN1Data.bcLeft ∧
      ContDiff ℝ ⊤ kppBigN1Data.bcRight ∧
      ContDiff ℝ ⊤ (Function.uncurry kppBigN1Data.forcing) :=
  ⟨contDiff_kppInitialProfile20 ⊤, contDiff_const, contDiff_const, contDiff_const⟩

/-- Perturbation parameter bounds `0 < ε < 1` for `kppBigN2Data`. -/
theorem kppBigN2Data_eps_mem_Ioo :
    0 < kppBigN2Data.eps ∧ kppBigN2Data.eps < 1 := by
  rw [kppBigN2Data_eps]
  norm_num

/-- Smoothness (`ContDiff ℝ ⊤`) of `ic`, `bcLeft`, `bcRight`, and `Function.uncurry forcing`
for `kppBigN2Data`. -/
theorem kppBigN2Data_smooth :
    ContDiff ℝ ⊤ kppBigN2Data.ic ∧
      ContDiff ℝ ⊤ kppBigN2Data.bcLeft ∧
      ContDiff ℝ ⊤ kppBigN2Data.bcRight ∧
      ContDiff ℝ ⊤ (Function.uncurry kppBigN2Data.forcing) :=
  ⟨contDiff_kppInitialProfile20 ⊤, contDiff_const, contDiff_const, contDiff_const⟩

/-- Perturbation parameter bounds `0 < ε < 1` for `kppVariousData`. -/
theorem kppVariousData_eps_mem_Ioo :
    0 < kppVariousData.eps ∧ kppVariousData.eps < 1 := by
  rw [kppVariousData_eps]
  norm_num

/-- Smoothness (`ContDiff ℝ ⊤`) of the oscillatory initial profile of `kppVariousData`. -/
theorem contDiff_kppVariousData_ic : ContDiff ℝ ⊤ kppVariousData.ic := by
  rw [kppVariousData_ic]
  exact contDiff_const.add
    ((contDiff_const.mul contDiff_id).mul ((contDiff_const.mul contDiff_id).sin))

/-- Smoothness (`ContDiff ℝ ⊤`) of the left boundary profile of `kppVariousData`. -/
theorem contDiff_kppVariousData_bcLeft : ContDiff ℝ ⊤ kppVariousData.bcLeft := by
  rw [kppVariousData_bcLeft]
  exact contDiff_id.neg.exp

/-- Smoothness (`ContDiff ℝ ⊤`) of the right boundary profile of `kppVariousData`. -/
theorem contDiff_kppVariousData_bcRight : ContDiff ℝ ⊤ kppVariousData.bcRight := by
  rw [kppVariousData_bcRight]
  exact contDiff_const.add contDiff_id.sin

/-- Smoothness (`ContDiff ℝ ⊤`) of the uncurried forcing term of `kppVariousData`. -/
theorem contDiff_kppVariousData_forcing :
    ContDiff ℝ ⊤ (Function.uncurry kppVariousData.forcing) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2) * Real.cos (3 * p.1))
  exact ((contDiff_const.mul contDiff_snd).sin).mul ((contDiff_const.mul contDiff_fst).cos)

/-- Smoothness (`ContDiff ℝ ⊤`) of `ic`, `bcLeft`, `bcRight`, and `Function.uncurry forcing`
for `kppVariousData`. -/
theorem kppVariousData_smooth :
    ContDiff ℝ ⊤ kppVariousData.ic ∧
      ContDiff ℝ ⊤ kppVariousData.bcLeft ∧
      ContDiff ℝ ⊤ kppVariousData.bcRight ∧
      ContDiff ℝ ⊤ (Function.uncurry kppVariousData.forcing) :=
  ⟨contDiff_kppVariousData_ic, contDiff_kppVariousData_bcLeft,
    contDiff_kppVariousData_bcRight, contDiff_kppVariousData_forcing⟩

/-- Continuous corner compatibility of `kppVariousData` at `(x, t) = (0, 0)` and `(2, 0)`. -/
theorem kppVariousData_corner_compatibility :
    kppVariousData.ic 0 = kppVariousData.bcLeft 0 ∧
      kppVariousData.ic 2 = kppVariousData.bcRight 0 := by
  rw [kppVariousData_ic, kppVariousData_bcLeft, kppVariousData_bcRight]
  dsimp only
  refine ⟨by simp, ?_⟩
  have h4pi : 2 * Real.pi * (2 : ℝ) = (4 : ℕ) * Real.pi := by push_cast; ring
  rw [h4pi, Real.sin_nat_mul_pi, Real.sin_zero]
  norm_num

end Papers.arxiv_2511_11137
