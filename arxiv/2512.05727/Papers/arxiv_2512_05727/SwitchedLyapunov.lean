module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.UniformStability
public import Papers.arxiv_2512_05727.UnperturbedEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Switched Homogeneous Lyapunov Functions and Dissipation Estimates

Shared analytical engine for the Lyapunov functions `V_{old}` (`\label{eq:V_old}`) and `V`
(`\label{eq:V_new}`) in Ruderman and Efimov (`arXiv:2512.05727v1`, Section 4):

1. **Unified switched homogeneous quadratic form** `switchedLyapunovV a η ε x`:
   captures both `lyapunovVOld γ ε` (on `quadrantC ∪ {0}`, where `a = γ`) and `lyapunovVNew γ D η ε`
   (on `ℝ × ℝ`, where `a = γ - D - η`).
2. **Continuity, positive definiteness, and radial `\mathcal{K}_\infty` sandwich bounds**:
   for `0 < a` and `0 ≤ ε < Real.sqrt (2 * a)`, `switchedLyapunovV a η ε` is continuous on `ℝ × ℝ`
   (vanishing of the cross-term across `switchingAxes`) and sandwiched between explicit
   `ODE.IsClassKInf` radial comparison functions.
3. **Dissipation along Filippov solutions and monotonicity across `switchingAxes`**:
   - On `quadrantC`, `deriv (switchedLyapunovV a η ε ∘ x)` satisfies the `3/2`-Young dissipation
     inequality (`\label{sec:4}`, lines 416–426) and square-root decay bound.
   - On `interior quadrantU`, `deriv (switchedLyapunovV (γ - D - η) η ε ∘ x) ≤ -η |x₂|`
     (`\label{sec:4}`, lines 444–447).
   - Because `switchingAxes \ {0}` is visited only at isolated instants when `0 ≤ D < γ`,
     `switchedLyapunovV` is antitone on `[0, ∞)` across switching boundaries.

## Main declarations

- `Papers.«arxiv-2512.05727».xiVec`, `Papers.«arxiv-2512.05727».switchedLyapunovV`,
  `Papers.«arxiv-2512.05727».switchedLyapunovV_eq_quadForm`,
  `Papers.«arxiv-2512.05727».continuous_switchedLyapunovV`,
  `Papers.«arxiv-2512.05727».switchedLyapunovV_sandwich_bounds`.
- `Papers.«arxiv-2512.05727».hasDerivAt_switchedLyapunovV_le_on_C`,
  `Papers.«arxiv-2512.05727».hasDerivAt_switchedLyapunovV_le_on_interior_U`,
  `Papers.«arxiv-2512.05727».antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos`,
  `Papers.«arxiv-2512.05727».sqrt_abs_fst_add_cube_div_ge`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{eq:V_old}` (lines 296–307) and `\label{eq:V_new}` (lines 391–408): `xiVec`,
    `switchedLyapunovV`, `switchedLyapunovV_eq_quadForm`, `continuous_switchedLyapunovV`,
    `switchedLyapunovV_sandwich_bounds`.
  - `\label{sec:4}` (lines 409–454): `hasDerivAt_switchedLyapunovV_le_on_C`,
    `hasDerivAt_switchedLyapunovV_le_on_interior_U`,
    `antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

/-! ## 1. Unified Switched Homogeneous Lyapunov Function and Radial Bounds -/

section SwitchedLyapunovDefs

/-- Homogeneous state vector `\xi(x) = (\sqrt{|x_1|} \mathrm{sign}(x_1), x_2)`
(`\label{eq:V_old}`, `\label{eq:V_new}`). -/
noncomputable def xiVec (x : ℝ × ℝ) : ℝ × ℝ := (Real.sqrt |x.1| * ODE.scalarSgn x.1, x.2)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».xiVec`. -/
theorem xiVec_def (x : ℝ × ℝ) : xiVec x = (Real.sqrt |x.1| * ODE.scalarSgn x.1, x.2) := rfl

/-- Unified switched homogeneous Lyapunov function
`a |x_1| + \epsilon(x) \sqrt{|x_1|} \mathrm{sign}(x_1) x_2 + \frac{1}{2} x_2^2`,
where `\epsilon(x) = \varepsilon` if `x_1 x_2 < 0` and `0` otherwise. -/
noncomputable def switchedLyapunovV (a η ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  let _ := η
  a * |x.1| + (if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 +
    x.2 ^ 2 / 2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».switchedLyapunovV`. -/
theorem switchedLyapunovV_def (a η ε : ℝ) (x : ℝ × ℝ) :
    switchedLyapunovV a η ε x =
      a * |x.1| +
        (if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 +
        x.2 ^ 2 / 2 := rfl

/-- `switchedLyapunovV a η ε` vanishes at the origin. -/
@[simp]
theorem switchedLyapunovV_zero (a η ε : ℝ) : switchedLyapunovV a η ε 0 = 0 := by
  simp [switchedLyapunovV_def]

/-- Even symmetry of `switchedLyapunovV a η ε`. -/
@[simp, grind =]
theorem switchedLyapunovV_neg (a η ε : ℝ) (x : ℝ × ℝ) :
    switchedLyapunovV a η ε (-x) = switchedLyapunovV a η ε x := by
  rw [switchedLyapunovV_def, switchedLyapunovV_def]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_mul_neg, abs_neg, ODE.scalarSgn_neg, neg_sq]
  ring

/-- Evaluation of `switchedLyapunovV a η ε` in `quadrantC` (`x.1 * x.2 < 0`). -/
theorem switchedLyapunovV_eq_of_mem_quadrantC (a η ε : ℝ) {x : ℝ × ℝ} (hx : x ∈ quadrantC) :
    switchedLyapunovV a η ε x =
      a * |x.1| + ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2 := by
  rw [switchedLyapunovV_def, ite_eq_left (mem_quadrantC_iff.mp hx)]

/-- Evaluation of `switchedLyapunovV a η ε` in `quadrantU` (`0 ≤ x.1 * x.2`). -/
theorem switchedLyapunovV_eq_of_mem_quadrantU (a η ε : ℝ) {x : ℝ × ℝ} (hx : x ∈ quadrantU) :
    switchedLyapunovV a η ε x = a * |x.1| + x.2 ^ 2 / 2 := by
  rw [switchedLyapunovV_def, ite_eq_right (not_lt.mpr (mem_quadrantU_iff.mp hx))]; ring

/-- Matrix quadratic-form identity `\frac{1}{2} \xi(x)^\top \begin{bmatrix} 2a & \epsilon(x) \\
\epsilon(x) & 1 \end{bmatrix} \xi(x)` for `switchedLyapunovV a η ε`. -/
theorem switchedLyapunovV_eq_quadForm (a η ε : ℝ) (x : ℝ × ℝ) :
    let epsX := if x.1 * x.2 < 0 then ε else 0
    switchedLyapunovV a η ε x =
      (1 / 2 : ℝ) * (xiVec x).1 * (2 * a * (xiVec x).1 + epsX * (xiVec x).2) +
        (1 / 2 : ℝ) * (xiVec x).2 * (epsX * (xiVec x).1 + 1 * (xiVec x).2) := by
  intro epsX
  have hsq : (xiVec x).1 ^ 2 = |x.1| := by
    rw [xiVec_def, mul_pow, Real.sq_sqrt (abs_nonneg x.1)]
    rcases lt_trichotomy x.1 0 with hn | h0 | hp
    · rw [ODE.scalarSgn_of_neg hn]; ring
    · simp [h0]
    · rw [ODE.scalarSgn_of_pos hp]; ring
  rw [switchedLyapunovV_def, xiVec_def]
  rw [xiVec_def] at hsq
  dsimp only [epsX]
  calc a * |x.1| + (if x.1 * x.2 < 0 then ε else 0) *
          (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2
      = a * (Real.sqrt |x.1| * ODE.scalarSgn x.1) ^ 2 +
          (if x.1 * x.2 < 0 then ε else 0) *
            (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2 := by rw [hsq]
    _ = (1 / 2 : ℝ) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) *
          (2 * a * (Real.sqrt |x.1| * ODE.scalarSgn x.1) +
            (if x.1 * x.2 < 0 then ε else 0) * x.2) +
          (1 / 2 : ℝ) * x.2 *
            ((if x.1 * x.2 < 0 then ε else 0) *
              (Real.sqrt |x.1| * ODE.scalarSgn x.1) + 1 * x.2) := by ring

/-- Continuity of the coupling factor `(Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2` on `ℝ × ℝ`. -/
private lemma continuous_xiCoupling :
    Continuous (fun x : ℝ × ℝ ↦ (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2) := by
  have h1 : Continuous (fun t : ℝ ↦ Real.sqrt |t| * ODE.scalarSgn t) := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with hn | rfl | hp
    · have hev : (fun s : ℝ ↦ Real.sqrt |s| * ODE.scalarSgn s) =ᶠ[𝓝 t]
          fun s : ℝ ↦ -Real.sqrt (-s) := by
        filter_upwards [Iio_mem_nhds hn] with s hs
        rw [abs_of_neg hs, ODE.scalarSgn_of_neg hs]; ring
      exact ((Real.continuous_sqrt.comp continuous_neg).neg.continuousAt).congr hev.symm
    · simp only [ContinuousAt, ODE.scalarSgn_zero, mul_zero]
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (pow_pos hδ 2)] with s hs
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      calc Real.sqrt |s| * |ODE.scalarSgn s|
          ≤ Real.sqrt |s| * 1 := mul_le_mul_of_nonneg_left (ODE.abs_scalarSgn_le_one s)
            (Real.sqrt_nonneg _)
        _ = Real.sqrt |s| := mul_one _
        _ < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg s) hs
        _ = δ := Real.sqrt_sq hδ.le
    · have hev : (fun s : ℝ ↦ Real.sqrt |s| * ODE.scalarSgn s) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.sqrt s := by
        filter_upwards [Ioi_mem_nhds hp] with s hs
        rw [abs_of_pos hs, ODE.scalarSgn_of_pos hs, mul_one]
      exact (Real.continuous_sqrt.continuousAt).congr hev.symm
  exact (h1.comp continuous_fst).mul continuous_snd

/-- Continuity of `switchedLyapunovV a η ε` on `ℝ × ℝ` (`\label{sec:4}`, lines 405–408). -/
theorem continuous_switchedLyapunovV (a η ε : ℝ) : Continuous (switchedLyapunovV a η ε) := by
  let g : ℝ × ℝ → ℝ := fun x ↦ (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2
  have hg_cont : Continuous g := continuous_xiCoupling
  have hg_zero : ∀ x : ℝ × ℝ, x.1 * x.2 = 0 → g x = 0 := by
    intro x hx
    dsimp only [g]
    rcases mul_eq_zero.mp hx with h1 | h2
    · simp [h1]
    · simp [h2]
  have hpiece : Continuous (fun x : ℝ × ℝ ↦ (if x.1 * x.2 < 0 then ε else 0) * g x) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy (x.1 * x.2) 0 with hn | hz | hp
    · have hev : (fun y : ℝ × ℝ ↦ (if y.1 * y.2 < 0 then ε else 0) * g y) =ᶠ[𝓝 x]
          fun y : ℝ × ℝ ↦ ε * g y := by
        have hopen : IsOpen {y : ℝ × ℝ | y.1 * y.2 < 0} :=
          isOpen_lt (continuous_fst.mul continuous_snd) continuous_const
        filter_upwards [hopen.mem_nhds hn] with y hy
        rw [ite_eq_left hy]
      exact ((continuous_const.mul hg_cont).continuousAt).congr hev.symm
    · rw [ContinuousAt, hg_zero x hz, mul_zero]
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hε : 0 < |ε| + 1 := by positivity
      have hgt0 : Tendsto g (𝓝 x) (𝓝 0) := hg_zero x hz ▸ hg_cont.continuousAt
      filter_upwards [Metric.tendsto_nhds.mp hgt0 (δ / (|ε| + 1)) (div_pos hδ hε)] with y hy
      rw [Real.dist_eq, sub_zero] at hy ⊢
      by_cases hy_neg : y.1 * y.2 < 0
      · rw [ite_eq_left hy_neg, abs_mul]
        calc |ε| * |g y| ≤ (|ε| + 1) * |g y| := by nlinarith [abs_nonneg (g y)]
          _ < (|ε| + 1) * (δ / (|ε| + 1)) := mul_lt_mul_of_pos_left hy hε
          _ = δ := mul_div_cancel₀ δ hε.ne'
      · rw [ite_eq_right hy_neg, zero_mul, abs_zero]; exact hδ
    · have hev : (fun y : ℝ × ℝ ↦ (if y.1 * y.2 < 0 then ε else 0) * g y) =ᶠ[𝓝 x]
          fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ × ℝ | 0 < y.1 * y.2} :=
          isOpen_lt continuous_const (continuous_fst.mul continuous_snd)
        filter_upwards [hopen.mem_nhds hp] with y hy
        rw [ite_eq_right (not_lt.mpr hy.le), zero_mul]
      exact continuousAt_const.congr hev.symm
  have h1 : Continuous (fun x : ℝ × ℝ ↦ a * |x.1|) :=
    continuous_const.mul (continuous_abs.comp continuous_fst)
  have h2 : Continuous (fun x : ℝ × ℝ ↦ x.2 ^ 2 / 2) :=
    ((continuous_snd.pow 2).div_const 2)
  exact ((h1.add hpiece).add h2).congr fun x ↦ by
    rw [switchedLyapunovV_def]; dsimp only [g, Pi.add_apply]; ring

/-- Lower comparison radial function `r ↦ c * r ^ 2 / (1 + r)` is of class `\mathcal{K}_\infty`
whenever `0 < c`. -/
theorem isClassKInf_quad_div_one_add {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKInf (fun r : ℝ ↦ c * r ^ 2 / (1 + r)) := by
  rw [ODE.isClassKInf_iff]
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · refine ContinuousOn.div (continuous_const.mul (continuous_pow 2)).continuousOn
      (continuous_const.add continuous_id).continuousOn fun r hr ↦ ?_
    linarith [mem_Ici.mp hr]
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hd1 : 0 < 1 + r₁ := by linarith [mem_Ici.mp hr₁]
    have hd2 : 0 < 1 + r₂ := by linarith [mem_Ici.mp hr₂]
    rw [div_lt_div_iff₀ hd1 hd2]
    have h1 : 0 ≤ r₁ := mem_Ici.mp hr₁
    have hdiff : 0 < (r₂ - r₁) * (r₂ + r₁ + r₁ * r₂) :=
      mul_pos (sub_pos.mpr hlt) (by nlinarith)
    nlinarith
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * b / c))] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hrb : 2 * b / c ≤ r := (le_max_right _ _).trans hr
    have h1r : 1 + r ≤ 2 * r := by linarith
    have hdiv : c * r / 2 ≤ c * r ^ 2 / (1 + r) := by
      rw [div_le_div_iff₀ zero_lt_two (by linarith)]
      calc c * r * (1 + r) ≤ c * r * (2 * r) := mul_le_mul_of_nonneg_left h1r (by positivity)
        _ = c * r ^ 2 * 2 := by ring
    have hcb : b ≤ c * r / 2 := by
      have := mul_le_mul_of_nonneg_left hrb hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    linarith

/-- Upper comparison radial function `r ↦ c * (r + r ^ 2)` is of class `\mathcal{K}_\infty`
whenever `0 < c`. -/
theorem isClassKInf_linear_add_sq {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKInf (fun r : ℝ ↦ c * (r + r ^ 2)) :=
  (ODE.isClassKInf_id.add (ODE.isClassKInf_pow (by norm_num))).const_mul hc

/-- Coercivity and radial `\mathcal{K}_\infty` sandwich bounds for `switchedLyapunovV a η ε`:
for `0 < a`, `0 ≤ ε`, and `ε < Real.sqrt (2 * a)`, there exist `α₁, α₂ : ℝ → ℝ` of class
`\mathcal{K}_\infty` such that `α₁ ‖x‖ ≤ switchedLyapunovV a η ε x ≤ α₂ ‖x‖` for all
`x : ℝ × ℝ`, and `0 < switchedLyapunovV a η ε x` whenever `x ≠ 0`. -/
theorem switchedLyapunovV_sandwich_bounds {a η ε : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * a)) :
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      (∀ x : ℝ × ℝ, α₁ ‖x‖ ≤ switchedLyapunovV a η ε x ∧
        switchedLyapunovV a η ε x ≤ α₂ ‖x‖) ∧
      (∀ x : ℝ × ℝ, x ≠ 0 → 0 < switchedLyapunovV a η ε x) := by
  have hsq2a : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
  let θ : ℝ := ε / Real.sqrt (2 * a)
  have hθ0 : 0 ≤ θ := div_nonneg hε0 hsq2a.le
  have hθ1 : θ < 1 := (div_lt_one hsq2a).mpr hε
  have hε_eq : ε = θ * Real.sqrt (2 * a) := (div_mul_cancel₀ ε hsq2a.ne').symm
  have hcross_bound : ∀ x : ℝ × ℝ,
      |(if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2| ≤
        θ * (a * |x.1| + x.2 ^ 2 / 2) := by
    intro x
    have hcoeff : |(if x.1 * x.2 < 0 then ε else 0)| ≤ ε := by
      split_ifs <;> simp [abs_of_nonneg hε0, hε0]
    have habs_s : |ODE.scalarSgn x.1| ≤ 1 := ODE.abs_scalarSgn_le_one x.1
    have h1 : |(if x.1 * x.2 < 0 then ε else 0) *
        (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2| ≤ ε * (Real.sqrt |x.1| * |x.2|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg |x.1|)]
      have hmul : |(if x.1 * x.2 < 0 then ε else 0)| *
          (Real.sqrt |x.1| * |ODE.scalarSgn x.1|) * |x.2| =
          (|(if x.1 * x.2 < 0 then ε else 0)| * |ODE.scalarSgn x.1|) *
            (Real.sqrt |x.1| * |x.2|) := by ring
      rw [hmul]
      calc (|(if x.1 * x.2 < 0 then ε else 0)| * |ODE.scalarSgn x.1|) *
              (Real.sqrt |x.1| * |x.2|)
          ≤ (ε * 1) * (Real.sqrt |x.1| * |x.2|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcoeff habs_s (abs_nonneg _) hε0)
              (by positivity)
        _ = ε * (Real.sqrt |x.1| * |x.2|) := by ring
    have hamgm : Real.sqrt (2 * a) * Real.sqrt |x.1| * |x.2| ≤ a * |x.1| + x.2 ^ 2 / 2 := by
      have hsq : 0 ≤ (Real.sqrt (2 * a) * Real.sqrt |x.1| - |x.2|) ^ 2 := sq_nonneg _
      have hs1 : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      have hs2 : Real.sqrt |x.1| ^ 2 = |x.1| := Real.sq_sqrt (abs_nonneg x.1)
      nlinarith [sq_abs x.2]
    calc |(if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2|
        ≤ ε * (Real.sqrt |x.1| * |x.2|) := h1
      _ = θ * (Real.sqrt (2 * a) * Real.sqrt |x.1| * |x.2|) := by rw [hε_eq]; ring
      _ ≤ θ * (a * |x.1| + x.2 ^ 2 / 2) := mul_le_mul_of_nonneg_left hamgm hθ0
  let m : ℝ := min a (1 / 2)
  have hm : 0 < m := lt_min ha (by norm_num)
  let c₁ : ℝ := (1 - θ) * (m / 2)
  let c₂ : ℝ := (1 + θ) * max a (1 / 2)
  have hc₁ : 0 < c₁ := mul_pos (sub_pos.mpr hθ1) (half_pos hm)
  have hc₂ : 0 < c₂ := mul_pos (by linarith) (lt_max_of_lt_left ha)
  have hE_low_fn : ∀ x : ℝ × ℝ, (m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖) ≤ a * |x.1| + x.2 ^ 2 / 2 := by
    intro x
    have hn1 : |x.1| ≤ ‖x‖ := norm_fst_le x
    have hn2 : |x.2| ≤ ‖x‖ := norm_snd_le x
    have hmax : ‖x‖ = max |x.1| |x.2| := Prod.norm_def x
    have hma : m ≤ a := min_le_left _ _
    have hm2 : m ≤ 1 / 2 := min_le_right _ _
    have hbase : m * (|x.1| + x.2 ^ 2) ≤ a * |x.1| + x.2 ^ 2 / 2 := by
      nlinarith [abs_nonneg x.1, sq_nonneg x.2]
    have hdiv_le : ‖x‖ ^ 2 / (1 + ‖x‖) ≤ 2 * (|x.1| + x.2 ^ 2) := by
      rw [div_le_iff₀ (by linarith [norm_nonneg x])]
      rcases le_total |x.1| |x.2| with h12 | h21
      · have hn_eq : ‖x‖ = |x.2| := by rw [hmax, max_eq_right h12]
        rw [hn_eq]; nlinarith [abs_nonneg x.1, abs_nonneg x.2, sq_abs x.2]
      · have hn_eq : ‖x‖ = |x.1| := by rw [hmax, max_eq_left h21]
        rw [hn_eq]; nlinarith [abs_nonneg x.1, sq_nonneg x.2]
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (half_pos hm).le
    have h1 : (m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖) = (m / 2) * (‖x‖ ^ 2 / (1 + ‖x‖)) := by ring
    have h2 : (m / 2) * (2 * (|x.1| + x.2 ^ 2)) = m * (|x.1| + x.2 ^ 2) := by ring
    linarith
  refine ⟨fun r ↦ c₁ * r ^ 2 / (1 + r), fun r ↦ c₂ * (r + r ^ 2),
    isClassKInf_quad_div_one_add hc₁, isClassKInf_linear_add_sq hc₂, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hE_high : a * |x.1| + x.2 ^ 2 / 2 ≤ max a (1 / 2) * (‖x‖ + ‖x‖ ^ 2) := by
      have hn1 : |x.1| ≤ ‖x‖ := norm_fst_le x
      have hn2 : |x.2| ≤ ‖x‖ := norm_snd_le x
      have hsq2 : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg x.2, sq_abs x.2]
      have hma : a ≤ max a (1 / 2) := le_max_left _ _
      have hm2 : (1 / 2 : ℝ) ≤ max a (1 / 2) := le_max_right _ _
      nlinarith [abs_nonneg x.1, sq_nonneg x.2, norm_nonneg x]
    have hcb := hcross_bound x
    have hV_low : (1 - θ) * (a * |x.1| + x.2 ^ 2 / 2) ≤ switchedLyapunovV a η ε x := by
      rw [switchedLyapunovV_def]
      linarith [neg_abs_le
        ((if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2)]
    have hV_high : switchedLyapunovV a η ε x ≤ (1 + θ) * (a * |x.1| + x.2 ^ 2 / 2) := by
      rw [switchedLyapunovV_def]
      linarith [le_abs_self
        ((if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2)]
    refine ⟨?_, ?_⟩
    · dsimp only [c₁]
      calc (1 - θ) * (m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖)
          = (1 - θ) * ((m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖)) := by ring
        _ ≤ (1 - θ) * (a * |x.1| + x.2 ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hE_low_fn x) (sub_pos.mpr hθ1).le
        _ ≤ switchedLyapunovV a η ε x := hV_low
    · dsimp only [c₂]
      calc switchedLyapunovV a η ε x
          ≤ (1 + θ) * (a * |x.1| + x.2 ^ 2 / 2) := hV_high
        _ ≤ (1 + θ) * (max a (1 / 2) * (‖x‖ + ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hE_high (by linarith)
        _ = (1 + θ) * max a (1 / 2) * (‖x‖ + ‖x‖ ^ 2) := by ring
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hα₁ : 0 < c₁ * ‖x‖ ^ 2 / (1 + ‖x‖) := by positivity
    have hcb := hcross_bound x
    have hV_low : (1 - θ) * (a * |x.1| + x.2 ^ 2 / 2) ≤ switchedLyapunovV a η ε x := by
      rw [switchedLyapunovV_def]
      linarith [neg_abs_le
        ((if x.1 * x.2 < 0 then ε else 0) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2)]
    have hlow : c₁ * ‖x‖ ^ 2 / (1 + ‖x‖) ≤ switchedLyapunovV a η ε x := by
      dsimp only [c₁]
      calc (1 - θ) * (m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖)
          = (1 - θ) * ((m / 2) * ‖x‖ ^ 2 / (1 + ‖x‖)) := by ring
        _ ≤ (1 - θ) * (a * |x.1| + x.2 ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hE_low_fn x) (sub_pos.mpr hθ1).le
        _ ≤ switchedLyapunovV a η ε x := hV_low
    linarith

/-- Elementary comparison `Real.sqrt (|x.1| + x.2 ^ 2) ≤ Real.sqrt 2 * (Real.sqrt |x.1| +
|x.2| ^ 3 / |x.1|)` for `x.1 ≠ 0`, used to convert `3/2`-Young dissipation into square-root
decay. -/
theorem sqrt_abs_fst_add_cube_div_ge {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) :
    Real.sqrt (|x.1| + x.2 ^ 2) ≤
      Real.sqrt 2 * (Real.sqrt |x.1| + |x.2| ^ 3 / |x.1|) := by
  have ha : 0 < |x.1| := abs_pos.mpr hx1
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases le_total (x.2 ^ 2) |x.1| with hle | hgt
  · have h1 : Real.sqrt (|x.1| + x.2 ^ 2) ≤ Real.sqrt 2 * Real.sqrt |x.1| := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : 0 ≤ |x.2| ^ 3 / |x.1| := by positivity
    nlinarith
  · have hb_pos : 0 < |x.2| := by
      by_contra h0; push Not at h0
      have h0' : x.2 = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      rw [h0'] at hgt; norm_num at hgt; exact hx1 hgt
    have hb_le : |x.2| ≤ |x.2| ^ 3 / |x.1| := by
      rw [← sq_abs] at hgt
      rw [le_div_iff₀ ha]
      nlinarith [sq_abs x.2]
    have h1 : Real.sqrt (|x.1| + x.2 ^ 2) ≤ Real.sqrt 2 * |x.2| := by
      rw [← Real.sqrt_sq (abs_nonneg x.2), ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
    have h2 : 0 ≤ Real.sqrt |x.1| := Real.sqrt_nonneg _
    nlinarith

end SwitchedLyapunovDefs

/-! ## 2. Derivative Bounds on `C` and `interior U`, and Switching Monotonicity -/

section SwitchedLyapunovDissipation

private lemma isACOn_of_acInt_sl {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) : ODE.IsAbsolutelyContinuousOn f a b := by
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨deriv f, hf.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  linarith [(hf.mono hsub).integral_deriv_eq_sub]

private lemma acInt_clm_sl (L : ℝ × ℝ →L[ℝ] ℝ) {x : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ L (x t)) a b := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx
  have hvL : IntervalIntegrable (fun s ↦ L (v s)) volume a b :=
    ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩
  refine (((LipschitzWith.const (L (x a))).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hvL.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; have h0 := congrArg L (hrep t ht); rw [map_add] at h0
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  dsimp only [Pi.add_apply]; rw [L.intervalIntegral_comp_comm (hv.mono_set hsub), ← h0]

private lemma acInt_const_mul_sl (c : ℝ) {u : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ c * u t) a b :=
  ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).mul hu

/-- Pointwise derivative identity and `3/2`-Young dissipation estimate for
`switchedLyapunovV a η ε` along a Filippov solution in `quadrantC` (`\label{sec:4}`,
lines 415–426). -/
theorem hasDerivAt_switchedLyapunovV_le_on_C {γ D a η ε : ℝ} (hD : 0 ≤ D)
    (ha_le : a ≤ γ) (hε0 : 0 < ε) {x : ℝ → ℝ × ℝ} {d : ℝ → ℝ} {t : ℝ}
    (hxC : x t ∈ quadrantC) (hd_le : |d t| ≤ D)
    (hderiv : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t) :
    HasDerivAt (fun s ↦ switchedLyapunovV a η ε (x s))
        (deriv (fun s ↦ switchedLyapunovV a η ε (x s)) t) t ∧
      deriv (fun s ↦ switchedLyapunovV a η ε (x s)) t ≤
        -(γ - 1 / 2 - D - (2 / (3 * ε)) * ((γ - a + D) ^ (3 / 2 : ℝ))) * ε *
            Real.sqrt |(x t).1| -
          (2 / 3 - ε) * (|(x t).2| ^ 3 / |(x t).1|) := by
  have hx1_ne : (x t).1 ≠ 0 := fst_ne_zero_of_mem_quadrantC hxC
  have hx2_ne : (x t).2 ≠ 0 := snd_ne_zero_of_mem_quadrantC hxC
  have habs1_pos : 0 < |(x t).1| := abs_pos.mpr hx1_ne
  have hsq1_pos : 0 < Real.sqrt |(x t).1| := Real.sqrt_pos.mpr habs1_pos
  have hc0 : ContinuousAt x t := hderiv.continuousAt
  let sg : ℝ := ODE.scalarSgn (x t).1
  have hev_eq : (fun s ↦ switchedLyapunovV a η ε (x s)) =ᶠ[𝓝 t]
      fun s ↦ a * (sg * (x s).1) +
        ε * (Real.sqrt (sg * (x s).1) * sg) * (x s).2 + (x s).2 ^ 2 / 2 := by
    have hsign_ev : ∀ᶠ s in 𝓝 t, ODE.scalarSgn (x s).1 = sg := by
      rcases lt_or_gt_of_ne hx1_ne with hn | hp
      · filter_upwards [(continuous_fst.continuousAt.comp hc0).eventually (isOpen_Iio.mem_nhds hn)]
          with s hs
        dsimp only [Function.comp_apply] at hs
        dsimp only [sg]; rw [ODE.scalarSgn_of_neg hn, ODE.scalarSgn_of_neg hs]
      · filter_upwards [(continuous_fst.continuousAt.comp hc0).eventually (isOpen_Ioi.mem_nhds hp)]
          with s hs
        dsimp only [Function.comp_apply] at hs
        dsimp only [sg]; rw [ODE.scalarSgn_of_pos hp, ODE.scalarSgn_of_pos hs]
    filter_upwards [hc0.eventually (isOpen_quadrantC.mem_nhds hxC), hsign_ev] with s hsC hsg
    have habs_s : |(x s).1| = sg * (x s).1 := by
      rw [← hsg]
      rcases lt_trichotomy (x s).1 0 with hn | hz | hp
      · rw [abs_of_neg hn, ODE.scalarSgn_of_neg hn]; ring
      · simp [hz]
      · rw [abs_of_pos hp, ODE.scalarSgn_of_pos hp]; ring
    rw [switchedLyapunovV_eq_of_mem_quadrantC a η ε hsC, habs_s, hsg]
  have hf1 : HasDerivAt (fun s ↦ (x s).1) (x t).2 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv (by simp)
  have hf2 : HasDerivAt (fun s ↦ (x s).2) (controlLaw γ (x t) + d t) t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv (by simp)
  have hsg_abs : sg * (x t).1 = |(x t).1| := by
    dsimp only [sg]
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · rw [ODE.scalarSgn_of_neg hn, abs_of_neg hn]; ring
    · rw [ODE.scalarSgn_of_pos hp, abs_of_pos hp]; ring
  have hsg_sq : sg ^ 2 = 1 := by
    dsimp only [sg]
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · rw [ODE.scalarSgn_of_neg hn]; ring
    · rw [ODE.scalarSgn_of_pos hp]; ring
  have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (sg * (x s).1))
      (sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) t := by
    have hlin : HasDerivAt (fun s ↦ sg * (x s).1) (sg * (x t).2) t := hf1.const_mul sg
    have hs := (Real.hasDerivAt_sqrt (by rw [hsg_abs]; exact habs1_pos.ne')).comp t hlin
    rw [hsg_abs] at hs
    exact hs.congr_deriv (by ring)
  have hprod_d : HasDerivAt (fun s ↦ ε * (Real.sqrt (sg * (x s).1) * sg) * (x s).2)
      (ε * ((sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) * sg) * (x t).2 +
        ε * (Real.sqrt |(x t).1| * sg) * (controlLaw γ (x t) + d t)) t := by
    have hleft : HasDerivAt (fun s ↦ ε * (Real.sqrt (sg * (x s).1) * sg))
        (ε * ((sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) * sg)) t :=
      (hsqrt_d.mul_const sg).const_mul ε
    have hm := hleft.mul hf2
    rw [hsg_abs] at hm
    exact hm
  have hsq2_d : HasDerivAt (fun s ↦ (x s).2 ^ 2 / 2) ((x t).2 * (controlLaw γ (x t) + d t)) t :=
    ((hf2.pow 2).div_const 2).congr_deriv (by norm_num; ring)
  have htot : HasDerivAt (fun s ↦ switchedLyapunovV a η ε (x s))
      (a * (sg * (x t).2) +
        (ε * ((sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) * sg) * (x t).2 +
          ε * (Real.sqrt |(x t).1| * sg) * (controlLaw γ (x t) + d t)) +
        (x t).2 * (controlLaw γ (x t) + d t)) t :=
    (((hf1.const_mul sg).const_mul a).fun_add hprod_d |>.fun_add hsq2_d).congr_of_eventuallyEq
      hev_eq
  refine ⟨htot.deriv ▸ htot, ?_⟩
  rw [htot.deriv]
  have hctrl : controlLaw γ (x t) = -γ * sg - |(x t).2| * |(x t).1|⁻¹ * (x t).2 := by
    rw [controlLaw_def, dampingTerm_eq_of_mem_quadrantC hxC]
  have hsg_x2 : sg * (x t).2 = -|(x t).2| := by
    have hmul_neg : (x t).1 * (x t).2 < 0 := mem_quadrantC_iff.mp hxC
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · have hx2_pos : 0 < (x t).2 := pos_of_mul_neg_right hmul_neg hn.le
      dsimp only [sg]; rw [ODE.scalarSgn_of_neg hn, abs_of_pos hx2_pos]; ring
    · have hx2_neg : (x t).2 < 0 := neg_of_mul_neg_right hmul_neg hp.le
      dsimp only [sg]; rw [ODE.scalarSgn_of_pos hp, abs_of_neg hx2_neg]; ring
  have hquad_sqrt : |(x t).2| ^ 2 / Real.sqrt |(x t).1| = (x t).2 ^ 2 / Real.sqrt |(x t).1| := by
    rw [sq_abs]
  have halg : a * (sg * (x t).2) +
      (ε * ((sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) * sg) * (x t).2 +
        ε * (Real.sqrt |(x t).1| * sg) * (controlLaw γ (x t) + d t)) +
      (x t).2 * (controlLaw γ (x t) + d t) =
      -(γ - sg * d t) * ε * Real.sqrt |(x t).1| - |(x t).2| ^ 3 / |(x t).1| +
        ε * (3 / 2 : ℝ) * ((x t).2 ^ 2 / Real.sqrt |(x t).1|) +
        (γ - a) * |(x t).2| + (x t).2 * d t := by
    rw [hctrl]
    have h1 : sg ^ 2 * (x t).2 ^ 2 / (2 * Real.sqrt |(x t).1|) =
        (1 / 2 : ℝ) * ((x t).2 ^ 2 / Real.sqrt |(x t).1|) := by
      rw [hsg_sq]; ring
    have h2 : (Real.sqrt |(x t).1| * sg) * (-γ * sg - |(x t).2| * |(x t).1|⁻¹ * (x t).2 + d t) =
        -(γ - sg * d t) * Real.sqrt |(x t).1| + |(x t).2| ^ 2 / Real.sqrt |(x t).1| := by
      have hterm1 : (Real.sqrt |(x t).1| * sg) * (-γ * sg) = -γ * Real.sqrt |(x t).1| * sg ^ 2 := by
        ring
      have hterm2 : (Real.sqrt |(x t).1| * sg) * (|(x t).2| * |(x t).1|⁻¹ * (x t).2) =
          -|(x t).2| ^ 2 / Real.sqrt |(x t).1| := by
        have hsqrt_inv : Real.sqrt |(x t).1| * |(x t).1|⁻¹ = (Real.sqrt |(x t).1|)⁻¹ := by
          apply mul_left_cancel₀ hsq1_pos.ne'
          calc Real.sqrt |(x t).1| * (Real.sqrt |(x t).1| * |(x t).1|⁻¹)
              = (Real.sqrt |(x t).1| * Real.sqrt |(x t).1|) * |(x t).1|⁻¹ := by ring
            _ = |(x t).1| * |(x t).1|⁻¹ := by rw [Real.mul_self_sqrt habs1_pos.le]
            _ = 1 := mul_inv_cancel₀ habs1_pos.ne'
            _ = Real.sqrt |(x t).1| * (Real.sqrt |(x t).1|)⁻¹ :=
              (mul_inv_cancel₀ hsq1_pos.ne').symm
        calc (Real.sqrt |(x t).1| * sg) * (|(x t).2| * |(x t).1|⁻¹ * (x t).2)
            = (sg * (x t).2) * |(x t).2| * (Real.sqrt |(x t).1| * |(x t).1|⁻¹) := by ring
          _ = (-|(x t).2|) * |(x t).2| * (Real.sqrt |(x t).1|)⁻¹ := by rw [hsg_x2, hsqrt_inv]
          _ = -|(x t).2| ^ 2 / Real.sqrt |(x t).1| := by rw [div_eq_mul_inv]; ring
      calc (Real.sqrt |(x t).1| * sg) * (-γ * sg - |(x t).2| * |(x t).1|⁻¹ * (x t).2 + d t)
          = (Real.sqrt |(x t).1| * sg) * (-γ * sg) -
              (Real.sqrt |(x t).1| * sg) * (|(x t).2| * |(x t).1|⁻¹ * (x t).2) +
              Real.sqrt |(x t).1| * (sg * d t) := by ring
        _ = -γ * Real.sqrt |(x t).1| * 1 - (-|(x t).2| ^ 2 / Real.sqrt |(x t).1|) +
              Real.sqrt |(x t).1| * (sg * d t) := by rw [hterm1, hsg_sq, hterm2]
        _ = -(γ - sg * d t) * Real.sqrt |(x t).1| + |(x t).2| ^ 2 / Real.sqrt |(x t).1| := by ring
    have h3 : (x t).2 * (-γ * sg - |(x t).2| * |(x t).1|⁻¹ * (x t).2 + d t) =
        γ * |(x t).2| - |(x t).2| ^ 3 / |(x t).1| + (x t).2 * d t := by
      calc (x t).2 * (-γ * sg - |(x t).2| * |(x t).1|⁻¹ * (x t).2 + d t)
          = -γ * (sg * (x t).2) - |(x t).2| * (x t).2 ^ 2 * |(x t).1|⁻¹ + (x t).2 * d t := by ring
        _ = -γ * (-|(x t).2|) - |(x t).2| * |(x t).2| ^ 2 * |(x t).1|⁻¹ + (x t).2 * d t := by
              rw [hsg_x2, sq_abs]
        _ = γ * |(x t).2| - |(x t).2| ^ 3 / |(x t).1| + (x t).2 * d t := by
              rw [div_eq_mul_inv]; ring
    have h4 : a * (sg * (x t).2) = -a * |(x t).2| := by rw [hsg_x2]; ring
    have h5 : ε * ((sg * (x t).2 / (2 * Real.sqrt |(x t).1|)) * sg) * (x t).2 =
        ε * (sg ^ 2 * (x t).2 ^ 2 / (2 * Real.sqrt |(x t).1|)) := by ring
    rw [h4, h5, h1, mul_assoc ε, h2, h3, hquad_sqrt]
    ring
  rw [halg]
  have hsg_d_le : sg * d t ≤ D := by
    have habs_sg : |sg| ≤ 1 := ODE.abs_scalarSgn_le_one (x t).1
    calc sg * d t ≤ |sg * d t| := le_abs_self _
      _ = |sg| * |d t| := abs_mul _ _
      _ ≤ 1 * D := mul_le_mul habs_sg hd_le (abs_nonneg _) zero_le_one
      _ = D := one_mul D
  have hx2_d_le : (x t).2 * d t ≤ D * |(x t).2| := by
    calc (x t).2 * d t ≤ |(x t).2 * d t| := le_abs_self _
      _ = |(x t).2| * |d t| := abs_mul _ _
      _ ≤ |(x t).2| * D := mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
      _ = D * |(x t).2| := mul_comm _ _
  have hy1 := ODE.sq_div_sqrt_le_young (x t).2 habs1_pos
  have hc_nn : 0 ≤ γ - a + D := by linarith
  have hy2 := ODE.mul_abs_le_three_halves_young (x t).2 hc_nn habs1_pos
  rw [← ODE.rpow_three_halves_eq_mul_sqrt hc_nn] at hy2
  have hy1_scaled : ε * (3 / 2 : ℝ) * ((x t).2 ^ 2 / Real.sqrt |(x t).1|) ≤
      (1 / 2 : ℝ) * ε * Real.sqrt |(x t).1| + ε * (|(x t).2| ^ 3 / |(x t).1|) := by
    have := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ ε * (3 / 2 : ℝ))
    linarith
  have hterm_d : -(γ - sg * d t) * ε * Real.sqrt |(x t).1| ≤
      -(γ - D) * ε * Real.sqrt |(x t).1| := by
    have hnonpos : (sg * d t - D) * (ε * Real.sqrt |(x t).1|) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [show -(γ - sg * d t) * ε * Real.sqrt |(x t).1| =
      -(γ - D) * ε * Real.sqrt |(x t).1| + (sg * d t - D) * (ε * Real.sqrt |(x t).1|) by ring]
  have hcomb : (γ - a) * |(x t).2| + (x t).2 * d t ≤ (γ - a + D) * |(x t).2| := by linarith
  have hcancel : (2 / (3 * ε)) * ((γ - a + D) ^ (3 / 2 : ℝ)) * ε * Real.sqrt |(x t).1| =
      (2 / 3 : ℝ) * ((γ - a + D) ^ (3 / 2 : ℝ)) * Real.sqrt |(x t).1| := by
    have h1 : (2 / (3 * ε)) * ((γ - a + D) ^ (3 / 2 : ℝ)) * ε =
        (2 / 3 : ℝ) * ((γ - a + D) ^ (3 / 2 : ℝ)) := by field_simp [hε0.ne']
    rw [h1]
  linarith

/-- Pointwise derivative identity and velocity dissipation estimate
`deriv (switchedLyapunovV (γ - D - η) η ε ∘ x) t ≤ -η * |(x t).2|` on `interior quadrantU`
(`0 < (x t).1 * (x t).2`) (`\label{sec:4}`, lines 444–447). -/
theorem hasDerivAt_switchedLyapunovV_le_on_interior_U {γ D η ε : ℝ}
    {x : ℝ → ℝ × ℝ} {d : ℝ → ℝ} {t : ℝ}
    (hxU : 0 < (x t).1 * (x t).2) (hd_le : |d t| ≤ D)
    (hderiv : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t) :
    HasDerivAt (fun s ↦ switchedLyapunovV (γ - D - η) η ε (x s))
        (deriv (fun s ↦ switchedLyapunovV (γ - D - η) η ε (x s)) t) t ∧
      deriv (fun s ↦ switchedLyapunovV (γ - D - η) η ε (x s)) t ≤ -η * |(x t).2| := by
  have hx1_ne : (x t).1 ≠ 0 := left_ne_zero_of_mul hxU.ne'
  have hc0 : ContinuousAt x t := hderiv.continuousAt
  let sg : ℝ := ODE.scalarSgn (x t).1
  have hev_eq : (fun s ↦ switchedLyapunovV (γ - D - η) η ε (x s)) =ᶠ[𝓝 t]
      fun s ↦ (γ - D - η) * (sg * (x s).1) + (x s).2 ^ 2 / 2 := by
    have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1 * z.2} :=
      isOpen_lt continuous_const (continuous_fst.mul continuous_snd)
    have hsign_ev : ∀ᶠ s in 𝓝 t, ODE.scalarSgn (x s).1 = sg := by
      rcases lt_or_gt_of_ne hx1_ne with hn | hp
      · filter_upwards [(continuous_fst.continuousAt.comp hc0).eventually (isOpen_Iio.mem_nhds hn)]
          with s hs
        dsimp only [Function.comp_apply] at hs
        dsimp only [sg]; rw [ODE.scalarSgn_of_neg hn, ODE.scalarSgn_of_neg hs]
      · filter_upwards [(continuous_fst.continuousAt.comp hc0).eventually (isOpen_Ioi.mem_nhds hp)]
          with s hs
        dsimp only [Function.comp_apply] at hs
        dsimp only [sg]; rw [ODE.scalarSgn_of_pos hp, ODE.scalarSgn_of_pos hs]
    filter_upwards [hc0.eventually (hopen.mem_nhds hxU), hsign_ev] with s hsU hsg
    have habs_s : |(x s).1| = sg * (x s).1 := by
      rw [← hsg]
      rcases lt_trichotomy (x s).1 0 with hn | hz | hp
      · rw [abs_of_neg hn, ODE.scalarSgn_of_neg hn]; ring
      · simp [hz]
      · rw [abs_of_pos hp, ODE.scalarSgn_of_pos hp]; ring
    rw [switchedLyapunovV_eq_of_mem_quadrantU (γ - D - η) η ε (mem_quadrantU_iff.mpr hsU.le),
      habs_s]
  have hf1 : HasDerivAt (fun s ↦ (x s).1) (x t).2 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv (by simp)
  have hf2 : HasDerivAt (fun s ↦ (x s).2) (controlLaw γ (x t) + d t) t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv (by simp)
  have hsq2_d : HasDerivAt (fun s ↦ (x s).2 ^ 2 / 2) ((x t).2 * (controlLaw γ (x t) + d t)) t :=
    ((hf2.pow 2).div_const 2).congr_deriv (by norm_num; ring)
  have htot : HasDerivAt (fun s ↦ switchedLyapunovV (γ - D - η) η ε (x s))
      ((γ - D - η) * (sg * (x t).2) + (x t).2 * (controlLaw γ (x t) + d t)) t :=
    (((hf1.const_mul sg).const_mul (γ - D - η)).fun_add hsq2_d).congr_of_eventuallyEq hev_eq
  refine ⟨htot.deriv ▸ htot, ?_⟩
  rw [htot.deriv]
  have hctrl : controlLaw γ (x t) = -γ * sg :=
    controlLaw_eq_of_mem_quadrantU (mem_quadrantU_iff.mpr hxU.le)
  have hsg_x2 : sg * (x t).2 = |(x t).2| := by
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · have hx2_neg : (x t).2 < 0 := neg_of_mul_pos_right hxU hn.le
      dsimp only [sg]; rw [ODE.scalarSgn_of_neg hn, abs_of_neg hx2_neg]; ring
    · have hx2_pos : 0 < (x t).2 := pos_of_mul_pos_right hxU hp.le
      dsimp only [sg]; rw [ODE.scalarSgn_of_pos hp, abs_of_pos hx2_pos]; ring
  have hx2_d_le : (x t).2 * d t ≤ D * |(x t).2| := by
    calc (x t).2 * d t ≤ |(x t).2 * d t| := le_abs_self _
      _ = |(x t).2| * |d t| := abs_mul _ _
      _ ≤ |(x t).2| * D := mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
      _ = D * |(x t).2| := mul_comm _ _
  have halg : (γ - D - η) * (sg * (x t).2) + (x t).2 * (controlLaw γ (x t) + d t) =
      -(D + η) * |(x t).2| + (x t).2 * d t := by
    rw [hctrl]
    have h1 : (γ - D - η) * (sg * (x t).2) + (x t).2 * (-γ * sg + d t) =
        -(D + η) * (sg * (x t).2) + (x t).2 * d t := by ring
    rw [h1, hsg_x2]
  rw [halg]
  linarith

/-- Nonincrease of `switchedLyapunovV a η ε ∘ x` across `switchingAxes` on any open interval
`(u, w)` (`0 ≤ u < w`) disjoint from `{t | x t ∈ switchingAxes}`. -/
private lemma switchedLyapunovV_le_of_no_switching {γ a η ε u w : ℝ}
    (hu0 : 0 ≤ u) (huw : u < w) {x : ℝ → ℝ × ℝ} {d : ℝ → ℝ}
    (hx : IsModifiedQCSol γ d x)
    (hderiv : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (x t).1 * (x t).2 ≠ 0 → deriv (fun s ↦ switchedLyapunovV a η ε (x s)) t ≤ 0)
    (hno : ∀ t ∈ Set.Ioo u w, x t ∉ switchingAxes) :
    switchedLyapunovV a η ε (x w) ≤ switchedLyapunovV a η ε (x u) := by
  let V := switchedLyapunovV a η ε
  have hmid : u < (u + w) / 2 ∧ (u + w) / 2 < w := ⟨by linarith, by linarith⟩
  have hmid_ne := not_mem_switchingAxes_iff.mp (hno _ hmid)
  have hsign1 : ∀ t ∈ Set.Ioo u w, (x t).1 ≠ 0 :=
    fun t ht ↦ (not_mem_switchingAxes_iff.mp (hno t ht)).1
  have hsign2 : ∀ t ∈ Set.Ioo u w, (x t).2 ≠ 0 :=
    fun t ht ↦ (not_mem_switchingAxes_iff.mp (hno t ht)).2
  have hsame1 : ∀ t ∈ Set.Ioo u w, ODE.scalarSgn (x t).1 = ODE.scalarSgn (x ((u + w) / 2)).1 := by
    intro t ht
    have ht0 : 0 ≤ t := hu0.trans ht.1.le
    have hm0 : 0 ≤ (u + w) / 2 := hu0.trans hmid.1.le
    rcases lt_or_gt_of_ne hmid_ne.1 with hn | hp
    · have htn : (x t).1 < 0 := by
        by_contra hge; push Not at hge
        have hpos_t : 0 < (x t).1 := lt_of_le_of_ne hge (Ne.symm (hsign1 t ht))
        rcases le_total t ((u + w) / 2) with hle | hge'
        · have hcont : ContinuousOn (fun r ↦ -(x r).1) (Set.Icc t ((u + w) / 2)) :=
            ((continuous_fst.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht0))).fun_neg
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).1) hle hcont
            ⟨neg_nonpos.mpr hpos_t.le, neg_nonneg.mpr hn.le⟩
          exact hsign1 s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmid.2⟩ (neg_eq_zero.mp hs0)
        · have hcont : ContinuousOn (fun r ↦ (x r).1) (Set.Icc ((u + w) / 2) t) :=
            (continuous_fst.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hm0))
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).1) hge' hcont
            ⟨hn.le, hpos_t.le⟩
          exact hsign1 s ⟨hmid.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ hs0
      rw [ODE.scalarSgn_of_neg htn, ODE.scalarSgn_of_neg hn]
    · have htp : 0 < (x t).1 := by
        by_contra hle; push Not at hle
        have hneg_t : (x t).1 < 0 := lt_of_le_of_ne hle (hsign1 t ht)
        rcases le_total t ((u + w) / 2) with hle' | hge
        · have hcont : ContinuousOn (fun r ↦ (x r).1) (Set.Icc t ((u + w) / 2)) :=
            (continuous_fst.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht0))
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).1) hle' hcont
            ⟨hneg_t.le, hp.le⟩
          exact hsign1 s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmid.2⟩ hs0
        · have hcont : ContinuousOn (fun r ↦ -(x r).1) (Set.Icc ((u + w) / 2) t) :=
            ((continuous_fst.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hm0))).fun_neg
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).1) hge hcont
            ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hneg_t.le⟩
          exact hsign1 s ⟨hmid.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ (neg_eq_zero.mp hs0)
      rw [ODE.scalarSgn_of_pos htp, ODE.scalarSgn_of_pos hp]
  have hsame2 : ∀ t ∈ Set.Ioo u w, ODE.scalarSgn (x t).2 = ODE.scalarSgn (x ((u + w) / 2)).2 := by
    intro t ht
    have ht0 : 0 ≤ t := hu0.trans ht.1.le
    have hm0 : 0 ≤ (u + w) / 2 := hu0.trans hmid.1.le
    rcases lt_or_gt_of_ne hmid_ne.2 with hn | hp
    · have htn : (x t).2 < 0 := by
        by_contra hge; push Not at hge
        have hpos_t : 0 < (x t).2 := lt_of_le_of_ne hge (Ne.symm (hsign2 t ht))
        rcases le_total t ((u + w) / 2) with hle | hge'
        · have hcont : ContinuousOn (fun r ↦ -(x r).2) (Set.Icc t ((u + w) / 2)) :=
            ((continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht0))).fun_neg
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).2) hle hcont
            ⟨neg_nonpos.mpr hpos_t.le, neg_nonneg.mpr hn.le⟩
          exact hsign2 s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmid.2⟩ (neg_eq_zero.mp hs0)
        · have hcont : ContinuousOn (fun r ↦ (x r).2) (Set.Icc ((u + w) / 2) t) :=
            (continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hm0))
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).2) hge' hcont
            ⟨hn.le, hpos_t.le⟩
          exact hsign2 s ⟨hmid.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ hs0
      rw [ODE.scalarSgn_of_neg htn, ODE.scalarSgn_of_neg hn]
    · have htp : 0 < (x t).2 := by
        by_contra hle; push Not at hle
        have hneg_t : (x t).2 < 0 := lt_of_le_of_ne hle (hsign2 t ht)
        rcases le_total t ((u + w) / 2) with hle' | hge
        · have hcont : ContinuousOn (fun r ↦ (x r).2) (Set.Icc t ((u + w) / 2)) :=
            (continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht0))
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).2) hle' hcont
            ⟨hneg_t.le, hp.le⟩
          exact hsign2 s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmid.2⟩ hs0
        · have hcont : ContinuousOn (fun r ↦ -(x r).2) (Set.Icc ((u + w) / 2) t) :=
            ((continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hm0))).fun_neg
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).2) hge hcont
            ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hneg_t.le⟩
          exact hsign2 s ⟨hmid.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ (neg_eq_zero.mp hs0)
      rw [ODE.scalarSgn_of_pos htp, ODE.scalarSgn_of_pos hp]
  have hsub_le : ∀ {u' w' : ℝ}, u < u' → u' ≤ w' → w' < w → V (x w') ≤ V (x u') := by
    intro u' w' huu' hu'w' hw'w
    rcases eq_or_lt_of_le hu'w' with rfl | hlt'
    · exact le_rfl
    · have hw_pos : 0 < w := hu0.trans_lt huw
      have hx_ac := ((isModifiedQCSol_iff.mp hx).2 w hw_pos).mono
        (hu0.trans huu'.le) hu'w' hw'w.le |>.isAbsolutelyContinuousOn
      let sg : ℝ := ODE.scalarSgn (x ((u + w) / 2)).1
      have hpos_sg : ∀ t ∈ Set.Icc u' w', 0 < sg * (x t).1 := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo u w := ⟨huu'.trans_le ht.1, ht.2.trans_lt hw'w⟩
        have hst := hsame1 t ht_oo
        dsimp only [sg]; rw [← hst]
        rcases lt_or_gt_of_ne (hsign1 t ht_oo) with hn | hp
        · rw [ODE.scalarSgn_of_neg hn]; nlinarith
        · rw [ODE.scalarSgn_of_pos hp]; nlinarith
      have habs_sg : ∀ t ∈ Set.Icc u' w', |(x t).1| = sg * (x t).1 := fun t ht ↦ by
        have h1 : |(x t).1| = |sg * (x t).1| := by
          rw [abs_mul]
          rcases lt_or_gt_of_ne hmid_ne.1 with hn | hp
          · simp [sg, ODE.scalarSgn_of_neg hn]
          · simp [sg, ODE.scalarSgn_of_pos hp]
        rw [h1, abs_of_pos (hpos_sg t ht)]
      let c_ind : ℝ := if (x ((u + w) / 2)).1 * (x ((u + w) / 2)).2 < 0 then ε else 0
      have hV_eq : ∀ t ∈ Set.Icc u' w',
          V (x t) = a * (sg * (x t).1) +
            c_ind * (Real.sqrt (sg * (x t).1) * sg) * (x t).2 + (x t).2 ^ 2 / 2 := by
        intro t ht
        have ht_oo : t ∈ Set.Ioo u w := ⟨huu'.trans_le ht.1, ht.2.trans_lt hw'w⟩
        have hst1 := hsame1 t ht_oo
        have hst2 := hsame2 t ht_oo
        have hind_eq : (if (x t).1 * (x t).2 < 0 then ε else 0) = c_ind := by
          dsimp only [c_ind]
          have hsign_prod : (x t).1 * (x t).2 < 0 ↔
              (x ((u + w) / 2)).1 * (x ((u + w) / 2)).2 < 0 := by
            rcases lt_or_gt_of_ne (hsign1 t ht_oo) with hn1 | hp1 <;>
            rcases lt_or_gt_of_ne (hsign2 t ht_oo) with hn2 | hp2
            · have hm1 : (x ((u + w) / 2)).1 < 0 := by
                by_contra hge; push Not at hge
                rw [ODE.scalarSgn_of_neg hn1,
                  ODE.scalarSgn_of_pos (lt_of_le_of_ne hge (Ne.symm hmid_ne.1))] at hst1
                norm_num at hst1
              have hm2 : (x ((u + w) / 2)).2 < 0 := by
                by_contra hge; push Not at hge
                rw [ODE.scalarSgn_of_neg hn2,
                  ODE.scalarSgn_of_pos (lt_of_le_of_ne hge (Ne.symm hmid_ne.2))] at hst2
                norm_num at hst2
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
            · have hm1 : (x ((u + w) / 2)).1 < 0 := by
                by_contra hge; push Not at hge
                rw [ODE.scalarSgn_of_neg hn1,
                  ODE.scalarSgn_of_pos (lt_of_le_of_ne hge (Ne.symm hmid_ne.1))] at hst1
                norm_num at hst1
              have hm2 : 0 < (x ((u + w) / 2)).2 := by
                by_contra hle; push Not at hle
                rw [ODE.scalarSgn_of_pos hp2,
                  ODE.scalarSgn_of_neg (lt_of_le_of_ne hle hmid_ne.2)] at hst2
                norm_num at hst2
              exact ⟨fun _ ↦ mul_neg_of_neg_of_pos hm1 hm2, fun _ ↦ mul_neg_of_neg_of_pos hn1 hp2⟩
            · have hm1 : 0 < (x ((u + w) / 2)).1 := by
                by_contra hle; push Not at hle
                rw [ODE.scalarSgn_of_pos hp1,
                  ODE.scalarSgn_of_neg (lt_of_le_of_ne hle hmid_ne.1)] at hst1
                norm_num at hst1
              have hm2 : (x ((u + w) / 2)).2 < 0 := by
                by_contra hge; push Not at hge
                rw [ODE.scalarSgn_of_neg hn2,
                  ODE.scalarSgn_of_pos (lt_of_le_of_ne hge (Ne.symm hmid_ne.2))] at hst2
                norm_num at hst2
              exact ⟨fun _ ↦ mul_neg_of_pos_of_neg hm1 hm2, fun _ ↦ mul_neg_of_pos_of_neg hp1 hn2⟩
            · have hm1 : 0 < (x ((u + w) / 2)).1 := by
                by_contra hle; push Not at hle
                rw [ODE.scalarSgn_of_pos hp1,
                  ODE.scalarSgn_of_neg (lt_of_le_of_ne hle hmid_ne.1)] at hst1
                norm_num at hst1
              have hm2 : 0 < (x ((u + w) / 2)).2 := by
                by_contra hle; push Not at hle
                rw [ODE.scalarSgn_of_pos hp2,
                  ODE.scalarSgn_of_neg (lt_of_le_of_ne hle hmid_ne.2)] at hst2
                norm_num at hst2
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
          by_cases hcond : (x ((u + w) / 2)).1 * (x ((u + w) / 2)).2 < 0
          · rw [ite_eq_left (hsign_prod.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (mt hsign_prod.mp hcond), ite_eq_right hcond]
        change switchedLyapunovV a η ε (x t) =
          a * (sg * (x t).1) + c_ind * (Real.sqrt (sg * (x t).1) * sg) * (x t).2 + (x t).2 ^ 2 / 2
        rw [switchedLyapunovV_def, habs_sg t ht]
        rw [hind_eq]
        dsimp only [sg]; rw [← hst1]
      have h1_ac : AbsolutelyContinuousOnInterval (fun t ↦ a * (sg * (x t).1)) u' w' :=
        acInt_const_mul_sl a (acInt_const_mul_sl sg
          (acInt_clm_sl (ContinuousLinearMap.fst ℝ ℝ ℝ) hlt'.le hx_ac))
      have hsq_ac : AbsolutelyContinuousOnInterval
          (fun t ↦ Real.sqrt (sg * (x t).1)) u' w' := by
        have hlin_ac := acInt_const_mul_sl sg
          (acInt_clm_sl (ContinuousLinearMap.fst ℝ ℝ ℝ) hlt'.le hx_ac)
        obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt'.le)
          (hlin_ac.continuousOn'.mono (by rw [uIcc_of_le hlt'.le]))
        have hc_pos : 0 < sg * (x c).1 := hpos_sg c hc_mem
        have hsqc_pos : 0 < 2 * Real.sqrt (sg * (x c).1) := by positivity
        let K : NNReal := ⟨(2 * Real.sqrt (sg * (x c).1))⁻¹, by positivity⟩
        have hlip : LipschitzOnWith K Real.sqrt (Set.Ici (sg * (x c).1)) := by
          refine LipschitzOnWith.of_dist_le_mul fun a' ha' b' hb' ↦ ?_
          rw [Real.dist_eq, Real.dist_eq]
          have hsum_ge : 2 * Real.sqrt (sg * (x c).1) ≤ Real.sqrt a' + Real.sqrt b' := by
            have h1 := Real.sqrt_le_sqrt ha'
            have h2 := Real.sqrt_le_sqrt hb'
            linarith
          have hdiff_eq :
              (Real.sqrt a' - Real.sqrt b') * (Real.sqrt a' + Real.sqrt b') = a' - b' := by
            calc (Real.sqrt a' - Real.sqrt b') * (Real.sqrt a' + Real.sqrt b')
                = Real.sqrt a' ^ 2 - Real.sqrt b' ^ 2 := by ring
              _ = a' - b' := by
                    rw [Real.sq_sqrt (hc_pos.le.trans ha'), Real.sq_sqrt (hc_pos.le.trans hb')]
          have hsum_pos : 0 < Real.sqrt a' + Real.sqrt b' := by linarith
          have habs_eq :
              |Real.sqrt a' - Real.sqrt b'| = |a' - b'| / (Real.sqrt a' + Real.sqrt b') := by
            rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hdiff_eq]
          rw [habs_eq, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hsqc_pos hsum_ge) (abs_nonneg _)
        exact hlip.comp_absolutelyContinuousOnInterval
          (fun s hs ↦ by rw [uIcc_of_le hlt'.le] at hs; exact hc_min hs) hlin_ac
      have h2_ac : AbsolutelyContinuousOnInterval
          (fun t ↦ c_ind * (Real.sqrt (sg * (x t).1) * sg) * (x t).2) u' w' := by
        have hleft := acInt_const_mul_sl c_ind (acInt_const_mul_sl sg hsq_ac)
        have hright := acInt_clm_sl (ContinuousLinearMap.snd ℝ ℝ ℝ) hlt'.le hx_ac
        exact (hleft.mul hright).congr fun t _ ↦ by
          change c_ind * (sg * Real.sqrt (sg * (x t).1)) * (x t).2 = _; ring
      have h3_ac : AbsolutelyContinuousOnInterval (fun t ↦ (x t).2 ^ 2 / 2) u' w' := by
        have hf2_ac := acInt_clm_sl (ContinuousLinearMap.snd ℝ ℝ ℝ) hlt'.le hx_ac
        exact (acInt_const_mul_sl (1 / 2) (hf2_ac.mul hf2_ac)).congr fun t _ ↦ by
          change (1 / 2 : ℝ) * ((x t).2 * (x t).2) = _; ring
      have hV_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ V (x t)) u' w' :=
        isACOn_of_acInt_sl hlt'.le (((h1_ac.add h2_ac).add h3_ac).congr fun t ht ↦ by
          rw [uIcc_of_le hlt'.le] at ht; exact (hV_eq t ht).symm)
      have hae_np : ∀ᵐ t ∂(volume.restrict (Set.Icc u' w')), deriv (fun s ↦ V (x s)) t ≤ 0 := by
        have hsub : Set.Icc u' w' ⊆ Set.Icc 0 w :=
          Set.Icc_subset_Icc (hu0.trans huu'.le) hw'w.le
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hderiv w hw_pos),
          ae_restrict_mem measurableSet_Icc] with t hdt hm
        have ht_oo : t ∈ Set.Ioo u w := ⟨huu'.trans_le hm.1, hm.2.trans_lt hw'w⟩
        have hne := not_mem_switchingAxes_iff.mp (hno t ht_oo)
        exact hdt (mul_ne_zero hne.1 hne.2)
      exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hlt'.le hV_ac hae_np
  have hcont_V : ContinuousOn (fun t ↦ V (x t)) (Set.Ici 0) :=
    (continuous_switchedLyapunovV a η ε).continuousOn.comp hx.continuousOn
      (Set.mapsTo_univ x (Set.Ici 0))
  have htend_u : Tendsto (fun t ↦ V (x t)) (𝓝[>] u) (𝓝 (V (x u))) :=
    (hcont_V u (mem_Ici.mpr hu0)).tendsto.mono_left
      (nhdsWithin_mono u fun _ ht ↦ hu0.trans (le_of_lt ht))
  have htend_w : Tendsto (fun t ↦ V (x t)) (𝓝[<] w) (𝓝 (V (x w))) := by
    have hle_nhds : 𝓝[<] w ≤ 𝓝[Set.Ici 0] w :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT huw) fun s hs ↦ mem_Ici.mpr (hu0.trans hs.1.le))
    exact (hcont_V w (mem_Ici.mpr (hu0.trans huw.le))).tendsto.mono_left hle_nhds
  -- Fix `m = (u + w) / 2`; for `u' ∈ (u, m)`, `V (x m) ≤ V (x u')`, and for `w' ∈ (m, w)`,
  -- `V (x w') ≤ V (x m)`.
  have hleft_le : V (x ((u + w) / 2)) ≤ V (x u) := by
    have hev : ∀ᶠ u' in 𝓝[>] u, V (x ((u + w) / 2)) ≤ V (x u') := by
      have hm_mem : Set.Ioo u ((u + w) / 2) ∈ 𝓝[>] u :=
        Ioo_mem_nhdsGT hmid.1
      filter_upwards [hm_mem] with u' hu'
      exact hsub_le hu'.1 hu'.2.le hmid.2
    exact ge_of_tendsto htend_u hev
  have hright_le : V (x w) ≤ V (x ((u + w) / 2)) := by
    have hev : ∀ᶠ w' in 𝓝[<] w, V (x w') ≤ V (x ((u + w) / 2)) := by
      have hm_mem : Set.Ioo ((u + w) / 2) w ∈ 𝓝[<] w :=
        Ioo_mem_nhdsLT hmid.2
      filter_upwards [hm_mem] with w' hw'
      exact hsub_le hmid.1 hw'.1.le hw'.2
    exact le_of_tendsto htend_w hev
  exact hright_le.trans hleft_le

/-- Isolated-visit property on `switchingAxes \ {0}`: for `0 ≤ D < γ`,
`IsBoundedMeasurableDisturbance D d`, `IsModifiedQCSol γ d x`, and any `t₀ ≥ 0` with `x t₀ ≠ 0`,
there exists `δ > 0` such that `x t ∉ switchingAxes` for all `t ∈ Set.Ici 0` with
`0 < |t - t₀| < δ`. -/
private lemma isolated_switchingAxes_visit {γ D : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx0 : x t₀ ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ici 0, 0 < |t - t₀| → |t - t₀| < δ → x t ∉ switchingAxes := by
  have hD_nn : 0 ≤ D := hd.nonneg
  have hgap : 0 < γ - D := sub_pos.mpr hγ
  have hc0 : ContinuousWithinAt x (Set.Ici 0) t₀ := hx.continuousOn t₀ (mem_Ici.mpr ht₀)
  by_cases hsw : x t₀ ∈ switchingAxes
  · rcases mem_switchingAxes_iff.mp hsw with hx1_0 | hx2_0
    · have hx2_ne : (x t₀).2 ≠ 0 := fun h2 ↦ hx0 (Prod.ext hx1_0 h2)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((continuous_snd.continuousAt.comp_continuousWithinAt hc0).eventually
          (isOpen_ne.mem_nhds hx2_ne))
      refine ⟨δ / 2, half_pos hδ, fun t ht hne hlt ↦ ?_⟩
      have hseg : ∀ s ∈ Set.uIcc t₀ t, (x s).2 ≠ 0 := fun s hs ↦ by
        have hs_dist : dist s t₀ < δ := by
          rw [Real.dist_eq]
          rcases le_total t₀ t with hle | hge
          · rw [uIcc_of_le hle] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact (sub_le_sub_right hs.2 t₀).trans_lt
              ((abs_of_nonneg (sub_nonneg.mpr hle) ▸ hlt).trans (half_lt_self hδ))
          · rw [uIcc_of_ge hge] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
            have h1 : t₀ - s ≤ t₀ - t := sub_le_sub_left hs.1 t₀
            have h2 : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
            linarith [half_lt_self hδ]
        have hs_ici : s ∈ Set.Ici 0 := by
          rcases le_total t₀ t with hle | hge
          · rw [uIcc_of_le hle] at hs; exact ht₀.trans hs.1
          · rw [uIcc_of_ge hge] at hs; exact ht.trans hs.1
        exact hsub ⟨hs_dist, hs_ici⟩
      have hx1_ne : (x t).1 ≠ 0 := by
        intro hxt1
        have ht0 : 0 ≤ t := mem_Ici.mp ht
        have hT : 0 < max t₀ t + 1 := by linarith [le_max_left t₀ t]
        have hx_ac := ((isModifiedQCSol_iff.mp hx).2 (max t₀ t + 1) hT).isAbsolutelyContinuousOn
        obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
        have hae_v1 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (max t₀ t + 1))), (v s).1 = (x s).2 := by
          filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep,
            hx.ae_hasDerivAt_mem hT.le] with s hvs ⟨hds, hmem⟩
          obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
          exact (congrArg Prod.fst (hvs.unique hds)).trans h1
        let p₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hne)) with hlt' | hgt'
        · have hsub_u : uIcc t t₀ ⊆ uIcc 0 (max t₀ t + 1) := by
            rw [uIcc_of_le hlt'.le, uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc ht0 (by linarith [le_max_left t₀ t])
          have hrep1 : (x t₀).1 - (x t).1 = ∫ s in t..t₀, p₁ (v s) := by
            have hv_t₀ : IntervalIntegrable v volume 0 t₀ := hv.mono_set (by
              rw [uIcc_of_le ht₀, uIcc_of_le hT.le]
              exact Set.Icc_subset_Icc_right (by linarith [le_max_left t₀ t]))
            have hv_t : IntervalIntegrable v volume 0 t := hv.mono_set (by
              rw [uIcc_of_le ht0, uIcc_of_le hT.le]
              exact Set.Icc_subset_Icc_right (by linarith [le_max_right t₀ t]))
            have hc_t₀ := p₁.intervalIntegral_comp_comm hv_t₀
            have hc_t := p₁.intervalIntegral_comp_comm hv_t
            have ha := congrArg Prod.fst (hrep t₀ ⟨ht₀, by linarith [le_max_left t₀ t]⟩)
            have hb := congrArg Prod.fst (hrep t ⟨ht0, by linarith [le_max_right t₀ t]⟩)
            rw [Prod.fst_add] at ha hb
            change (x t₀).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t₀, v s) at ha
            change (x t).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t, v s) at hb
            rw [← hc_t₀] at ha
            rw [← hc_t] at hb
            have hv_sub := hv.mono_set hsub_u
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (a := 0) (b := t) (c := t₀)
              (⟨p₁.integrable_comp hv_t.1, p₁.integrable_comp hv_t.2⟩ :
                IntervalIntegrable (fun s ↦ p₁ (v s)) volume 0 t)
              (⟨p₁.integrable_comp hv_sub.1, p₁.integrable_comp hv_sub.2⟩ :
                IntervalIntegrable (fun s ↦ p₁ (v s)) volume t t₀)
            linarith
          have hint_eq : ∫ s in t..t₀, p₁ (v s) = ∫ s in t..t₀, (x s).2 := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [ae_restrict_iff' measurableSet_Icc] at hae_v1
            filter_upwards [hae_v1] with s hs hm
            rw [uIoc_of_le hlt'.le] at hm
            exact hs ⟨ht0.trans hm.1.le, hm.2.trans (by linarith [le_max_left t₀ t])⟩
          rw [hx1_0, hxt1, sub_zero, hint_eq] at hrep1
          have hcont2 : ContinuousOn (fun s ↦ (x s).2) (Set.Icc t t₀) :=
            (continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht0))
          rcases lt_or_gt_of_ne hx2_ne with hn2 | hp2
          · have hneg2 : ∀ s ∈ Set.Icc t t₀, (x s).2 < 0 := fun s hs ↦ by
              by_contra hge; push Not at hge
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).2) hs.2
                (hcont2.mono (Set.Icc_subset_Icc_left hs.1)).fun_neg
                ⟨neg_nonpos.mpr hge, neg_nonneg.mpr hn2.le⟩
              exact hseg r (Set.uIcc_of_ge hlt'.le ▸ ⟨hs.1.trans hr.1, hr.2⟩) (neg_eq_zero.mp hr0)
            have hint_pos : 0 < ∫ s in t..t₀, -(x s).2 :=
              intervalIntegral.integral_pos (f := fun s ↦ -(x s).2) hlt' hcont2.fun_neg
                (fun s hs ↦ neg_nonneg.mpr (hneg2 s (Set.Ioc_subset_Icc_self hs)).le)
                ⟨t₀, right_mem_Icc.mpr hlt'.le, neg_pos.mpr hn2⟩
            rw [intervalIntegral.integral_neg] at hint_pos
            linarith
          · have hpos2 : ∀ s ∈ Set.Icc t t₀, 0 < (x s).2 := fun s hs ↦ by
              by_contra hle; push Not at hle
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).2) hs.2
                (hcont2.mono (Set.Icc_subset_Icc_left hs.1)) ⟨hle, hp2.le⟩
              exact hseg r (Set.uIcc_of_ge hlt'.le ▸ ⟨hs.1.trans hr.1, hr.2⟩) hr0
            have hint_pos : 0 < ∫ s in t..t₀, (x s).2 :=
              intervalIntegral.integral_pos (f := fun s ↦ (x s).2) hlt' hcont2
                (fun s hs ↦ (hpos2 s (Set.Ioc_subset_Icc_self hs)).le)
                ⟨t₀, right_mem_Icc.mpr hlt'.le, hp2⟩
            linarith
        · have hsub_u : uIcc t₀ t ⊆ uIcc 0 (max t₀ t + 1) := by
            rw [uIcc_of_le hgt'.le, uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc ht₀ (by linarith [le_max_right t₀ t])
          have hrep1 : (x t).1 - (x t₀).1 = ∫ s in t₀..t, p₁ (v s) := by
            have hv_t₀ : IntervalIntegrable v volume 0 t₀ := hv.mono_set (by
              rw [uIcc_of_le ht₀, uIcc_of_le hT.le]
              exact Set.Icc_subset_Icc_right (by linarith [le_max_left t₀ t]))
            have hv_t : IntervalIntegrable v volume 0 t := hv.mono_set (by
              rw [uIcc_of_le ht0, uIcc_of_le hT.le]
              exact Set.Icc_subset_Icc_right (by linarith [le_max_right t₀ t]))
            have hc_t₀ := p₁.intervalIntegral_comp_comm hv_t₀
            have hc_t := p₁.intervalIntegral_comp_comm hv_t
            have ha := congrArg Prod.fst (hrep t₀ ⟨ht₀, by linarith [le_max_left t₀ t]⟩)
            have hb := congrArg Prod.fst (hrep t ⟨ht0, by linarith [le_max_right t₀ t]⟩)
            rw [Prod.fst_add] at ha hb
            change (x t₀).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t₀, v s) at ha
            change (x t).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t, v s) at hb
            rw [← hc_t₀] at ha
            rw [← hc_t] at hb
            have hv_sub := hv.mono_set hsub_u
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (a := 0) (b := t₀) (c := t)
              (⟨p₁.integrable_comp hv_t₀.1, p₁.integrable_comp hv_t₀.2⟩ :
                IntervalIntegrable (fun s ↦ p₁ (v s)) volume 0 t₀)
              (⟨p₁.integrable_comp hv_sub.1, p₁.integrable_comp hv_sub.2⟩ :
                IntervalIntegrable (fun s ↦ p₁ (v s)) volume t₀ t)
            linarith
          have hint_eq : ∫ s in t₀..t, p₁ (v s) = ∫ s in t₀..t, (x s).2 := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [ae_restrict_iff' measurableSet_Icc] at hae_v1
            filter_upwards [hae_v1] with s hs hm
            rw [uIoc_of_le hgt'.le] at hm
            exact hs ⟨ht₀.trans hm.1.le, hm.2.trans (by linarith [le_max_right t₀ t])⟩
          rw [hx1_0, hxt1, sub_zero, hint_eq] at hrep1
          have hcont2 : ContinuousOn (fun s ↦ (x s).2) (Set.Icc t₀ t) :=
            (continuous_snd.comp_continuousOn hx.continuousOn).mono
              (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀))
          rcases lt_or_gt_of_ne hx2_ne with hn2 | hp2
          · have hneg2 : ∀ s ∈ Set.Icc t₀ t, (x s).2 < 0 := fun s hs ↦ by
              by_contra hge; push Not at hge
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).2) hs.1
                (hcont2.mono (Set.Icc_subset_Icc_right hs.2)) ⟨hn2.le, hge⟩
              exact hseg r (Set.uIcc_of_le hgt'.le ▸ ⟨hr.1, hr.2.trans hs.2⟩) hr0
            have hint_pos : 0 < ∫ s in t₀..t, -(x s).2 :=
              intervalIntegral.integral_pos (f := fun s ↦ -(x s).2) hgt' hcont2.fun_neg
                (fun s hs ↦ neg_nonneg.mpr (hneg2 s (Set.Ioc_subset_Icc_self hs)).le)
                ⟨t₀, left_mem_Icc.mpr hgt'.le, neg_pos.mpr hn2⟩
            rw [intervalIntegral.integral_neg] at hint_pos
            linarith
          · have hpos2 : ∀ s ∈ Set.Icc t₀ t, 0 < (x s).2 := fun s hs ↦ by
              by_contra hle; push Not at hle
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).2) hs.1
                (hcont2.mono (Set.Icc_subset_Icc_right hs.2)).fun_neg
                ⟨neg_nonpos.mpr hp2.le, neg_nonneg.mpr hle⟩
              exact hseg r (Set.uIcc_of_le hgt'.le ▸ ⟨hr.1, hr.2.trans hs.2⟩) (neg_eq_zero.mp hr0)
            have hint_pos : 0 < ∫ s in t₀..t, (x s).2 :=
              intervalIntegral.integral_pos (f := fun s ↦ (x s).2) hgt' hcont2
                (fun s hs ↦ (hpos2 s (Set.Ioc_subset_Icc_self hs)).le)
                ⟨t₀, left_mem_Icc.mpr hgt'.le, hp2⟩
            linarith
      exact not_mem_switchingAxes_iff.mpr ⟨hx1_ne, hseg t (right_mem_uIcc)⟩
    · have hx1_ne : (x t₀).1 ≠ 0 := fun h1 ↦ hx0 (Prod.ext h1 hx2_0)
      have hquad0 : (x t₀).2 ^ 2 - ((γ - D) / 2) * |(x t₀).1| < 0 := by
        rw [hx2_0]
        have : 0 < |(x t₀).1| := abs_pos.mpr hx1_ne
        nlinarith
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        (((continuous_fst.continuousAt.comp_continuousWithinAt hc0).eventually
          (isOpen_ne.mem_nhds hx1_ne)).and
        (((continuous_snd.pow 2).sub
          (continuous_const.mul (continuous_abs.comp continuous_fst))).continuousAt
          |>.comp_continuousWithinAt hc0 |>.eventually (isOpen_Iio.mem_nhds hquad0)))
      refine ⟨δ / 2, half_pos hδ, fun t ht hne hlt ↦ ?_⟩
      have hseg : ∀ s ∈ Set.uIcc t₀ t,
          (x s).1 ≠ 0 ∧ (x s).2 ^ 2 < ((γ - D) / 2) * |(x s).1| := fun s hs ↦ by
        have hs_dist : dist s t₀ < δ := by
          rw [Real.dist_eq]
          rcases le_total t₀ t with hle | hge
          · rw [uIcc_of_le hle] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact (sub_le_sub_right hs.2 t₀).trans_lt
              ((abs_of_nonneg (sub_nonneg.mpr hle) ▸ hlt).trans (half_lt_self hδ))
          · rw [uIcc_of_ge hge] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
            have h1 : t₀ - s ≤ t₀ - t := sub_le_sub_left hs.1 t₀
            have h2 : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
            linarith [half_lt_self hδ]
        have hs_ici : s ∈ Set.Ici 0 := by
          rcases le_total t₀ t with hle | hge
          · rw [uIcc_of_le hle] at hs; exact ht₀.trans hs.1
          · rw [uIcc_of_ge hge] at hs; exact ht.trans hs.1
        have h := hsub ⟨hs_dist, hs_ici⟩
        exact ⟨h.1, sub_neg.mp h.2⟩
      let sg : ℝ := ODE.scalarSgn (x t₀).1
      have hsg_sq : sg ^ 2 = 1 := by
        dsimp only [sg]
        rcases lt_or_gt_of_ne hx1_ne with hn | hp
        · rw [ODE.scalarSgn_of_neg hn]; ring
        · rw [ODE.scalarSgn_of_pos hp]; ring
      have habs_sg : |sg| = 1 := by
        dsimp only [sg]
        rcases lt_or_gt_of_ne hx1_ne with hn | hp
        · rw [ODE.scalarSgn_of_neg hn, abs_neg, abs_one]
        · rw [ODE.scalarSgn_of_pos hp, abs_one]
      have hsame_sg : ∀ s ∈ Set.uIcc t₀ t, ODE.scalarSgn (x s).1 = sg := by
        intro s hs
        have hcont1 : ContinuousOn (fun r ↦ (x r).1) (Set.uIcc t₀ t) :=
          (continuous_fst.comp_continuousOn hx.continuousOn).mono fun r hr ↦ by
            rcases le_total t₀ t with hle | hge
            · rw [uIcc_of_le hle] at hr; exact ht₀.trans hr.1
            · rw [uIcc_of_ge hge] at hr; exact ht.trans hr.1
        rcases lt_or_gt_of_ne hx1_ne with hn | hp
        · have hsn : (x s).1 < 0 := by
            by_contra hge; push Not at hge
            have hsp : 0 < (x s).1 := lt_of_le_of_ne hge (Ne.symm (hseg s hs).1)
            rcases le_total t₀ t with hle | hge'
            · rw [uIcc_of_le hle] at hs
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).1) hs.1
                (hcont1.mono (by rw [uIcc_of_le hle]; exact Set.Icc_subset_Icc_right hs.2))
                ⟨hn.le, hsp.le⟩
              exact (hseg r (Set.uIcc_of_le hle ▸ ⟨hr.1, hr.2.trans hs.2⟩)).1 hr0
            · rw [uIcc_of_ge hge'] at hs
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).1) hs.2
                (hcont1.mono (by rw [uIcc_of_ge hge']; exact Set.Icc_subset_Icc_left hs.1)).fun_neg
                ⟨neg_nonpos.mpr hsp.le, neg_nonneg.mpr hn.le⟩
              exact (hseg r (Set.uIcc_of_ge hge' ▸ ⟨hs.1.trans hr.1, hr.2⟩)).1 (neg_eq_zero.mp hr0)
          dsimp only [sg]; rw [ODE.scalarSgn_of_neg hsn, ODE.scalarSgn_of_neg hn]
        · have hsp : 0 < (x s).1 := by
            by_contra hle; push Not at hle
            have hsn : (x s).1 < 0 := lt_of_le_of_ne hle (hseg s hs).1
            rcases le_total t₀ t with hle' | hge
            · rw [uIcc_of_le hle'] at hs
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).1) hs.1
                (hcont1.mono (by rw [uIcc_of_le hle']; exact Set.Icc_subset_Icc_right hs.2)).fun_neg
                ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hsn.le⟩
              exact (hseg r (Set.uIcc_of_le hle' ▸ ⟨hr.1, hr.2.trans hs.2⟩)).1 (neg_eq_zero.mp hr0)
            · rw [uIcc_of_ge hge] at hs
              obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).1) hs.2
                (hcont1.mono (by rw [uIcc_of_ge hge]; exact Set.Icc_subset_Icc_left hs.1))
                ⟨hsn.le, hp.le⟩
              exact (hseg r (Set.uIcc_of_ge hge ▸ ⟨hs.1.trans hr.1, hr.2⟩)).1 hr0
          dsimp only [sg]; rw [ODE.scalarSgn_of_pos hsp, ODE.scalarSgn_of_pos hp]
      have hx2_ne : (x t).2 ≠ 0 := by
        intro hxt2
        have ht0 : 0 ≤ t := mem_Ici.mp ht
        have hT : 0 < max t₀ t + 1 := by linarith [le_max_left t₀ t]
        have hx_ac := ((isModifiedQCSol_iff.mp hx).2 (max t₀ t + 1) hT).isAbsolutelyContinuousOn
        obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
        have hae_v2 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (max t₀ t + 1))),
            s ∈ Set.uIcc t₀ t → sg * (v s).2 ≤ -((γ - D) / 2) := by
          filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep,
            hx.ae_hasDerivAt_mem hT.le, hd.ae_abs_le_Icc (T := max t₀ t + 1)] with
            s hvs ⟨hds, hmem⟩ hds_le hs_mem
          have hbs := hseg s hs_mem
          rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := s) hbs.1,
            Set.mem_singleton_iff] at hmem
          have hv2 : (v s).2 = controlLaw γ (x s) + d s :=
            (congrArg Prod.snd (hvs.unique hds)).trans (by rw [hmem])
          rw [hv2, controlLaw_def, hsame_sg s hs_mem]
          have hd_le : sg * d s ≤ D := by
            calc sg * d s ≤ |sg * d s| := le_abs_self _
              _ = |sg| * |d s| := abs_mul _ _
              _ ≤ 1 * D := mul_le_mul habs_sg.le hds_le (abs_nonneg _) zero_le_one
              _ = D := one_mul D
          have hdamp_le : -sg * dampingTerm (x s) ≤ (γ - D) / 2 := by
            by_cases hC : x s ∈ quadrantC
            · rw [dampingTerm_eq_of_mem_quadrantC hC]
              have hsg_x2 : sg * (x s).2 = -|(x s).2| := by
                rw [← hsame_sg s hs_mem]
                have hmul_neg : (x s).1 * (x s).2 < 0 := mem_quadrantC_iff.mp hC
                rcases lt_or_gt_of_ne hbs.1 with hn | hp
                · rw [ODE.scalarSgn_of_neg hn, abs_of_pos (pos_of_mul_neg_right hmul_neg hn.le)]
                  ring
                · rw [ODE.scalarSgn_of_pos hp, abs_of_neg (neg_of_mul_neg_right hmul_neg hp.le)]
                  ring
              have h1 : -sg * (|(x s).2| * |(x s).1|⁻¹ * (x s).2) =
                  (x s).2 ^ 2 / |(x s).1| := by
                calc -sg * (|(x s).2| * |(x s).1|⁻¹ * (x s).2)
                    = -(sg * (x s).2) * |(x s).2| * |(x s).1|⁻¹ := by ring
                  _ = |(x s).2| ^ 2 * |(x s).1|⁻¹ := by rw [hsg_x2]; ring
                  _ = (x s).2 ^ 2 / |(x s).1| := by rw [sq_abs, div_eq_mul_inv]
              rw [h1]
              exact (div_le_iff₀ (abs_pos.mpr hbs.1)).mpr hbs.2.le
            · have hU : x s ∈ quadrantU := by
                rw [mem_quadrantU_iff]; rw [mem_quadrantC_iff, not_lt] at hC; exact hC
              rw [dampingTerm_eq_zero_of_mem_quadrantU hU]; nlinarith
          have halg : sg * (-γ * sg - dampingTerm (x s) + d s) =
              -γ * sg ^ 2 + (-sg * dampingTerm (x s)) + sg * d s := by ring
          rw [halg, hsg_sq]
          linarith
        let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
        have hv_t₀ : IntervalIntegrable v volume 0 t₀ := hv.mono_set (by
          rw [uIcc_of_le ht₀, uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right (by linarith [le_max_left t₀ t]))
        have hv_t : IntervalIntegrable v volume 0 t := hv.mono_set (by
          rw [uIcc_of_le ht0, uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right (by linarith [le_max_right t₀ t]))
        have ha : (x t₀).2 = (x 0).2 + ∫ s in (0 : ℝ)..t₀, p₂ (v s) := by
          have h := congrArg Prod.snd (hrep t₀ ⟨ht₀, by linarith [le_max_left t₀ t]⟩)
          rw [Prod.snd_add] at h
          change (x t₀).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t₀, v s) at h
          rwa [← p₂.intervalIntegral_comp_comm hv_t₀] at h
        have hb : (x t).2 = (x 0).2 + ∫ s in (0 : ℝ)..t, p₂ (v s) := by
          have h := congrArg Prod.snd (hrep t ⟨ht0, by linarith [le_max_right t₀ t]⟩)
          rw [Prod.snd_add] at h
          change (x t).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t, v s) at h
          rwa [← p₂.intervalIntegral_comp_comm hv_t] at h
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hne)) with hlt' | hgt'
        · have hsub_u : uIcc t t₀ ⊆ uIcc 0 (max t₀ t + 1) := by
            rw [uIcc_of_le hlt'.le, uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc ht0 (by linarith [le_max_left t₀ t])
          have hrep2 : sg * ((x t₀).2 - (x t).2) = ∫ s in t..t₀, sg * (v s).2 := by
            have hv_sub := hv.mono_set hsub_u
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (a := 0) (b := t) (c := t₀)
              (⟨p₂.integrable_comp hv_t.1, p₂.integrable_comp hv_t.2⟩ :
                IntervalIntegrable (fun s ↦ p₂ (v s)) volume 0 t)
              (⟨p₂.integrable_comp hv_sub.1, p₂.integrable_comp hv_sub.2⟩ :
                IntervalIntegrable (fun s ↦ p₂ (v s)) volume t t₀)
            rw [intervalIntegral.integral_const_mul]
            change sg * ((x t₀).2 - (x t).2) = sg * ∫ s in t..t₀, p₂ (v s)
            linear_combination sg * ha - sg * hb - sg * hadd
          have hint_le : ∫ s in t..t₀, sg * (v s).2 ≤ ∫ _ in t..t₀, -((γ - D) / 2) := by
            have hv_sub := hv.mono_set hsub_u
            have h_ii : IntervalIntegrable (fun s ↦ sg * (v s).2) volume t t₀ :=
              ⟨(p₂.integrable_comp hv_sub.1).const_mul sg,
               (p₂.integrable_comp hv_sub.2).const_mul sg⟩
            refine intervalIntegral.integral_mono_ae_restrict hlt'.le h_ii
              intervalIntegrable_const ?_
            have hsub_cc : Set.Icc t t₀ ⊆ Set.Icc 0 (max t₀ t + 1) :=
              Set.Icc_subset_Icc ht0 (by linarith [le_max_left t₀ t])
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc hae_v2,
              ae_restrict_mem measurableSet_Icc] with s hs hm
            exact hs (Set.uIcc_of_ge hlt'.le ▸ hm)
          rw [hx2_0, hxt2, sub_zero, mul_zero] at hrep2
          rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
          nlinarith
        · have hsub_u : uIcc t₀ t ⊆ uIcc 0 (max t₀ t + 1) := by
            rw [uIcc_of_le hgt'.le, uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc ht₀ (by linarith [le_max_right t₀ t])
          have hrep2 : sg * ((x t).2 - (x t₀).2) = ∫ s in t₀..t, sg * (v s).2 := by
            have hv_sub := hv.mono_set hsub_u
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (a := 0) (b := t₀) (c := t)
              (⟨p₂.integrable_comp hv_t₀.1, p₂.integrable_comp hv_t₀.2⟩ :
                IntervalIntegrable (fun s ↦ p₂ (v s)) volume 0 t₀)
              (⟨p₂.integrable_comp hv_sub.1, p₂.integrable_comp hv_sub.2⟩ :
                IntervalIntegrable (fun s ↦ p₂ (v s)) volume t₀ t)
            rw [intervalIntegral.integral_const_mul]
            change sg * ((x t).2 - (x t₀).2) = sg * ∫ s in t₀..t, p₂ (v s)
            linear_combination sg * hb - sg * ha - sg * hadd
          have hint_le : ∫ s in t₀..t, sg * (v s).2 ≤ ∫ _ in t₀..t, -((γ - D) / 2) := by
            have hv_sub := hv.mono_set hsub_u
            have h_ii : IntervalIntegrable (fun s ↦ sg * (v s).2) volume t₀ t :=
              ⟨(p₂.integrable_comp hv_sub.1).const_mul sg,
               (p₂.integrable_comp hv_sub.2).const_mul sg⟩
            refine intervalIntegral.integral_mono_ae_restrict hgt'.le h_ii
              intervalIntegrable_const ?_
            have hsub_cc : Set.Icc t₀ t ⊆ Set.Icc 0 (max t₀ t + 1) :=
              Set.Icc_subset_Icc ht₀ (by linarith [le_max_right t₀ t])
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc hae_v2,
              ae_restrict_mem measurableSet_Icc] with s hs hm
            exact hs (Set.uIcc_of_le hgt'.le ▸ hm)
          rw [hx2_0, hxt2, sub_zero, mul_zero] at hrep2
          rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
          nlinarith
      exact not_mem_switchingAxes_iff.mpr ⟨(hseg t right_mem_uIcc).1, hx2_ne⟩
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hc0.eventually (isClosed_switchingAxes.isOpen_compl.mem_nhds hsw))
    refine ⟨δ, hδ, fun t ht _ hlt ↦ hsub ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), ht⟩⟩

/-- Helper: on any compact interval `[u, w]` (`0 ≤ u ≤ w`) along which `x t ≠ 0` everywhere,
`switchedLyapunovV a η ε (x w) ≤ switchedLyapunovV a η ε (x u)` whenever the a.e. derivative off
`switchingAxes` is nonpositive. -/
private lemma switchedLyapunovV_le_of_ne_zero_on_Icc {γ D a η ε u w : ℝ} (hγ : D < γ)
    {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x)
    (hderiv : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (x t).1 * (x t).2 ≠ 0 → deriv (fun s ↦ switchedLyapunovV a η ε (x s)) t ≤ 0)
    (hu0 : 0 ≤ u) (huw : u ≤ w) (hne : ∀ t ∈ Set.Icc u w, x t ≠ 0) :
    switchedLyapunovV a η ε (x w) ≤ switchedLyapunovV a η ε (x u) := by
  let Z : Set ℝ := {t ∈ Set.Icc u w | x t ∈ switchingAxes}
  have hZ_compact : IsCompact Z := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ ht ↦ ht.1)
    have hcont_sub : ContinuousOn x (Set.Icc u w) :=
      hx.continuousOn.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu0))
    exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_switchingAxes
  have hZ_finite : Z.Finite := by
    let r : ℝ → ℝ := fun t₀ ↦
      if h : 0 ≤ t₀ ∧ x t₀ ≠ 0 then
        Classical.choose (isolated_switchingAxes_visit hγ hd hx h.1 h.2)
      else 1
    have hr_spec : ∀ t₀ ∈ Z, 0 < r t₀ ∧
        ∀ t ∈ Set.Ici 0, 0 < |t - t₀| → |t - t₀| < r t₀ → x t ∉ switchingAxes := by
      intro t₀ ht₀
      have hcond : 0 ≤ t₀ ∧ x t₀ ≠ 0 := ⟨hu0.trans ht₀.1.1, hne t₀ ht₀.1⟩
      have heq : r t₀ = Classical.choose (isolated_switchingAxes_visit hγ hd hx hcond.1 hcond.2) :=
        dite_eq_left hcond
      rw [heq]
      exact Classical.choose_spec (isolated_switchingAxes_visit hγ hd hx hcond.1 hcond.2)
    have hcov : Z ⊆ ⋃ t₀ ∈ Z, Metric.ball t₀ (r t₀) := fun t ht ↦
      Set.mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (hr_spec t ht).1⟩
    obtain ⟨S, hSZ, hS_fin, hS_cov⟩ := hZ_compact.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball) hcov
    refine hS_fin.subset fun t ht ↦ ?_
    obtain ⟨t₀, ht₀S, ht_ball⟩ := Set.mem_iUnion₂.mp (hS_cov ht)
    have ht₀Z := hSZ ht₀S
    by_cases heq : t = t₀
    · rwa [heq]
    · exfalso
      rw [Metric.mem_ball, Real.dist_eq] at ht_ball
      exact (hr_spec t₀ ht₀Z).2 t (hu0.trans ht.1.1)
        (abs_pos.mpr (sub_ne_zero.mpr heq)) ht_ball ht.2
  have hind : ∀ n : ℕ, ∀ u' w' : ℝ, 0 ≤ u' → u' ≤ w' →
      (∀ t ∈ Set.Icc u' w', x t ≠ 0) →
      ({t ∈ Set.Ioo u' w' | x t ∈ switchingAxes} : Set ℝ).Finite →
      ({t ∈ Set.Ioo u' w' | x t ∈ switchingAxes} : Set ℝ).ncard ≤ n →
      switchedLyapunovV a η ε (x w') ≤ switchedLyapunovV a η ε (x u') := by
    intro n
    induction n with
    | zero =>
      intro u' w' hu'0 hu'w' _ hfin hcard
      rcases eq_or_lt_of_le hu'w' with rfl | hlt
      · exact le_rfl
      · have hemp : {t ∈ Set.Ioo u' w' | x t ∈ switchingAxes} = ∅ :=
          (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hcard)
        refine switchedLyapunovV_le_of_no_switching hu'0 hlt hx hderiv fun t ht hsw ↦ ?_
        have hmem : t ∈ ({t ∈ Set.Ioo u' w' | x t ∈ switchingAxes} : Set ℝ) := ⟨ht, hsw⟩
        rw [hemp] at hmem
        exact Set.notMem_empty t hmem
    | succ k ih =>
      intro u' w' hu'0 hu'w' hne' hfin hcard
      let Z' : Set ℝ := {t ∈ Set.Ioo u' w' | x t ∈ switchingAxes}
      have hfin' : Z'.Finite := hfin
      rcases Z'.eq_empty_or_nonempty with hemp | hneZ
      · refine ih u' w' hu'0 hu'w' hne' hfin' ?_
        change Z'.ncard ≤ k
        rw [hemp, Set.ncard_empty]
        exact Nat.zero_le k
      · have hfin_fs : hfin'.toFinset.Nonempty := hfin'.toFinset_nonempty.mpr hneZ
        let m : ℝ := hfin'.toFinset.min' hfin_fs
        have hm_mem : m ∈ Z' := hfin'.mem_toFinset.mp (hfin'.toFinset.min'_mem hfin_fs)
        have hum : u' < m := hm_mem.1.1
        have hmw : m < w' := hm_mem.1.2
        have hleft : switchedLyapunovV a η ε (x m) ≤ switchedLyapunovV a η ε (x u') := by
          refine switchedLyapunovV_le_of_no_switching hu'0 hum hx hderiv fun t ht hsw ↦ ?_
          have htZ : t ∈ Z' := ⟨⟨ht.1, ht.2.trans hmw⟩, hsw⟩
          have hm_le : m ≤ t := hfin'.toFinset.min'_le t (hfin'.mem_toFinset.mpr htZ)
          linarith [ht.2]
        let Z'' : Set ℝ := {t ∈ Set.Ioo m w' | x t ∈ switchingAxes}
        have hsub_Z : Z'' ⊆ Z' \ {m} := fun t ht ↦
          ⟨⟨⟨hum.trans ht.1.1, ht.1.2⟩, ht.2⟩, ne_of_gt ht.1.1⟩
        have hfin'' : Z''.Finite := hfin'.sdiff.subset hsub_Z
        have hcard'' : Z''.ncard ≤ k := by
          have h1 : Z''.ncard ≤ (Z' \ {m}).ncard := Set.ncard_le_ncard hsub_Z hfin'.sdiff
          have h2 : (Z' \ {m}).ncard + 1 = Z'.ncard :=
            Set.ncard_sdiff_singleton_add_one hm_mem hfin'
          change Z'.ncard ≤ k + 1 at hcard
          omega
        have hright : switchedLyapunovV a η ε (x w') ≤ switchedLyapunovV a η ε (x m) :=
          ih m w' (hu'0.trans hum.le) hmw.le
            (fun t ht ↦ hne' t ⟨hum.le.trans ht.1, ht.2⟩) hfin'' hcard''
        exact hright.trans hleft
  have hZ_open_sub : {t ∈ Set.Ioo u w | x t ∈ switchingAxes} ⊆ Z := fun _ ht ↦
    ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  exact hind _ u w hu0 huw hne (hZ_finite.subset hZ_open_sub) le_rfl

/-- **Global nonincrease of `switchedLyapunovV a η ε` across switching axes**: for `0 ≤ D < γ`,
`0 < a`, `0 ≤ η`, `ε < Real.sqrt (2 * a)`, and any global Filippov solution `IsModifiedQCSol γ d x`
along which `deriv (switchedLyapunovV a η ε ∘ x) t ≤ 0` holds a.e. off `switchingAxes`, the
composite `t ↦ switchedLyapunovV a η ε (x t)` is antitone on `[0, ∞)` (and any trajectory hitting
`0` remains at `0` thereafter). -/
theorem antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos {γ D a η ε : ℝ} (hγ : D < γ)
    (ha : 0 < a) (hε0 : 0 ≤ ε) (hε : ε < Real.sqrt (2 * a))
    {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x)
    (hderiv : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (x t).1 * (x t).2 ≠ 0 → deriv (fun s ↦ switchedLyapunovV a η ε (x s)) t ≤ 0) :
    AntitoneOn (fun t ↦ switchedLyapunovV a η ε (x t)) (Set.Ici 0) := by
  obtain ⟨_, _, _, _, _, hpos_V⟩ := switchedLyapunovV_sandwich_bounds (η := η) ha hε0 hε
  intro u hu w hw huw
  have hu0 : 0 ≤ u := mem_Ici.mp hu
  by_cases hzero : ∃ t₀ ∈ Set.Icc u w, x t₀ = 0
  · suffices hxw0 : x w = 0 by
      dsimp only
      rw [hxw0, switchedLyapunovV_zero]
      by_cases hxu0 : x u = 0
      · rw [hxu0, switchedLyapunovV_zero]
      · exact (hpos_V (x u) hxu0).le
    by_contra hxw_ne
    let S : Set ℝ := {t ∈ Set.Icc u w | x t = 0}
    have hS_ne : S.Nonempty := hzero
    have hS_bdd : BddAbove S := ⟨w, fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S := by
      have hcont_sub : ContinuousOn x (Set.Icc u w) :=
        hx.continuousOn.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu0))
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let t₁ : ℝ := sSup S
    have ht₁S : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_lt : t₁ < w := lt_of_le_of_ne ht₁S.1.2 (fun h ↦ hxw_ne (h ▸ ht₁S.2))
    have hne_after : ∀ s ∈ Set.Ioc t₁ w, x s ≠ 0 := by
      intro s hs hxs0
      have hsS : s ∈ S := ⟨⟨ht₁S.1.1.trans hs.1.le, hs.2⟩, hxs0⟩
      linarith [le_csSup hS_bdd hsS, hs.1]
    have hle_after : ∀ u' ∈ Set.Ioo t₁ w,
        switchedLyapunovV a η ε (x w) ≤ switchedLyapunovV a η ε (x u') := by
      intro u' hu'
      refine switchedLyapunovV_le_of_ne_zero_on_Icc hγ hd hx hderiv
        (hu0.trans (ht₁S.1.1.trans hu'.1.le)) hu'.2.le fun s hs ↦ ?_
      exact hne_after s ⟨hu'.1.trans_le hs.1, hs.2⟩
    have hcont_V : ContinuousOn (fun t ↦ switchedLyapunovV a η ε (x t)) (Set.Ici 0) :=
      (continuous_switchedLyapunovV a η ε).continuousOn.comp hx.continuousOn
        (Set.mapsTo_univ x (Set.Ici 0))
    have htend : Tendsto (fun t ↦ switchedLyapunovV a η ε (x t)) (𝓝[>] t₁)
        (𝓝 (switchedLyapunovV a η ε (x t₁))) :=
      (hcont_V t₁ (mem_Ici.mpr (hu0.trans ht₁S.1.1))).tendsto.mono_left
        (nhdsWithin_mono t₁ fun _ ht ↦ (hu0.trans ht₁S.1.1).trans (le_of_lt ht))
    have hev : ∀ᶠ u' in 𝓝[>] t₁,
        switchedLyapunovV a η ε (x w) ≤ switchedLyapunovV a η ε (x u') :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ht₁_lt) fun u' hu' ↦ hle_after u' hu'
    have hVw_le : switchedLyapunovV a η ε (x w) ≤ 0 := by
      have h := ge_of_tendsto htend hev
      rwa [ht₁S.2, switchedLyapunovV_zero] at h
    linarith [hpos_V (x w) hxw_ne]
  · push Not at hzero
    exact switchedLyapunovV_le_of_ne_zero_on_Icc hγ hd hx hderiv hu0 huw hzero

end SwitchedLyapunovDissipation
end Papers.arxiv_2512_05727
