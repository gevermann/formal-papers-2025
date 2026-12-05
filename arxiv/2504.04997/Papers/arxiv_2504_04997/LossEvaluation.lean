module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer, Kinga
   Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H. F. Rudd, Carola-Bibiane
   Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural network for
   first-hitting time prediction of intermittently observed discrete and continuous sequential
   events", arXiv:2504.04997, https://arxiv.org/abs/2504.04997v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer,
Kinga Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd,
Carola-Bibiane Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural
network for first-hitting time prediction of intermittently observed discrete and continuous
sequential events", arXiv:2504.04997 (v1), https://arxiv.org/abs/2504.04997v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2504_04997/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2504_04997.SurvSurfMonotonicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential-Event Loss `LossDyDg` and Monotonicity Violation Metrics

This module formalizes the sequential-event loss function `LossDyDg` from Section 3.2 of
`arXiv:2504.04997v1`, its global grade-extrapolation property under monotonicity from Section 5,
the extent of monotonicity violation metric from Section 3.3 (line 100) and Section 4, and their
direct specializations and non-vacuity witnesses on the 4-layer SurvSurf architectures, under
standard Lean axioms.

## Mathematical overview

1. **Sequential-event loss `LossDyDg` (Section 3.2, Equations 3–4, and Section 5)**:
   At monitoring time $t$ for subject $i$ with covariates $x_i$, target grade $g_{i,t}$, grade step
   $\delta_g > 0$, and progression indicator $y \in \{0, 1\}$, the local grade increment is
   $$\Delta \widehat{\mathrm{CIF}}_g =
     \widehat{\mathrm{CIF}}(t, g_{i,t}, x_i) - \widehat{\mathrm{CIF}}(t, g_{i,t} + \delta_g, x_i)$$
   and the pointwise loss is
   $$\mathrm{LossDyDg}_{i,t} =
     -\bigl[y \log(\Delta \widehat{\mathrm{CIF}}_g) +
       (1 - y) \log(1 - \widehat{\mathrm{CIF}}(t, g_{i,t}, x_i))\bigr].$$
   When $k$ is the most severe event grade observed by time $t$ (inclusive), the monitoring encoding
   sets $g_{i,t} = k$ and $y_{i,t} = 1$; when no progression from baseline has been observed by $t$,
   it sets $g_{i,t} = 0 + \delta_g = \delta_g$ and $y_{i,t} = 0$. Under grade antitonicity,
   $\Delta \widehat{\mathrm{CIF}}_g \ge 0$ and lower-bounds the global cumulative incidence
   difference $\widehat{\mathrm{CIF}}(t, g_{\mathrm{low}}, x_i) -
   \widehat{\mathrm{CIF}}(t, g_{\mathrm{high}}, x_i)$ for every $g_{\mathrm{low}} \le g_{i,t}$ and
   $g_{\mathrm{high}} \ge g_{i,t} + \delta_g$ (`text/discussion.tex`, line 11).

2. **Extent of monotonicity violation (Section 3.3, line 100 & Section 4)**:
   The extent of monotonicity violation is the maximum positive value of
   $\widehat{\mathrm{CIF}}_{\mathrm{event}=k+1}(t, x_i) -
   \widehat{\mathrm{CIF}}_{\mathrm{event}=k}(t, x_i)$ across subjects, times, and grades, which
   vanishes identically for any grade-antitone model and hence for every non-negative SurvSurf
   network.

## Main declarations

* `Papers.arxiv_2504_04997.deltaCIFg`,
  `Papers.arxiv_2504_04997.deltaCIFg_nonneg_of_anti_grade`,
  `Papers.arxiv_2504_04997.deltaCIFg_le_diff_of_anti_grade`: Local grade increment
  $\Delta \widehat{\mathrm{CIF}}_g$ and the Section 5 global grade-extrapolation inequality.
* `Papers.arxiv_2504_04997.discreteGradeStep`,
  `Papers.arxiv_2504_04997.propertyPriceGradeStep`,
  `Papers.arxiv_2504_04997.monitoringTargetGrade`,
  `Papers.arxiv_2504_04997.monitoringTargetIndicator`: Grade-step hyperparameters
  $\delta_g \in \{1, 0.01\}$ and monitoring encoding $(g_{i,t}, y_{i,t})$.
* `Papers.arxiv_2504_04997.lossDyDg`, `Papers.arxiv_2504_04997.lossDyDg_progressed_nonneg`,
  `Papers.arxiv_2504_04997.lossDyDg_no_progression_nonneg`,
  `Papers.arxiv_2504_04997.lossDyDg_nonneg`, `Papers.arxiv_2504_04997.LossDyDgSample`,
  `Papers.arxiv_2504_04997.lossDyDgBatch`: Pointwise and batch `LossDyDg` with branch-specific
  and general non-negativity and strict monotonicity properties.
* `Papers.arxiv_2504_04997.monotonicityViolationAt`,
  `Papers.arxiv_2504_04997.consecutiveMonotonicityViolation`,
  `Papers.arxiv_2504_04997.maxMonotonicityViolation`,
  `Papers.arxiv_2504_04997.maxMonotonicityViolation_eq_zero_of_anti_grade`: Pointwise and
  cohort-wide extent of monotonicity violation and its vanishing under grade antitonicity.
* `Papers.arxiv_2504_04997.survSurfCIF_deltaCIFg_le_diff`,
  `Papers.arxiv_2504_04997.survSurfCIF_deltaCIFg_pos_of_outLayer_pos`,
  `Papers.arxiv_2504_04997.survSurfSimFourLayerNet_lossDyDg_witness`,
  `Papers.arxiv_2504_04997.survSurfCIF_maxMonotonicityViolation_eq_zero`: Direct SurvSurf
  specializations and non-vacuity witnesses for strictly positive $\Delta \widehat{\mathrm{CIF}}_g$
  and non-negative `LossDyDg` on the concrete 4-layer networks.

## Source correspondence

* `text/method.tex` (Section 3.2 `\label{sec:LossFn}`, lines 54–72, Equations 3–4
  `\label{DyDg_essense}`) & Section 3.4 (lines 105–107): `LossDyDg`,
  $\Delta \widehat{\mathrm{CIF}}_g$, monitoring encoding $(g_{i,t}, y_{i,t})$, batch mean
  `LossDyDg_batch`, and $\delta_g \in \{1, 0.01\}$ ↔ `Papers.arxiv_2504_04997.deltaCIFg`,
  `Papers.arxiv_2504_04997.discreteGradeStep`, `Papers.arxiv_2504_04997.propertyPriceGradeStep`,
  `Papers.arxiv_2504_04997.monitoringTargetGrade`,
  `Papers.arxiv_2504_04997.monitoringTargetIndicator`, `Papers.arxiv_2504_04997.lossDyDg`,
  `Papers.arxiv_2504_04997.lossDyDgBatch`.
* `text/discussion.tex` (Section 5, line 11): Global grade-extrapolation lower bound via
  $\Delta \widehat{\mathrm{CIF}}_g$ ↔ `Papers.arxiv_2504_04997.deltaCIFg_le_diff_of_anti_grade`,
  `Papers.arxiv_2504_04997.survSurfCIF_deltaCIFg_le_diff`.
* `text/method.tex` (Section 3.3, line 100) & `text/results.tex` (line 17): Extent of monotonicity
  violation and guaranteed zero violation for SurvSurf ↔
  `Papers.arxiv_2504_04997.monotonicityViolationAt`,
  `Papers.arxiv_2504_04997.consecutiveMonotonicityViolation`,
  `Papers.arxiv_2504_04997.maxMonotonicityViolation`,
  `Papers.arxiv_2504_04997.survSurfCIF_monotonicityViolationAt_eq_zero`,
  `Papers.arxiv_2504_04997.survSurfCIF_maxMonotonicityViolation_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04997

/-! ### Section 3.2 & Section 5: Grade Increment $\Delta \widehat{\mathrm{CIF}}_g$ and `LossDyDg` -/

section LossDyDg

variable {X : Type*}

/-- The local grade increment
$\Delta \widehat{\mathrm{CIF}}_g = \widehat{\mathrm{CIF}}(t, g, x) -
\widehat{\mathrm{CIF}}(t, g + \delta_g, x)$ at monitoring time `t`, event grade `g`, grade step
`deltaG`, and subject feature vector `x` (Section 3.2, Equation 4). -/
def deltaCIFg (cifHat : ℝ → ℝ → X → ℝ) (t g deltaG : ℝ) (x : X) : ℝ :=
  cifHat t g x - cifHat t (g + deltaG) x

@[simp, grind =]
theorem deltaCIFg_def (cifHat : ℝ → ℝ → X → ℝ) (t g deltaG : ℝ) (x : X) :
    deltaCIFg cifHat t g deltaG x = cifHat t g x - cifHat t (g + deltaG) x := by
  rfl

/-- If the predicted cumulative incidence function `cifHat t · x` is antitone in the event grade and
`0 ≤ deltaG`, then the grade increment $\Delta \widehat{\mathrm{CIF}}_g$ is non-negative. -/
theorem deltaCIFg_nonneg_of_anti_grade {cifHat : ℝ → ℝ → X → ℝ} {t g deltaG : ℝ} {x : X}
    (hanti : ∀ ⦃g₁ g₂ : ℝ⦄, g₁ ≤ g₂ → cifHat t g₂ x ≤ cifHat t g₁ x) (hdelta : 0 ≤ deltaG) :
    0 ≤ deltaCIFg cifHat t g deltaG x :=
  sub_nonneg.mpr (hanti (le_add_of_nonneg_right hdelta))

/-- If the predicted cumulative incidence function `cifHat t · x` is strictly antitone in the event
grade and `0 < deltaG`, then the grade increment $\Delta \widehat{\mathrm{CIF}}_g$ is strictly
positive. -/
theorem deltaCIFg_pos_of_strictAnti_grade {cifHat : ℝ → ℝ → X → ℝ} {t g deltaG : ℝ} {x : X}
    (hstrict : StrictAnti (fun γ ↦ cifHat t γ x)) (hdelta : 0 < deltaG) :
    0 < deltaCIFg cifHat t g deltaG x :=
  sub_pos.mpr (hstrict (lt_add_of_pos_right g hdelta))

/-- When $\widehat{\mathrm{CIF}}(t, g + \delta_g, x) \ge 0$, the local grade increment
$\Delta \widehat{\mathrm{CIF}}_g$ is bounded above by $\widehat{\mathrm{CIF}}(t, g, x)$. -/
theorem deltaCIFg_le_cifHat {cifHat : ℝ → ℝ → X → ℝ} {t g deltaG : ℝ} {x : X}
    (hnonneg : 0 ≤ cifHat t (g + deltaG) x) :
    deltaCIFg cifHat t g deltaG x ≤ cifHat t g x :=
  sub_le_self _ hnonneg

/-- When $\widehat{\mathrm{CIF}}(t, g + \delta_g, x) \ge 0$ and
$\widehat{\mathrm{CIF}}(t, g, x) \le 1$, the local grade increment
$\Delta \widehat{\mathrm{CIF}}_g$ is bounded above by `1`. -/
theorem deltaCIFg_le_one_of_bounds {cifHat : ℝ → ℝ → X → ℝ} {t g deltaG : ℝ} {x : X}
    (hnonneg : 0 ≤ cifHat t (g + deltaG) x) (hle : cifHat t g x ≤ 1) :
    deltaCIFg cifHat t g deltaG x ≤ 1 :=
  le_trans (deltaCIFg_le_cifHat hnonneg) hle

/-- Global grade-extrapolation inequality (Section 5, `text/discussion.tex` line 11): when
`cifHat t · x` is antitone in the event grade and `0 ≤ deltaG`, the local grade increment
$\Delta \widehat{\mathrm{CIF}}_g(t, g, \delta_g, x)$ is non-negative and lower-bounds the global
predicted cumulative incidence difference
$\widehat{\mathrm{CIF}}(t, g_{\mathrm{low}}, x) - \widehat{\mathrm{CIF}}(t, g_{\mathrm{high}}, x)$
between any smaller event grade $g_{\mathrm{low}} \le g$ and any larger event grade
$g_{\mathrm{high}} \ge g + \delta_g$. -/
theorem deltaCIFg_le_diff_of_anti_grade {cifHat : ℝ → ℝ → X → ℝ} {t g deltaG gLow gHigh : ℝ}
    {x : X} (hanti : ∀ ⦃g₁ g₂ : ℝ⦄, g₁ ≤ g₂ → cifHat t g₂ x ≤ cifHat t g₁ x)
    (hdelta : 0 ≤ deltaG) (hgLow : gLow ≤ g) (hgHigh : g + deltaG ≤ gHigh) :
    0 ≤ deltaCIFg cifHat t g deltaG x ∧
      deltaCIFg cifHat t g deltaG x ≤ cifHat t gLow x - cifHat t gHigh x := by
  refine ⟨deltaCIFg_nonneg_of_anti_grade hanti hdelta, ?_⟩
  rw [deltaCIFg_def]
  exact sub_le_sub (hanti hgLow) (hanti hgHigh)

/-- Unit grade step hyperparameter $\delta_g = 1$ used for discrete integer-graded sequential events
in `Sim-Main`, `Sim-LackProg`, and `RW-TRAE` (Sections 3.2 and 3.4). -/
def discreteGradeStep : ℝ := 1

/-- Grade step hyperparameter $\delta_g = 0.01$ (1% property price change) used for continuous
threshold-based sequential events in `RW-Property` (Section 3.4). -/
noncomputable def propertyPriceGradeStep : ℝ := 0.01

theorem discreteGradeStep_def : discreteGradeStep = 1 := by rfl
theorem propertyPriceGradeStep_def : propertyPriceGradeStep = 0.01 := by rfl

/-- The discrete grade step $\delta_g = 1$ is strictly positive. -/
theorem discreteGradeStep_pos : 0 < discreteGradeStep := by
  norm_num [discreteGradeStep_def]

/-- The property-price grade step $\delta_g = 0.01$ is strictly positive. -/
theorem propertyPriceGradeStep_pos : 0 < propertyPriceGradeStep := by
  norm_num [propertyPriceGradeStep_def]

/-- Target grade $g_{i,t}$ assigned to a monitoring observation at time `t` (Section 3.2): equal to
the most severe observed grade `k` if progression has been observed by `t` (`some k`), and equal to
$0 + \delta_g = \delta_g$ if no progression from baseline has been observed by `t` (`none`). -/
def monitoringTargetGrade (deltaG : ℝ) (observedMaxGrade : Option ℝ) : ℝ :=
  match observedMaxGrade with
  | some k => k
  | none => deltaG

/-- Binary progression indicator $y_{i,t} \in \{0, 1\}$ assigned to a monitoring observation at time
`t` (Section 3.2): equal to `1` if progression to some grade `k` has been observed by `t`
(`some k`), and equal to `0` if no progression from baseline has been observed by `t` (`none`). -/
def monitoringTargetIndicator (observedMaxGrade : Option ℝ) : ℝ :=
  match observedMaxGrade with
  | some _ => 1
  | none => 0

@[simp, grind =]
theorem monitoringTargetGrade_some (deltaG k : ℝ) :
    monitoringTargetGrade deltaG (some k) = k := by
  rfl

@[simp, grind =]
theorem monitoringTargetGrade_none (deltaG : ℝ) :
    monitoringTargetGrade deltaG none = deltaG := by
  rfl

@[simp, grind =]
theorem monitoringTargetIndicator_some (k : ℝ) :
    monitoringTargetIndicator (some k) = 1 := by
  rfl

@[simp, grind =]
theorem monitoringTargetIndicator_none :
    monitoringTargetIndicator none = 0 := by
  rfl

/-- The monitoring progression indicator $y_{i,t}$ always takes value either `0` or `1`. -/
theorem monitoringTargetIndicator_eq_zero_or_one (observedMaxGrade : Option ℝ) :
    monitoringTargetIndicator observedMaxGrade = 0 ∨
      monitoringTargetIndicator observedMaxGrade = 1 := by
  cases observedMaxGrade with
  | none => exact Or.inl monitoringTargetIndicator_none
  | some k => exact Or.inr (monitoringTargetIndicator_some k)

/-- The monitoring progression indicator $y_{i,t}$ always lies in $[0, 1]$. -/
theorem monitoringTargetIndicator_mem_Icc (observedMaxGrade : Option ℝ) :
    0 ≤ monitoringTargetIndicator observedMaxGrade ∧
      monitoringTargetIndicator observedMaxGrade ≤ 1 := by
  cases observedMaxGrade <;> simp

/-- Pointwise sequential-event loss function
$\mathrm{LossDyDg}_{i,t} = -\bigl[y \log(\Delta \widehat{\mathrm{CIF}}_g) +
(1 - y) \log(1 - \widehat{\mathrm{CIF}}(t, g_{i,t}, x_i))\bigr]$ at monitoring time `t`, target
grade `g`, progression indicator `y`, grade step `deltaG`, and subject covariates `x`
(Section 3.2, Equation 3). -/
noncomputable def lossDyDg (cifHat : ℝ → ℝ → X → ℝ) (deltaG t g y : ℝ) (x : X) : ℝ :=
  -(y * Real.log (deltaCIFg cifHat t g deltaG x) + (1 - y) * Real.log (1 - cifHat t g x))

theorem lossDyDg_def (cifHat : ℝ → ℝ → X → ℝ) (deltaG t g y : ℝ) (x : X) :
    lossDyDg cifHat deltaG t g y x =
      -(y * Real.log (deltaCIFg cifHat t g deltaG x) + (1 - y) * Real.log (1 - cifHat t g x)) := by
  rfl

/-- When progression has been observed by monitoring time `t` ($y = 1$, with $g_{i,t} = k$),
$\mathrm{LossDyDg}_{i,t}$ reduces to $-\log(\Delta \widehat{\mathrm{CIF}}_g)$, penalizing small
probability gaps between the observed most severe grade $k$ and the next severity threshold
$k + \delta_g$. -/
@[simp]
theorem lossDyDg_of_progressed (cifHat : ℝ → ℝ → X → ℝ) (deltaG t g : ℝ) (x : X) :
    lossDyDg cifHat deltaG t g 1 x = -Real.log (deltaCIFg cifHat t g deltaG x) := by
  simp [lossDyDg_def]

/-- When no progression from baseline has been observed by monitoring time `t` ($y = 0$, with
$g_{i,t} = \delta_g$), $\mathrm{LossDyDg}_{i,t}$ reduces to
$-\log(1 - \widehat{\mathrm{CIF}}(t, g_{i,t}, x_i))$, penalizing large predicted cumulative
incidence for the earliest event in the sequence. -/
@[simp]
theorem lossDyDg_of_no_progression (cifHat : ℝ → ℝ → X → ℝ) (deltaG t g : ℝ) (x : X) :
    lossDyDg cifHat deltaG t g 0 x = -Real.log (1 - cifHat t g x) := by
  simp [lossDyDg_def]

/-- Evaluating `lossDyDg` on the monitoring encoding for a trajectory with observed maximum grade
`some k` by time `t` gives $-\log(\Delta \widehat{\mathrm{CIF}}_g(t, k, \delta_g, x))$. -/
theorem lossDyDg_monitoring_some (cifHat : ℝ → ℝ → X → ℝ) (deltaG t k : ℝ) (x : X) :
    lossDyDg cifHat deltaG t (monitoringTargetGrade deltaG (some k))
        (monitoringTargetIndicator (some k)) x =
      -Real.log (deltaCIFg cifHat t k deltaG x) := by
  simp

/-- Evaluating `lossDyDg` on the monitoring encoding for a trajectory with no observed progression
by time `t` (`none`) gives $-\log(1 - \widehat{\mathrm{CIF}}(t, \delta_g, x))$. -/
theorem lossDyDg_monitoring_none (cifHat : ℝ → ℝ → X → ℝ) (deltaG t : ℝ) (x : X) :
    lossDyDg cifHat deltaG t (monitoringTargetGrade deltaG none)
        (monitoringTargetIndicator none) x =
      -Real.log (1 - cifHat t deltaG x) := by
  simp

/-- Sharp branch-specific non-negativity for the progressed branch ($y = 1$): whenever
$0 < \Delta \widehat{\mathrm{CIF}}_g \le 1$, the progressed loss
$\mathrm{LossDyDg}(t, g, 1, x) = -\log(\Delta \widehat{\mathrm{CIF}}_g)$ is non-negative. -/
theorem lossDyDg_progressed_nonneg {cifHat : ℝ → ℝ → X → ℝ} {deltaG t g : ℝ} {x : X}
    (hDeltaPos : 0 < deltaCIFg cifHat t g deltaG x)
    (hDeltaLe : deltaCIFg cifHat t g deltaG x ≤ 1) :
    0 ≤ lossDyDg cifHat deltaG t g 1 x := by
  rw [lossDyDg_of_progressed, neg_nonneg]
  exact Real.log_nonpos (le_of_lt hDeltaPos) hDeltaLe

/-- Sharp branch-specific non-negativity for the unprogressed branch ($y = 0$): whenever
$0 \le \widehat{\mathrm{CIF}}(t, g, x) < 1$, the unprogressed loss
$\mathrm{LossDyDg}(t, g, 0, x) = -\log(1 - \widehat{\mathrm{CIF}}(t, g, x))$ is non-negative. -/
theorem lossDyDg_no_progression_nonneg {cifHat : ℝ → ℝ → X → ℝ} {deltaG t g : ℝ} {x : X}
    (hCifNonneg : 0 ≤ cifHat t g x) (hCifLt : cifHat t g x < 1) :
    0 ≤ lossDyDg cifHat deltaG t g 0 x := by
  rw [lossDyDg_of_no_progression, neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith)

/-- Under valid probability bounds $0 < \Delta \widehat{\mathrm{CIF}}_g \le 1$,
$0 \le \widehat{\mathrm{CIF}}(t, g, x) < 1$, and $0 \le y \le 1$, the pointwise loss
`lossDyDg` is non-negative. -/
theorem lossDyDg_nonneg {cifHat : ℝ → ℝ → X → ℝ} {deltaG t g y : ℝ} {x : X}
    (hDeltaPos : 0 < deltaCIFg cifHat t g deltaG x)
    (hDeltaLe : deltaCIFg cifHat t g deltaG x ≤ 1)
    (hCifNonneg : 0 ≤ cifHat t g x) (hCifLt : cifHat t g x < 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ lossDyDg cifHat deltaG t g y x := by
  rw [lossDyDg_def, neg_nonneg]
  have hlog1 : Real.log (deltaCIFg cifHat t g deltaG x) ≤ 0 :=
    Real.log_nonpos (le_of_lt hDeltaPos) hDeltaLe
  have hlog2 : Real.log (1 - cifHat t g x) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hy0 hlog1)
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog2)

/-- Strict antitonicity of the progressed loss branch ($y = 1$) with respect to the local grade
increment $\Delta \widehat{\mathrm{CIF}}_g > 0$: increasing the probability gap between grade $g$
and grade $g + \delta_g$ strictly decreases `lossDyDg`. -/
theorem lossDyDg_progressed_strictAnti_deltaCIFg {cifHat₁ cifHat₂ : ℝ → ℝ → X → ℝ}
    {deltaG t g : ℝ} {x : X} (hpos : 0 < deltaCIFg cifHat₁ t g deltaG x)
    (hlt : deltaCIFg cifHat₁ t g deltaG x < deltaCIFg cifHat₂ t g deltaG x) :
    lossDyDg cifHat₂ deltaG t g 1 x < lossDyDg cifHat₁ deltaG t g 1 x := by
  simp only [lossDyDg_of_progressed, neg_lt_neg_iff]
  exact Real.log_lt_log hpos hlt

/-- Strict monotonicity of the unprogressed loss branch ($y = 0$) with respect to the predicted
cumulative incidence $\widehat{\mathrm{CIF}}(t, g, x) < 1$: increasing the predicted incidence of
an event that has not yet occurred strictly increases `lossDyDg`. -/
theorem lossDyDg_no_progression_strictMono_cifHat {cifHat₁ cifHat₂ : ℝ → ℝ → X → ℝ}
    {deltaG t g : ℝ} {x : X} (hlt : cifHat₁ t g x < cifHat₂ t g x)
    (hsub : cifHat₂ t g x < 1) :
    lossDyDg cifHat₁ deltaG t g 0 x < lossDyDg cifHat₂ deltaG t g 0 x := by
  simp only [lossDyDg_of_no_progression, neg_lt_neg_iff]
  exact Real.log_lt_log (by linarith) (by linarith)

/-- A single sampled monitoring observation $(t, g_{i,t}, y_{i,t}, x_i)$ in a training batch for
`LossDyDg` (Section 3.2, line 71). -/
@[ext]
structure LossDyDgSample (X : Type*) where
  /-- Monitoring time-point $t$. -/
  t : ℝ
  /-- Target event grade $g_{i,t}$. -/
  g : ℝ
  /-- Binary progression indicator $y_{i,t} \in \{0, 1\}$. -/
  y : ℝ
  /-- Subject baseline covariate vector $x_i$. -/
  x : X

/-- Validity predicate for a `LossDyDgSample` with respect to a model `cifHat` and grade step
`deltaG`: either the sample is a progressed observation ($y = 1$) with
$0 < \Delta \widehat{\mathrm{CIF}}_g \le 1$, an unprogressed observation ($y = 0$) with
$0 \le \widehat{\mathrm{CIF}}(t, g, x) < 1$, or a soft label $y \in [0, 1]$ satisfying both
bounds. -/
def LossDyDgSample.IsValidBranch (s : LossDyDgSample X) (cifHat : ℝ → ℝ → X → ℝ)
    (deltaG : ℝ) : Prop :=
  (s.y = 1 ∧ 0 < deltaCIFg cifHat s.t s.g deltaG s.x ∧ deltaCIFg cifHat s.t s.g deltaG s.x ≤ 1) ∨
    (s.y = 0 ∧ 0 ≤ cifHat s.t s.g s.x ∧ cifHat s.t s.g s.x < 1) ∨
    (0 < deltaCIFg cifHat s.t s.g deltaG s.x ∧ deltaCIFg cifHat s.t s.g deltaG s.x ≤ 1 ∧
      0 ≤ cifHat s.t s.g s.x ∧ cifHat s.t s.g s.x < 1 ∧ 0 ≤ s.y ∧ s.y ≤ 1)

/-- The batch loss $\mathrm{LossDyDg}_{\mathrm{batch}}$ defined as the arithmetic mean of
$\mathrm{LossDyDg}_{i,t}$ across a finite batch of sampled $(i, t)$ observations
(Section 3.2, line 71). -/
noncomputable def lossDyDgBatch {ι : Type*} (cifHat : ℝ → ℝ → X → ℝ) (deltaG : ℝ)
    (batch : Finset ι) (sample : ι → LossDyDgSample X) : ℝ :=
  (batch.card : ℝ)⁻¹ *
    ∑ b ∈ batch, lossDyDg cifHat deltaG (sample b).t (sample b).g (sample b).y (sample b).x

theorem lossDyDgBatch_def {ι : Type*} (cifHat : ℝ → ℝ → X → ℝ) (deltaG : ℝ)
    (batch : Finset ι) (sample : ι → LossDyDgSample X) :
    lossDyDgBatch cifHat deltaG batch sample =
      (batch.card : ℝ)⁻¹ *
        ∑ b ∈ batch,
          lossDyDg cifHat deltaG (sample b).t (sample b).g (sample b).y (sample b).x := by
  rfl

/-- The batch loss $\mathrm{LossDyDg}_{\mathrm{batch}}$ is non-negative whenever every sample in the
batch satisfies branch-specific or joint probability validity (`IsValidBranch`). -/
theorem lossDyDgBatch_nonneg {ι : Type*} {cifHat : ℝ → ℝ → X → ℝ} {deltaG : ℝ}
    {batch : Finset ι} {sample : ι → LossDyDgSample X}
    (hvalid : ∀ b ∈ batch, (sample b).IsValidBranch cifHat deltaG) :
    0 ≤ lossDyDgBatch cifHat deltaG batch sample := by
  rw [lossDyDgBatch_def]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro b hb
  rcases hvalid b hb with ⟨hy, h1, h2⟩ | ⟨hy, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [hy]
    exact lossDyDg_progressed_nonneg h1 h2
  · rw [hy]
    exact lossDyDg_no_progression_nonneg h3 h4
  · exact lossDyDg_nonneg h1 h2 h3 h4 h5 h6

end LossDyDg

/-! ### Section 3.3 (line 100) & Section 4: Extent of Monotonicity Violation -/

section MonotonicityViolation

variable {X ι : Type*}

/-- Pointwise extent of monotonicity violation between a lower event grade `g1` and a higher event
grade `g2` at time `t` for subject covariates `x`, defined as the positive part
$\max(0, \widehat{\mathrm{CIF}}(t, g_2, x) - \widehat{\mathrm{CIF}}(t, g_1, x))$
(Section 3.3, line 100). -/
def monotonicityViolationAt (cifHat : ℝ → ℝ → X → ℝ) (t g1 g2 : ℝ) (x : X) : ℝ :=
  max 0 (cifHat t g2 x - cifHat t g1 x)

@[simp, grind =]
theorem monotonicityViolationAt_def (cifHat : ℝ → ℝ → X → ℝ) (t g1 g2 : ℝ) (x : X) :
    monotonicityViolationAt cifHat t g1 g2 x = max 0 (cifHat t g2 x - cifHat t g1 x) := by
  rfl

/-- Pointwise extent of monotonicity violation between consecutive discrete event grades $k$ and
$k + 1$ at time `t` for subject covariates `x`:
$\max(0, \widehat{\mathrm{CIF}}_{\mathrm{event}=k+1}(t, x_i) -
\widehat{\mathrm{CIF}}_{\mathrm{event}=k}(t, x_i))$ (Section 3.3, line 100). -/
def consecutiveMonotonicityViolation (cifHat : ℝ → ℝ → X → ℝ) (t k : ℝ) (x : X) : ℝ :=
  monotonicityViolationAt cifHat t k (k + 1) x

@[simp, grind =]
theorem consecutiveMonotonicityViolation_def (cifHat : ℝ → ℝ → X → ℝ) (t k : ℝ) (x : X) :
    consecutiveMonotonicityViolation cifHat t k x =
      monotonicityViolationAt cifHat t k (k + 1) x := by
  rfl

/-- The pointwise monotonicity violation between grades $g$ and $g + \delta_g$ equals the positive
part of $-\Delta \widehat{\mathrm{CIF}}_g(t, g, \delta_g, x)$. -/
theorem monotonicityViolationAt_add_eq_max_neg_deltaCIFg (cifHat : ℝ → ℝ → X → ℝ)
    (t g deltaG : ℝ) (x : X) :
    monotonicityViolationAt cifHat t g (g + deltaG) x =
      max 0 (-deltaCIFg cifHat t g deltaG x) := by
  simp [monotonicityViolationAt_def, deltaCIFg_def, neg_sub]

/-- The pointwise extent of monotonicity violation is always non-negative. -/
theorem monotonicityViolationAt_nonneg (cifHat : ℝ → ℝ → X → ℝ) (t g1 g2 : ℝ) (x : X) :
    0 ≤ monotonicityViolationAt cifHat t g1 g2 x :=
  le_max_left 0 _

/-- If `cifHat t · x` is antitone in the event grade (as guaranteed by SurvSurf), then for every
pair of event grades $g_1 \le g_2$, the pointwise extent of monotonicity violation is identically
zero. -/
theorem monotonicityViolationAt_eq_zero_of_anti_grade {cifHat : ℝ → ℝ → X → ℝ} {t g1 g2 : ℝ}
    {x : X} (hanti : ∀ ⦃k₁ k₂ : ℝ⦄, k₁ ≤ k₂ → cifHat t k₂ x ≤ cifHat t k₁ x) (hg : g1 ≤ g2) :
    monotonicityViolationAt cifHat t g1 g2 x = 0 :=
  max_eq_left (sub_nonpos.mpr (hanti hg))

/-- If `cifHat t · x` is antitone in the event grade, then the consecutive-grade monotonicity
violation between events $k$ and $k + 1$ is identically zero. -/
theorem consecutiveMonotonicityViolation_eq_zero_of_anti_grade {cifHat : ℝ → ℝ → X → ℝ}
    {t k : ℝ} {x : X} (hanti : ∀ ⦃k₁ k₂ : ℝ⦄, k₁ ≤ k₂ → cifHat t k₂ x ≤ cifHat t k₁ x) :
    consecutiveMonotonicityViolation cifHat t k x = 0 :=
  monotonicityViolationAt_eq_zero_of_anti_grade hanti (by linarith)

/-- Maximum extent of monotonicity violation across a finite evaluation grid `evalGrid` of subjects,
time-points, and ordered event grade pairs $(g_1(e), g_2(e))$ (Section 3.3, line 100). -/
def maxMonotonicityViolation (cifHat : ℝ → ℝ → X → ℝ) (evalGrid : Finset ι)
    (t g1 g2 : ι → ℝ) (x : ι → X) : ℝ :=
  evalGrid.fold max 0 (fun e ↦ monotonicityViolationAt cifHat (t e) (g1 e) (g2 e) (x e))

theorem maxMonotonicityViolation_def (cifHat : ℝ → ℝ → X → ℝ) (evalGrid : Finset ι)
    (t g1 g2 : ι → ℝ) (x : ι → X) :
    maxMonotonicityViolation cifHat evalGrid t g1 g2 x =
      evalGrid.fold max 0 (fun e ↦ monotonicityViolationAt cifHat (t e) (g1 e) (g2 e) (x e)) := by
  rfl

/-- The cohort-wide maximum extent of monotonicity violation `maxMonotonicityViolation` is always
non-negative. -/
theorem maxMonotonicityViolation_nonneg (cifHat : ℝ → ℝ → X → ℝ) (evalGrid : Finset ι)
    (t g1 g2 : ι → ℝ) (x : ι → X) :
    0 ≤ maxMonotonicityViolation cifHat evalGrid t g1 g2 x := by
  classical
  induction evalGrid using Finset.induction_on with
  | empty => simp [maxMonotonicityViolation_def]
  | @insert a s _ ih =>
    rw [maxMonotonicityViolation_def, Finset.fold_insert_idem]
    exact le_max_of_le_right ih

/-- Every pointwise monotonicity violation in the evaluation grid `evalGrid` is bounded above by
`maxMonotonicityViolation`. -/
theorem monotonicityViolationAt_le_maxMonotonicityViolation (cifHat : ℝ → ℝ → X → ℝ)
    {evalGrid : Finset ι} (t g1 g2 : ι → ℝ) (x : ι → X) {e : ι} (he : e ∈ evalGrid) :
    monotonicityViolationAt cifHat (t e) (g1 e) (g2 e) (x e) ≤
      maxMonotonicityViolation cifHat evalGrid t g1 g2 x := by
  rw [maxMonotonicityViolation_def, Finset.le_fold_max]
  exact Or.inr ⟨e, he, le_rfl⟩

/-- When `cifHat` is antitone in the event grade at every evaluation point in `evalGrid` (as
guaranteed for SurvSurf in Section 3.1 and Appendix A.1), the cohort-wide maximum extent of
monotonicity violation is identically zero (Section 3.3, line 100 and Section 4, line 17). -/
theorem maxMonotonicityViolation_eq_zero_of_anti_grade {cifHat : ℝ → ℝ → X → ℝ}
    {evalGrid : Finset ι} {t g1 g2 : ι → ℝ} {x : ι → X}
    (hanti : ∀ e ∈ evalGrid, ∀ ⦃k₁ k₂ : ℝ⦄,
      k₁ ≤ k₂ → cifHat (t e) k₂ (x e) ≤ cifHat (t e) k₁ (x e))
    (hg : ∀ e ∈ evalGrid, g1 e ≤ g2 e) :
    maxMonotonicityViolation cifHat evalGrid t g1 g2 x = 0 := by
  apply le_antisymm
  · rw [maxMonotonicityViolation_def, Finset.fold_max_le]
    refine ⟨le_rfl, fun e he ↦ ?_⟩
    rw [monotonicityViolationAt_eq_zero_of_anti_grade (hanti e he) (hg e he)]
  · exact maxMonotonicityViolation_nonneg cifHat evalGrid t g1 g2 x

end MonotonicityViolation

/-! ### Direct Specializations and Non-Vacuity Witnesses for SurvSurf -/

section SurvSurfEvaluationGuarantees

variable {d0 : ℕ} {ι : Type*}

/-- For any non-negative SurvSurf network `net`, monitoring time $t \ge 0$, and grade step
$\delta_g \ge 0$, the local grade increment $\Delta \widehat{\mathrm{CIF}}_g$ of `survSurfCIF net`
is non-negative and bounded above by the global cumulative incidence difference
$\widehat{\mathrm{CIF}}(t, g_{\mathrm{low}}, z_0) -
\widehat{\mathrm{CIF}}(t, g_{\mathrm{high}}, z_0)$ for every earlier grade $g_{\mathrm{low}} \le g$
and later grade $g_{\mathrm{high}} \ge g + \delta_g$. -/
theorem survSurfCIF_deltaCIFg_le_diff {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t g deltaG gLow gHigh : ℝ} (ht : 0 ≤ t) (hdelta : 0 ≤ deltaG) (hLow : gLow ≤ g)
    (hHigh : g + deltaG ≤ gHigh) (z0 : Fin d0 → ℝ) :
    0 ≤ deltaCIFg (survSurfCIF net) t g deltaG z0 ∧
      deltaCIFg (survSurfCIF net) t g deltaG z0 ≤
        survSurfCIF net t gLow z0 - survSurfCIF net t gHigh z0 :=
  deltaCIFg_le_diff_of_anti_grade (survSurfCIF_anti_grade hnet ht z0) hdelta hLow hHigh

/-- For any non-negative SurvSurf network with strictly positive output-layer interaction weights
$\gamma_{k_{\max},0}, M_{k_{\max},0}^{\mathrm{time}}, M_{k_{\max},0}^{\mathrm{grade}} > 0$,
monitoring time $t > 0$, and positive grade step $\delta_g > 0$, the local grade increment
$\Delta \widehat{\mathrm{CIF}}_g$ is strictly positive and strictly less than `1`. -/
theorem survSurfCIF_deltaCIFg_pos_of_outLayer_pos {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    (hγ : 0 < net.outLayer.gamma 0) (hmT : 0 < net.outLayer.mTime 0)
    (hmG : 0 < net.outLayer.mGrade 0) {t g deltaG : ℝ} (ht : 0 < t) (hdelta : 0 < deltaG)
    (z0 : Fin d0 → ℝ) :
    0 < deltaCIFg (survSurfCIF net) t g deltaG z0 ∧
      deltaCIFg (survSurfCIF net) t g deltaG z0 < 1 := by
  refine ⟨deltaCIFg_pos_of_strictAnti_grade
      (survSurfCIF_strictAnti_grade_of_outLayer_pos hnet hγ hmT hmG ht z0) hdelta, ?_⟩
  exact lt_of_le_of_lt
    (deltaCIFg_le_cifHat (survSurfCIF_nonneg hnet (le_of_lt ht) (g + deltaG) z0))
    (survSurfCIF_lt_one net t g z0)

/-- Non-vacuity witness on the 4-layer 32-feature benchmark architecture `survSurfSimFourLayerNet`:
for any monitoring time $t > 0$, event grade $g$, positive grade step $\delta_g > 0$, and input
features $z_0$, the local grade increment satisfies $0 < \Delta \widehat{\mathrm{CIF}}_g < 1$ and
both branches (`y = 1` progressed and `y = 0` unprogressed) of `lossDyDg` are well-defined and
non-negative. -/
theorem survSurfSimFourLayerNet_lossDyDg_witness {t deltaG : ℝ} (ht : 0 < t) (hdelta : 0 < deltaG)
    (g : ℝ) (z0 : Fin 32 → ℝ) :
    0 < deltaCIFg (survSurfCIF survSurfSimFourLayerNet) t g deltaG z0 ∧
      deltaCIFg (survSurfCIF survSurfSimFourLayerNet) t g deltaG z0 < 1 ∧
      0 ≤ lossDyDg (survSurfCIF survSurfSimFourLayerNet) deltaG t g 1 z0 ∧
      0 ≤ lossDyDg (survSurfCIF survSurfSimFourLayerNet) deltaG t g 0 z0 := by
  have hstrict := (survSurfSimFourLayerNet_cif_guarantees g z0).2.2.2.2.2 ht
  have hpos : 0 < deltaCIFg (survSurfCIF survSurfSimFourLayerNet) t g deltaG z0 :=
    deltaCIFg_pos_of_strictAnti_grade hstrict hdelta
  have hNonneg := survSurfCIF_nonneg survSurfSimFourLayerNet_isNonneg (le_of_lt ht) g z0
  have hNonnegNext :=
    survSurfCIF_nonneg survSurfSimFourLayerNet_isNonneg (le_of_lt ht) (g + deltaG) z0
  have hLtOne := survSurfCIF_lt_one survSurfSimFourLayerNet t g z0
  have hDeltaLtOne : deltaCIFg (survSurfCIF survSurfSimFourLayerNet) t g deltaG z0 < 1 :=
    lt_of_le_of_lt (deltaCIFg_le_cifHat hNonnegNext) hLtOne
  exact ⟨hpos, hDeltaLtOne,
    lossDyDg_progressed_nonneg hpos (le_of_lt hDeltaLtOne),
    lossDyDg_no_progression_nonneg hNonneg hLtOne⟩

/-- Non-vacuity witness on the 4-layer 52-feature real-world architecture
`survSurfRealWorldFourLayerNet`: for any monitoring time $t > 0$, event grade $g$, positive grade
step $\delta_g > 0$, and input features $z_0$, the local grade increment satisfies
$0 < \Delta \widehat{\mathrm{CIF}}_g < 1$ and both branches of `lossDyDg` are non-negative. -/
theorem survSurfRealWorldFourLayerNet_lossDyDg_witness {t deltaG : ℝ} (ht : 0 < t)
    (hdelta : 0 < deltaG) (g : ℝ) (z0 : Fin 52 → ℝ) :
    0 < deltaCIFg (survSurfCIF survSurfRealWorldFourLayerNet) t g deltaG z0 ∧
      deltaCIFg (survSurfCIF survSurfRealWorldFourLayerNet) t g deltaG z0 < 1 ∧
      0 ≤ lossDyDg (survSurfCIF survSurfRealWorldFourLayerNet) deltaG t g 1 z0 ∧
      0 ≤ lossDyDg (survSurfCIF survSurfRealWorldFourLayerNet) deltaG t g 0 z0 := by
  have hstrict := (survSurfRealWorldFourLayerNet_cif_guarantees g z0).2.2.2.2.2 ht
  have hpos : 0 < deltaCIFg (survSurfCIF survSurfRealWorldFourLayerNet) t g deltaG z0 :=
    deltaCIFg_pos_of_strictAnti_grade hstrict hdelta
  have hNonneg := survSurfCIF_nonneg survSurfRealWorldFourLayerNet_isNonneg (le_of_lt ht) g z0
  have hNonnegNext :=
    survSurfCIF_nonneg survSurfRealWorldFourLayerNet_isNonneg (le_of_lt ht) (g + deltaG) z0
  have hLtOne := survSurfCIF_lt_one survSurfRealWorldFourLayerNet t g z0
  have hDeltaLtOne : deltaCIFg (survSurfCIF survSurfRealWorldFourLayerNet) t g deltaG z0 < 1 :=
    lt_of_le_of_lt (deltaCIFg_le_cifHat hNonnegNext) hLtOne
  exact ⟨hpos, hDeltaLtOne,
    lossDyDg_progressed_nonneg hpos (le_of_lt hDeltaLtOne),
    lossDyDg_no_progression_nonneg hNonneg hLtOne⟩

/-- For any non-negative SurvSurf network `net`, monitoring time $t \ge 0$, and ordered event grades
$g_1 \le g_2$, the pointwise extent of monotonicity violation of `survSurfCIF net` is identically
zero. -/
theorem survSurfCIF_monotonicityViolationAt_eq_zero {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {t g1 g2 : ℝ} (ht : 0 ≤ t) (hg : g1 ≤ g2) (z0 : Fin d0 → ℝ) :
    monotonicityViolationAt (survSurfCIF net) t g1 g2 z0 = 0 :=
  monotonicityViolationAt_eq_zero_of_anti_grade (survSurfCIF_anti_grade hnet ht z0) hg

/-- For any non-negative SurvSurf network `net` and any finite evaluation grid `evalGrid` with
non-negative monitoring times $t(e) \ge 0$ and ordered event grades $g_1(e) \le g_2(e)$, the
cohort-wide maximum extent of monotonicity violation of `survSurfCIF net` is identically zero. -/
theorem survSurfCIF_maxMonotonicityViolation_eq_zero {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {evalGrid : Finset ι} {t g1 g2 : ι → ℝ} {z0 : ι → Fin d0 → ℝ}
    (ht : ∀ e ∈ evalGrid, 0 ≤ t e) (hg : ∀ e ∈ evalGrid, g1 e ≤ g2 e) :
    maxMonotonicityViolation (survSurfCIF net) evalGrid t g1 g2 z0 = 0 :=
  maxMonotonicityViolation_eq_zero_of_anti_grade
    (fun e he ↦ survSurfCIF_anti_grade hnet (ht e he) (z0 e)) hg

end SurvSurfEvaluationGuarantees

end Papers.arxiv_2504_04997
