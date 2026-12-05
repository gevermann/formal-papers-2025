module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_17178.TemporalDefs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relaxed Step-Ratio Constraint, Two-Step Splitting Bound, and Cubic Nonuniform Mesh

This module establishes the relaxed step-ratio root theory and positivity of the two-variable
dissipation factor (`arXiv:2508.17178v1`, Section 2), the universal lower bound
$\rho^*(\alpha) > \overline{\rho} = 4.7476114$, small-$\alpha$ divergence, and implicit
derivative formula for $\rho^*(\alpha)$, the two-step quadratic splitting lower bound for the
modified L2 Caputo decomposition, and the step-ratio and graded-step properties of the cubic
nonuniform temporal mesh (Section 5.1), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.splittingTheta_num_pos`,
  `Papers.arxiv_2508_17178.stepRatioAuxQ2_one_pos`,
  `Papers.arxiv_2508_17178.tendsto_stepRatioAuxQ2_atTop`,
  `Papers.arxiv_2508_17178.existsUnique_stepRatioStar`,
  `Papers.arxiv_2508_17178.one_lt_stepRatioStar`,
  `Papers.arxiv_2508_17178.stepRatioAuxQ2_stepRatioStar`,
  `Papers.arxiv_2508_17178.stepRatioAuxQ2_pos_iff`,
  `Papers.arxiv_2508_17178.stepRatioAuxQ2_nonneg_iff`: existence, uniqueness, and sign
  characterizations of the critical step-ratio root $\rho^*(\alpha) > 1$.
* `Papers.arxiv_2508_17178.stepRatioAuxQ2_rhoBar_pos`,
  `Papers.arxiv_2508_17178.rhoBar_lt_stepRatioStar`,
  `Papers.arxiv_2508_17178.tendsto_stepRatioStar_zero_right`,
  `Papers.arxiv_2508_17178.continuousOn_stepRatioStar`,
  `Papers.arxiv_2508_17178.hasDerivAt_stepRatioStar_quot`,
  `Papers.arxiv_2508_17178.deriv_stepRatioStar_eq_quot`,
  `Papers.arxiv_2508_17178.hasDerivAt_stepRatioStar`,
  `Papers.arxiv_2508_17178.deriv_stepRatioStar`: universal lower bound
  $\overline{\rho} < \rho^*(\alpha)$ on $(0, 1)$, divergence $\rho^*(\alpha) \to +\infty$ as
  $\alpha \to 0^+$, continuity, and implicit derivative identities in terms of
  $q_3(\rho^*(\alpha), \alpha)$.
* `Papers.arxiv_2508_17178.strictAntiOn_stepRatioQ_left`,
  `Papers.arxiv_2508_17178.strictAntiOn_stepRatioQ_right`,
  `Papers.arxiv_2508_17178.stepRatioQ_pos_of_le`,
  `Papers.arxiv_2508_17178.stepRatioQ_pos_of_lt`: monotonicity and strict positivity of
  $q(z, y, \alpha)$ for $1 \le z, y \le \rho^*(\alpha)$.
* `Papers.arxiv_2508_17178.two_step_splitting_lower_bound`,
  `Papers.arxiv_2508_17178.two_step_splitting_lower_bound_of_ratio_le`: two-step L2 splitting
  lower bound via Young's inequality.
* `Papers.arxiv_2508_17178.cubicTemporalMesh_ratio_eq`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh_ratio_bounds`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh_maxStep_eq`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh_maxStep_bounds`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh_step_one_le`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh_step_one_le_maxStep_pow`: step-ratio bounds and
  graded step-size estimates for the cubic nonuniform temporal mesh.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Le.2.2}` (L392--432): unique root $\rho^*(\alpha)$ of $q_2(\rho, \alpha) = 0$ and
    positivity of $q(z, y, \alpha)$ for $1 \le z, y < \rho^*(\alpha)$.
  * `\label{Re.1}` (L434--459): implicit derivative of $\rho^*(\alpha)$, small-$\alpha$
    asymptotics $\rho^*(\alpha) \to +\infty$, and universal lower bound
    $\rho^*(\alpha) > \overline{\rho} = 4.7476114$.
  * `\label{Le.2.3}` (L461--499): two-step quadratic lower bound for the leading L2 terms.
  * Section 5.1 (L1117--1125): cubic nonuniform temporal mesh properties.

## Formalization Notes

All theorem and lemma statements formalized in this module hold without modification. In the
proof of `\label{Le.2.2}` (L430--431), because $\theta(\alpha)$ is defined with denominator
$1 + \overline{\rho}$ rather than $1 + \rho^*(\alpha)$, the boundary value $q(\rho^*, \rho^*,
\alpha)$ is strictly positive rather than equal to $0$, which follows from the inequality
$\overline{\rho} < \rho^*(\alpha)$ established in `\label{Re.1}`.
-/

public section

namespace Papers.arxiv_2508_17178

open Filter Set Topology

/-! ### 1. Critical Step-Ratio Root $\rho^*(\alpha)$ -/

private lemma hasDerivAt_auxTwoPow (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (-s) * s + 1 / 2 - s)
      ((2 : ℝ) ^ (-t) * (1 - t * Real.log 2) - 1) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (-s))
      (Real.log 2 * (-1) * (2 : ℝ) ^ (-t)) t :=
    HasDerivAt.const_rpow (by positivity) (hasDerivAt_id' t).fun_neg
  exact (((h2.fun_mul (hasDerivAt_id' t)).fun_add (hasDerivAt_const t (1 / 2 : ℝ))).fun_sub
    (hasDerivAt_id' t)).congr_deriv (by ring)

private lemma two_rpow_neg_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (2 : ℝ) ^ (-α) * α + 1 / 2 - α := by
  let f : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t) * t + 1 / 2 - t
  have hf_anti : StrictAntiOn f (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t _ ↦ (hasDerivAt_auxTwoPow t).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_auxTwoPow t).deriv]
    have hpow_pos : 0 < (2 : ℝ) ^ (-t) := by positivity
    have hpow_lt : (2 : ℝ) ^ (-t) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ht.1)
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hfac_pos : 0 < 1 - t * Real.log 2 := by nlinarith [ht.2]
    have hfac_lt : 1 - t * Real.log 2 < 1 := by nlinarith [ht.1]
    nlinarith
  have h1 : f 1 = 0 := by simp only [f]; norm_num
  have hlt : f 1 < f α := hf_anti ⟨hα0.le, hα1.le⟩ ⟨by norm_num, le_rfl⟩ hα1
  rw [h1] at hlt; exact hlt

/-- Strict positivity of the auxiliary numerator $2^{1-\alpha}\alpha^2 + \alpha - 2\alpha^2 > 0$
appearing in `splittingTheta` for $\alpha \in (0, 1)$. -/
theorem splittingTheta_num_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2 := by
  have hpow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  have hfac : (2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2 =
      2 * α * ((2 : ℝ) ^ (-α) * α + 1 / 2 - α) := by rw [hpow]; ring
  rw [hfac]
  exact mul_pos (by positivity) (two_rpow_neg_mul_pos hα0 hα1)

/-- Strict positivity of $q_2(1, \alpha) > 0$ for $\alpha \in (0, 1)$. -/
theorem stepRatioAuxQ2_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stepRatioAuxQ2 1 α := by
  rw [stepRatioAuxQ2_def, Real.one_rpow]
  linarith [two_rpow_neg_mul_pos hα0 hα1, (by positivity : 0 < (2 : ℝ) / α)]

private noncomputable def stepRatioStatPt (α : ℝ) : ℝ :=
  ((1 + 1 / α) / (2 - α / 2)) ^ (1 / (1 - α / 2))

private lemma one_lt_stepRatioStatPt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 < stepRatioStatPt α := by
  have h1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
  exact Real.one_lt_rpow ((one_lt_div (by linarith)).mpr (by linarith))
    (one_div_pos.mpr (by linarith))

private lemma hasDerivAt_stepRatioAuxQ2_left {ρ α : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ stepRatioAuxQ2 r α) (1 / α + 1 - (2 - α / 2) * ρ ^ (1 - α / 2)) ρ := by
  have h_eq : (fun r ↦ stepRatioAuxQ2 r α) =
      fun r ↦ (1 + r) / α + r - r ^ (2 - α / 2) + (2 : ℝ) ^ (-α) * α + 1 / 2 - α := by
    ext r; exact stepRatioAuxQ2_def r α
  rw [h_eq]
  have hlin : HasDerivAt (fun r : ℝ ↦ (1 + r) / α + r) (1 / α + 1) ρ :=
    ((((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)).div_const α).fun_add
      (hasDerivAt_id' ρ)).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (2 - α / 2)) ((2 - α / 2) * ρ ^ (1 - α / 2)) ρ :=
    (Real.hasDerivAt_rpow_const (p := 2 - α / 2) (Or.inl hρ.ne')).congr_deriv
      (by congr 2; ring)
  exact ((((hlin.fun_sub hrpow).fun_add (hasDerivAt_const ρ ((2 : ℝ) ^ (-α) * α))).fun_add
    (hasDerivAt_const ρ (1 / 2 : ℝ))).fun_sub (hasDerivAt_const ρ α)).congr_deriv (by ring)

private lemma stepRatioStatPt_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (stepRatioStatPt α) ^ (1 - α / 2) = (1 + 1 / α) / (2 - α / 2) := by
  have hexp_pos : 0 < 1 - α / 2 := by linarith
  have hbase_pos : 0 < (1 + 1 / α) / (2 - α / 2) := div_pos (by positivity) (by linarith)
  rw [stepRatioStatPt, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hexp_pos.ne',
    Real.rpow_one]

private lemma stepRatioAuxQ2_deriv_neg_of_gt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : stepRatioStatPt α < r) :
    1 + 1 / α < (2 - α / 2) * r ^ (1 - α / 2) := by
  have hg1 : 1 < stepRatioStatPt α := one_lt_stepRatioStatPt hα0 hα1
  have hpow_gt : (1 + 1 / α) / (2 - α / 2) < r ^ (1 - α / 2) := by
    rw [← stepRatioStatPt_rpow hα0 hα1]
    exact Real.rpow_lt_rpow (by linarith) hr (by linarith)
  have hcoef_pos : 0 < 2 - α / 2 := by linarith
  have := mul_lt_mul_of_pos_left hpow_gt hcoef_pos
  rwa [mul_div_cancel₀ _ hcoef_pos.ne'] at this

private lemma strictMonoOn_stepRatioAuxQ2_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (fun r ↦ stepRatioAuxQ2 r α) (Icc 1 (stepRatioStatPt α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r hr ↦
    (hasDerivAt_stepRatioAuxQ2_left (by linarith [hr.1])).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro r hr
  have hr_pos : 0 < r := by linarith [hr.1]
  rw [(hasDerivAt_stepRatioAuxQ2_left hr_pos).deriv]
  have hpow_lt : r ^ (1 - α / 2) < (1 + 1 / α) / (2 - α / 2) := by
    rw [← stepRatioStatPt_rpow hα0 hα1]
    exact Real.rpow_lt_rpow hr_pos.le hr.2 (by linarith)
  have hcoef_pos : 0 < 2 - α / 2 := by linarith
  have hmul := mul_lt_mul_of_pos_left hpow_lt hcoef_pos
  rw [mul_div_cancel₀ _ hcoef_pos.ne'] at hmul
  linarith

private lemma strictAntiOn_stepRatioAuxQ2_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun r ↦ stepRatioAuxQ2 r α) (Ici (stepRatioStatPt α)) := by
  have hg1 : 1 < stepRatioStatPt α := one_lt_stepRatioStatPt hα0 hα1
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun r hr ↦ (hasDerivAt_stepRatioAuxQ2_left
    (by linarith [mem_Ici.mp hr])).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro r hr
  rw [mem_Ioi] at hr
  rw [(hasDerivAt_stepRatioAuxQ2_left (by linarith)).deriv]
  linarith [stepRatioAuxQ2_deriv_neg_of_gt hα0 hα1 hr]

/-- Divergence $q_2(\rho, \alpha) \to -\infty$ as $\rho \to +\infty$ for $\alpha < 1$. -/
theorem tendsto_stepRatioAuxQ2_atTop {α : ℝ} (hα1 : α < 1) :
    Tendsto (fun r ↦ stepRatioAuxQ2 r α) atTop atBot := by
  have h1 : Tendsto (fun r : ℝ ↦ -(r ^ (1 - α / 2)) + (1 + 1 / α)) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_rpow_atTop (by linarith))).atBot_add tendsto_const_nhds
  have h2 : Tendsto (fun r : ℝ ↦ r * (-(r ^ (1 - α / 2)) + (1 + 1 / α)) +
      (1 / α + (2 : ℝ) ^ (-α) * α + 1 / 2 - α)) atTop atBot :=
    (tendsto_id.atTop_mul_atBot₀ h1).atBot_add tendsto_const_nhds
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [stepRatioAuxQ2_def]
  have hrpow : r * r ^ (1 - α / 2) = r ^ (2 - α / 2) := by
    rw [← Real.rpow_one_add' hr.le (by linarith)]; congr 1; ring
  linarith [show (1 + r) / α = 1 / α + r * (1 / α) by ring]

private lemma exists_root_gt_statPt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ r : ℝ, stepRatioStatPt α < r ∧ stepRatioAuxQ2 r α = 0 := by
  set g := stepRatioStatPt α
  have hg1 : 1 < g := one_lt_stepRatioStatPt hα0 hα1
  have hqg : 0 < stepRatioAuxQ2 g α := (stepRatioAuxQ2_one_pos hα0 hα1).trans
    (strictMonoOn_stepRatioAuxQ2_Icc hα0 hα1 ⟨le_rfl, hg1.le⟩ ⟨hg1.le, le_rfl⟩ hg1)
  have hev := (tendsto_stepRatioAuxQ2_atTop hα1).eventually (eventually_lt_atBot 0)
  obtain ⟨R, hR⟩ := (hev.and (eventually_gt_atTop g)).exists
  have hcont : ContinuousOn (fun r ↦ stepRatioAuxQ2 r α) (Icc g R) :=
    fun r hr ↦
      (hasDerivAt_stepRatioAuxQ2_left (by linarith [hr.1])).continuousAt.continuousWithinAt
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hR.2.le hcont ⟨hR.1.le, hqg.le⟩
  exact ⟨r, lt_of_le_of_ne hr_mem.1 (fun h_eq ↦ by rw [← h_eq] at hr_eq; linarith), hr_eq⟩

private lemma stepRatioStar_spec_aux {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stepRatioStatPt α < stepRatioStar α ∧
      stepRatioAuxQ2 (stepRatioStar α) α = 0 ∧
      ∀ ρ : ℝ, 1 ≤ ρ → (stepRatioAuxQ2 ρ α ≤ 0 ↔ stepRatioStar α ≤ ρ) := by
  obtain ⟨r, hgr, hr0⟩ := exists_root_gt_statPt hα0 hα1
  have hg1 : 1 < stepRatioStatPt α := one_lt_stepRatioStatPt hα0 hα1
  have h1r : 1 < r := hg1.trans hgr
  have hiff : ∀ ρ : ℝ, 1 ≤ ρ → (stepRatioAuxQ2 ρ α ≤ 0 ↔ r ≤ ρ) := by
    intro ρ hρ1
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      by_cases hρg : ρ ≤ stepRatioStatPt α
      · have hq1 := stepRatioAuxQ2_one_pos hα0 hα1
        rcases eq_or_lt_of_le hρ1 with rfl | hρ1_lt
        · linarith
        · linarith [strictMonoOn_stepRatioAuxQ2_Icc hα0 hα1 ⟨le_rfl, hg1.le⟩ ⟨hρ1, hρg⟩ hρ1_lt]
      · push Not at hρg
        linarith [strictAntiOn_stepRatioAuxQ2_Ici hα0 hα1 hρg.le hgr.le hlt]
    · intro hrρ
      rcases eq_or_lt_of_le hrρ with rfl | hrρ_lt
      · exact hr0.le
      · linarith [strictAntiOn_stepRatioAuxQ2_Ici hα0 hα1 hgr.le (hgr.le.trans hrρ) hrρ_lt]
  have hset : {ρ : ℝ | 1 < ρ ∧ stepRatioAuxQ2 ρ α ≤ 0} = Ici r := by
    ext ρ
    simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨hρ1, hle⟩ ↦ (hiff ρ hρ1.le).mp hle,
      fun hrρ ↦ ⟨h1r.trans_le hrρ, (hiff ρ (h1r.trans_le hrρ).le).mpr hrρ⟩⟩
  have hstar : stepRatioStar α = r := by rw [stepRatioStar_def, hset, csInf_Ici]
  rw [hstar]
  exact ⟨hgr, hr0, hiff⟩

/-- The critical step-ratio root satisfies $\rho^*(\alpha) > 1$ for every $\alpha \in (0, 1)$. -/
theorem one_lt_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 < stepRatioStar α :=
  (one_lt_stepRatioStatPt hα0 hα1).trans (stepRatioStar_spec_aux hα0 hα1).1

/-- The critical step-ratio $\rho^*(\alpha)$ satisfies $q_2(\rho^*(\alpha), \alpha) = 0$ for
every $\alpha \in (0, 1)$. -/
theorem stepRatioAuxQ2_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stepRatioAuxQ2 (stepRatioStar α) α = 0 :=
  (stepRatioStar_spec_aux hα0 hα1).2.1

/-- Nonnegativity characterization $0 \le q_2(\rho, \alpha) \iff \rho \le \rho^*(\alpha)$ on
$[1, \infty)$ for $\alpha \in (0, 1)$. -/
theorem stepRatioAuxQ2_nonneg_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    0 ≤ stepRatioAuxQ2 ρ α ↔ ρ ≤ stepRatioStar α := by
  obtain ⟨hgr, hr0, hiff⟩ := stepRatioStar_spec_aux hα0 hα1
  constructor
  · intro h0
    by_contra hlt; push Not at hlt
    linarith [strictAntiOn_stepRatioAuxQ2_Ici hα0 hα1 hgr.le (hgr.le.trans hlt.le) hlt]
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hr0.ge
    · by_contra hneg; push Not at hneg
      linarith [(hiff ρ hρ).mp hneg.le]

/-- Strict positivity characterization $0 < q_2(\rho, \alpha) \iff \rho < \rho^*(\alpha)$ on
$[1, \infty)$ for $\alpha \in (0, 1)$. -/
theorem stepRatioAuxQ2_pos_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    0 < stepRatioAuxQ2 ρ α ↔ ρ < stepRatioStar α := by
  rw [← not_iff_not]; push Not
  exact (stepRatioStar_spec_aux hα0 hα1).2.2 ρ hρ

/-- Unique existence of the root $\rho > 1$ of $q_2(\rho, \alpha) = 0$ for $\alpha \in (0, 1)$. -/
theorem existsUnique_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! ρ : ℝ, 1 < ρ ∧ stepRatioAuxQ2 ρ α = 0 := by
  refine ⟨stepRatioStar α, ⟨one_lt_stepRatioStar hα0 hα1, stepRatioAuxQ2_stepRatioStar hα0 hα1⟩,
    fun ρ ⟨hρ1, hρ0⟩ ↦ le_antisymm
      ((stepRatioAuxQ2_nonneg_iff hα0 hα1 hρ1.le).mp hρ0.ge)
      (((stepRatioStar_spec_aux hα0 hα1).2.2 ρ hρ1.le).mp hρ0.le)⟩

/-! ### 2. Universal Lower Bound $\overline{\rho} < \rho^*(\alpha)$ and Implicit Derivative -/

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hnonneg t ht

private lemma abs_exp_sub_sum_le {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ n * ((n + 1 : ℝ) / (n.factorial * n : ℝ)) := by
  have h := Complex.exp_bound (show ‖(x : ℂ)‖ ≤ 1 by simpa using hx) hn
  have hcast : (((Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) =
      Complex.exp x - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  rw [← hcast, Complex.norm_real, Complex.norm_real] at h
  simpa [Real.norm_eq_abs, div_eq_mul_inv] using h

private lemma exp_ten_interval {x y lo hi : ℝ} (hx : |x| ≤ 1)
    (hlo : lo ≤ ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ) -
      |x| ^ 10 * ((11 : ℝ) / (Nat.factorial 10 * 10 : ℝ))) (hy : |y| ≤ 1)
    (hhi : ∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ) +
      |y| ^ 10 * ((11 : ℝ) / (Nat.factorial 10 * 10 : ℝ)) ≤ hi) {z : ℝ}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    lo ≤ Real.exp z ∧ Real.exp z ≤ hi := by
  have hbx := abs_le.mp (abs_exp_sub_sum_le hx (n := 10) (by decide))
  have hby := abs_le.mp (abs_exp_sub_sum_le hy (n := 10) (by decide))
  exact ⟨(by linarith : lo ≤ Real.exp x).trans (Real.exp_le_exp.mpr hxz),
    (Real.exp_le_exp.mpr hzy).trans (by linarith : Real.exp y ≤ hi)⟩

private lemma log_rhoBar_half_bounds :
    (778820813 : ℝ) / 1000000000 < Real.log rhoBar / 2 ∧
      Real.log rhoBar / 2 < (778820815 : ℝ) / 1000000000 := by
  let u : ℝ := (261943 : ℝ) / 24000000
  let S5 : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range 5, t ^ (k + 1) / (k + 1 : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by norm_num [u]
  have hg_deriv : ∀ t < (1 : ℝ),
      HasDerivAt (fun s ↦ -Real.log (1 - s) - S5 s) (t ^ 5 / (1 - t)) t := by
    intro t ht
    have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
      exact (hsub.log (sub_ne_zero.mpr ht.ne')).fun_neg.congr_deriv (by ring)
    have hpoly : HasDerivAt S5 (1 + t + t ^ 2 + t ^ 3 + t ^ 4) t := by
      have hS5 : S5 = fun s ↦ s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4 + s ^ 5 / 5 := by
        ext s; simp [S5, Finset.sum_range_succ]; ring
      rw [hS5]
      exact (((((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)).fun_add ((hasDerivAt_pow 4 t).div_const 4)).fun_add
        ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by ring)
    refine (hlog.fun_sub hpoly).congr_deriv ?_
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [hne]; ring
  have hlo_log : S5 u ≤ -Real.log (1 - u) := by
    let g := fun s ↦ -Real.log (1 - s) - S5 s
    have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (f := g) (a := 0) (b := u)
      (fun t ht ↦ hg_deriv t (ht.2.trans_lt hu1))
      (fun t ht ↦ div_nonneg (pow_nonneg ht.1.le 5) (sub_nonneg.mpr (ht.2.trans hu1).le))
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have h0 : g 0 = 0 := by simp [g, S5]
    rw [h0] at hle; dsimp only [g] at hle; linarith
  have hhi_log : -Real.log (1 - u) ≤ S5 u + u ^ 6 / (6 * (1 - u)) := by
    let h := fun s ↦ s ^ 6 / (6 * (1 - u)) - (-Real.log (1 - s) - S5 s)
    have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (f := h)
      (f' := fun t ↦ t ^ 5 / (1 - u) - t ^ 5 / (1 - t)) (a := 0) (b := u)
      (fun t ht ↦ by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 6 / (6 * (1 - u))) (t ^ 5 / (1 - u)) t :=
          ((hasDerivAt_pow 6 t).div_const (6 * (1 - u))).congr_deriv (by ring)
        exact hp.fun_sub (hg_deriv t (ht.2.trans_lt hu1)))
      (fun t ht ↦ sub_nonneg.mpr
        (div_le_div_of_nonneg_left (pow_nonneg ht.1.le 5) (by linarith) (by linarith [ht.2])))
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have h0 : h 0 = 0 := by simp [h, S5]
    rw [h0] at hle; dsimp only [h] at hle; linarith
  have hdecomp : rhoBar = ((8 : ℝ) * 3 / 5) * (1 - u) := by rw [rhoBar_def]; norm_num [u]
  have hlog_eq : Real.log rhoBar =
      3 * Real.log 2 + Real.log 3 - Real.log 5 + Real.log (1 - u) := by
    rw [hdecomp, Real.log_mul (by norm_num) (by linarith),
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    ring
  have hl2a := Real.log_two_gt_d9; have hl2b := Real.log_two_lt_d9
  have hl3a := Real.log_three_gt_d9; have hl3b := Real.log_three_lt_d9
  have hl5a := Real.log_five_gt_d9; have hl5b := Real.log_five_lt_d9
  simp only [S5, Finset.sum_range_succ, Finset.sum_range_zero, u] at hlo_log hhi_log
  rw [hlog_eq]
  constructor <;> linarith

private noncomputable def auxPolyP (α : ℝ) : ℝ :=
  (1 + rhoBar) + (rhoBar + 1 / 2) * α - α ^ 2 +
    α ^ 2 * Real.exp (-Real.log 2 * α) -
    rhoBar ^ 2 * α * Real.exp (-(Real.log rhoBar / 2) * α)

private noncomputable def auxPolyP1 (α : ℝ) : ℝ :=
  (rhoBar + 1 / 2) - 2 * α +
    (2 * α - Real.log 2 * α ^ 2) * Real.exp (-Real.log 2 * α) -
    rhoBar ^ 2 * (1 - (Real.log rhoBar / 2) * α) * Real.exp (-(Real.log rhoBar / 2) * α)

private noncomputable def auxPolyP2 (α : ℝ) : ℝ :=
  -2 + (2 - 4 * Real.log 2 * α + (Real.log 2 * α) ^ 2) * Real.exp (-Real.log 2 * α) +
    rhoBar ^ 2 * (Real.log rhoBar / 2) * (2 - (Real.log rhoBar / 2) * α) *
      Real.exp (-(Real.log rhoBar / 2) * α)

private lemma hasDerivAt_exp_neg_mul (c α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * α)) α :=
  (((hasDerivAt_id' α).const_mul (-c)).exp).congr_deriv (by ring)

private lemma hasDerivAt_auxPolyP (α : ℝ) : HasDerivAt auxPolyP (auxPolyP1 α) α := by
  let c := Real.log rhoBar / 2
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + rhoBar) + (rhoBar + 1 / 2) * t - t ^ 2)
      ((rhoBar + 1 / 2) - 2 * α) α :=
    ((((hasDerivAt_const α (1 + rhoBar)).fun_add
      ((hasDerivAt_id' α).const_mul (rhoBar + 1 / 2))).fun_sub
      (hasDerivAt_pow 2 α))).congr_deriv (by ring)
  have h2 := ((hasDerivAt_pow 2 α).fun_mul (hasDerivAt_exp_neg_mul (Real.log 2) α)).congr_deriv
    (show 2 * α ^ (2 - 1) * Real.exp (-Real.log 2 * α) +
        α ^ 2 * (-Real.log 2 * Real.exp (-Real.log 2 * α)) =
      (2 * α - Real.log 2 * α ^ 2) * Real.exp (-Real.log 2 * α) by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ rhoBar ^ 2 * t * Real.exp (-c * t))
      (rhoBar ^ 2 * (1 - c * α) * Real.exp (-c * α)) α :=
    (((hasDerivAt_id' α).const_mul (rhoBar ^ 2)).fun_mul (hasDerivAt_exp_neg_mul c α)).congr_deriv
      (by ring)
  exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by dsimp only [auxPolyP1, c])

private lemma hasDerivAt_auxPolyP1 (α : ℝ) : HasDerivAt auxPolyP1 (auxPolyP2 α) α := by
  let c := Real.log rhoBar / 2
  have h1 : HasDerivAt (fun t : ℝ ↦ (rhoBar + 1 / 2) - 2 * t) (-2) α :=
    ((hasDerivAt_const α (rhoBar + 1 / 2)).fun_sub
      ((hasDerivAt_id' α).const_mul 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * t - Real.log 2 * t ^ 2) * Real.exp (-Real.log 2 * t))
      ((2 - 4 * Real.log 2 * α + (Real.log 2 * α) ^ 2) * Real.exp (-Real.log 2 * α)) α :=
    ((((hasDerivAt_id' α).const_mul 2).fun_sub
      ((hasDerivAt_pow 2 α).const_mul (Real.log 2))).fun_mul
        (hasDerivAt_exp_neg_mul (Real.log 2) α)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ rhoBar ^ 2 * (1 - c * t) * Real.exp (-c * t))
      (-(rhoBar ^ 2 * c * (2 - c * α) * Real.exp (-c * α))) α :=
    ((((hasDerivAt_const α (1 : ℝ)).fun_sub
      ((hasDerivAt_id' α).const_mul c)).const_mul (rhoBar ^ 2)).fun_mul
        (hasDerivAt_exp_neg_mul c α)).congr_deriv (by ring)
  exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by simp only [auxPolyP2, c]; ring)

private lemma six_le_auxPolyP2 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    6 ≤ auxPolyP2 α := by
  obtain ⟨hc_lo, hc_hi⟩ := log_rhoBar_half_bounds
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have he2_pos : 0 < Real.exp (-Real.log 2 * α) := Real.exp_pos _
  have he2_le : Real.exp (-Real.log 2 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hquad : (-4 / 5 : ℝ) ≤ 2 - 4 * Real.log 2 * α + (Real.log 2 * α) ^ 2 := by
    nlinarith [sq_nonneg (Real.log 2 * α)]
  have hterm2 : (-4 / 5 : ℝ) ≤
      (2 - 4 * Real.log 2 * α + (Real.log 2 * α) ^ 2) * Real.exp (-Real.log 2 * α) := by
    nlinarith
  have hexp_c_lo : (44 / 100 : ℝ) ≤ Real.exp (-(Real.log rhoBar / 2) * α) := by
    have hbd := abs_le.mp
      (abs_exp_sub_sum_le (x := (-4 / 5 : ℝ)) (by norm_num) (n := 6) (by decide))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
    norm_num at hbd
    exact (by linarith : (44 / 100 : ℝ) ≤ Real.exp (-4 / 5 : ℝ)).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  have hr2 : (45 / 2 : ℝ) ≤ rhoBar ^ 2 := by rw [rhoBar_def]; norm_num
  have hterm3 : 9 ≤ rhoBar ^ 2 * (Real.log rhoBar / 2) * (2 - (Real.log rhoBar / 2) * α) *
      Real.exp (-(Real.log rhoBar / 2) * α) := by
    have hp1 := mul_le_mul hr2 (by linarith : (77 / 100 : ℝ) ≤ Real.log rhoBar / 2)
      (by positivity) (by positivity)
    have hp2 := mul_le_mul hp1 (by nlinarith : (6 / 5 : ℝ) ≤ 2 - (Real.log rhoBar / 2) * α)
      (by positivity) (by positivity)
    linarith [mul_le_mul hp2 hexp_c_lo (by positivity) (by positivity)]
  simp only [auxPolyP2]; linarith

private lemma auxPolyP_at_pivot :
    (2 : ℝ) / 10 ^ 8 < auxPolyP ((822653 : ℝ) / 1000000) ∧
      |auxPolyP1 ((822653 : ℝ) / 1000000)| < (1 : ℝ) / 10 ^ 5 := by
  set α₀ : ℝ := (822653 : ℝ) / 1000000
  obtain ⟨hc_lo, hc_hi⟩ := log_rhoBar_half_bounds
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  obtain ⟨he2_lo, he2_hi⟩ := exp_ten_interval
    (x := (-570219608 : ℝ) / 10 ^ 9) (y := (-570219607 : ℝ) / 10 ^ 9)
    (lo := (565401256 : ℝ) / 10 ^ 9) (hi := (565401271 : ℝ) / 10 ^ 9)
    (z := -Real.log 2 * α₀) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [α₀]; linarith) (by simp only [α₀]; linarith)
  obtain ⟨hec_lo, hec_hi⟩ := exp_ten_interval
    (x := (-640699280 : ℝ) / 10 ^ 9) (y := (-640699276 : ℝ) / 10 ^ 9)
    (lo := (526923820 : ℝ) / 10 ^ 9) (hi := (526923831 : ℝ) / 10 ^ 9)
    (z := -(Real.log rhoBar / 2) * α₀) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [α₀]; linarith) (by simp only [α₀]; linarith)
  constructor
  · simp only [auxPolyP, rhoBar_def, α₀] at *; nlinarith
  · rw [abs_lt]
    have hfac2_lo : 2 * α₀ - (693147181 / 10 ^ 9 : ℝ) * α₀ ^ 2 ≤
        2 * α₀ - Real.log 2 * α₀ ^ 2 := by simp only [α₀]; linarith
    have hfac2_hi : 2 * α₀ - Real.log 2 * α₀ ^ 2 ≤
        2 * α₀ - (693147180 / 10 ^ 9 : ℝ) * α₀ ^ 2 := by simp only [α₀]; linarith
    have hfacc_lo : 1 - (778820815 / 10 ^ 9 : ℝ) * α₀ ≤
        1 - (Real.log rhoBar / 2) * α₀ := by simp only [α₀]; linarith
    have hfacc_hi : 1 - (Real.log rhoBar / 2) * α₀ ≤
        1 - (778820813 / 10 ^ 9 : ℝ) * α₀ := by simp only [α₀]; linarith
    have hp2_lo := mul_le_mul hfac2_lo he2_lo (by norm_num) (le_trans (by norm_num [α₀]) hfac2_lo)
    have hp2_hi := mul_le_mul hfac2_hi he2_hi (Real.exp_nonneg _) (by norm_num [α₀])
    have hpc_lo := mul_le_mul hfacc_lo hec_lo (by norm_num) (le_trans (by norm_num [α₀]) hfacc_lo)
    have hpc_hi := mul_le_mul hfacc_hi hec_hi (Real.exp_nonneg _) (by norm_num [α₀])
    simp only [auxPolyP1, rhoBar_def, α₀] at *
    constructor <;> linarith

/-- Universal strict positivity $q_2(\overline{\rho}, \alpha) > 0$ at
$\overline{\rho} = 4.7476114$ for every $\alpha \in (0, 1)$. -/
theorem stepRatioAuxQ2_rhoBar_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stepRatioAuxQ2 rhoBar α := by
  set α₀ : ℝ := (822653 : ℝ) / 1000000
  let R : ℝ → ℝ := fun t ↦
    auxPolyP t - (auxPolyP α₀ + auxPolyP1 α₀ * (t - α₀) + 3 * (t - α₀) ^ 2)
  let R1 : ℝ → ℝ := fun t ↦ auxPolyP1 t - auxPolyP1 α₀ - 6 * (t - α₀)
  have hR_deriv : ∀ t, HasDerivAt R (R1 t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - α₀) 1 t :=
      ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t α₀)).congr_deriv (by ring)
    have hq := ((hasDerivAt_const t (auxPolyP α₀)).fun_add
      (hsub.const_mul (auxPolyP1 α₀))).fun_add ((hsub.pow 2).const_mul 3)
    exact ((hasDerivAt_auxPolyP t).fun_sub hq).congr_deriv (by simp only [R1]; ring)
  have hR1_deriv : ∀ t, HasDerivAt R1 (auxPolyP2 t - 6) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ 6 * (s - α₀)) 6 t :=
      (((hasDerivAt_id' t).fun_sub (hasDerivAt_const t α₀)).const_mul 6).congr_deriv (by ring)
    exact (((hasDerivAt_auxPolyP1 t).fun_sub (hasDerivAt_const t (auxPolyP1 α₀))).fun_sub
      hsub).congr_deriv (by ring)
  have hR1_mono : MonotoneOn R1 (Icc 0 1) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg (fun t _ ↦ hR1_deriv t)
      (fun t ht ↦ by linarith [six_le_auxPolyP2 ht.1.le ht.2.le])
  have hR1_zero : R1 α₀ = 0 := by simp [R1]
  have hR_zero : R α₀ = 0 := by simp [R]
  have hα₀_mem : α₀ ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [α₀], by norm_num [α₀]⟩
  have hR_nonneg : 0 ≤ R α := by
    rcases le_total α α₀ with hle | hge
    · have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 0) (b := α₀)
        (fun t _ ↦ (hR_deriv t).fun_neg)
        (fun t ht ↦ by linarith [hR1_mono ⟨ht.1.le, ht.2.le.trans hα₀_mem.2⟩ hα₀_mem ht.2.le])
      have := hmono ⟨hα0.le, hle⟩ ⟨hα₀_mem.1, le_rfl⟩ hle
      dsimp at this; linarith
    · have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg (a := α₀) (b := 1)
        (fun t _ ↦ hR_deriv t)
        (fun t ht ↦ by linarith [hR1_mono hα₀_mem ⟨hα₀_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le])
      linarith [hmono ⟨le_rfl, hα₀_mem.2⟩ ⟨hge, hα1.le⟩ hge]
  obtain ⟨hP0, hP1⟩ := auxPolyP_at_pivot
  have hP1_sq : (auxPolyP1 α₀) ^ 2 < ((1 : ℝ) / 10 ^ 5) ^ 2 :=
    sq_lt_sq.mpr (by simpa using hP1)
  have hsq_nonneg : 0 ≤ 3 * (α - α₀ + auxPolyP1 α₀ / 6) ^ 2 := by positivity
  have hP_pos : 0 < auxPolyP α := by dsimp only [R] at hR_nonneg; nlinarith
  have hP_eq : auxPolyP α = α * stepRatioAuxQ2 rhoBar α := by
    have hr_pos : 0 < rhoBar := by rw [rhoBar_def]; positivity
    have he2 : Real.exp (-Real.log 2 * α) = (2 : ℝ) ^ (-α) := by
      rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    have her : Real.exp (-(Real.log rhoBar / 2) * α) = rhoBar ^ (-(α / 2)) := by
      rw [Real.rpow_def_of_pos hr_pos]; congr 1; ring
    have hrpow : rhoBar ^ (2 - α / 2) = rhoBar ^ 2 * rhoBar ^ (-(α / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_two]
    simp only [auxPolyP, stepRatioAuxQ2_def, he2, her, hrpow]
    field_simp [hα0.ne']; ring
  exact pos_of_mul_pos_right (hP_eq ▸ hP_pos) hα0.le

/-- Universal step-ratio lower bound $\overline{\rho} = 4.7476114 < \rho^*(\alpha)$ for every
$\alpha \in (0, 1)$. -/
theorem rhoBar_lt_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rhoBar < stepRatioStar α :=
  (stepRatioAuxQ2_pos_iff hα0 hα1 (by rw [rhoBar_def]; norm_num)).mp
    (stepRatioAuxQ2_rhoBar_pos hα0 hα1)

/-- Divergence $\rho^*(\alpha) \to +\infty$ as $\alpha \to 0^+$. -/
theorem tendsto_stepRatioStar_zero_right :
    Tendsto stepRatioStar (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro B
  let R : ℝ := max B 2
  have hR2 : 2 ≤ R := le_max_right B 2
  have hBR : B ≤ R := le_max_left B 2
  let δ : ℝ := min (1 / 2) ((1 + R) / (1 + R ^ 2))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ)] with α hα
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2.trans_le (min_le_left _ _ |>.trans (by norm_num))
  have hα_bd : α < (1 + R) / (1 + R ^ 2) := hα.2.trans_le (min_le_right _ _)
  have hrpow : R ^ (2 - α / 2) ≤ R ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_two R)
  have hdiv : 1 + R ^ 2 < (1 + R) / α := by
    rw [lt_div_iff₀ hα0]
    have := mul_lt_mul_of_pos_left hα_bd (show 0 < 1 + R ^ 2 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hq2_pos : 0 < stepRatioAuxQ2 R α := by
    rw [stepRatioAuxQ2_def]; linarith [two_rpow_neg_mul_pos hα0 hα1]
  exact hBR.trans ((stepRatioAuxQ2_pos_iff hα0 hα1 (by linarith)).mp hq2_pos).le

private lemma continuousAt_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousAt stepRatioStar α := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set r₀ := stepRatioStar α
  have hr₀1 : 1 < r₀ := one_lt_stepRatioStar hα0 hα1
  set η : ℝ := min (ε / 2) ((r₀ - 1) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  have hlo1 : 1 < r₀ - η := by linarith [min_le_right (ε / 2) ((r₀ - 1) / 2)]
  have hq_lo : 0 < stepRatioAuxQ2 (r₀ - η) α :=
    (stepRatioAuxQ2_pos_iff hα0 hα1 hlo1.le).mpr (by linarith)
  have hq_hi : stepRatioAuxQ2 (r₀ + η) α < 0 := by
    have hnot : ¬ 0 ≤ stepRatioAuxQ2 (r₀ + η) α := by
      rw [stepRatioAuxQ2_nonneg_iff hα0 hα1 (by linarith)]; linarith
    linarith
  have hcont_a : ∀ r : ℝ, 0 < r → ContinuousAt (fun a ↦ stepRatioAuxQ2 r a) α := fun r hr ↦ by
    have h_eq : (fun a ↦ stepRatioAuxQ2 r a) =
        fun a ↦ (1 + r) / a + r - Real.exp (Real.log r * (2 - a / 2)) +
          Real.exp (Real.log 2 * (-a)) * a + 1 / 2 - a := by
      ext a
      rw [stepRatioAuxQ2_def, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos (by positivity)]
    rw [h_eq]
    have hne : α ≠ 0 := hα0.ne'
    fun_prop (disch := assumption)
  have hev1 := (hcont_a (r₀ - η) (by linarith)).eventually (Ioi_mem_nhds hq_lo)
  have hev2 := (hcont_a (r₀ + η) (by linarith)).eventually (Iio_mem_nhds hq_hi)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hev1.and (hev2.and (Ioo_mem_nhds hα0 hα1)))
  refine ⟨δ, hδ_pos, fun {a} ha ↦ ?_⟩
  obtain ⟨h1, h2, ha0, ha1⟩ := hδ ha
  have h_gt : r₀ - η < stepRatioStar a := (stepRatioAuxQ2_pos_iff ha0 ha1 hlo1.le).mp h1
  have h_lt : stepRatioStar a < r₀ + η := by
    by_contra hge; push Not at hge
    linarith [(stepRatioAuxQ2_nonneg_iff ha0 ha1 (by linarith)).mpr hge]
  rw [Real.dist_eq, abs_lt]
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  constructor <;> linarith

/-- Continuity of the critical step-ratio $\rho^*(\alpha)$ on $(0, 1)$. -/
theorem continuousOn_stepRatioStar : ContinuousOn stepRatioStar (Ioo 0 1) :=
  fun _ hα ↦ (continuousAt_stepRatioStar hα.1 hα.2).continuousWithinAt

private lemma hasDerivAt_implicit_of_continuousAt {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x₀ a b : ℝ}
    (hcont : ContinuousAt φ x₀)
    (hzero : ∀ᶠ x in 𝓝 x₀, F x (φ x) = F x₀ (φ x₀))
    (hfderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, φ x₀))
    (hb : b ≠ 0) :
    HasDerivAt φ (-a / b) x₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set L := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx_cont : ContinuousAt (fun h : ℝ ↦ x₀ + h) 0 := by fun_prop
  have hx : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by simpa using hx_cont.tendsto
  have hmap : Tendsto (fun h : ℝ ↦ (x₀ + h, φ (x₀ + h))) (𝓝 0) (𝓝 (x₀, φ x₀)) :=
    hx.prodMk_nhds (hcont.tendsto.comp hx)
  have hcomp_o : (fun h : ℝ ↦ F (x₀ + h) (φ (x₀ + h)) - F x₀ (φ x₀) -
      (a * h + b * (φ (x₀ + h) - φ x₀))) =o[𝓝 0]
      fun h : ℝ ↦ (h, φ (x₀ + h) - φ x₀) :=
    (hfderiv.isLittleO.comp_tendsto hmap).congr' (Eventually.of_forall fun h ↦ by simp [L])
      (Eventually.of_forall fun h ↦ by ext <;> simp)
  have hlin_o : (fun h : ℝ ↦ a * h + b * (φ (x₀ + h) - φ x₀)) =o[𝓝 0]
      fun h : ℝ ↦ (h, φ (x₀ + h) - φ x₀) := by
    have hneg : (fun h : ℝ ↦ -(a * h + b * (φ (x₀ + h) - φ x₀))) =o[𝓝 0]
        fun h : ℝ ↦ (h, φ (x₀ + h) - φ x₀) := by
      refine hcomp_o.congr' ?_ EventuallyEq.rfl
      filter_upwards [hx.eventually hzero] with h hh; simp [hh]
    simpa using hneg.neg_left
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hbigO : (fun h : ℝ ↦ (h, φ (x₀ + h) - φ x₀)) =O[𝓝 0] fun h : ℝ ↦ h := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + (2 * |a| + |b|) / |b|, ?_⟩
    filter_upwards [hlin_o.bound (by positivity : 0 < |b| / 2)] with h hh
    rw [Prod.norm_def] at hh ⊢
    simp only [Real.norm_eq_abs] at hh ⊢
    have htri : |b| * |φ (x₀ + h) - φ x₀| - |a| * |h| ≤ |a * h + b * (φ (x₀ + h) - φ x₀)| := by
      simpa [abs_mul, sub_eq_add_neg, add_comm] using
        abs_sub_abs_le_abs_sub (b * (φ (x₀ + h) - φ x₀)) (-(a * h))
    have hmax := max_le_add_of_nonneg (abs_nonneg h) (abs_nonneg (φ (x₀ + h) - φ x₀))
    have hdy' : |φ (x₀ + h) - φ x₀| ≤ ((2 * |a| + |b|) / |b|) * |h| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]; nlinarith
    have h1 : |h| ≤ (1 + (2 * |a| + |b|) / |b|) * |h| := by
      linarith [show 0 ≤ ((2 * |a| + |b|) / |b|) * |h| by positivity]
    exact max_le h1 (hdy'.trans (by linarith [abs_nonneg h]))
  refine ((hlin_o.trans_isBigO hbigO).const_mul_left (1 / b)).congr'
    (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [smul_eq_mul]
  have h1 : h * (-a / b) * b = -a * h := by rw [mul_assoc, div_mul_cancel₀ _ hb]; ring
  rw [one_div_mul_eq_div, div_eq_iff hb]; linarith

/-- Differentiability and direct implicit-function quotient formula for $\rho^*(\alpha)$ on
$(0, 1)$. -/
theorem hasDerivAt_stepRatioStar_quot {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt stepRatioStar
      (((stepRatioStar α) ^ (2 - α / 2) / 2 * Real.log (stepRatioStar α) -
          (1 + stepRatioStar α) / α ^ 2 + (2 : ℝ) ^ (-α) -
          (2 : ℝ) ^ (-α) * α * Real.log 2 - 1) /
        ((2 - α / 2) * (stepRatioStar α) ^ (1 - α / 2) - 1 / α - 1)) α := by
  set r₀ := stepRatioStar α
  have hgr : stepRatioStatPt α < r₀ := (stepRatioStar_spec_aux hα0 hα1).1
  have hr₀_pos : 0 < r₀ := by linarith [one_lt_stepRatioStatPt hα0 hα1]
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2) * p.1⁻¹)
      ((-(1 + r₀) / α ^ 2) • fst + (1 / α) • snd) (α, r₀) := by
    have hnum := (hasFDerivAt_const (1 : ℝ) (α, r₀)).fun_add snd.hasFDerivAt
    have hinv := (hasDerivAt_inv hα0.ne').comp_hasFDerivAt (α, r₀) fst.hasFDerivAt
    refine (hnum.fun_mul hinv).congr_fderiv ?_
    ext <;> simp [fst, snd]; field_simp [hα0.ne']; ring
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ (2 - p.1 / 2))
      ((-(r₀ ^ (2 - α / 2) * Real.log r₀) / 2) • fst +
        ((2 - α / 2) * r₀ ^ (1 - α / 2)) • snd) (α, r₀) := by
    have hexp_1d : HasDerivAt (fun s : ℝ ↦ 2 - s / 2) (-1 / 2) α :=
      ((hasDerivAt_const α (2 : ℝ)).fun_sub
        ((hasDerivAt_id' α).div_const 2)).congr_deriv (by ring)
    refine (snd.hasFDerivAt.rpow (hexp_1d.comp_hasFDerivAt (α, r₀) fst.hasFDerivAt)
      hr₀_pos).congr_fderiv ?_
    have hexp_sub : (2 : ℝ) - α / 2 - 1 = 1 - α / 2 := by ring
    ext <;> simp [fst, snd, hexp_sub]; ring
  have hf3 := (hasDerivAt_auxTwoPow (α, r₀).1).comp_hasFDerivAt (α, r₀) fst.hasFDerivAt
  set A : ℝ := -(1 + r₀) / α ^ 2 + r₀ ^ (2 - α / 2) * Real.log r₀ / 2 +
    (2 : ℝ) ^ (-α) - (2 : ℝ) ^ (-α) * α * Real.log 2 - 1
  set B : ℝ := 1 / α + 1 - (2 - α / 2) * r₀ ^ (1 - α / 2)
  have hf_all : HasFDerivAt (fun p : ℝ × ℝ ↦ stepRatioAuxQ2 p.2 p.1)
      (A • fst + B • snd) (α, r₀) := by
    have h_eq : (fun p : ℝ × ℝ ↦ stepRatioAuxQ2 p.2 p.1) =
        fun p ↦ (((1 + p.2) * p.1⁻¹ + p.2) - p.2 ^ (2 - p.1 / 2)) +
          ((fun s : ℝ ↦ (2 : ℝ) ^ (-s) * s + 1 / 2 - s) ∘ Prod.fst) p := by
      ext p; rw [stepRatioAuxQ2_def, div_eq_mul_inv]; dsimp; ring
    rw [h_eq]
    refine (((hf1.fun_add snd.hasFDerivAt).fun_sub hf2).fun_add hf3).congr_fderiv ?_
    ext <;> simp [A, B, fst, snd]; ring
  have hB_neg : B < 0 := by simp only [B]; linarith [stepRatioAuxQ2_deriv_neg_of_gt hα0 hα1 hgr]
  have hzero : ∀ᶠ a in 𝓝 α, stepRatioAuxQ2 (stepRatioStar a) a = stepRatioAuxQ2 r₀ α := by
    filter_upwards [Ioo_mem_nhds hα0 hα1] with a ha
    rw [stepRatioAuxQ2_stepRatioStar ha.1 ha.2, stepRatioAuxQ2_stepRatioStar hα0 hα1]
  refine (hasDerivAt_implicit_of_continuousAt (F := fun a r ↦ stepRatioAuxQ2 r a)
    (continuousAt_stepRatioStar hα0 hα1) hzero hf_all hB_neg.ne).congr_deriv ?_
  dsimp only [A, B]; rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- Direct quotient formula for $\mathrm{d}\rho^*(\alpha)/\mathrm{d}\alpha$ on $(0, 1)$. -/
theorem deriv_stepRatioStar_eq_quot {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    deriv stepRatioStar α =
      ((stepRatioStar α) ^ (2 - α / 2) / 2 * Real.log (stepRatioStar α) -
          (1 + stepRatioStar α) / α ^ 2 + (2 : ℝ) ^ (-α) -
          (2 : ℝ) ^ (-α) * α * Real.log 2 - 1) /
        ((2 - α / 2) * (stepRatioStar α) ^ (1 - α / 2) - 1 / α - 1) :=
  (hasDerivAt_stepRatioStar_quot hα0 hα1).deriv

/-- Differentiability and exact implicit derivative formula for $\rho^*(\alpha)$ in terms of
`stepRatioAuxQ3` for $\alpha \in (0, 1)$. -/
theorem hasDerivAt_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt stepRatioStar
      ((stepRatioStar α) ^ (2 - α / 2) * stepRatioAuxQ3 (stepRatioStar α) α /
        ((4 - α) * α * (stepRatioStar α) ^ (1 - α / 2) - 2 - 2 * α)) α := by
  refine (hasDerivAt_stepRatioStar_quot hα0 hα1).congr_deriv ?_
  set r₀ := stepRatioStar α
  have hgr : stepRatioStatPt α < r₀ := (stepRatioStar_spec_aux hα0 hα1).1
  have hr₀_pos : 0 < r₀ := by linarith [one_lt_stepRatioStatPt hα0 hα1]
  have hr₀_eq : stepRatioAuxQ2 r₀ α = 0 := stepRatioAuxQ2_stepRatioStar hα0 hα1
  rw [stepRatioAuxQ2_def] at hr₀_eq
  have hden_q3 : 1 + r₀ + α * r₀ + (2 : ℝ) ^ (-α) * α ^ 2 + α / 2 - α ^ 2 =
      α * r₀ ^ (2 - α / 2) := by
    have := congr_arg (α * ·) hr₀_eq
    simp only [mul_zero] at this
    linarith [show α * ((1 + r₀) / α) = 1 + r₀ from mul_div_cancel₀ _ hα0.ne']
  set D := (2 - α / 2) * r₀ ^ (1 - α / 2) - 1 / α - 1
  have hD_pos : 0 < D := by simp only [D]; linarith [stepRatioAuxQ2_deriv_neg_of_gt hα0 hα1 hgr]
  have hden_main_eq : (4 - α) * α * r₀ ^ (1 - α / 2) - 2 - 2 * α = 2 * α * D := by
    simp only [D]; field_simp [hα0.ne']; ring
  rw [stepRatioAuxQ3_def, hden_q3, hden_main_eq]
  set p2 := r₀ ^ (2 - α / 2)
  have hp2_ne : p2 ≠ 0 := (by positivity : 0 < p2).ne'
  rw [div_eq_div_iff hD_pos.ne' (mul_ne_zero (by positivity) hD_pos.ne')]
  field_simp [hα0.ne', hp2_ne]; ring

/-- Implicit derivative identity for $\mathrm{d}\rho^*(\alpha)/\mathrm{d}\alpha$ in terms of
$q_3(\rho^*(\alpha), \alpha)$ for $\alpha \in (0, 1)$. -/
theorem deriv_stepRatioStar {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    deriv stepRatioStar α =
      (stepRatioStar α) ^ (2 - α / 2) * stepRatioAuxQ3 (stepRatioStar α) α /
        ((4 - α) * α * (stepRatioStar α) ^ (1 - α / 2) - 2 - 2 * α) :=
  (hasDerivAt_stepRatioStar hα0 hα1).deriv

/-! ### 3. Monotonicity and Strict Positivity of $q(z, y, \alpha)$ -/

/-- Strict decrease of $q(z, y, \alpha)$ in its first variable $z$ on $[1, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem strictAntiOn_stepRatioQ_left {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (y : ℝ) :
    StrictAntiOn (fun z ↦ stepRatioQ z y α) (Ici 1) := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun x ↦ stepRatioQ x y α)
      (α * (4 - (4 - α) * z ^ (1 - α / 2) - (2 - α) * z ^ (2 - α / 2)) /
        (2 * (1 + z) ^ 2)) z := by
    intro z hz
    have h_eq : (fun x ↦ stepRatioQ x y α) =
        fun x ↦ 2 * splittingTheta α * (2 - α) +
          (2 * α * x - α * x ^ (2 - α / 2)) / (1 + x) -
          (α * y ^ (2 - α / 2)) / (1 + y) := by
      ext x; exact stepRatioQ_def x y α
    rw [h_eq]
    have hr : HasDerivAt (fun x : ℝ ↦ x ^ (2 - α / 2)) ((2 - α / 2) * z ^ (1 - α / 2)) z := by
      refine (Real.hasDerivAt_rpow_const (p := 2 - α / 2) (Or.inl hz.ne')).congr_deriv ?_
      congr 2; ring
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * α * x - α * x ^ (2 - α / 2))
        (2 * α - α * ((2 - α / 2) * z ^ (1 - α / 2))) z :=
      (((hasDerivAt_id' z).const_mul (2 * α)).fun_sub (hr.const_mul α)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id' z)).congr_deriv (by ring)
    have h1z : 1 + z ≠ 0 := by linarith
    have hquot := hnum.fun_div hden h1z
    refine (((hasDerivAt_const z (2 * splittingTheta α * (2 - α))).fun_add hquot).fun_sub
      (hasDerivAt_const z ((α * y ^ (2 - α / 2)) / (1 + y)))).congr_deriv ?_
    set p1 := z ^ (1 - α / 2)
    set p2 := z ^ (2 - α / 2)
    have hpow : z * p1 = p2 := by
      simp only [p1, p2]
      rw [← Real.rpow_one_add' hz.le (by linarith)]
      congr 1; ring
    rw [← hpow]
    field_simp [h1z]
    ring
  have hcont : ContinuousOn (fun x ↦ stepRatioQ x y α) (Ici 1) :=
    fun z hz ↦ (hd z (by linarith [mem_Ici.mp hz])).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) hcont ?_
  rw [interior_Ici]
  intro z hz
  rw [mem_Ioi] at hz
  rw [(hd z (by linarith)).deriv]
  have hp1 : 1 ≤ z ^ (1 - α / 2) := Real.one_le_rpow hz.le (by linarith)
  have hp2 : 1 ≤ z ^ (2 - α / 2) := Real.one_le_rpow hz.le (by linarith)
  have hnum_neg : 4 - (4 - α) * z ^ (1 - α / 2) - (2 - α) * z ^ (2 - α / 2) < 0 := by
    have h4 : 4 - α ≤ (4 - α) * z ^ (1 - α / 2) := le_mul_of_one_le_right (by linarith) hp1
    have h2 : 2 - α ≤ (2 - α) * z ^ (2 - α / 2) := le_mul_of_one_le_right (by linarith) hp2
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 hnum_neg) (by positivity)

/-- Strict decrease of $q(z, y, \alpha)$ in its second variable $y$ on $(0, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem strictAntiOn_stepRatioQ_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    StrictAntiOn (fun y ↦ stepRatioQ z y α) (Ioi 0) := by
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun x ↦ stepRatioQ z x α)
      (α * y ^ (1 - α / 2) * (α - 4 - (2 - α) * y) / (2 * (1 + y) ^ 2)) y := by
    intro y hy
    have h_eq : (fun x ↦ stepRatioQ z x α) =
        fun x ↦ (2 * splittingTheta α * (2 - α) +
          (2 * α * z - α * z ^ (2 - α / 2)) / (1 + z)) -
          (α * x ^ (2 - α / 2)) / (1 + x) := by
      ext x; exact stepRatioQ_def z x α
    rw [h_eq]
    have hr : HasDerivAt (fun x : ℝ ↦ x ^ (2 - α / 2)) ((2 - α / 2) * y ^ (1 - α / 2)) y := by
      refine (Real.hasDerivAt_rpow_const (p := 2 - α / 2) (Or.inl hy.ne')).congr_deriv ?_
      congr 2; ring
    have hnum := hr.const_mul α
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 y :=
      ((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)).congr_deriv (by ring)
    have h1y : 1 + y ≠ 0 := by linarith
    refine ((hasDerivAt_const y _).fun_sub (hnum.fun_div hden h1y)).congr_deriv ?_
    set p1 := y ^ (1 - α / 2)
    set p2 := y ^ (2 - α / 2)
    have hpow : y * p1 = p2 := by
      simp only [p1, p2]
      rw [← Real.rpow_one_add' hy.le (by linarith)]
      congr 1; ring
    rw [← hpow]
    field_simp [h1y]
    ring
  have hcont : ContinuousOn (fun x ↦ stepRatioQ z x α) (Ioi 0) :=
    fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro y hy
  rw [mem_Ioi] at hy
  rw [(hd y hy).deriv]
  have hy_pow : 0 < α * y ^ (1 - α / 2) := by positivity
  have hfac_neg : α - 4 - (2 - α) * y < 0 := by nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy_pow hfac_neg) (by positivity)

private lemma stepRatioQ_diag_eq {r α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : -1 < r) :
    stepRatioQ r r α =
      (2 * α / (1 + r)) * stepRatioAuxQ2 r α +
        ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) * (1 / (1 + rhoBar) - 1 / (1 + r)) := by
  have h2α : 2 - α ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have h1rb : 1 + rhoBar ≠ 0 := by rw [rhoBar_def]; norm_num
  have hpow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  rw [stepRatioQ_def, splittingTheta_def, stepRatioAuxQ2_def, hpow]
  field_simp [h2α, h1r, h1rb, hα0.ne']
  ring

/-- Strict positivity $q(z, y, \alpha) > 0$ on the closed box $1 \le z, y \le \rho^*(\alpha)$
for $\alpha \in (0, 1)$. -/
theorem stepRatioQ_pos_of_le {z y α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz1 : 1 ≤ z) (hz2 : z ≤ stepRatioStar α) (hy1 : 1 ≤ y) (hy2 : y ≤ stepRatioStar α) :
    0 < stepRatioQ z y α := by
  set r₀ := stepRatioStar α
  have hr₀1 : 1 < r₀ := one_lt_stepRatioStar hα0 hα1
  have hrb_lt : rhoBar < r₀ := rhoBar_lt_stepRatioStar hα0 hα1
  have hrb_pos : 0 < 1 + rhoBar := by rw [rhoBar_def]; positivity
  have hdiag_pos : 0 < stepRatioQ r₀ r₀ α := by
    rw [stepRatioQ_diag_eq hα0 hα1 (by linarith), stepRatioAuxQ2_stepRatioStar hα0 hα1, mul_zero,
      zero_add]
    refine mul_pos (splittingTheta_num_pos hα0 hα1) (sub_pos.mpr ?_)
    exact one_div_lt_one_div_of_lt hrb_pos (by linarith)
  have hstep1 : stepRatioQ r₀ r₀ α ≤ stepRatioQ r₀ y α :=
    (strictAntiOn_stepRatioQ_right hα0 hα1 r₀).antitoneOn (by linarith : (0 : ℝ) < y)
      (by linarith : (0 : ℝ) < r₀) hy2
  have hstep2 : stepRatioQ r₀ y α ≤ stepRatioQ z y α :=
    (strictAntiOn_stepRatioQ_left hα0 hα1 y).antitoneOn hz1 hr₀1.le hz2
  exact hdiag_pos.trans_le (hstep1.trans hstep2)

/-- Strict positivity $q(z, y, \alpha) > 0$ for $1 \le z < \rho^*(\alpha)$ and
$1 \le y < \rho^*(\alpha)$ with $\alpha \in (0, 1)$. -/
theorem stepRatioQ_pos_of_lt {z y α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz1 : 1 ≤ z) (hz2 : z < stepRatioStar α) (hy1 : 1 ≤ y) (hy2 : y < stepRatioStar α) :
    0 < stepRatioQ z y α :=
  stepRatioQ_pos_of_le hα0 hα1 hz1 hz2.le hy1 hy2.le

/-! ### 4. Two-Step L2 Splitting Quadratic Lower Bound -/

section TwoStepSplitting

variable {N : ℕ} {T : ℝ}

private lemma kernelC_zero_eq (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    kernelC M α n 0 = (2 - α) / (M.step n ^ α * Real.Gamma (3 - α)) := by
  have hn0 : 0 < n := by omega
  have htau_pos : 0 < M.step n := M.step_pos hn
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 2 - α := by linarith
  have hgam2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hgam3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2α.ne']
  rw [kernelC_def]
  simp only [hn0, ↓reduceIte, Nat.sub_zero, sub_self, Real.zero_rpow h1α.ne', sub_zero,
    ← M.step_of_one_le hn, hgam3]
  have hrpow : M.step n ^ (1 - α) = M.step n * M.step n ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add htau_pos, Real.rpow_one]
  have hrpow_inv : M.step n ^ (-α) = 1 / M.step n ^ α := by
    rw [Real.rpow_neg htau_pos.le, one_div]
  rw [hrpow, hrpow_inv]
  field_simp [htau_pos.ne', hgam2.ne', h2α.ne', (Real.rpow_pos_of_pos htau_pos α).ne']

private lemma kernelD_zero_eq (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    kernelD M α n 0 = α / (M.step n ^ α * Real.Gamma (3 - α)) := by
  have hn0 : 0 < n := by omega
  have htau_pos : 0 < M.step n := M.step_pos hn
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 2 - α := by linarith
  have hgam2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hgam3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2α.ne']
  rw [kernelD_def]
  simp only [hn0, ↓reduceIte, Nat.sub_zero, sub_self, Real.zero_rpow h2α.ne',
    Real.zero_rpow h1α.ne', sub_zero, add_zero, ← M.step_of_one_le hn, hgam3]
  have hrpow2 : M.step n ^ (2 - α) = M.step n ^ 2 / M.step n ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add htau_pos, Real.rpow_two, Real.rpow_neg htau_pos.le,
      div_eq_mul_inv]
  have hrpow1 : M.step n ^ (1 - α) = M.step n / M.step n ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add htau_pos, Real.rpow_one, Real.rpow_neg htau_pos.le,
      div_eq_mul_inv]
  rw [hrpow2, hrpow1]
  field_simp [htau_pos.ne', hgam2.ne', h2α.ne', (Real.rpow_pos_of_pos htau_pos α).ne']
  ring

/-- Two-step quadratic lower bound for the leading modified L2 Caputo coefficients ($n \ge 2$ and
$\alpha \in (0, 1)$). -/
theorem two_step_splitting_lower_bound (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) (w : ℕ → ℝ) :
    ((splittingTheta α * kernelC M α n 0 + (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0) *
        backDiff w n -
      ((M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0) * backDiff w (n - 1)) *
      backDiff w n ≥
      (α * M.ratio (n + 1) ^ (2 - α / 2) * (backDiff w n) ^ 2) /
          (2 * (1 + M.ratio (n + 1)) * M.step n ^ α * Real.Gamma (3 - α)) -
        (α * M.ratio n ^ (2 - α / 2) * (backDiff w (n - 1)) ^ 2) /
          (2 * (1 + M.ratio n) * M.step (n - 1) ^ α * Real.Gamma (3 - α)) +
        (stepRatioQ (M.ratio n) (M.ratio (n + 1)) α * (backDiff w n) ^ 2) /
          (2 * M.step n ^ α * Real.Gamma (3 - α)) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  rw [kernelC_zero_eq M hα1 hn1, kernelD_zero_eq M hα1 hn1]
  set r_n := M.ratio n
  set r_np1 := M.ratio (n + 1)
  set τ_n := M.step n
  set τ_nm1 := M.step (n - 1)
  set Γ3 := Real.Gamma (3 - α)
  set u_n := backDiff w n
  set u_nm1 := backDiff w (n - 1)
  have hr_pos : 0 < r_n := M.ratio_pos hn
  have h1r_pos : 0 < 1 + r_n := M.one_add_ratio_pos n
  have h1r1_pos : 0 < 1 + r_np1 := M.one_add_ratio_pos (n + 1)
  have hτn_pos : 0 < τ_n := M.step_pos hn1
  have hτnm1_pos : 0 < τ_nm1 := M.step_pos hnm1
  have hΓ_pos : 0 < Γ3 := Real.Gamma_pos_of_pos (by linarith)
  have hyoung : u_nm1 * u_n ≤
      (r_n ^ (-α / 2) * u_n ^ 2 + r_n ^ (α / 2) * u_nm1 ^ 2) / 2 := by
    have hsq : 0 ≤ (r_n ^ (-α / 4) * u_n - r_n ^ (α / 4) * u_nm1) ^ 2 := sq_nonneg _
    have hp1 : (r_n ^ (-α / 4)) ^ 2 = r_n ^ (-α / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hp2 : (r_n ^ (α / 4)) ^ 2 = r_n ^ (α / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hpm : r_n ^ (-α / 4) * r_n ^ (α / 4) = 1 := by
      rw [← Real.rpow_add hr_pos, show -α / 4 + α / 4 = 0 by ring, Real.rpow_zero]
    have hexpand : (r_n ^ (-α / 4) * u_n - r_n ^ (α / 4) * u_nm1) ^ 2 =
        r_n ^ (-α / 2) * u_n ^ 2 + r_n ^ (α / 2) * u_nm1 ^ 2 - 2 * (u_nm1 * u_n) := by
      calc
        (r_n ^ (-α / 4) * u_n - r_n ^ (α / 4) * u_nm1) ^ 2
            = (r_n ^ (-α / 4)) ^ 2 * u_n ^ 2 + (r_n ^ (α / 4)) ^ 2 * u_nm1 ^ 2 -
                2 * (r_n ^ (-α / 4) * r_n ^ (α / 4)) * (u_nm1 * u_n) := by ring
        _ = r_n ^ (-α / 2) * u_n ^ 2 + r_n ^ (α / 2) * u_nm1 ^ 2 - 2 * (u_nm1 * u_n) := by
            rw [hp1, hp2, hpm]; ring
    linarith
  have hr_step : τ_n ^ α = r_n ^ α * τ_nm1 ^ α := by
    have h_eq : τ_n = r_n * τ_nm1 := by
      simp only [τ_n, r_n, τ_nm1, M.ratio_of_two_le hn]
      exact (div_mul_cancel₀ _ hτnm1_pos.ne').symm
    rw [h_eq, Real.mul_rpow hr_pos.le hτnm1_pos.le]
  have hr_pow1 : r_n ^ 2 * r_n ^ (-α / 2) = r_n ^ (2 - α / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hr_pos]; congr 1; ring
  have hr_pow2 : r_n ^ 2 * r_n ^ (α / 2) = r_n ^ α * r_n ^ (2 - α / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
  have hτnα_ne : τ_n ^ α ≠ 0 := (Real.rpow_pos_of_pos hτn_pos α).ne'
  have hrα_ne : r_n ^ α ≠ 0 := (Real.rpow_pos_of_pos hr_pos α).ne'
  have hτnm1α_ne : τ_nm1 ^ α ≠ 0 := (Real.rpow_pos_of_pos hτnm1_pos α).ne'
  have hterm_cross :
      (r_n ^ 2 / (1 + r_n)) * (α / (τ_n ^ α * Γ3)) * u_nm1 * u_n ≤
        (α * r_n ^ (2 - α / 2) * u_n ^ 2) / (2 * (1 + r_n) * τ_n ^ α * Γ3) +
          (α * r_n ^ (2 - α / 2) * u_nm1 ^ 2) / (2 * (1 + r_n) * τ_nm1 ^ α * Γ3) := by
    have hcoef_nonneg : 0 ≤ (r_n ^ 2 / (1 + r_n)) * (α / (τ_n ^ α * Γ3)) := by positivity
    set p_neg := r_n ^ (-α / 2)
    set p_pos := r_n ^ (α / 2)
    calc
      (r_n ^ 2 / (1 + r_n)) * (α / (τ_n ^ α * Γ3)) * u_nm1 * u_n
          = ((r_n ^ 2 / (1 + r_n)) * (α / (τ_n ^ α * Γ3))) * (u_nm1 * u_n) := by ring
      _ ≤ ((r_n ^ 2 / (1 + r_n)) * (α / (τ_n ^ α * Γ3))) *
            ((p_neg * u_n ^ 2 + p_pos * u_nm1 ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hyoung hcoef_nonneg
      _ = (α * (r_n ^ 2 * p_neg) * u_n ^ 2) / (2 * (1 + r_n) * τ_n ^ α * Γ3) +
            (α * (r_n ^ 2 * p_pos) * u_nm1 ^ 2) /
              (2 * (1 + r_n) * τ_n ^ α * Γ3) := by
          field_simp [h1r_pos.ne', hτnα_ne, hΓ_pos.ne']
      _ = (α * r_n ^ (2 - α / 2) * u_n ^ 2) / (2 * (1 + r_n) * τ_n ^ α * Γ3) +
            (α * r_n ^ (2 - α / 2) * u_nm1 ^ 2) / (2 * (1 + r_n) * τ_nm1 ^ α * Γ3) := by
          simp only [p_neg, p_pos]
          rw [hr_pow1, hr_pow2, hr_step]
          congr 1
          set q := r_n ^ (2 - α / 2)
          field_simp [h1r_pos.ne', hrα_ne, hτnm1α_ne, hΓ_pos.ne']
  have hmain_eq :
      (splittingTheta α * ((2 - α) / (τ_n ^ α * Γ3)) +
          (r_n / (1 + r_n)) * (α / (τ_n ^ α * Γ3))) * u_n ^ 2 -
        (α * r_n ^ (2 - α / 2) * u_n ^ 2) / (2 * (1 + r_n) * τ_n ^ α * Γ3) =
        (α * r_np1 ^ (2 - α / 2) * u_n ^ 2) / (2 * (1 + r_np1) * τ_n ^ α * Γ3) +
          (stepRatioQ r_n r_np1 α * u_n ^ 2) / (2 * τ_n ^ α * Γ3) := by
    rw [stepRatioQ_def]
    set qn := r_n ^ (2 - α / 2)
    set qnp1 := r_np1 ^ (2 - α / 2)
    field_simp [h1r_pos.ne', h1r1_pos.ne', hτnα_ne, hΓ_pos.ne']
    ring
  linarith

/-- Telescoping consequence of `two_step_splitting_lower_bound` when adjacent step ratios satisfy
$1 \le \rho_n, \rho_{n+1} \le \rho^*(\alpha)$, dropping the nonnegative dissipation term. -/
theorem two_step_splitting_lower_bound_of_ratio_le (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hρn1 : 1 ≤ M.ratio n) (hρn2 : M.ratio n ≤ stepRatioStar α)
    (hρnp1_1 : 1 ≤ M.ratio (n + 1)) (hρnp1_2 : M.ratio (n + 1) ≤ stepRatioStar α)
    (w : ℕ → ℝ) :
    ((splittingTheta α * kernelC M α n 0 + (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0) *
        backDiff w n -
      ((M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0) * backDiff w (n - 1)) *
      backDiff w n ≥
      (α * M.ratio (n + 1) ^ (2 - α / 2) * (backDiff w n) ^ 2) /
          (2 * (1 + M.ratio (n + 1)) * M.step n ^ α * Real.Gamma (3 - α)) -
        (α * M.ratio n ^ (2 - α / 2) * (backDiff w (n - 1)) ^ 2) /
          (2 * (1 + M.ratio n) * M.step (n - 1) ^ α * Real.Gamma (3 - α)) := by
  have hbase := two_step_splitting_lower_bound M hα0 hα1 hn w
  have hq_pos := stepRatioQ_pos_of_le hα0 hα1 hρn1 hρn2 hρnp1_1 hρnp1_2
  have hτ_pos : 0 < M.step n ^ α := Real.rpow_pos_of_pos (M.step_pos (by omega)) α
  have hΓ_pos : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hq_term : 0 ≤ (stepRatioQ (M.ratio n) (M.ratio (n + 1)) α * (backDiff w n) ^ 2) /
      (2 * M.step n ^ α * Real.Gamma (3 - α)) := by positivity
  linarith

end TwoStepSplitting

/-! ### 5. Specialized Cubic Nonuniform Temporal Mesh Properties -/

section CubicMesh

variable {N : ℕ} {T : ℝ}

/-- Exact adjacent step-ratio formula $\rho_k = \left(\frac{2k+1}{2k-1}\right)^3$ for $k \ge 2$
on `cubicTemporalMesh`. -/
theorem cubicTemporalMesh_ratio_eq (hN : 0 < N) (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    (cubicTemporalMesh hN hT).ratio k = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hkm1_0 : k - 1 ≠ 0 := by omega
  rw [TemporalMesh.ratio_of_two_le _ hk, cubicTemporalMesh_step, cubicTemporalMesh_step,
    cubicMeshStep_def, cubicMeshStep_def]
  simp only [hk0, hkm1_0, ↓reduceIte]
  have hden_pos : (0 : ℝ) < (cubicMeshDenom N : ℝ) := by
    rw [cubicMeshDenom_def]
    exact_mod_cast (show 0 < N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) by positivity)
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have h2k : 2 * ((k : ℝ) - 1) + 1 = 2 * (k : ℝ) - 1 := by ring
  rw [hsub, h2k]
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [div_pow]
  field_simp [hden_pos.ne', hT.ne', hk_pos.ne']

/-- Complete step-ratio chain $1 < \rho_k \le (5/3)^3 < \overline{\rho} < \rho^*(\alpha)$ for
$k \ge 2$ and $\alpha \in (0, 1)$ on `cubicTemporalMesh`. -/
theorem cubicTemporalMesh_ratio_bounds (hN : 0 < N) (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 < (cubicTemporalMesh hN hT).ratio k ∧
      (cubicTemporalMesh hN hT).ratio k ≤ (5 / 3 : ℝ) ^ 3 ∧
      (5 / 3 : ℝ) ^ 3 < rhoBar ∧
      rhoBar < stepRatioStar α := by
  rw [cubicTemporalMesh_ratio_eq hN hT hk]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hgt1 : 1 < (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) := by
    rw [one_lt_div hden_pos]; linarith
  have hle53 : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ≤ 5 / 3 := by
    rw [div_le_iff₀ hden_pos]; linarith
  refine ⟨one_lt_pow₀ hgt1 (by decide), pow_le_pow_left₀ (by positivity) hle53 3, ?_,
    rhoBar_lt_stepRatioStar hα0 hα1⟩
  rw [rhoBar_def]
  norm_num

/-- The maximum step size $\tau_{\max}$ of `cubicTemporalMesh` is attained at the final step
$\tau_N$. -/
theorem cubicTemporalMesh_maxStep_eq (hN : 0 < N) (hT : 0 < T) :
    (cubicTemporalMesh hN hT).maxStep = cubicMeshStep N T N := by
  apply le_antisymm
  · rw [TemporalMesh.maxStep_le_iff]
    intro k hk1 hkN
    have hk0 : k ≠ 0 := by omega
    rw [cubicTemporalMesh_step, cubicMeshStep_def, cubicMeshStep_def]
    simp only [hk0, hN.ne', ↓reduceIte]
    have hden_pos : (0 : ℝ) < (cubicMeshDenom N : ℝ) := by
      rw [cubicMeshDenom_def]
      exact_mod_cast (show 0 < N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) by positivity)
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hpow : (2 * (k : ℝ) + 1) ^ 3 ≤ (2 * (N : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hden_pos.le) hT.le
  · rw [← cubicTemporalMesh_step hN hT N]
    exact (cubicTemporalMesh hN hT).step_le_maxStep hN le_rfl

/-- Two-sided quasi-uniform step-size bounds $T / N \le \tau_{\max} < 4 T / N$ for
`cubicTemporalMesh`. -/
theorem cubicTemporalMesh_maxStep_bounds (hN : 0 < N) (hT : 0 < T) :
    T / (N : ℝ) ≤ (cubicTemporalMesh hN hT).maxStep ∧
      (cubicTemporalMesh hN hT).maxStep < 4 * T / (N : ℝ) := by
  rw [cubicTemporalMesh_maxStep_eq hN hT, cubicMeshStep_def]
  simp only [hN.ne', ↓reduceIte]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hden_eq : (cubicMeshDenom N : ℝ) =
      (N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) := by
    rw [cubicMeshDenom_def]; push_cast; ring
  rw [hden_eq]
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) := by
    positivity
  constructor
  · rw [div_le_iff₀ hN_pos]
    have hpoly : ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) ≤
        (2 * (N : ℝ) + 1) ^ 3 := by
      have : (2 * (N : ℝ) + 1) ^ 3 - ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) =
          ((N : ℝ) - 1) * (6 * (N : ℝ) ^ 2 + 10 * (N : ℝ) + 5) := by ring
      nlinarith
    calc
      T = (((N : ℝ) * (((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) /
            ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T := by
          field_simp [hden_pos.ne']
      _ ≤ (((N : ℝ) * (2 * (N : ℝ) + 1) ^ 3) /
            ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T := by
          gcongr
      _ = ((2 * (N : ℝ) + 1) ^ 3 /
            ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T *
              (N : ℝ) := by
          ring
  · rw [lt_div_iff₀ hN_pos]
    have hpoly : (2 * (N : ℝ) + 1) ^ 3 <
        4 * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) := by
      have : 4 * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) -
          (2 * (N : ℝ) + 1) ^ 3 = 20 * (N : ℝ) ^ 2 + 38 * (N : ℝ) + 23 := by ring
      nlinarith
    calc
      ((2 * (N : ℝ) + 1) ^ 3 /
          ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T * (N : ℝ)
          = (((N : ℝ) * (2 * (N : ℝ) + 1) ^ 3) /
              ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T := by ring
      _ < (((N : ℝ) * (4 * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) /
            ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3))) * T := by
          gcongr
      _ = 4 * T := by field_simp [hden_pos.ne']

/-- Quartic initial-step bound $\tau_1 \le \frac{27}{2} T / N^4$ on `cubicTemporalMesh`. -/
theorem cubicTemporalMesh_step_one_le (hN : 0 < N) (hT : 0 < T) :
    (cubicTemporalMesh hN hT).step 1 ≤ (27 / 2 : ℝ) * T / (N : ℝ) ^ 4 := by
  rw [cubicTemporalMesh_step, cubicMeshStep_def]
  simp only [one_ne_zero, ↓reduceIte]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden_eq : (cubicMeshDenom N : ℝ) =
      2 * (N : ℝ) ^ 4 + 8 * (N : ℝ) ^ 3 + 11 * (N : ℝ) ^ 2 + 6 * (N : ℝ) := by
    rw [cubicMeshDenom_def]; push_cast; ring
  rw [hden_eq]
  have hden_ge : 2 * (N : ℝ) ^ 4 ≤
      2 * (N : ℝ) ^ 4 + 8 * (N : ℝ) ^ 3 + 11 * (N : ℝ) ^ 2 + 6 * (N : ℝ) := by
    have : 0 ≤ 8 * (N : ℝ) ^ 3 + 11 * (N : ℝ) ^ 2 + 6 * (N : ℝ) := by positivity
    linarith
  have h1 : (2 * ((1 : ℕ) : ℝ) + 1) ^ 3 = (27 : ℝ) := by norm_num
  rw [h1]
  calc
    ((27 : ℝ) / (2 * (N : ℝ) ^ 4 + 8 * (N : ℝ) ^ 3 + 11 * (N : ℝ) ^ 2 + 6 * (N : ℝ))) * T
        ≤ ((27 : ℝ) / (2 * (N : ℝ) ^ 4)) * T :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge) hT.le
    _ = (27 / 2 : ℝ) * T / (N : ℝ) ^ 4 := by ring

/-- Graded initial-step bound $\tau_1 \le \tau_{\max}^4 / T^3$ (and hence
$\tau_1 \le \frac{27}{2 T^3} \tau_{\max}^4$) on `cubicTemporalMesh`. -/
theorem cubicTemporalMesh_step_one_le_maxStep_pow (hN : 0 < N) (hT : 0 < T) :
    (cubicTemporalMesh hN hT).step 1 ≤ (cubicTemporalMesh hN hT).maxStep ^ 4 / T ^ 3 ∧
      (cubicTemporalMesh hN hT).step 1 ≤
        (27 / (2 * T ^ 3)) * (cubicTemporalMesh hN hT).maxStep ^ 4 := by
  have hsharp : (cubicTemporalMesh hN hT).step 1 ≤
      (cubicTemporalMesh hN hT).maxStep ^ 4 / T ^ 3 := by
    rw [cubicTemporalMesh_step, cubicTemporalMesh_maxStep_eq hN hT,
      cubicMeshStep_def, cubicMeshStep_def]
    simp only [one_ne_zero, hN.ne', ↓reduceIte]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set D : ℝ := (cubicMeshDenom N : ℝ)
    have hD_eq : D = (N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) := by
      simp only [D, cubicMeshDenom_def]; push_cast; ring
    have hD_pos : 0 < D := by rw [hD_eq]; positivity
    have h3D : 3 * D ≤ (2 * (N : ℝ) + 1) ^ 4 := by
      rw [hD_eq]
      have : (2 * (N : ℝ) + 1) ^ 4 -
          3 * ((N : ℝ) * ((N : ℝ) + 2) * (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3)) =
          ((N : ℝ) - 1) * (10 * (N : ℝ) ^ 3 + 18 * (N : ℝ) ^ 2 + 9 * (N : ℝ) - 1) := by ring
      have hfac : 0 ≤ 10 * (N : ℝ) ^ 3 + 18 * (N : ℝ) ^ 2 + 9 * (N : ℝ) - 1 := by
        have : 1 ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
        nlinarith
      nlinarith
    have h27 : 27 * D ^ 3 ≤ ((2 * (N : ℝ) + 1) ^ 3) ^ 4 := by
      calc
        27 * D ^ 3 = (3 * D) ^ 3 := by ring
        _ ≤ ((2 * (N : ℝ) + 1) ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) h3D 3
        _ = ((2 * (N : ℝ) + 1) ^ 3) ^ 4 := by ring
    have h1 : (2 * ((1 : ℕ) : ℝ) + 1) ^ 3 = (27 : ℝ) := by norm_num
    rw [h1]
    calc
      (27 / D) * T = (27 * D ^ 3 * T) / D ^ 4 := by
        field_simp [hD_pos.ne']
      _ ≤ (((2 * (N : ℝ) + 1) ^ 3) ^ 4 * T) / D ^ 4 := by gcongr
      _ = (((2 * (N : ℝ) + 1) ^ 3 / D) * T) ^ 4 / T ^ 3 := by
        field_simp [hD_pos.ne', hT.ne']
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hmax_pos : 0 ≤ (cubicTemporalMesh hN hT).maxStep ^ 4 / T ^ 3 := by positivity
  calc
    (cubicTemporalMesh hN hT).maxStep ^ 4 / T ^ 3
        ≤ (27 / 2 : ℝ) * ((cubicTemporalMesh hN hT).maxStep ^ 4 / T ^ 3) :=
        le_mul_of_one_le_left hmax_pos (by norm_num)
    _ = (27 / (2 * T ^ 3)) * (cubicTemporalMesh hN hT).maxStep ^ 4 := by ring

end CubicMesh

end Papers.arxiv_2508_17178
