module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Yuping Zhao,
   Bingli Jiao, "Energy Efficiency Optimization for Movable Antenna-Aided Communication
   Systems", arXiv:2508.05033 (v1), https://arxiv.org/abs/2508.05033v1, DOI:
   https://doi.org/10.1109/iWRFAT65352.2025.11103250. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.DinkelbachFractional
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_05033.GainSurrogates
public import Papers.arxiv_2508_05033.UpperBound

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinkelbach Slack Reformulation and Repaired SCA Subproblem for Movable Antenna EE

This module formalizes the Dinkelbach slack variable reformulation, the repaired Successive Convex
Approximation (SCA) subproblem, joint convexity, and Algorithm 1 monotonicity and convergence from
Section III-B and Appendix B of `arXiv:2508.05033v1` ("Energy Efficiency Optimization for Movable
Antenna-Aided Communication Systems" by Jingze Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) in
standard Lean axioms.

## Main declarations

- **Bridge to MRC upper bound formulation**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.mrcThroughput_eq_gainPower`,
    `Papers.arxiv_2508_05033.DownlinkConfig.mrcTotalEnergy_eq_gainPower`,
    `Papers.arxiv_2508_05033.DownlinkConfig.algAlpha`,
    `Papers.arxiv_2508_05033.DownlinkConfig.algAlpha_def`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.algAlpha_eq_mrcEnergyEfficiency`: bridge identities
    connecting `UpperBound` MRC definitions to `gainPower` and `algAlpha`.
- **Dinkelbach and slack variable reformulation**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.dinkelbachSlackObj`,
    `Papers.arxiv_2508_05033.DownlinkConfig.dinkelbachSlackObj_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.IsDinkelbachSlackFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isDinkelbachSlackFeasible_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.dinkelbachSlackObj_le_mrcGap`,
    `Papers.arxiv_2508_05033.DownlinkConfig.canonicalSlack_isDinkelbachSlackFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.dinkelbachSlackObj_canonicalSlack`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isMaxOn_dinkelbachSlackObj_iff_isMaxOn_mrcGap`, and
    `DownlinkConfig.isMaxOn_mrcEnergyEfficiency_iff_isMaxOn_dinkelbachSlackObj`.
- **Repaired SCA convex subproblem and Algorithm 1 convergence**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.scaSubproblemObj`,
    `Papers.arxiv_2508_05033.DownlinkConfig.scaSubproblemObj_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.expLogTwoTangent`,
    `Papers.arxiv_2508_05033.DownlinkConfig.expLogTwoTangent_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.expLogTwoTangent_self`,
    `Papers.arxiv_2508_05033.DownlinkConfig.IsSCASubproblemFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isSCASubproblemFeasible_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.scaSubproblemObj_le_dinkelbachSlackObj`,
    `Papers.arxiv_2508_05033.DownlinkConfig.scaSubproblemObj_self`,
    `Papers.arxiv_2508_05033.DownlinkConfig.expLogTwoTangent_le`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isDinkelbachSlackFeasible_of_isSCASubproblemFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.canonicalSlack_isSCASubproblemFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.concaveOn_scaSubproblemObj`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.convex_scaSubproblemFeasible`.
  - `Papers.arxiv_2508_05033.DownlinkConfig.algSubproblemValue`,
    `Papers.arxiv_2508_05033.DownlinkConfig.algSubproblemValue_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.alg_monotone_alpha`,
    `Papers.arxiv_2508_05033.DownlinkConfig.alg_strict_alpha_of_lt`,
    `Papers.arxiv_2508_05033.DownlinkConfig.alg_tendsto_alpha_and_finite_termination`,
    `Papers.arxiv_2508_05033.DownlinkConfig.alg_tendsto_alpha_le_eeUpperBound`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.alg_subproblemObj_gain_tendsto`: monotonicity, strict
    step improvement, convergence, finite $\epsilon$-termination, and upper-bound domination by
    `DownlinkConfig.eeUpperBound`.

## Source correspondence

Formalizes Section III-B (`\eqref{max_single1}`–`\eqref{max_single3}`, Algorithm `\label{alg}`) and
Appendix B of `MA_EE.tex`
(`arXiv:2508.05033v1`). See `Papers/arxiv_2508_05033/SCAWitnesses.lean` for the compiling source
erratum counterexample and concrete intended-domain SCA witnesses.

## Formalization Notes

In `MA_EE.tex` (`arXiv:2508.05033v1`), the quadratic surrogate term
$\frac{1}{2}\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right)$ in
`\eqref{obj}` and constraint C10 omits the $1/v$ factor present in the $-\frac{\delta \gamma}{v}$
term of `\eqref{max_single2}`. When $v \ne 1$, omitting $1/v$ breaks minorization and tangency
relative to the Dinkelbach slack objective and breaks the C10-to-C5 feasibility implication;
`DownlinkConfig.scaSubproblemObj` and `DownlinkConfig.IsSCASubproblemFeasible` restore the $1/v$
factor so the SCA subproblem is a sound inner minorant.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2508_05033

namespace DownlinkConfig

/-! ### Bridge to MRC Upper Bound Formulation -/

/-- Expression of `DownlinkConfig.mrcThroughput` in terms of `DownlinkConfig.gainPower`. -/
lemma mrcThroughput_eq_gainPower (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcThroughput x =
      cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) :=
  rfl

/-- Expression of `DownlinkConfig.mrcTotalEnergy` in terms of movement and transmit energy. -/
lemma mrcTotalEnergy_eq_gainPower (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcTotalEnergy x = cfg.movementEnergy x + cfg.Pt * cfg.commDuration x :=
  rfl

/-- Dinkelbach energy-efficiency parameter $\alpha(x)$ updated at position $x$:
$\alpha(x) = \frac{(T - |x - x^0| / v) \log_2(1 + h(x) / \sigma^2)}
{E_0 |x - x^0| + P_{\mathrm{t}} (T - |x - x^0| / v)}$. -/
noncomputable def algAlpha (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  (cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) /
    (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x)

/-- Definitional unfolding lemma for `DownlinkConfig.algAlpha`. -/
lemma algAlpha_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.algAlpha x =
      (cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) /
        (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) :=
  rfl

/-- Equivalence between `DownlinkConfig.algAlpha` and `DownlinkConfig.mrcEnergyEfficiency`. -/
lemma algAlpha_eq_mrcEnergyEfficiency (cfg : DownlinkConfig) (x : ℝ) :
    cfg.algAlpha x = cfg.mrcEnergyEfficiency x := by
  rw [algAlpha_def, mrcEnergyEfficiency_def, mrcThroughput_eq_gainPower,
    mrcTotalEnergy_eq_gainPower]

private noncomputable def algNum (cfg : DownlinkConfig) (y : ℝ) : ℝ :=
  cfg.commDuration y * Real.logb 2 (1 + cfg.gainPower y / cfg.sigmaSq)

private noncomputable def algDen (cfg : DownlinkConfig) (y : ℝ) : ℝ :=
  cfg.movementEnergy y + cfg.Pt * cfg.commDuration y

private lemma mrcDen_pos_of_isMRCFeasible (cfg : DownlinkConfig) (hRth : 0 < cfg.Rth)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    {y : ℝ} (hy : cfg.IsMRCFeasible y) :
    0 < algDen cfg y := by
  rw [isMRCFeasible_def, mrcThroughput_eq_gainPower] at hy
  have hgp : 0 ≤ cfg.gainPower y := cfg.gainPower_nonneg hPt y
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + cfg.gainPower y / cfg.sigmaSq) :=
    Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hgp hsigma.le])
  have hcomm_pos : 0 < cfg.commDuration y := by
    by_contra hle
    push Not at hle
    have hprod_nonpos := mul_nonpos_of_nonpos_of_nonneg hle hlog_nonneg
    linarith [hy.2]
  have hlog_pos : 0 < Real.logb 2 (1 + cfg.gainPower y / cfg.sigmaSq) := by
    by_contra hle
    push Not at hle
    have hprod_nonpos := mul_nonpos_of_nonneg_of_nonpos hcomm_pos.le hle
    linarith [hy.2]
  have hgp_pos : 0 < cfg.gainPower y := by
    by_contra hle
    push Not at hle
    have harg_le : 1 + cfg.gainPower y / cfg.sigmaSq ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg hle hsigma.le]
    have harg_pos : 0 < 1 + cfg.gainPower y / cfg.sigmaSq := by positivity
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    rw [Real.logb_one] at hlog_le
    linarith
  have hPt_pos : 0 < cfg.Pt := by
    by_contra hle
    push Not at hle
    have hPt0 : cfg.Pt = 0 := le_antisymm hle hPt
    have hgp0 : cfg.gainPower y = 0 := by simp [gainPower_def, hPt0]
    linarith
  exact add_pos_of_nonneg_of_pos (cfg.movementEnergy_nonneg hE0 y) (mul_pos hPt_pos hcomm_pos)

private lemma algAlpha_nonneg_of_isMRCFeasible (cfg : DownlinkConfig) (hRth : 0 < cfg.Rth)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    {y : ℝ} (hy : cfg.IsMRCFeasible y) :
    0 ≤ cfg.algAlpha y := by
  rw [algAlpha_def]
  exact div_nonneg (hRth.le.trans hy.2)
    (cfg.mrcDen_pos_of_isMRCFeasible hRth hsigma hE0 hPt hy).le

/-! ### Dinkelbach and Slack Variable Reformulation -/

/-- Dinkelbach and slack reformulation objective
$T \log_2(1 + \beta / \sigma^2) - \frac{\delta \gamma}{v} -
\frac{\delta}{v} (\alpha P - \alpha P_{\mathrm{t}})$. -/
noncomputable def dinkelbachSlackObj (cfg : DownlinkConfig) (alpha beta gamma delta : ℝ) : ℝ :=
  cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v -
    (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)

/-- Definitional unfolding lemma for `DownlinkConfig.dinkelbachSlackObj`. -/
lemma dinkelbachSlackObj_def (cfg : DownlinkConfig) (alpha beta gamma delta : ℝ) :
    cfg.dinkelbachSlackObj alpha beta gamma delta =
      cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v -
        (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) :=
  rfl

/-- Feasibility predicate for the Dinkelbach slack reformulation over $(x, \beta, \gamma, \delta)$.
-/
noncomputable def IsDinkelbachSlackFeasible (cfg : DownlinkConfig)
    (x beta gamma delta : ℝ) : Prop :=
  x ∈ movingRegion cfg.A ∧
    -cfg.sigmaSq < beta ∧
    cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v ∧
    beta ≤ cfg.gainPower x ∧
    Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) ≤ gamma ∧
    x - cfg.x0 ≤ delta ∧
    cfg.x0 - x ≤ delta

/-- Definitional unfolding lemma for `DownlinkConfig.IsDinkelbachSlackFeasible`. -/
lemma isDinkelbachSlackFeasible_def (cfg : DownlinkConfig) (x beta gamma delta : ℝ) :
    cfg.IsDinkelbachSlackFeasible x beta gamma delta =
      (x ∈ movingRegion cfg.A ∧
        -cfg.sigmaSq < beta ∧
        cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v ∧
        beta ≤ cfg.gainPower x ∧
        Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) ≤ gamma ∧
        x - cfg.x0 ≤ delta ∧
        cfg.x0 - x ≤ delta) :=
  rfl

/-- Any slack-feasible tuple $(x, \beta, \gamma, \delta)$ satisfies the MRC minimum throughput
constraint and has `dinkelbachSlackObj` bounded above by the shifted Dinkelbach gap of the MRC
fractional problem. -/
theorem dinkelbachSlackObj_le_mrcGap (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt)
    {alpha : ℝ} (halpha : 0 ≤ alpha) (hP : cfg.Pt ≤ cfg.driverPower)
    {x beta gamma delta : ℝ}
    (hfeas : cfg.IsDinkelbachSlackFeasible x beta gamma delta) :
    cfg.Rth ≤ cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) ∧
      cfg.dinkelbachSlackObj alpha beta gamma delta ≤
        cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
          alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) +
          alpha * cfg.Pt * cfg.T := by
  rw [isDinkelbachSlackFeasible_def] at hfeas
  rcases hfeas with ⟨_, hbeta_gt, hC5, hC6, hC7, hC8, hC9⟩
  have habs_le : |x - cfg.x0| ≤ delta := abs_sub_le_iff.mpr ⟨hC8, hC9⟩
  have h1beta_pos : 0 < 1 + beta / cfg.sigmaSq := by
    have hnum : 0 < cfg.sigmaSq + beta := by linarith
    have hid : 1 + beta / cfg.sigmaSq = (cfg.sigmaSq + beta) / cfg.sigmaSq := by
      field_simp [hsigma.ne']
    rw [hid]
    exact div_pos hnum hsigma
  have h1beta_le : 1 + beta / cfg.sigmaSq ≤ 1 + cfg.gainPower x / cfg.sigmaSq := by
    gcongr
  have hlog_le :
      Real.logb 2 (1 + beta / cfg.sigmaSq) ≤
        Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) :=
    Real.logb_le_logb_of_le (by norm_num) h1beta_pos h1beta_le
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have hgp : 0 ≤ cfg.gainPower x := cfg.gainPower_nonneg hPt x
    linarith [div_nonneg hgp hsigma.le]
  have hprod_le :
      |x - cfg.x0| * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) ≤ delta * gamma :=
    mul_le_mul habs_le hC7 hlog_nonneg ((abs_nonneg _).trans habs_le)
  have hdiv_le :
      |x - cfg.x0| * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) / cfg.v ≤
        delta * gamma / cfg.v :=
    div_le_div_of_nonneg_right hprod_le hv.le
  have hrate_le :
      cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v ≤
        cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) := by
    have hT_le :
        cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) ≤
          cfg.T * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) :=
      mul_le_mul_of_nonneg_left hlog_le hT.le
    have hid :
        cfg.T * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
            |x - cfg.x0| * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) / cfg.v =
          cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) := by
      rw [commDuration_def]
      ring
    linarith
  refine ⟨hC5.trans hrate_le, ?_⟩
  have hpen_nonneg : 0 ≤ alpha * cfg.driverPower - alpha * cfg.Pt := by
    have hsub : 0 ≤ cfg.driverPower - cfg.Pt := sub_nonneg.mpr hP
    have hmul : 0 ≤ alpha * (cfg.driverPower - cfg.Pt) := mul_nonneg halpha hsub
    linarith
  have hdelta_div : |x - cfg.x0| / cfg.v ≤ delta / cfg.v :=
    div_le_div_of_nonneg_right habs_le hv.le
  have hpen_le :
      (|x - cfg.x0| / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) ≤
        (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) :=
    mul_le_mul_of_nonneg_right hdelta_div hpen_nonneg
  have hpen_eq :
      -(|x - cfg.x0| / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) =
        -alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) +
          alpha * cfg.Pt * cfg.T := by
    rw [driverPower_def, movementEnergy_def, commDuration_def]
    field_simp [hv.ne']
    ring
  rw [dinkelbachSlackObj_def]
  linarith

/-- Every MRC-feasible position $x$ induces a slack-feasible tuple via the canonical slack choices
$\beta = h(x)$, $\gamma = \log_2(1 + h(x) / \sigma^2)$, and $\delta = |x - x^0|$. -/
theorem canonicalSlack_isDinkelbachSlackFeasible (cfg : DownlinkConfig)
    (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt) {x : ℝ}
    (hx : x ∈ movingRegion cfg.A)
    (hC4 : cfg.Rth ≤ cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) :
    cfg.IsDinkelbachSlackFeasible x (cfg.gainPower x)
      (Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) |x - cfg.x0| := by
  rw [isDinkelbachSlackFeasible_def]
  have hgp : 0 ≤ cfg.gainPower x := cfg.gainPower_nonneg hPt x
  have hC5 :
      cfg.Rth ≤
        cfg.T * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
          |x - cfg.x0| * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) / cfg.v := by
    have hid :
        cfg.T * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
            |x - cfg.x0| * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) / cfg.v =
          cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) := by
      rw [commDuration_def]
      ring
    linarith
  exact ⟨hx, by linarith, hC5, le_rfl, le_rfl, le_abs_self _,
    (le_abs_self (cfg.x0 - x)).trans_eq (abs_sub_comm cfg.x0 x)⟩

/-- Exact identity evaluating `dinkelbachSlackObj` at the canonical slack choices. -/
theorem dinkelbachSlackObj_canonicalSlack (cfg : DownlinkConfig) (hv : cfg.v ≠ 0)
    (alpha x : ℝ) :
    cfg.dinkelbachSlackObj alpha (cfg.gainPower x)
        (Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) |x - cfg.x0| =
      cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
        alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) +
        alpha * cfg.Pt * cfg.T := by
  rw [dinkelbachSlackObj_def, driverPower_def, movementEnergy_def, commDuration_def]
  field_simp [hv]
  ring

/-- Global maximizer equivalence between the Dinkelbach gap of the MRC fractional problem and the
slack reformulation `dinkelbachSlackObj` over `IsDinkelbachSlackFeasible`. -/
theorem isMaxOn_dinkelbachSlackObj_iff_isMaxOn_mrcGap (cfg : DownlinkConfig)
    (hT : 0 < cfg.T) (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt)
    {alpha : ℝ} (halpha : 0 ≤ alpha) (hP : cfg.Pt ≤ cfg.driverPower) (xStar : ℝ) :
    IsMaxOn
        (fun x =>
          cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
            alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x))
        {x | cfg.IsMRCFeasible x} xStar ↔
      IsMaxOn
        (fun q : ℝ × ℝ × ℝ × ℝ => cfg.dinkelbachSlackObj alpha q.2.1 q.2.2.1 q.2.2.2)
        {q | cfg.IsDinkelbachSlackFeasible q.1 q.2.1 q.2.2.1 q.2.2.2}
        (xStar, cfg.gainPower xStar, Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq),
          |xStar - cfg.x0|) := by
  have hcanon_eq :
      ∀ x : ℝ,
        cfg.dinkelbachSlackObj alpha (cfg.gainPower x)
            (Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) |x - cfg.x0| =
          (cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
            alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x)) +
            alpha * cfg.Pt * cfg.T :=
    fun x => cfg.dinkelbachSlackObj_canonicalSlack hv.ne' alpha x
  constructor
  · intro hmax q hq
    rcases cfg.dinkelbachSlackObj_le_mrcGap hT hv hsigma hPt halpha hP hq with ⟨hC4, hle⟩
    have hx_feas : cfg.IsMRCFeasible q.1 := ⟨hq.1, hC4⟩
    have hgap_le :
        cfg.commDuration q.1 * Real.logb 2 (1 + cfg.gainPower q.1 / cfg.sigmaSq) -
            alpha * (cfg.movementEnergy q.1 + cfg.Pt * cfg.commDuration q.1) ≤
          cfg.commDuration xStar * Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq) -
            alpha * (cfg.movementEnergy xStar + cfg.Pt * cfg.commDuration xStar) :=
      hmax hx_feas
    change
      cfg.dinkelbachSlackObj alpha q.2.1 q.2.2.1 q.2.2.2 ≤
        cfg.dinkelbachSlackObj alpha (cfg.gainPower xStar)
          (Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq)) |xStar - cfg.x0|
    rw [hcanon_eq xStar]
    linarith
  · intro hmax x hx
    have hq_feas :
        (x, cfg.gainPower x, Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq), |x - cfg.x0|) ∈
          {q | cfg.IsDinkelbachSlackFeasible q.1 q.2.1 q.2.2.1 q.2.2.2} :=
      cfg.canonicalSlack_isDinkelbachSlackFeasible hsigma hPt hx.1 hx.2
    have hle :
        cfg.dinkelbachSlackObj alpha (cfg.gainPower x)
            (Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq)) |x - cfg.x0| ≤
          cfg.dinkelbachSlackObj alpha (cfg.gainPower xStar)
            (Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq)) |xStar - cfg.x0| :=
      hmax hq_feas
    rw [hcanon_eq x, hcanon_eq xStar] at hle
    change
      cfg.commDuration x * Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) -
          alpha * (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) ≤
        cfg.commDuration xStar * Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq) -
          alpha * (cfg.movementEnergy xStar + cfg.Pt * cfg.commDuration xStar)
    linarith

/-- Global maximizer equivalence between the MRC energy efficiency problem and the Dinkelbach
slack reformulation `dinkelbachSlackObj` at optimal parameter `α⋆ = cfg.algAlpha xStar`. -/
theorem isMaxOn_mrcEnergyEfficiency_iff_isMaxOn_dinkelbachSlackObj (cfg : DownlinkConfig)
    (hT : 0 < cfg.T) (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 ≤ cfg.Pt) (hRth : 0 < cfg.Rth) (hP : cfg.Pt ≤ cfg.driverPower)
    {xStar : ℝ} (hxStar : cfg.IsMRCFeasible xStar) :
    IsMaxOn cfg.mrcEnergyEfficiency {x | cfg.IsMRCFeasible x} xStar ↔
      IsMaxOn
        (fun q : ℝ × ℝ × ℝ × ℝ =>
          cfg.dinkelbachSlackObj (cfg.algAlpha xStar) q.2.1 q.2.2.1 q.2.2.2)
        {q | cfg.IsDinkelbachSlackFeasible q.1 q.2.1 q.2.2.1 q.2.2.2}
        (xStar, cfg.gainPower xStar, Real.logb 2 (1 + cfg.gainPower xStar / cfg.sigmaSq),
          |xStar - cfg.x0|) := by
  have hden_pos : ∀ x ∈ {x | cfg.IsMRCFeasible x}, 0 < algDen cfg x := fun x hx =>
    cfg.mrcDen_pos_of_isMRCFeasible hRth hsigma hE0 hPt hx
  have halpha_nn : 0 ≤ cfg.algAlpha xStar :=
    cfg.algAlpha_nonneg_of_isMRCFeasible hRth hsigma hE0 hPt hxStar
  have hdink := PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap
    (num := algNum cfg) (den := algDen cfg) hxStar hden_pos
  have hslack := cfg.isMaxOn_dinkelbachSlackObj_iff_isMaxOn_mrcGap
    hT hv hsigma hPt halpha_nn hP xStar
  exact hdink.trans hslack

/-! ### Repaired SCA Convex Subproblem and Algorithm 1 Convergence -/

/-- Repaired SCA convex subproblem objective around local point $(\delta_0, \gamma_0)$:
$T \log_2(1 + \beta / \sigma^2) -
\frac{1}{2v}\left(\frac{\gamma_0}{\delta_0}\delta^2 + \frac{\delta_0}{\gamma_0}\gamma^2\right) -
\frac{\delta}{v}(\alpha P - \alpha P_{\mathrm{t}})$. -/
noncomputable def scaSubproblemObj (cfg : DownlinkConfig)
    (alpha delta0 gamma0 beta gamma delta : ℝ) : ℝ :=
  cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
    (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) -
    (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)

/-- Definitional unfolding lemma for `DownlinkConfig.scaSubproblemObj`. -/
lemma scaSubproblemObj_def (cfg : DownlinkConfig)
    (alpha delta0 gamma0 beta gamma delta : ℝ) :
    cfg.scaSubproblemObj alpha delta0 gamma0 beta gamma delta =
      cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) -
        (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) :=
  rfl

/-- First-order Taylor tangent minorant of $\sigma^2 2^\gamma - \sigma^2$ at $\gamma_0$:
$\sigma^2 2^{\gamma_0} - \sigma^2 + \sigma^2 2^{\gamma_0}(\gamma - \gamma_0) \ln 2$. -/
noncomputable def expLogTwoTangent (cfg : DownlinkConfig) (gamma0 gamma : ℝ) : ℝ :=
  cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq +
    cfg.sigmaSq * (2 : ℝ) ^ gamma0 * (gamma - gamma0) * Real.log 2

/-- Definitional unfolding lemma for `DownlinkConfig.expLogTwoTangent`. -/
lemma expLogTwoTangent_def (cfg : DownlinkConfig) (gamma0 gamma : ℝ) :
    cfg.expLogTwoTangent gamma0 gamma =
      cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq +
        cfg.sigmaSq * (2 : ℝ) ^ gamma0 * (gamma - gamma0) * Real.log 2 :=
  rfl

/-- Evaluation of `expLogTwoTangent` at its expansion point $\gamma_0$. -/
@[simp]
lemma expLogTwoTangent_self (cfg : DownlinkConfig) (gamma0 : ℝ) :
    cfg.expLogTwoTangent gamma0 gamma0 = cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq := by
  simp [expLogTwoTangent_def]

/-- Feasibility predicate for the repaired SCA convex subproblem around $(x_0, \delta_0, \gamma_0)$
with curvature parameter $\varepsilon$. -/
noncomputable def IsSCASubproblemFeasible (cfg : DownlinkConfig)
    (eps x0 delta0 gamma0 x beta gamma delta : ℝ) : Prop :=
  x ∈ movingRegion cfg.A ∧
    -cfg.sigmaSq < beta ∧
    x - cfg.x0 ≤ delta ∧
    cfg.x0 - x ≤ delta ∧
    cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
      (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) ∧
    beta ≤ cfg.gainPowerLowerSurrogate eps x0 x ∧
    cfg.gainPowerUpperSurrogate eps x0 x ≤ cfg.expLogTwoTangent gamma0 gamma

/-- Definitional unfolding lemma for `DownlinkConfig.IsSCASubproblemFeasible`. -/
lemma isSCASubproblemFeasible_def (cfg : DownlinkConfig)
    (eps x0 delta0 gamma0 x beta gamma delta : ℝ) :
    cfg.IsSCASubproblemFeasible eps x0 delta0 gamma0 x beta gamma delta =
      (x ∈ movingRegion cfg.A ∧
        -cfg.sigmaSq < beta ∧
        x - cfg.x0 ≤ delta ∧
        cfg.x0 - x ≤ delta ∧
        cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
          (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) ∧
        beta ≤ cfg.gainPowerLowerSurrogate eps x0 x ∧
        cfg.gainPowerUpperSurrogate eps x0 x ≤ cfg.expLogTwoTangent gamma0 gamma) :=
  rfl

/-- Minorization `scaSubproblemObj ≤ dinkelbachSlackObj` for $v \ge 0$, $\delta_0 > 0$, and
$\gamma_0 > 0$. -/
theorem scaSubproblemObj_le_dinkelbachSlackObj (cfg : DownlinkConfig) (hv : 0 ≤ cfg.v)
    {delta0 gamma0 : ℝ} (hdelta0 : 0 < delta0) (hgamma0 : 0 < gamma0)
    (alpha beta gamma delta : ℝ) :
    cfg.scaSubproblemObj alpha delta0 gamma0 beta gamma delta ≤
      cfg.dinkelbachSlackObj alpha beta gamma delta := by
  rw [scaSubproblemObj_def, dinkelbachSlackObj_def]
  have hbilin := PaperLib.Optimization.Dinkelbach.bilinear_le_half_weighted_sq
    (δ := delta) (γ := gamma) hdelta0 hgamma0
  have hdiv :
      delta * gamma / cfg.v ≤
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hbilin hv
    have hid :
        (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) / cfg.v =
          (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) := by
      ring
    linarith
  linarith

/-- Exact tangency `scaSubproblemObj = dinkelbachSlackObj` at $(\delta, \gamma) = (\delta_0,
\gamma_0)$ for $\delta_0 > 0$ and $\gamma_0 > 0$. -/
theorem scaSubproblemObj_self (cfg : DownlinkConfig)
    {delta0 gamma0 : ℝ} (hdelta0 : 0 < delta0) (hgamma0 : 0 < gamma0)
    (alpha beta : ℝ) :
    cfg.scaSubproblemObj alpha delta0 gamma0 beta gamma0 delta0 =
      cfg.dinkelbachSlackObj alpha beta gamma0 delta0 := by
  rw [scaSubproblemObj_def, dinkelbachSlackObj_def]
  have hself := PaperLib.Optimization.Dinkelbach.bilinear_eq_half_weighted_sq_self hdelta0 hgamma0
  have hterm :
      (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta0 ^ 2 + (delta0 / gamma0) * gamma0 ^ 2) =
        delta0 * gamma0 / cfg.v := by
    calc
      (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta0 ^ 2 + (delta0 / gamma0) * gamma0 ^ 2)
          = ((1 / 2) * ((gamma0 / delta0) * delta0 ^ 2 + (delta0 / gamma0) * gamma0 ^ 2)) /
              cfg.v := by ring
      _ = delta0 * gamma0 / cfg.v := by rw [← hself]
  rw [hterm]

/-- Tangent lower bound
`expLogTwoTangent gamma0 gamma ≤ cfg.sigmaSq * (2 : ℝ) ^ gamma - cfg.sigmaSq` whenever
$\sigma^2 \ge 0$. -/
theorem expLogTwoTangent_le (cfg : DownlinkConfig) (hsigma : 0 ≤ cfg.sigmaSq)
    (gamma0 gamma : ℝ) :
    cfg.expLogTwoTangent gamma0 gamma ≤ cfg.sigmaSq * (2 : ℝ) ^ gamma - cfg.sigmaSq := by
  rw [expLogTwoTangent_def]
  have htan := PaperLib.Optimization.Dinkelbach.two_rpow_tangent_le gamma gamma0
  have hmul := mul_le_mul_of_nonneg_left htan hsigma
  linarith

/-- Inner feasibility inclusion: any point feasible for the repaired SCA subproblem is feasible for
the Dinkelbach slack reformulation. -/
theorem isDinkelbachSlackFeasible_of_isSCASubproblemFeasible (cfg : DownlinkConfig)
    (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt) (hv : 0 ≤ cfg.v)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x0 delta0 gamma0 x beta gamma delta : ℝ}
    (hdelta0 : 0 < delta0) (hgamma0 : 0 < gamma0)
    (hfeas : cfg.IsSCASubproblemFeasible eps x0 delta0 gamma0 x beta gamma delta) :
    cfg.IsDinkelbachSlackFeasible x beta gamma delta := by
  rw [isSCASubproblemFeasible_def] at hfeas
  rw [isDinkelbachSlackFeasible_def]
  rcases hfeas with ⟨hxA, hbeta_gt, hC8, hC9, hC10, hC11, hC12⟩
  have hbilin := PaperLib.Optimization.Dinkelbach.bilinear_le_half_weighted_sq
    (δ := delta) (γ := gamma) hdelta0 hgamma0
  have hdiv :
      delta * gamma / cfg.v ≤
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hbilin hv
    have hid :
        (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) / cfg.v =
          (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) := by
      ring
    linarith
  have hC5 : cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) - delta * gamma / cfg.v := by
    linarith
  have hC6 : beta ≤ cfg.gainPower x :=
    hC11.trans (cfg.gainPowerLowerSurrogate_le hPt heps x0 x)
  have hC7 : Real.logb 2 (1 + cfg.gainPower x / cfg.sigmaSq) ≤ gamma := by
    have hgp_le : cfg.gainPower x ≤ cfg.sigmaSq * (2 : ℝ) ^ gamma - cfg.sigmaSq :=
      (cfg.le_gainPowerUpperSurrogate hPt heps x0 x).trans
        (hC12.trans (cfg.expLogTwoTangent_le hsigma.le gamma0 gamma))
    have harg_le : 1 + cfg.gainPower x / cfg.sigmaSq ≤ (2 : ℝ) ^ gamma := by
      have hdiv_le : (cfg.gainPower x + cfg.sigmaSq) / cfg.sigmaSq ≤ (2 : ℝ) ^ gamma := by
        rw [div_le_iff₀ hsigma]
        linarith
      have hid :
          1 + cfg.gainPower x / cfg.sigmaSq = (cfg.gainPower x + cfg.sigmaSq) / cfg.sigmaSq := by
        field_simp [hsigma.ne']
        ring
      linarith
    have harg_pos : 0 < 1 + cfg.gainPower x / cfg.sigmaSq := by
      have hgp := cfg.gainPower_nonneg hPt x
      positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  exact ⟨hxA, hbeta_gt, hC5, hC6, hC7, hC8, hC9⟩

/-- Canonical slack variables at an MRC-feasible point $x_0$ are feasible for the repaired SCA
subproblem centered at $x_0$. -/
theorem canonicalSlack_isSCASubproblemFeasible (cfg : DownlinkConfig)
    (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt) (eps x0 : ℝ)
    (hx0 : x0 ∈ movingRegion cfg.A)
    (hC4 : cfg.Rth ≤ cfg.commDuration x0 * Real.logb 2 (1 + cfg.gainPower x0 / cfg.sigmaSq)) :
    cfg.IsSCASubproblemFeasible eps x0 |x0 - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower x0 / cfg.sigmaSq))
      x0 (cfg.gainPower x0) (Real.logb 2 (1 + cfg.gainPower x0 / cfg.sigmaSq))
      |x0 - cfg.x0| := by
  rw [isSCASubproblemFeasible_def]
  set delta0 : ℝ := |x0 - cfg.x0|
  set gamma0 : ℝ := Real.logb 2 (1 + cfg.gainPower x0 / cfg.sigmaSq)
  have hgp : 0 ≤ cfg.gainPower x0 := cfg.gainPower_nonneg hPt x0
  have hquad_eq :
      (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta0 ^ 2 + (delta0 / gamma0) * gamma0 ^ 2) =
        delta0 * gamma0 / cfg.v := by
    by_cases hd : delta0 = 0 <;> by_cases hg : gamma0 = 0 <;> simp [hd, hg]
    field_simp [hd, hg]
    ring
  have hC10 :
      cfg.Rth ≤ cfg.T * Real.logb 2 (1 + cfg.gainPower x0 / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * delta0 ^ 2 + (delta0 / gamma0) * gamma0 ^ 2) := by
    rw [hquad_eq]
    have hid :
        cfg.T * gamma0 - delta0 * gamma0 / cfg.v = cfg.commDuration x0 * gamma0 := by
      rw [commDuration_def]
      ring
    linarith
  have hC11 : cfg.gainPower x0 ≤ cfg.gainPowerLowerSurrogate eps x0 x0 := by
    rw [gainPowerLowerSurrogate_self]
  have hC12 : cfg.gainPowerUpperSurrogate eps x0 x0 ≤ cfg.expLogTwoTangent gamma0 gamma0 := by
    rw [gainPowerUpperSurrogate_self, expLogTwoTangent_self]
    have harg_pos : 0 < 1 + cfg.gainPower x0 / cfg.sigmaSq := by positivity
    have hrpow : (2 : ℝ) ^ gamma0 = 1 + cfg.gainPower x0 / cfg.sigmaSq :=
      Real.rpow_logb (by norm_num) (by norm_num) harg_pos
    rw [hrpow]
    have hid : cfg.sigmaSq * (1 + cfg.gainPower x0 / cfg.sigmaSq) - cfg.sigmaSq =
        cfg.gainPower x0 := by
      field_simp [hsigma.ne']
      ring
    rw [hid]
  exact ⟨hx0, by linarith, le_abs_self _,
    (le_abs_self (cfg.x0 - x0)).trans_eq (abs_sub_comm cfg.x0 x0), hC10, hC11, hC12⟩

/-- Joint concavity of `scaSubproblemObj` in $(\beta, \gamma, \delta)$ on
$\{(\beta, \gamma, \delta) : -\sigma^2 < \beta\}$. -/
theorem concaveOn_scaSubproblemObj (cfg : DownlinkConfig)
    (hT : 0 ≤ cfg.T) (hsigma : 0 < cfg.sigmaSq) (hv : 0 < cfg.v)
    {delta0 gamma0 : ℝ} (hdelta0 : 0 < delta0) (hgamma0 : 0 < gamma0) (alpha : ℝ) :
    ConcaveOn ℝ {p : ℝ × ℝ × ℝ | -cfg.sigmaSq < p.1}
      (fun p : ℝ × ℝ × ℝ => cfg.scaSubproblemObj alpha delta0 gamma0 p.1 p.2.1 p.2.2) := by
  refine ⟨fun p hp q hq a b ha hb hab => ?_, fun p hp q hq a b ha hb hab => ?_⟩
  · exact convex_Ioi (-cfg.sigmaSq) hp hq ha hb hab
  · simp only [scaSubproblemObj_def]
    change a * (cfg.T * Real.logb 2 (1 + p.1 / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * p.2.2 ^ 2 + (delta0 / gamma0) * p.2.1 ^ 2) -
        (p.2.2 / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)) +
      b * (cfg.T * Real.logb 2 (1 + q.1 / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) * ((gamma0 / delta0) * q.2.2 ^ 2 + (delta0 / gamma0) * q.2.1 ^ 2) -
        (q.2.2 / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)) ≤
      cfg.T * Real.logb 2 (1 + (a * p.1 + b * q.1) / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) *
          ((gamma0 / delta0) * (a * p.2.2 + b * q.2.2) ^ 2 +
            (delta0 / gamma0) * (a * p.2.1 + b * q.2.1) ^ 2) -
        ((a * p.2.2 + b * q.2.2) / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)
    have hu1 : 0 < 1 + p.1 / cfg.sigmaSq := by
      have hid : 1 + p.1 / cfg.sigmaSq = (cfg.sigmaSq + p.1) / cfg.sigmaSq := by
        field_simp [hsigma.ne']
      rw [hid]
      exact div_pos (by linarith [show -cfg.sigmaSq < p.1 from hp]) hsigma
    have hu2 : 0 < 1 + q.1 / cfg.sigmaSq := by
      have hid : 1 + q.1 / cfg.sigmaSq = (cfg.sigmaSq + q.1) / cfg.sigmaSq := by
        field_simp [hsigma.ne']
      rw [hid]
      exact div_pos (by linarith [show -cfg.sigmaSq < q.1 from hq]) hsigma
    have harg :
        1 + (a * p.1 + b * q.1) / cfg.sigmaSq =
          a * (1 + p.1 / cfg.sigmaSq) + b * (1 + q.1 / cfg.sigmaSq) := by
      calc
        1 + (a * p.1 + b * q.1) / cfg.sigmaSq
            = (a + b) + (a * p.1 + b * q.1) / cfg.sigmaSq := by rw [hab]
        _ = a * (1 + p.1 / cfg.sigmaSq) + b * (1 + q.1 / cfg.sigmaSq) := by ring
    have hlog_raw := strictConcaveOn_log_Ioi.concaveOn.2 hu1 hu2 ha hb hab
    simp only [smul_eq_mul] at hlog_raw
    have hlog2 :
        a * Real.logb 2 (1 + p.1 / cfg.sigmaSq) + b * Real.logb 2 (1 + q.1 / cfg.sigmaSq) ≤
          Real.logb 2 (1 + (a * p.1 + b * q.1) / cfg.sigmaSq) := by
      rw [harg, ← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv := div_le_div_of_nonneg_right hlog_raw hlog2_pos.le
      rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
      exact hdiv
    have hTlog :
        a * (cfg.T * Real.logb 2 (1 + p.1 / cfg.sigmaSq)) +
            b * (cfg.T * Real.logb 2 (1 + q.1 / cfg.sigmaSq)) ≤
          cfg.T * Real.logb 2 (1 + (a * p.1 + b * q.1) / cfg.sigmaSq) := by
      have hmul := mul_le_mul_of_nonneg_left hlog2 hT
      linarith
    have hw1 : 0 ≤ (1 / (2 * cfg.v)) * (gamma0 / delta0) := by positivity
    have hw2 : 0 ≤ (1 / (2 * cfg.v)) * (delta0 / gamma0) := by positivity
    have hquad_raw := (PaperLib.Optimization.Dinkelbach.convexOn_weighted_sq_sum hw1 hw2).2
      (Set.mem_univ (p.2.2, p.2.1)) (Set.mem_univ (q.2.2, q.2.1)) ha hb hab
    change (1 / (2 * cfg.v)) * (gamma0 / delta0) * (a * p.2.2 + b * q.2.2) ^ 2 +
        (1 / (2 * cfg.v)) * (delta0 / gamma0) * (a * p.2.1 + b * q.2.1) ^ 2 ≤
      a * ((1 / (2 * cfg.v)) * (gamma0 / delta0) * p.2.2 ^ 2 +
          (1 / (2 * cfg.v)) * (delta0 / gamma0) * p.2.1 ^ 2) +
        b * ((1 / (2 * cfg.v)) * (gamma0 / delta0) * q.2.2 ^ 2 +
          (1 / (2 * cfg.v)) * (delta0 / gamma0) * q.2.1 ^ 2) at hquad_raw
    have hquad :
        (1 / (2 * cfg.v)) *
            ((gamma0 / delta0) * (a * p.2.2 + b * q.2.2) ^ 2 +
              (delta0 / gamma0) * (a * p.2.1 + b * q.2.1) ^ 2) ≤
          a * ((1 / (2 * cfg.v)) *
              ((gamma0 / delta0) * p.2.2 ^ 2 + (delta0 / gamma0) * p.2.1 ^ 2)) +
            b * ((1 / (2 * cfg.v)) *
              ((gamma0 / delta0) * q.2.2 ^ 2 + (delta0 / gamma0) * q.2.1 ^ 2)) := by
      linarith
    have hlin :
        a * ((p.2.2 / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)) +
            b * ((q.2.2 / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)) =
          ((a * p.2.2 + b * q.2.2) / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) := by
      ring
    linarith

/-- Joint convexity of the feasible set of the repaired SCA subproblem in
$(x, \beta, \gamma, \delta) \in \mathbb{R}^4$. -/
theorem convex_scaSubproblemFeasible (cfg : DownlinkConfig)
    (hT : 0 ≤ cfg.T) (hsigma : 0 < cfg.sigmaSq) (hv : 0 < cfg.v)
    {eps : ℝ} (heps : 0 ≤ eps) (x0 : ℝ) {delta0 gamma0 : ℝ}
    (hdelta0 : 0 < delta0) (hgamma0 : 0 < gamma0) :
    Convex ℝ {q : ℝ × ℝ × ℝ × ℝ |
      cfg.IsSCASubproblemFeasible eps x0 delta0 gamma0 q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isSCASubproblemFeasible_def] at hq₁ hq₂ ⊢
  rcases hq₁ with ⟨hxA₁, hbeta₁, hC8₁, hC9₁, hC10₁, hC11₁, hC12₁⟩
  rcases hq₂ with ⟨hxA₂, hbeta₂, hC8₂, hC9₂, hC10₂, hC11₂, hC12₂⟩
  change (a * q₁.1 + b * q₂.1) ∈ movingRegion cfg.A ∧
    -cfg.sigmaSq < a * q₁.2.1 + b * q₂.2.1 ∧
    (a * q₁.1 + b * q₂.1) - cfg.x0 ≤ a * q₁.2.2.2 + b * q₂.2.2.2 ∧
    cfg.x0 - (a * q₁.1 + b * q₂.1) ≤ a * q₁.2.2.2 + b * q₂.2.2.2 ∧
    cfg.Rth ≤ cfg.T * Real.logb 2 (1 + (a * q₁.2.1 + b * q₂.2.1) / cfg.sigmaSq) -
      (1 / (2 * cfg.v)) *
        ((gamma0 / delta0) * (a * q₁.2.2.2 + b * q₂.2.2.2) ^ 2 +
          (delta0 / gamma0) * (a * q₁.2.2.1 + b * q₂.2.2.1) ^ 2) ∧
    a * q₁.2.1 + b * q₂.2.1 ≤ cfg.gainPowerLowerSurrogate eps x0 (a * q₁.1 + b * q₂.1) ∧
    cfg.gainPowerUpperSurrogate eps x0 (a * q₁.1 + b * q₂.1) ≤
      cfg.expLogTwoTangent gamma0 (a * q₁.2.2.1 + b * q₂.2.2.1)
  refine ⟨convex_movingRegion cfg.A hxA₁ hxA₂ ha hb hab,
    convex_Ioi (-cfg.sigmaSq) hbeta₁ hbeta₂ ha hb hab, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hC8₁ ha
    have h2 := mul_le_mul_of_nonneg_left hC8₂ hb
    have hx0 : a * cfg.x0 + b * cfg.x0 = cfg.x0 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hC9₁ ha
    have h2 := mul_le_mul_of_nonneg_left hC9₂ hb
    have hx0 : a * cfg.x0 + b * cfg.x0 = cfg.x0 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hconc := (cfg.concaveOn_scaSubproblemObj hT hsigma hv hdelta0 hgamma0 0).2
      hbeta₁ hbeta₂ ha hb hab
    simp only [scaSubproblemObj_def] at hconc
    change a * (cfg.T * Real.logb 2 (1 + q₁.2.1 / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) *
          ((gamma0 / delta0) * q₁.2.2.2 ^ 2 + (delta0 / gamma0) * q₁.2.2.1 ^ 2) -
        (q₁.2.2.2 / cfg.v) * (0 * cfg.driverPower - 0 * cfg.Pt)) +
      b * (cfg.T * Real.logb 2 (1 + q₂.2.1 / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) *
          ((gamma0 / delta0) * q₂.2.2.2 ^ 2 + (delta0 / gamma0) * q₂.2.2.1 ^ 2) -
        (q₂.2.2.2 / cfg.v) * (0 * cfg.driverPower - 0 * cfg.Pt)) ≤
      cfg.T * Real.logb 2 (1 + (a * q₁.2.1 + b * q₂.2.1) / cfg.sigmaSq) -
        (1 / (2 * cfg.v)) *
          ((gamma0 / delta0) * (a * q₁.2.2.2 + b * q₂.2.2.2) ^ 2 +
            (delta0 / gamma0) * (a * q₁.2.2.1 + b * q₂.2.2.1) ^ 2) -
        ((a * q₁.2.2.2 + b * q₂.2.2.2) / cfg.v) * (0 * cfg.driverPower - 0 * cfg.Pt) at hconc
    have h1 := mul_le_mul_of_nonneg_left hC10₁ ha
    have h2 := mul_le_mul_of_nonneg_left hC10₂ hb
    have hR : a * cfg.Rth + b * cfg.Rth = cfg.Rth := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hconc := (cfg.concaveOn_gainPowerLowerSurrogate heps x0).2
      (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hconc
    have h1 := mul_le_mul_of_nonneg_left hC11₁ ha
    have h2 := mul_le_mul_of_nonneg_left hC11₂ hb
    linarith
  · have hconv := (cfg.convexOn_gainPowerUpperSurrogate heps x0).2
      (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    have h1 := mul_le_mul_of_nonneg_left hC12₁ ha
    have h2 := mul_le_mul_of_nonneg_left hC12₂ hb
    have haff :
        a * cfg.expLogTwoTangent gamma0 q₁.2.2.1 + b * cfg.expLogTwoTangent gamma0 q₂.2.2.1 =
          cfg.expLogTwoTangent gamma0 (a * q₁.2.2.1 + b * q₂.2.2.1) := by
      simp only [expLogTwoTangent_def]
      calc
        a * (cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq +
              cfg.sigmaSq * (2 : ℝ) ^ gamma0 * (q₁.2.2.1 - gamma0) * Real.log 2) +
            b * (cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq +
              cfg.sigmaSq * (2 : ℝ) ^ gamma0 * (q₂.2.2.1 - gamma0) * Real.log 2)
            = (a + b) * (cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq) +
                cfg.sigmaSq * (2 : ℝ) ^ gamma0 *
                  (a * q₁.2.2.1 + b * q₂.2.2.1 - (a + b) * gamma0) * Real.log 2 := by ring
        _ = cfg.sigmaSq * (2 : ℝ) ^ gamma0 - cfg.sigmaSq +
              cfg.sigmaSq * (2 : ℝ) ^ gamma0 *
                (a * q₁.2.2.1 + b * q₂.2.2.1 - gamma0) * Real.log 2 := by
            rw [hab, one_mul, one_mul]
    linarith

private lemma alg_iterate_isMRCFeasible (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hPt : 0 ≤ cfg.Pt)
    (hP : cfg.Pt ≤ cfg.driverPower) {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ}
    (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k,
      cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    ∀ k, cfg.IsMRCFeasible (x k) := by
  intro k
  cases k with
  | zero => exact hx0
  | succ m =>
    have hdink := cfg.isDinkelbachSlackFeasible_of_isSCASubproblemFeasible hsigma hPt hv.le heps
      (hpos m).1 (hpos m).2 (hfeas m)
    have hmrc := cfg.dinkelbachSlackObj_le_mrcGap hT hv hsigma hPt (le_refl 0) hP hdink
    exact ⟨hdink.1, hmrc.1⟩

/-- Objective value of the repaired SCA subproblem attained at step `k + 1` for Dinkelbach
parameter `cfg.algAlpha (x k)`. -/
noncomputable def algSubproblemValue (cfg : DownlinkConfig)
    (x beta gamma delta : ℕ → ℝ) (k : ℕ) : ℝ :=
  cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
    (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))

/-- Definitional unfolding lemma for `DownlinkConfig.algSubproblemValue`. -/
lemma algSubproblemValue_def (cfg : DownlinkConfig)
    (x beta gamma delta : ℕ → ℝ) (k : ℕ) :
    cfg.algSubproblemValue x beta gamma delta k =
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)) :=
  rfl

private lemma algSubproblemValue_sub_le_dinkelbachGap (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    (hRth : 0 < cfg.Rth) (hP : cfg.Pt ≤ cfg.driverPower)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} {k : ℕ} (hxk : cfg.IsMRCFeasible (x k))
    (hposk : 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeask : cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T ≤
      PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
        (cfg.algAlpha (x k)) (x (k + 1)) := by
  have hdink := cfg.isDinkelbachSlackFeasible_of_isSCASubproblemFeasible hsigma hPt hv.le heps
    hposk.1 hposk.2 hfeask
  have halpha_nn := cfg.algAlpha_nonneg_of_isMRCFeasible hRth hsigma hE0 hPt hxk
  have hsca := cfg.scaSubproblemObj_le_dinkelbachSlackObj hv.le hposk.1 hposk.2
    (cfg.algAlpha (x k)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))
  have hmrc := cfg.dinkelbachSlackObj_le_mrcGap hT hv hsigma hPt halpha_nn hP hdink
  rw [algSubproblemValue_def, PaperLib.Optimization.Dinkelbach.dinkelbachGap_def]
  change cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)) -
      cfg.algAlpha (x k) * cfg.Pt * cfg.T ≤
    cfg.commDuration (x (k + 1)) * Real.logb 2 (1 + cfg.gainPower (x (k + 1)) / cfg.sigmaSq) -
      cfg.algAlpha (x k) *
        (cfg.movementEnergy (x (k + 1)) + cfg.Pt * cfg.commDuration (x (k + 1)))
  linarith

private lemma zero_le_algSubproblemValue_sub (cfg : DownlinkConfig) (hv : cfg.v ≠ 0)
    {x beta gamma delta : ℕ → ℝ} {k : ℕ} (hdenk : algDen cfg (x k) ≠ 0)
    (hposk : 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hstepk : cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.algSubproblemValue x beta gamma delta k) :
    0 ≤ cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T := by
  have hself_sca := cfg.scaSubproblemObj_self hposk.1 hposk.2
    (cfg.algAlpha (x k)) (cfg.gainPower (x k))
  have hcanon := cfg.dinkelbachSlackObj_canonicalSlack hv (cfg.algAlpha (x k)) (x k)
  have hgap0 : algNum cfg (x k) - cfg.algAlpha (x k) * algDen cfg (x k) = 0 := by
    change algNum cfg (x k) - (algNum cfg (x k) / algDen cfg (x k)) * algDen cfg (x k) = 0
    rw [div_mul_cancel₀ _ hdenk, sub_self]
  dsimp only [algNum, algDen] at hgap0
  linarith

private noncomputable def algSurrogate (cfg : DownlinkConfig)
    (x beta gamma delta : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if y = x k then 0
  else if y = x (k + 1) then
    cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T
  else PaperLib.Optimization.Dinkelbach.dinkelbachGap
    (algNum cfg) (algDen cfg) (cfg.algAlpha (x k)) y

private lemma algSurrogate_self (cfg : DownlinkConfig)
    (x beta gamma delta : ℕ → ℝ) (k : ℕ) :
    algSurrogate cfg x beta gamma delta k (x k) = 0 := by
  simp [algSurrogate]

private lemma algSurrogate_minor_touch (cfg : DownlinkConfig) (hT : 0 < cfg.T) (hv : 0 < cfg.v)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt) (hRth : 0 < cfg.Rth)
    (hP : cfg.Pt ≤ cfg.driverPower) {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    (∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y}, 0 < algDen cfg y) ∧
      (∀ k, x k ∈ {y : ℝ | cfg.IsMRCFeasible y}) ∧
      (∀ k, ∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y},
        algSurrogate cfg x beta gamma delta k y ≤
          PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
            (PaperLib.Optimization.Dinkelbach.fractionalRatio
              (algNum cfg) (algDen cfg) (x k)) y) ∧
      (∀ k,
        algSurrogate cfg x beta gamma delta k (x k) =
          PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
            (PaperLib.Optimization.Dinkelbach.fractionalRatio
              (algNum cfg) (algDen cfg) (x k)) (x k)) := by
  have hden : ∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y}, 0 < algDen cfg y := fun y hy =>
    cfg.mrcDen_pos_of_isMRCFeasible hRth hsigma hE0 hPt hy
  have hxS : ∀ k, x k ∈ {y : ℝ | cfg.IsMRCFeasible y} :=
    alg_iterate_isMRCFeasible cfg hT hv hsigma hPt hP heps hx0 hpos hfeas
  refine ⟨hden, hxS, ?_, ?_⟩
  · intro k y _
    change algSurrogate cfg x beta gamma delta k y ≤
      PaperLib.Optimization.Dinkelbach.dinkelbachGap
        (algNum cfg) (algDen cfg) (cfg.algAlpha (x k)) y
    dsimp only [algSurrogate]
    split_ifs with h1 h2
    · rw [h1]
      exact (PaperLib.Optimization.Dinkelbach.dinkelbachGap_self
        (num := algNum cfg) (den := algDen cfg) (hden (x k) (hxS k)).ne').ge
    · rw [h2]
      exact algSubproblemValue_sub_le_dinkelbachGap cfg hT hv hsigma hE0 hPt hRth hP heps
        (hxS k) (hpos k) (hfeas k)
    · exact le_rfl
  · intro k
    rw [algSurrogate_self]
    exact (PaperLib.Optimization.Dinkelbach.dinkelbachGap_self
      (num := algNum cfg) (den := algDen cfg) (hden (x k) (hxS k)).ne').symm

private lemma algSurrogate_spec (cfg : DownlinkConfig) (hT : 0 < cfg.T) (hv : 0 < cfg.v)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt) (hRth : 0 < cfg.Rth)
    (hP : cfg.Pt ≤ cfg.driverPower) {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    (hstep : ∀ k, cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    (∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y}, 0 < algDen cfg y) ∧
      (∀ k, x k ∈ {y : ℝ | cfg.IsMRCFeasible y}) ∧
      (∀ k, ∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y},
        algSurrogate cfg x beta gamma delta k y ≤
          PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
            (PaperLib.Optimization.Dinkelbach.fractionalRatio
              (algNum cfg) (algDen cfg) (x k)) y) ∧
      (∀ k,
        algSurrogate cfg x beta gamma delta k (x k) =
          PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
            (PaperLib.Optimization.Dinkelbach.fractionalRatio
              (algNum cfg) (algDen cfg) (x k)) (x k)) ∧
      (∀ k,
        algSurrogate cfg x beta gamma delta k (x k) ≤
          algSurrogate cfg x beta gamma delta k (x (k + 1))) := by
  obtain ⟨hden, hxS, hminor, htouch⟩ :=
    algSurrogate_minor_touch cfg hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas
  refine ⟨hden, hxS, hminor, htouch, ?_⟩
  intro k
  rw [algSurrogate_self]
  dsimp only [algSurrogate]
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_algSubproblemValue_sub cfg hv.ne' (hden (x k) (hxS k)).ne' (hpos k) (hstep k)
  · exact False.elim (h2 rfl)

/-- **Monotonicity of the Dinkelbach–SCA iteration**: for any feasible SCA iterate sequence solving
the repaired convex subproblem at each step, the updated Dinkelbach energy-efficiency sequence
`k ↦ cfg.algAlpha (x k)` is monotone nondecreasing. -/
theorem alg_monotone_alpha (cfg : DownlinkConfig) (hT : 0 < cfg.T) (hv : 0 < cfg.v)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt) (hRth : 0 < cfg.Rth)
    (hP : cfg.Pt ≤ cfg.driverPower) {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    (hstep : ∀ k, cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    Monotone (fun k => cfg.algAlpha (x k)) := by
  obtain ⟨hden, hxS, hminor, htouch, hstep_g⟩ :=
    algSurrogate_spec cfg hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas hstep
  exact PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_monotone
    hden hxS hminor htouch hstep_g

/-- **Strict improvement of the Dinkelbach–SCA iteration**: if at step `k` the repaired SCA
subproblem strictly improves over the current expansion point, then
`cfg.algAlpha (x k) < cfg.algAlpha (x (k + 1))`. -/
theorem alg_strict_alpha_of_lt (cfg : DownlinkConfig) (hT : 0 < cfg.T) (hv : 0 < cfg.v)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt) (hRth : 0 < cfg.Rth)
    (hP : cfg.Pt ≤ cfg.driverPower) {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    {k : ℕ}
    (hlt : cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| <
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) :
    cfg.algAlpha (x k) < cfg.algAlpha (x (k + 1)) := by
  obtain ⟨hden, hxS, hminor, htouch⟩ :=
    algSurrogate_minor_touch cfg hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas
  have hself_sca := cfg.scaSubproblemObj_self (hpos k).1 (hpos k).2
    (cfg.algAlpha (x k)) (cfg.gainPower (x k))
  have hcanon := cfg.dinkelbachSlackObj_canonicalSlack hv.ne' (cfg.algAlpha (x k)) (x k)
  have hgap0 : algNum cfg (x k) - cfg.algAlpha (x k) * algDen cfg (x k) = 0 := by
    have hden_ne : algDen cfg (x k) ≠ 0 := (hden (x k) (hxS k)).ne'
    change algNum cfg (x k) - (algNum cfg (x k) / algDen cfg (x k)) * algDen cfg (x k) = 0
    rw [div_mul_cancel₀ _ hden_ne, sub_self]
  dsimp only [algNum, algDen] at hgap0
  have hpos_sub :
      0 < cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T := by
    rw [algSubproblemValue_def]
    linarith
  have hle_gap := algSubproblemValue_sub_le_dinkelbachGap cfg hT hv hsigma hE0 hPt hRth hP heps
    (hxS k) (hpos k) (hfeas k)
  have hne : x (k + 1) ≠ x k := by
    intro heq
    have hgap_k1 :
        PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
          (cfg.algAlpha (x k)) (x (k + 1)) = 0 := by
      rw [heq]
      exact PaperLib.Optimization.Dinkelbach.dinkelbachGap_self
        (num := algNum cfg) (den := algDen cfg) (hden (x k) (hxS k)).ne'
    linarith
  have hlt_g :
      algSurrogate cfg x beta gamma delta k (x k) <
        algSurrogate cfg x beta gamma delta k (x (k + 1)) := by
    rw [algSurrogate_self]
    dsimp only [algSurrogate]
    simp only [hne, ↓reduceIte]
    exact hpos_sub
  exact PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_strict_of_lt
    hden hxS hminor htouch hlt_g

/-- **Convergence and finite $\epsilon$-termination of the Dinkelbach–SCA iteration**: whenever $U$
upper-bounds `cfg.algAlpha` on MRC-feasible positions, `k ↦ cfg.algAlpha (x k)` converges to a
limit $L \le U$ and satisfies `cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k) < tol` for all
$k \ge N$ for every `tol > 0`. -/
theorem alg_tendsto_alpha_and_finite_termination (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    (hRth : 0 < cfg.Rth) (hP : cfg.Pt ≤ cfg.driverPower)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    (hstep : ∀ k, cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    {U : ℝ} (hU : ∀ y, cfg.IsMRCFeasible y → cfg.algAlpha y ≤ U) :
    (∃ L ≤ U, Tendsto (fun k => cfg.algAlpha (x k)) atTop (𝓝 L)) ∧
      (∀ {tol : ℝ}, 0 < tol →
        ∃ N, ∀ k ≥ N, cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k) < tol) := by
  obtain ⟨hden, hxS, hminor, htouch, hstep_g⟩ :=
    algSurrogate_spec cfg hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas hstep
  refine ⟨PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_tendsto
    hden hxS hminor htouch hstep_g hU, ?_⟩
  intro tol htol
  exact PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_finite_termination_of_le
    hden hxS hminor htouch hstep_g hU htol

/-- **Upper-bounded convergence of the Dinkelbach–SCA iteration**: for any channel-gain maximizer
$\bar{x}$ on $[0, A]$, the updated Dinkelbach energy-efficiency sequence `k ↦ cfg.algAlpha (x k)`
converges to a limit $L \le \mathrm{EE}_{\mathrm{ub}}(\bar{x})$. -/
theorem alg_tendsto_alpha_le_eeUpperBound (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt)
    (hRth : 0 < cfg.Rth) (hP : cfg.Pt ≤ cfg.driverPower)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    (hstep : ∀ k, cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    {xBar : ℝ}
    (hmax : IsMaxOn (fun y => ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar) :
    ∃ L ≤ cfg.eeUpperBound xBar, Tendsto (fun k => cfg.algAlpha (x k)) atTop (𝓝 L) := by
  have hU : ∀ y, cfg.IsMRCFeasible y → cfg.algAlpha y ≤ cfg.eeUpperBound xBar := by
    intro y hy
    rw [cfg.algAlpha_eq_mrcEnergyEfficiency y]
    exact cfg.mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible
      hE0 hPt hsigma hRth.le hmax hy
  exact (cfg.alg_tendsto_alpha_and_finite_termination hT hv hsigma hE0 hPt.le hRth hP heps
    hx0 hpos hfeas hstep hU).1

/-- **Subproblem value convergence and stopping-criterion termination**: for any feasible SCA
iterate sequence with `cfg.algAlpha` bounded above by $U$, the subproblem objective gain
`V k - cfg.algAlpha (x k) * cfg.Pt * cfg.T` is nonnegative and converges to $0$, consecutive
subproblem values satisfy `V (k + 1) - V k → 0`, and for every `tol > 0` there exists $N$ such
that `|V (k + 1) - V k| < tol` for all $k \ge N$. -/
theorem alg_subproblemObj_gain_tendsto (cfg : DownlinkConfig) (hT : 0 < cfg.T)
    (hv : 0 < cfg.v) (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    (hRth : 0 < cfg.Rth) (hP : cfg.Pt ≤ cfg.driverPower)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps)
    {x beta gamma delta : ℕ → ℝ} (hx0 : cfg.IsMRCFeasible (x 0))
    (hpos : ∀ k, 0 < |x k - cfg.x0| ∧ 0 < Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
    (hfeas : ∀ k, cfg.IsSCASubproblemFeasible eps (x k) |x k - cfg.x0|
      (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    (hstep : ∀ k, cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) (cfg.gainPower (x k))
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq)) |x k - cfg.x0| ≤
      cfg.scaSubproblemObj (cfg.algAlpha (x k)) |x k - cfg.x0|
        (Real.logb 2 (1 + cfg.gainPower (x k) / cfg.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)))
    {U : ℝ} (hU : ∀ y, cfg.IsMRCFeasible y → cfg.algAlpha y ≤ U) :
    (∀ k, 0 ≤ cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T) ∧
      Tendsto (fun k =>
        cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T)
        atTop (𝓝 0) ∧
      Tendsto (fun k =>
        cfg.algSubproblemValue x beta gamma delta (k + 1) -
          cfg.algSubproblemValue x beta gamma delta k)
        atTop (𝓝 0) ∧
      (∀ {tol : ℝ}, 0 < tol →
        ∃ N, ∀ k ≥ N,
          |cfg.algSubproblemValue x beta gamma delta (k + 1) -
            cfg.algSubproblemValue x beta gamma delta k| < tol) := by
  have hxS : ∀ k, x k ∈ {y : ℝ | cfg.IsMRCFeasible y} :=
    alg_iterate_isMRCFeasible cfg hT hv hsigma hPt hP heps hx0 hpos hfeas
  have hden : ∀ y ∈ {y : ℝ | cfg.IsMRCFeasible y}, 0 < algDen cfg y := fun y hy =>
    cfg.mrcDen_pos_of_isMRCFeasible hRth hsigma hE0 hPt hy
  have hnonneg :
      ∀ k, 0 ≤ cfg.algSubproblemValue x beta gamma delta k -
        cfg.algAlpha (x k) * cfg.Pt * cfg.T := fun k =>
    zero_le_algSubproblemValue_sub cfg hv.ne' (hden (x k) (hxS k)).ne' (hpos k) (hstep k)
  let M : ℝ := cfg.E0 * (cfg.A + |cfg.x0|) + cfg.Pt * cfg.T
  have hden_le : ∀ k, algDen cfg (x (k + 1)) ≤ M := by
    intro k
    have hx_mem : x (k + 1) ∈ movingRegion cfg.A := (hxS (k + 1)).1
    have habs_y : |x (k + 1)| ≤ cfg.A := by
      rw [abs_of_nonneg hx_mem.1]
      exact hx_mem.2
    have habs_sub : |x (k + 1) - cfg.x0| ≤ cfg.A + |cfg.x0| := by
      linarith [abs_sub (x (k + 1)) cfg.x0]
    have hmov_le : cfg.movementEnergy (x (k + 1)) ≤ cfg.E0 * (cfg.A + |cfg.x0|) := by
      rw [movementEnergy_def]
      exact mul_le_mul_of_nonneg_left habs_sub hE0
    have hcomm_le : cfg.commDuration (x (k + 1)) ≤ cfg.T := by
      rw [commDuration_def]
      exact sub_le_self cfg.T (div_nonneg (abs_nonneg _) hv.le)
    have hpt_le : cfg.Pt * cfg.commDuration (x (k + 1)) ≤ cfg.Pt * cfg.T :=
      mul_le_mul_of_nonneg_left hcomm_le hPt
    dsimp only [algDen, M]
    linarith
  have hmono := cfg.alg_monotone_alpha hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas hstep
  have hupper :
      ∀ k, cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T ≤
        M * (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) := by
    intro k
    have hgap := algSubproblemValue_sub_le_dinkelbachGap cfg hT hv hsigma hE0 hPt hRth hP heps
      (hxS k) (hpos k) (hfeas k)
    have hden_pos : 0 < algDen cfg (x (k + 1)) := hden (x (k + 1)) (hxS (k + 1))
    have hnum_eq : algNum cfg (x (k + 1)) = cfg.algAlpha (x (k + 1)) * algDen cfg (x (k + 1)) := by
      change algNum cfg (x (k + 1)) =
        (algNum cfg (x (k + 1)) / algDen cfg (x (k + 1))) * algDen cfg (x (k + 1))
      rw [div_mul_cancel₀ _ hden_pos.ne']
    have hgap_eq :
        PaperLib.Optimization.Dinkelbach.dinkelbachGap (algNum cfg) (algDen cfg)
            (cfg.algAlpha (x k)) (x (k + 1)) =
          algDen cfg (x (k + 1)) * (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) := by
      rw [PaperLib.Optimization.Dinkelbach.dinkelbachGap_def, hnum_eq]
      ring
    have hdiff_nn : 0 ≤ cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k) :=
      sub_nonneg.mpr (hmono (Nat.le_succ k))
    have hmul_le :
        algDen cfg (x (k + 1)) * (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) ≤
          M * (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) :=
      mul_le_mul_of_nonneg_right (hden_le k) hdiff_nn
    linarith
  obtain ⟨⟨L, _, hL⟩, _⟩ := cfg.alg_tendsto_alpha_and_finite_termination
    hT hv hsigma hE0 hPt hRth hP heps hx0 hpos hfeas hstep hU
  have hL_shift : Tendsto (fun k => cfg.algAlpha (x (k + 1))) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hdiff_alpha :
      Tendsto (fun k => cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) atTop (𝓝 0) := by
    simpa using hL_shift.sub hL
  have hbound_tendsto :
      Tendsto (fun k => M * (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hdiff_alpha
  have hV_gap :
      Tendsto (fun k =>
        cfg.algSubproblemValue x beta gamma delta k - cfg.algAlpha (x k) * cfg.Pt * cfg.T)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto hnonneg hupper
  have hV_gap_shift :
      Tendsto (fun k =>
        cfg.algSubproblemValue x beta gamma delta (k + 1) -
          cfg.algAlpha (x (k + 1)) * cfg.Pt * cfg.T)
        atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hV_gap
  have hV_diff_eq :
      (fun k =>
        cfg.algSubproblemValue x beta gamma delta (k + 1) -
          cfg.algSubproblemValue x beta gamma delta k) =
        fun k =>
          (cfg.algSubproblemValue x beta gamma delta (k + 1) -
              cfg.algAlpha (x (k + 1)) * cfg.Pt * cfg.T) -
            (cfg.algSubproblemValue x beta gamma delta k -
              cfg.algAlpha (x k) * cfg.Pt * cfg.T) +
            (cfg.algAlpha (x (k + 1)) - cfg.algAlpha (x k)) * (cfg.Pt * cfg.T) := by
    ext k
    ring
  have hV_diff :
      Tendsto (fun k =>
        cfg.algSubproblemValue x beta gamma delta (k + 1) -
          cfg.algSubproblemValue x beta gamma delta k)
        atTop (𝓝 0) := by
    rw [hV_diff_eq]
    simpa using (hV_gap_shift.sub hV_gap).add (hdiff_alpha.mul tendsto_const_nhds)
  refine ⟨hnonneg, hV_gap, hV_diff, ?_⟩
  intro tol htol
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hV_diff tol htol
  refine ⟨N, fun k hk => ?_⟩
  have hdist := hN k hk
  rwa [Real.dist_eq, sub_zero] at hdist

end DownlinkConfig

end Papers.arxiv_2508_05033
