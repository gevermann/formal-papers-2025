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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2508_05033.BenchmarkSchemes
public import Papers.arxiv_2508_05033.GainSurrogates
public import Papers.arxiv_2508_05033.SCASubproblem
public import Papers.arxiv_2508_05033.UpperBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Erratum Counterexample and Concrete SCA Algorithm Witnesses

This module formalizes the compiling source erratum counterexample for the un-repaired SCA
subproblem in `\eqref{obj}` and constraint C10 of `arXiv:2508.05033v1` (where the $1/v$ factor on
the quadratic surrogate is omitted), together with concrete intended-domain non-vacuity and
strict-ascent witnesses for Algorithm 1.

## Main declarations

- **Unrepaired SCA subproblem and source erratum counterexample**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.unrepairedSCASubproblemObj`,
    `Papers.arxiv_2508_05033.DownlinkConfig.unrepairedSCASubproblemObj_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.IsUnrepairedSCASubproblemFeasible`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isUnrepairedSCASubproblemFeasible_def`, and
    `Papers.arxiv_2508_05033.unrepaired_sca_erratum_counterexample`: counterexample on
    `table1SimConfig` ($v = 0.2\,\mathrm{m/s} \ne 1$) proving strict violation of minorization and
    tangency relative to `dinkelbachSlackObj` at `(0, gainPower 0, logb 2 21, 1/100)` as well as
    failure of inner feasibility (`IsUnrepairedSCASubproblemFeasible` holds at
    `(0, gainPower 0, 9 * logb 2 21, 1/10)` while `IsDinkelbachSlackFeasible` fails).
- **Concrete intended-domain SCA witnesses**:
  - `Papers.arxiv_2508_05033.scaBenchmarkConfig` and
    `Papers.arxiv_2508_05033.scaBenchmark_witness`: canonical SCA subproblem feasibility and
    Algorithm 1 monotonicity witness.
  - `Papers.arxiv_2508_05033.strict_alg_step_witness`: non-constant Algorithm 1 iterate sequence
    on `strictGainLinkConfig` moving from $x^0 = 1/2$ to $x^1 = 9/16$ with strict improvement
    `strictGainLinkConfig.algAlpha (1/2) < strictGainLinkConfig.algAlpha (9/16)`.

## Source correspondence

Formalizes the un-repaired subproblem `\eqref{obj}` / C10 in Section III-B and instantiates
Algorithm 1 on `table1SimConfig` (Table I) and `strictGainLinkConfig` from
`MA_EE.tex` (`arXiv:2508.05033v1`).

## Formalization Notes

In `MA_EE.tex` (`arXiv:2508.05033v1`), `\eqref{obj}` and constraint
C10 omit the $1/v$ prefactor on
$\frac{1}{2}\left(\frac{\gamma^i}{\delta^i}\delta^2 + \frac{\delta^i}{\gamma^i}\gamma^2\right)$,
disproved on `table1SimConfig` ($v = 1/5$) by `unrepaired_sca_erratum_counterexample`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2508_05033

namespace DownlinkConfig

/-! ### Unrepaired SCA Subproblem (Source Erratum Counterexample) -/

/-- Unrepaired SCA subproblem objective where the quadratic surrogate term omits the $1/v$ factor
present in the Dinkelbach slack objective. -/
noncomputable def unrepairedSCASubproblemObj (cfg : DownlinkConfig)
    (alpha delta0 gamma0 beta gamma delta : ℝ) : ℝ :=
  cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
    (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) -
    (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt)

/-- Definitional unfolding lemma for `DownlinkConfig.unrepairedSCASubproblemObj`. -/
lemma unrepairedSCASubproblemObj_def (cfg : DownlinkConfig)
    (alpha delta0 gamma0 beta gamma delta : ℝ) :
    cfg.unrepairedSCASubproblemObj alpha delta0 gamma0 beta gamma delta =
      cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
        (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) -
        (delta / cfg.v) * (alpha * cfg.driverPower - alpha * cfg.Pt) :=
  rfl

/-- Unrepaired SCA subproblem feasibility predicate where the throughput constraint omits the $1/v$
factor on the quadratic surrogate. -/
noncomputable def IsUnrepairedSCASubproblemFeasible (cfg : DownlinkConfig)
    (eps x0 delta0 gamma0 x beta gamma delta : ℝ) : Prop :=
  x ∈ movingRegion cfg.A ∧
    -cfg.sigmaSq < beta ∧
    x - cfg.x0 ≤ delta ∧
    cfg.x0 - x ≤ delta ∧
    cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
      (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) ∧
    beta ≤ cfg.gainPowerLowerSurrogate eps x0 x ∧
    cfg.gainPowerUpperSurrogate eps x0 x ≤ cfg.expLogTwoTangent gamma0 gamma

/-- Definitional unfolding lemma for `DownlinkConfig.IsUnrepairedSCASubproblemFeasible`. -/
lemma isUnrepairedSCASubproblemFeasible_def (cfg : DownlinkConfig)
    (eps x0 delta0 gamma0 x beta gamma delta : ℝ) :
    cfg.IsUnrepairedSCASubproblemFeasible eps x0 delta0 gamma0 x beta gamma delta =
      (x ∈ movingRegion cfg.A ∧
        -cfg.sigmaSq < beta ∧
        x - cfg.x0 ≤ delta ∧
        cfg.x0 - x ≤ delta ∧
        cfg.Rth ≤ cfg.T * Real.logb 2 (1 + beta / cfg.sigmaSq) -
          (1 / 2) * ((gamma0 / delta0) * delta ^ 2 + (delta0 / gamma0) * gamma ^ 2) ∧
        beta ≤ cfg.gainPowerLowerSurrogate eps x0 x ∧
        cfg.gainPowerUpperSurrogate eps x0 x ≤ cfg.expLogTwoTangent gamma0 gamma) :=
  rfl

end DownlinkConfig

/-! ### Source Erratum Counterexample and Concrete Intended-Domain Witnesses -/

private lemma table1SimConfig_gainPower_zero :
    table1SimConfig.gainPower 0 = 1 / 500000000 := by
  have hchan : ∀ n : Fin 16,
      channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n =
        (11 - 2 * Complex.I) / 100000 := by
    intro n
    rw [channelVec_apply]
    change ∑ l : Fin 10, star (table1SimConfig.G l n) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
        table1SimConfig.vartheta l)) = _
    have hg : ∀ l : Fin 10,
        star (table1SimConfig.G l n) *
          Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
            table1SimConfig.vartheta l)) =
          (((l : ℂ) + 1) - Complex.I) / 500000 := by
      intro l
      have hexp :
          Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
            table1SimConfig.vartheta l)) = 1 := by simp
      rw [hexp, mul_one]
      change starRingEnd ℂ ((((l : ℂ) + 1) + Complex.I) / 500000) = _
      have h500k : starRingEnd ℂ (500000 : ℂ) = 500000 := Complex.conj_ofReal 500000
      rw [map_div₀, map_add, map_add, Complex.conj_I, Complex.conj_natCast, map_one, h500k]
      ring
    simp_rw [hg, ← Finset.sum_div]
    have hsum : (∑ l : Fin 10, (((l : ℂ) + 1) - Complex.I)) = 55 - 10 * Complex.I := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum]
    ring
  have hnormSq :
      ‖channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0‖ ^ 2 =
        1 / 5000000 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hent : ∀ n : Fin 16,
        ‖channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n‖ ^ 2 =
          (1 / 80000000 : ℝ) := by
      intro n
      rw [hchan n, ← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
    change ∑ n : Fin 16,
      ‖channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n‖ ^ 2 =
      1 / 5000000
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [DownlinkConfig.gainPower_def, hnormSq]
  change (1 / 100 : ℝ) * (1 / 5000000) = 1 / 500000000
  norm_num

/-- **Compiling erratum counterexample**: on `table1SimConfig` ($v = 0.2\,\mathrm{m/s} \ne 1$),
omitting the $1/v$ prefactor on the quadratic surrogate causes:
1. Strict failure of both minorization and tangency relative to `dinkelbachSlackObj` at
   `(0, gainPower 0, logb 2 21, 1/100)` for every Dinkelbach parameter `alpha`;
2. Failure of the inner feasibility inclusion (`IsUnrepairedSCASubproblemFeasible` does not imply
   `IsDinkelbachSlackFeasible`), witnessed at `(0, gainPower 0, 9 * logb 2 21, 1/10)`. -/
theorem unrepaired_sca_erratum_counterexample :
    table1SimConfig.gainPower 0 = 1 / 500000000 ∧
      (∀ alpha : ℝ,
        table1SimConfig.dinkelbachSlackObj alpha (table1SimConfig.gainPower 0)
            (Real.logb 2 21) (1 / 100) <
          table1SimConfig.unrepairedSCASubproblemObj alpha (1 / 100) (Real.logb 2 21)
            (table1SimConfig.gainPower 0) (Real.logb 2 21) (1 / 100)) ∧
      table1SimConfig.IsUnrepairedSCASubproblemFeasible
        table1SimConfig.gainPowerCurvatureBound 0 (1 / 100) (Real.logb 2 21)
        0 (table1SimConfig.gainPower 0) (9 * Real.logb 2 21) (1 / 10) ∧
      ¬ table1SimConfig.IsDinkelbachSlackFeasible
          0 (table1SimConfig.gainPower 0) (9 * Real.logb 2 21) (1 / 10) := by
  have hgp0 : table1SimConfig.gainPower 0 = 1 / 500000000 := table1SimConfig_gainPower_zero
  have hsigma : table1SimConfig.sigmaSq = 1 / 10 ^ 10 := rfl
  have hT : table1SimConfig.T = 5 := rfl
  have hv : table1SimConfig.v = 1 / 5 := rfl
  have hRth : table1SimConfig.Rth = 5 := rfl
  have hA : table1SimConfig.A = 1 / 50 := rfl
  have hx0 : table1SimConfig.x0 = 1 / 100 := rfl
  have hsnr_arg : 1 + table1SimConfig.gainPower 0 / table1SimConfig.sigmaSq = 21 := by
    rw [hgp0, hsigma]
    norm_num
  have hlog_gt : (4 : ℝ) < Real.logb 2 21 := by
    have h16 : (4 : ℝ) = Real.logb 2 (2 ^ (4 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    rw [h16]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog_lt : Real.logb 2 21 < 5 := by
    have h32 : (5 : ℝ) = Real.logb 2 (2 ^ (5 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    rw [h32]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog_ne : Real.logb 2 21 ≠ 0 := by linarith
  refine ⟨hgp0, ?_, ?_, ?_⟩
  · intro alpha
    rw [DownlinkConfig.dinkelbachSlackObj_def, DownlinkConfig.unrepairedSCASubproblemObj_def]
    rw [hsnr_arg, hT, hv]
    have hquad :
        ((Real.logb 2 21 / (1 / 100)) * (1 / 100) ^ 2 +
          ((1 / 100) / Real.logb 2 21) * (Real.logb 2 21) ^ 2) =
          Real.logb 2 21 / 50 := by
      field_simp [hlog_ne]
      ring
    rw [hquad]
    linarith
  · rw [DownlinkConfig.isUnrepairedSCASubproblemFeasible_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_movingRegion_iff, hA]
      norm_num
    · rw [hgp0, hsigma]
      norm_num
    · rw [hx0]
      norm_num
    · rw [hx0]
      norm_num
    · rw [hRth, hT, hsnr_arg]
      have hquad :
          ((Real.logb 2 21 / (1 / 100)) * (1 / 10) ^ 2 +
            ((1 / 100) / Real.logb 2 21) * (9 * Real.logb 2 21) ^ 2) =
            (181 / 100) * Real.logb 2 21 := by
        field_simp [hlog_ne]
        ring
      rw [hquad]
      linarith
    · rw [table1SimConfig.gainPowerLowerSurrogate_self]
    · rw [table1SimConfig.gainPowerUpperSurrogate_self, DownlinkConfig.expLogTwoTangent_def,
        hsigma, hgp0]
      have hrpow : (2 : ℝ) ^ Real.logb 2 21 = 21 :=
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
      rw [hrpow]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiff : 0 ≤ 9 * Real.logb 2 21 - Real.logb 2 21 := by linarith
      have hlin_pos :
          0 ≤ (1 / 10 ^ 10 : ℝ) * 21 * (9 * Real.logb 2 21 - Real.logb 2 21) * Real.log 2 := by
        positivity
      linarith
  · rw [DownlinkConfig.isDinkelbachSlackFeasible_def]
    rintro ⟨_, _, hC5, _, _, _, _⟩
    rw [hRth, hT, hsnr_arg, hv] at hC5
    have hdiv : (1 / 10 : ℝ) * (9 * Real.logb 2 21) / (1 / 5) = (9 / 2) * Real.logb 2 21 := by
      ring
    rw [hdiv] at hC5
    linarith

/-- Explicit non-degenerate two-path downlink configuration with driver power
$P = E_0 v = 2 \ge P_{\mathrm{t}}$ for instantiating the SCA subproblem and iterative Dinkelbach–SCA
convergence theorems. -/
@[reducible] noncomputable def scaBenchmarkConfig : DownlinkConfig where
  N := 2
  L := 2
  G := Matrix.of fun i j : Fin 2 =>
    if i = 0 then (if j = 0 then 1 + Complex.I else 2 - Complex.I)
    else (if j = 0 then 1 - 2 * Complex.I else 3 + Complex.I)
  lam := 2
  vartheta := ![-1 / 2, 1 / 2]
  sigmaSq := 1
  E0 := 2
  v := 1
  T := 4
  Pt := 2
  Rth := 1
  A := 2
  x0 := 1

/-- Non-vacuity witness instantiating the curvature bound, canonical SCA subproblem feasibility,
and Dinkelbach–SCA monotonicity on `scaBenchmarkConfig`. -/
lemma scaBenchmark_witness :
    0 ≤ scaBenchmarkConfig.gainPowerCurvatureBound ∧
      scaBenchmarkConfig.IsMRCFeasible 0 ∧
      scaBenchmarkConfig.IsSCASubproblemFeasible scaBenchmarkConfig.gainPowerCurvatureBound 0
        |(0 : ℝ) - scaBenchmarkConfig.x0|
        (Real.logb 2 (1 + scaBenchmarkConfig.gainPower 0 / scaBenchmarkConfig.sigmaSq))
        0 (scaBenchmarkConfig.gainPower 0)
        (Real.logb 2 (1 + scaBenchmarkConfig.gainPower 0 / scaBenchmarkConfig.sigmaSq))
        |(0 : ℝ) - scaBenchmarkConfig.x0| ∧
      Monotone (fun _ : ℕ => scaBenchmarkConfig.algAlpha 0) := by
  have hT : scaBenchmarkConfig.T = 4 := rfl
  have hv : scaBenchmarkConfig.v = 1 := rfl
  have hsigma : scaBenchmarkConfig.sigmaSq = 1 := rfl
  have hE0 : scaBenchmarkConfig.E0 = 2 := rfl
  have hPt : scaBenchmarkConfig.Pt = 2 := rfl
  have hRth : scaBenchmarkConfig.Rth = 1 := rfl
  have hA : scaBenchmarkConfig.A = 2 := rfl
  have hx0_eq : scaBenchmarkConfig.x0 = 1 := rfl
  have hcurv : 0 ≤ scaBenchmarkConfig.gainPowerCurvatureBound :=
    scaBenchmarkConfig.gainPowerCurvatureBound_nonneg (by rw [hPt]; norm_num)
  have h0 : channelVec scaBenchmarkConfig.G scaBenchmarkConfig.lam
      scaBenchmarkConfig.vartheta 0 0 = 2 + Complex.I := by
    rw [channelVec_apply]
    change ∑ l : Fin 2, star (scaBenchmarkConfig.G l 0) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * scaBenchmarkConfig.vartheta l)) = _
    rw [Fin.sum_univ_two]
    simp
    ring
  have h1 : channelVec scaBenchmarkConfig.G scaBenchmarkConfig.lam
      scaBenchmarkConfig.vartheta 0 1 = 5 := by
    rw [channelVec_apply]
    change ∑ l : Fin 2, star (scaBenchmarkConfig.G l 1) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * scaBenchmarkConfig.vartheta l)) = _
    rw [Fin.sum_univ_two]
    simp
    ring
  have hnormSq : ‖channelVec scaBenchmarkConfig.G scaBenchmarkConfig.lam
      scaBenchmarkConfig.vartheta 0‖ ^ 2 = 30 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 2, ‖channelVec scaBenchmarkConfig.G scaBenchmarkConfig.lam
      scaBenchmarkConfig.vartheta 0 i‖ ^ 2 = 30
    rw [Fin.sum_univ_two, h0, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  have hgp0 : scaBenchmarkConfig.gainPower 0 = 60 := by
    rw [DownlinkConfig.gainPower_def, hnormSq, hPt]
    norm_num
  have hcomm0 : scaBenchmarkConfig.commDuration 0 = 3 := by
    rw [DownlinkConfig.commDuration_def, hT, hx0_eq, hv]
    norm_num
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (1 + 60 / 1) := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hC4 :
      scaBenchmarkConfig.Rth ≤ scaBenchmarkConfig.commDuration 0 *
        Real.logb 2 (1 + scaBenchmarkConfig.gainPower 0 / scaBenchmarkConfig.sigmaSq) := by
    rw [hRth, hcomm0, hgp0, hsigma]
    linarith
  have hmem0 : (0 : ℝ) ∈ movingRegion scaBenchmarkConfig.A := by
    rw [mem_movingRegion_iff, hA]
    norm_num
  have hfeas0 : scaBenchmarkConfig.IsMRCFeasible 0 := ⟨hmem0, hC4⟩
  have hsca0 := scaBenchmarkConfig.canonicalSlack_isSCASubproblemFeasible
    (by rw [hsigma]; norm_num) (by rw [hPt]; norm_num)
    scaBenchmarkConfig.gainPowerCurvatureBound 0 hmem0 hC4
  have hpos : ∀ _ : ℕ,
      0 < |(0 : ℝ) - scaBenchmarkConfig.x0| ∧
        0 < Real.logb 2 (1 + scaBenchmarkConfig.gainPower 0 / scaBenchmarkConfig.sigmaSq) := by
    intro _
    rw [hx0_eq, hgp0, hsigma]
    exact ⟨by norm_num, by linarith⟩
  have hdrv : scaBenchmarkConfig.Pt ≤ scaBenchmarkConfig.driverPower := by
    rw [DownlinkConfig.driverPower_def, hPt, hE0, hv]
    norm_num
  have hmono := scaBenchmarkConfig.alg_monotone_alpha
    (by rw [hT]; norm_num) (by rw [hv]; norm_num) (by rw [hsigma]; norm_num)
    (by rw [hE0]; norm_num) (by rw [hPt]; norm_num) (by rw [hRth]; norm_num) hdrv
    (le_refl scaBenchmarkConfig.gainPowerCurvatureBound)
    (x := fun _ => 0)
    (beta := fun _ => scaBenchmarkConfig.gainPower 0)
    (gamma := fun _ =>
      Real.logb 2 (1 + scaBenchmarkConfig.gainPower 0 / scaBenchmarkConfig.sigmaSq))
    (delta := fun _ => |(0 : ℝ) - scaBenchmarkConfig.x0|)
    hfeas0 hpos (fun _ => hsca0) (fun _ => le_rfl)
  exact ⟨hcurv, hfeas0, hsca0, hmono⟩

private lemma strictGainLinkConfig_gainPower_half :
    strictGainLinkConfig.gainPower (1 / 2) = 4 := by
  have hexp0 :
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * (1 / 2 : ℝ) *
        strictGainLinkConfig.vartheta 0)) = 1 := by
    have hv0 : strictGainLinkConfig.vartheta 0 = 0 := by simp
    rw [hv0]
    simp
  have hexp1 :
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * (1 / 2 : ℝ) *
        strictGainLinkConfig.vartheta 1)) = Complex.I := by
    have hv1 : strictGainLinkConfig.vartheta 1 = 1 := by simp
    rw [hv1]
    have harg : Complex.I * ↑(2 * Real.pi / 2 * (1 / 2 : ℝ) * (1 : ℝ)) =
        Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have h0 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta (1 / 2) 0 = 1 - Complex.I := by
    rw [channelVec_apply, Fin.sum_univ_two, hexp0, hexp1]
    simp
    ring
  have h1 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta (1 / 2) 1 = 0 := by
    rw [channelVec_apply, Fin.sum_univ_two]
    simp
  have hnormSq : ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta (1 / 2)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 2, ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta (1 / 2) i‖ ^ 2 = 2
    rw [Fin.sum_univ_two, h0, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  rw [DownlinkConfig.gainPower_def, hnormSq]
  change (2 : ℝ) * 2 = 4
  norm_num

private lemma strictGainLinkConfig_pathCrossCorr :
    pathCrossCorr strictGainLinkConfig.G 0 1 = -1 := by
  rw [pathCrossCorr_def]
  change ∑ n : Fin 2, strictGainLinkConfig.G 0 n * star (strictGainLinkConfig.G 1 n) = -1
  rw [Fin.sum_univ_two]
  simp

private lemma strictGainLinkConfig_gainPowerDeriv_half :
    strictGainLinkConfig.gainPowerDeriv (1 / 2) = 4 * Real.pi := by
  rw [DownlinkConfig.gainPowerDeriv_def]
  change ∑ a : Fin 2, ∑ b ∈ Finset.Ioi a,
    -(4 * Real.pi * strictGainLinkConfig.Pt * ‖pathCrossCorr strictGainLinkConfig.G a b‖ *
      (strictGainLinkConfig.vartheta b - strictGainLinkConfig.vartheta a) /
      strictGainLinkConfig.lam) *
      Real.sin (2 * Real.pi / strictGainLinkConfig.lam * (1 / 2) *
        (strictGainLinkConfig.vartheta b - strictGainLinkConfig.vartheta a) +
        Complex.arg (pathCrossCorr strictGainLinkConfig.G a b)) = 4 * Real.pi
  rw [Fin.sum_univ_two]
  have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero,
    strictGainLinkConfig_pathCrossCorr, norm_neg, norm_one, Complex.arg_neg_one]
  have hv0 : strictGainLinkConfig.vartheta 0 = 0 := by simp
  have hv1 : strictGainLinkConfig.vartheta 1 = 1 := by simp
  have hPt : strictGainLinkConfig.Pt = 2 := rfl
  have hlam : strictGainLinkConfig.lam = 2 := rfl
  rw [hv0, hv1, hPt, hlam]
  have harg : 2 * Real.pi / 2 * (1 / 2 : ℝ) * (1 - 0) + Real.pi = Real.pi / 2 + Real.pi := by
    ring
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  ring

private lemma strictGainLinkConfig_curvatureBound :
    strictGainLinkConfig.gainPowerCurvatureBound = 4 * Real.pi ^ 2 := by
  rw [DownlinkConfig.gainPowerCurvatureBound_def]
  change ∑ a : Fin 2, ∑ b ∈ Finset.Ioi a,
    8 * Real.pi ^ 2 * strictGainLinkConfig.Pt * ‖pathCrossCorr strictGainLinkConfig.G a b‖ *
      (strictGainLinkConfig.vartheta b - strictGainLinkConfig.vartheta a) ^ 2 /
      strictGainLinkConfig.lam ^ 2 = 4 * Real.pi ^ 2
  rw [Fin.sum_univ_two]
  have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero,
    strictGainLinkConfig_pathCrossCorr, norm_neg, norm_one]
  have hv0 : strictGainLinkConfig.vartheta 0 = 0 := by simp
  have hv1 : strictGainLinkConfig.vartheta 1 = 1 := by simp
  have hPt : strictGainLinkConfig.Pt = 2 := rfl
  have hlam : strictGainLinkConfig.lam = 2 := rfl
  rw [hv0, hv1, hPt, hlam]
  ring

private lemma strictGainLinkConfig_step0_feasible
    (hlog5_gt : (2 : ℝ) < Real.logb 2 5) (hlog5_lt : Real.logb 2 5 < 3)
    (hlog2_gt : (1 / 2 : ℝ) < Real.log 2)
    (hlog11_gt : Real.logb 2 5 + 1 / 8 < Real.logb 2 (11 / 2)) :
    strictGainLinkConfig.IsSCASubproblemFeasible strictGainLinkConfig.gainPowerCurvatureBound
      (1 / 2) |(1 / 2 : ℝ) - strictGainLinkConfig.x0|
      (Real.logb 2 (1 + strictGainLinkConfig.gainPower (1 / 2) / strictGainLinkConfig.sigmaSq))
      (9 / 16) (9 / 2) (Real.logb 2 5 + 1 / 2) (9 / 16) := by
  have hT : strictGainLinkConfig.T = 4 := rfl
  have hv : strictGainLinkConfig.v = 1 := rfl
  have hsigma : strictGainLinkConfig.sigmaSq = 1 := rfl
  have hRth : strictGainLinkConfig.Rth = 1 := rfl
  have hA : strictGainLinkConfig.A = 2 := rfl
  have hx0_eq : strictGainLinkConfig.x0 = 0 := rfl
  have hgp_half : strictGainLinkConfig.gainPower (1 / 2) = 4 := strictGainLinkConfig_gainPower_half
  have hderiv_half : strictGainLinkConfig.gainPowerDeriv (1 / 2) = 4 * Real.pi :=
    strictGainLinkConfig_gainPowerDeriv_half
  have heps_eq : strictGainLinkConfig.gainPowerCurvatureBound = 4 * Real.pi ^ 2 :=
    strictGainLinkConfig_curvatureBound
  have hlog5_ne : Real.logb 2 5 ≠ 0 := by linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  rw [DownlinkConfig.isSCASubproblemFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_movingRegion_iff, hA]
    norm_num
  · rw [hsigma]
    norm_num
  · rw [hx0_eq]
    norm_num
  · rw [hx0_eq]
    norm_num
  · rw [hRth, hT, hsigma, hgp_half, hx0_eq, hv]
    have harg1 : (1 : ℝ) + (9 / 2) / 1 = 11 / 2 := by norm_num
    have harg0 : (1 : ℝ) + 4 / 1 = 5 := by norm_num
    have habs : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
    rw [harg1, harg0, habs]
    have hquad :
        ((Real.logb 2 5 / (1 / 2)) * (9 / 16) ^ 2 +
          ((1 / 2) / Real.logb 2 5) * (Real.logb 2 5 + 1 / 2) ^ 2) =
          (145 / 128) * Real.logb 2 5 + 1 / 2 + 1 / (8 * Real.logb 2 5) := by
      field_simp [hlog5_ne]
      ring
    have hinv : 1 / (8 * Real.logb 2 5) < 1 / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hquad]
    linarith
  · rw [DownlinkConfig.gainPowerLowerSurrogate_def, hgp_half, hderiv_half, heps_eq]
    have hsub : (9 / 16 : ℝ) - 1 / 2 = 1 / 16 := by norm_num
    rw [hsub]
    nlinarith
  · rw [DownlinkConfig.gainPowerUpperSurrogate_def, DownlinkConfig.expLogTwoTangent_def,
      hgp_half, hderiv_half, heps_eq, hsigma]
    have harg0 : (1 : ℝ) + 4 / 1 = 5 := by norm_num
    rw [harg0]
    have hrpow : (2 : ℝ) ^ Real.logb 2 5 = 5 :=
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    rw [hrpow]
    have hsub : (9 / 16 : ℝ) - 1 / 2 = 1 / 16 := by norm_num
    rw [hsub]
    nlinarith

private lemma strictGainLinkConfig_step0_lt
    (hlog5_gt : (2 : ℝ) < Real.logb 2 5) (hlog5_lt : Real.logb 2 5 < 3)
    (hlog11_gt : Real.logb 2 5 + 1 / 8 < Real.logb 2 (11 / 2)) :
    strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (1 / 2))
        |(1 / 2 : ℝ) - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (1 / 2) / strictGainLinkConfig.sigmaSq))
        (strictGainLinkConfig.gainPower (1 / 2))
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (1 / 2) / strictGainLinkConfig.sigmaSq))
        |(1 / 2 : ℝ) - strictGainLinkConfig.x0| <
      strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (1 / 2))
        |(1 / 2 : ℝ) - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (1 / 2) / strictGainLinkConfig.sigmaSq))
        (9 / 2) (Real.logb 2 5 + 1 / 2) (9 / 16) := by
  have hT : strictGainLinkConfig.T = 4 := rfl
  have hv : strictGainLinkConfig.v = 1 := rfl
  have hsigma : strictGainLinkConfig.sigmaSq = 1 := rfl
  have hE0 : strictGainLinkConfig.E0 = 2 := rfl
  have hPt : strictGainLinkConfig.Pt = 2 := rfl
  have hx0_eq : strictGainLinkConfig.x0 = 0 := rfl
  have hdrv_eq : strictGainLinkConfig.driverPower = 2 := by
    norm_num [DownlinkConfig.driverPower_def, hE0, hv]
  have hgp_half : strictGainLinkConfig.gainPower (1 / 2) = 4 := strictGainLinkConfig_gainPower_half
  have hlog5_ne : Real.logb 2 5 ≠ 0 := by linarith
  rw [DownlinkConfig.scaSubproblemObj_def, DownlinkConfig.scaSubproblemObj_def,
    hT, hv, hsigma, hPt, hdrv_eq, hgp_half, hx0_eq]
  have harg0 : (1 : ℝ) + 4 / 1 = 5 := by norm_num
  have harg1 : (1 : ℝ) + (9 / 2) / 1 = 11 / 2 := by norm_num
  have habs : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
  rw [harg0, harg1, habs]
  have hquad0 :
      ((Real.logb 2 5 / (1 / 2)) * (1 / 2) ^ 2 +
        ((1 / 2) / Real.logb 2 5) * (Real.logb 2 5) ^ 2) =
        Real.logb 2 5 := by
    field_simp [hlog5_ne]
    ring
  have hquad1 :
      ((Real.logb 2 5 / (1 / 2)) * (9 / 16) ^ 2 +
        ((1 / 2) / Real.logb 2 5) * (Real.logb 2 5 + 1 / 2) ^ 2) =
        (145 / 128) * Real.logb 2 5 + 1 / 2 + 1 / (8 * Real.logb 2 5) := by
    field_simp [hlog5_ne]
    ring
  have hinv : 1 / (8 * Real.logb 2 5) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hquad0, hquad1]
  simp only [sub_self, mul_zero, sub_zero]
  have hdiv2 : (1 : ℝ) / (2 * 1) = 1 / 2 := by norm_num
  rw [hdiv2]
  linarith

private lemma strictGainLinkConfig_log_bounds :
    (2 : ℝ) < Real.logb 2 5 ∧
      Real.logb 2 5 < 3 ∧
      (1 / 2 : ℝ) < Real.log 2 ∧
      Real.logb 2 5 + 1 / 8 < Real.logb 2 (11 / 2) := by
  have hlog5_gt : (2 : ℝ) < Real.logb 2 5 := by
    have h4 : (2 : ℝ) = Real.logb 2 (2 ^ (2 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    nth_rw 1 [h4]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> norm_num
  have hlog5_lt : Real.logb 2 5 < 3 := by
    have h8 : (3 : ℝ) = Real.logb 2 (2 ^ (3 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    nth_rw 1 [h8]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> norm_num
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_lt : Real.exp 1 < 4 := by
      have hexp_d9 := Real.exp_one_lt_d9
      linarith
    have hlog4_gt : 1 < Real.log 4 := by
      have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      rw [h1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h22, Real.log_pow]
      norm_num
    linarith
  have hlog11_gt : Real.logb 2 5 + 1 / 8 < Real.logb 2 (11 / 2) := by
    have hpow_gt : (2 : ℝ) < (11 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
    have h1_lt : (1 : ℝ) < Real.logb 2 ((11 / 10 : ℝ) ^ (8 : ℕ)) := by
      have h21 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      rw [h21]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) hpow_gt
    have hpow_eq : Real.logb 2 ((11 / 10 : ℝ) ^ (8 : ℕ)) = 8 * Real.logb 2 (11 / 10) := by
      rw [Real.logb_pow]
      norm_num
    have hstep_log : (1 / 8 : ℝ) < Real.logb 2 (11 / 10) := by linarith
    have hprod_eq : (11 / 2 : ℝ) = 5 * (11 / 10) := by norm_num
    rw [hprod_eq, Real.logb_mul (by norm_num) (by norm_num)]
    linarith
  exact ⟨hlog5_gt, hlog5_lt, hlog2_gt, hlog11_gt⟩

/-- **Non-constant Dinkelbach–SCA strict improvement witness**: on `strictGainLinkConfig`,
starting at $x^0 = 1/2$ and taking the SCA subproblem iterate $(x^1, \beta^1, \gamma^1, \delta^1) =
(9/16, 9/2, \log_2 5 + 1/2, 9/16)$ followed by canonical slack iterates for $k \ge 1$ satisfies
all SCA subproblem feasibility and ascent hypotheses and yields a strict energy-efficiency
increase `strictGainLinkConfig.algAlpha (1/2) < strictGainLinkConfig.algAlpha (9/16)`. -/
theorem strict_alg_step_witness :
    let eps : ℝ := strictGainLinkConfig.gainPowerCurvatureBound
    let x : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else 9 / 16
    let beta : ℕ → ℝ := fun k =>
      if k = 0 then strictGainLinkConfig.gainPower (1 / 2)
      else if k = 1 then 9 / 2
      else strictGainLinkConfig.gainPower (9 / 16)
    let gamma : ℕ → ℝ := fun k =>
      if k = 0 then Real.logb 2 5
      else if k = 1 then Real.logb 2 5 + 1 / 2
      else Real.logb 2 (1 + strictGainLinkConfig.gainPower (9 / 16) / strictGainLinkConfig.sigmaSq)
    let delta : ℕ → ℝ := fun k =>
      if k = 0 then 1 / 2
      else if k = 1 then 9 / 16
      else |(9 / 16 : ℝ) - strictGainLinkConfig.x0|
    strictGainLinkConfig.IsMRCFeasible (x 0) ∧
      (∀ k, 0 < |x k - strictGainLinkConfig.x0| ∧
        0 < Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq)) ∧
      (∀ k, strictGainLinkConfig.IsSCASubproblemFeasible eps (x k) |x k - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
        (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) ∧
      (∀ k, strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x k))
          |x k - strictGainLinkConfig.x0|
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
          (strictGainLinkConfig.gainPower (x k))
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
          |x k - strictGainLinkConfig.x0| ≤
        strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x k))
          |x k - strictGainLinkConfig.x0|
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
          (beta (k + 1)) (gamma (k + 1)) (delta (k + 1))) ∧
      strictGainLinkConfig.algAlpha (1 / 2) < strictGainLinkConfig.algAlpha (9 / 16) := by
  intro eps x beta gamma delta
  have hT : strictGainLinkConfig.T = 4 := rfl
  have hv : strictGainLinkConfig.v = 1 := rfl
  have hsigma : strictGainLinkConfig.sigmaSq = 1 := rfl
  have hE0 : strictGainLinkConfig.E0 = 2 := rfl
  have hPt : strictGainLinkConfig.Pt = 2 := rfl
  have hRth : strictGainLinkConfig.Rth = 1 := rfl
  have hA : strictGainLinkConfig.A = 2 := rfl
  have hx0_eq : strictGainLinkConfig.x0 = 0 := rfl
  have hdrv_eq : strictGainLinkConfig.driverPower = 2 := by
    norm_num [DownlinkConfig.driverPower_def, hE0, hv]
  have hgp_half : strictGainLinkConfig.gainPower (1 / 2) = 4 := strictGainLinkConfig_gainPower_half
  have hx0_val : x 0 = 1 / 2 := rfl
  have hx1_val : x 1 = 9 / 16 := by simp [x]
  have hb1_val : beta 1 = 9 / 2 := by simp [beta]
  have hg1_val : gamma 1 = Real.logb 2 5 + 1 / 2 := by simp [gamma]
  have hd1_val : delta 1 = 9 / 16 := by simp [delta]
  obtain ⟨hlog5_gt, hlog5_lt, hlog2_gt, hlog11_gt⟩ := strictGainLinkConfig_log_bounds
  have hfeas0 : strictGainLinkConfig.IsMRCFeasible (x 0) := by
    rw [hx0_val]
    refine ⟨?_, ?_⟩
    · rw [mem_movingRegion_iff, hA]
      norm_num
    · rw [DownlinkConfig.mrcThroughput_eq_gainPower, DownlinkConfig.commDuration_def,
        hRth, hT, hx0_eq, hv, hgp_half, hsigma]
      have hnum : (4 : ℝ) - |1 / 2 - 0| / 1 = 7 / 2 := by norm_num
      have harg : (1 : ℝ) + 4 / 1 = 5 := by norm_num
      rw [hnum, harg]
      linarith
  have hfeas_zero :
      strictGainLinkConfig.IsSCASubproblemFeasible eps (x 0) |x 0 - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x 0) / strictGainLinkConfig.sigmaSq))
        (x 1) (beta 1) (gamma 1) (delta 1) := by
    rw [hx0_val, hx1_val, hb1_val, hg1_val, hd1_val]
    exact strictGainLinkConfig_step0_feasible hlog5_gt hlog5_lt hlog2_gt hlog11_gt
  have hlt_zero :
      strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x 0))
          |x 0 - strictGainLinkConfig.x0|
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x 0) / strictGainLinkConfig.sigmaSq))
          (strictGainLinkConfig.gainPower (x 0))
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x 0) / strictGainLinkConfig.sigmaSq))
          |x 0 - strictGainLinkConfig.x0| <
        strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x 0))
          |x 0 - strictGainLinkConfig.x0|
          (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x 0) / strictGainLinkConfig.sigmaSq))
          (beta 1) (gamma 1) (delta 1) := by
    rw [hx0_val, hb1_val, hg1_val, hd1_val]
    exact strictGainLinkConfig_step0_lt hlog5_gt hlog5_lt hlog11_gt
  have hdink1 := strictGainLinkConfig.isDinkelbachSlackFeasible_of_isSCASubproblemFeasible
    (by rw [hsigma]; norm_num) (by rw [hPt]; norm_num) (by rw [hv]; norm_num) (le_refl eps)
    (by rw [hx0_val, hx0_eq]; norm_num)
    (by rw [hx0_val, hgp_half, hsigma]; norm_num; linarith)
    hfeas_zero
  have hmrc1_gap := strictGainLinkConfig.dinkelbachSlackObj_le_mrcGap
    (by rw [hT]; norm_num) (by rw [hv]; norm_num) (by rw [hsigma]; norm_num)
    (by rw [hPt]; norm_num) (le_refl 0) (by rw [hPt, hdrv_eq]) hdink1
  have hmem1 : (9 / 16 : ℝ) ∈ movingRegion strictGainLinkConfig.A := by
    rw [← hx1_val]
    exact hdink1.1
  have hC4_1 :
      strictGainLinkConfig.Rth ≤ strictGainLinkConfig.commDuration (9 / 16) *
        Real.logb 2
          (1 + strictGainLinkConfig.gainPower (9 / 16) / strictGainLinkConfig.sigmaSq) := by
    rw [← hx1_val]
    exact hmrc1_gap.1
  have hlog1_pos :
      0 < Real.logb 2
        (1 + strictGainLinkConfig.gainPower (9 / 16) / strictGainLinkConfig.sigmaSq) := by
    have hcomm1 : strictGainLinkConfig.commDuration (9 / 16) = 55 / 16 := by
      rw [DownlinkConfig.commDuration_def, hT, hx0_eq, hv]
      norm_num
    rw [hRth, hcomm1] at hC4_1
    linarith
  have hxk_succ : ∀ m : ℕ, x (m + 1) = 9 / 16 := fun m => by simp [x]
  have hbk_succ : ∀ m : ℕ, beta (m + 2) = strictGainLinkConfig.gainPower (9 / 16) :=
    fun m => by simp [beta]
  have hgk_succ :
      ∀ m : ℕ, gamma (m + 2) =
        Real.logb 2 (1 + strictGainLinkConfig.gainPower (9 / 16) / strictGainLinkConfig.sigmaSq) :=
    fun m => by simp [gamma]
  have hdk_succ : ∀ m : ℕ, delta (m + 2) = |(9 / 16 : ℝ) - strictGainLinkConfig.x0| :=
    fun m => by simp [delta]
  have hpos : ∀ k, 0 < |x k - strictGainLinkConfig.x0| ∧
      0 < Real.logb 2
        (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq) := by
    intro k
    cases k with
    | zero =>
      rw [hx0_val, hx0_eq, hgp_half, hsigma]
      have harg0 : (1 : ℝ) + 4 / 1 = 5 := by norm_num
      rw [harg0]
      exact ⟨by norm_num, by linarith⟩
    | succ m =>
      rw [hxk_succ m]
      refine ⟨?_, hlog1_pos⟩
      rw [hx0_eq]
      norm_num
  have hfeas : ∀ k, strictGainLinkConfig.IsSCASubproblemFeasible eps (x k)
      |x k - strictGainLinkConfig.x0|
      (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
      (x (k + 1)) (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)) := by
    intro k
    cases k with
    | zero => exact hfeas_zero
    | succ m =>
      rw [hxk_succ m, hxk_succ (m + 1), hbk_succ m, hgk_succ m, hdk_succ m]
      exact strictGainLinkConfig.canonicalSlack_isSCASubproblemFeasible
        (by rw [hsigma]; norm_num) (by rw [hPt]; norm_num) eps (9 / 16) hmem1 hC4_1
  have hstep : ∀ k, strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x k))
        |x k - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
        (strictGainLinkConfig.gainPower (x k))
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
        |x k - strictGainLinkConfig.x0| ≤
      strictGainLinkConfig.scaSubproblemObj (strictGainLinkConfig.algAlpha (x k))
        |x k - strictGainLinkConfig.x0|
        (Real.logb 2 (1 + strictGainLinkConfig.gainPower (x k) / strictGainLinkConfig.sigmaSq))
        (beta (k + 1)) (gamma (k + 1)) (delta (k + 1)) := by
    intro k
    cases k with
    | zero => exact hlt_zero.le
    | succ m =>
      rw [hxk_succ m, hbk_succ m, hgk_succ m, hdk_succ m]
  have hstrict := strictGainLinkConfig.alg_strict_alpha_of_lt
    (by rw [hT]; norm_num) (by rw [hv]; norm_num) (by rw [hsigma]; norm_num)
    (by rw [hE0]; norm_num) (by rw [hPt]; norm_num) (by rw [hRth]; norm_num)
    (by rw [hPt, hdrv_eq]) (le_refl eps) hfeas0 hpos hfeas hlt_zero
  rw [hx0_val, hx1_val] at hstrict
  exact ⟨hfeas0, hpos, hfeas, hstep, hstrict⟩

end Papers.arxiv_2508_05033
