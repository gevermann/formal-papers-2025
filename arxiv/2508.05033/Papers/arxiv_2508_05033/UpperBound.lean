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

public import Papers.arxiv_2508_05033.ChannelModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Ratio Combining Reduction and Energy Efficiency Upper Bound

This module formalizes the Maximum Ratio Combining (MRC) beamforming reduction, the fixed-power
MRC optimality inequality, the channel-gain maximizer existence theorem, and the closed-form
energy efficiency upper bound with its exact attainment condition from `arXiv:2508.05033v1`
("Energy Efficiency Optimization for Movable Antenna-Aided Communication Systems" by Jingze
Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) under standard Lean axioms.

## Main declarations

- **MRC beamformer and reduced problem**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.mrcBeamformer`: MRC transmit beamformer
    $\mathbf{w}(x) = \sqrt{P_{\mathrm{t}}} \mathbf{h}(x) / \|\mathbf{h}(x)\|_2$ (set to $0$
    when $\mathbf{h}(x) = 0$) with norm, squared-norm, and SNR identities
    (`norm_mrcBeamformer_eq_of_ne_zero`, `normSq_mrcBeamformer_eq_of_ne_zero`,
    `normSq_mrcBeamformer_le`, `snr_mrcBeamformer_eq`).
  - `Papers.arxiv_2508_05033.DownlinkConfig.mrcTotalEnergy`,
    `Papers.arxiv_2508_05033.DownlinkConfig.mrcThroughput`,
    `Papers.arxiv_2508_05033.DownlinkConfig.mrcEnergyEfficiency`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.IsMRCFeasible`: MRC objective and feasibility
    predicate, equivalence lemmas with `totalEnergy`, `throughput`, `energyEfficiency`, and
    `IsJointFeasible`, and fixed-power MRC optimality
    `energyEfficiency_le_mrcEnergyEfficiency_of_normSq_eq`.
- **Channel-gain maximizer and energy efficiency upper bound**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.exists_maxChannelGainPos`: existence of a
    channel-gain maximizer $\bar{x} \in [0, A]$ by compactness and continuity.
  - `Papers.arxiv_2508_05033.DownlinkConfig.eeUpperBound`: closed-form upper bound
    $\mathrm{EE}_{\mathrm{ub}} = \log_2(1 + P_{\mathrm{t}} \|\mathbf{h}(\bar{x})\|_2^2 /
    \sigma^2) / P_{\mathrm{t}}$, with `eeUpperBound_nonneg`,
    `mrcEnergyEfficiency_le_eeUpperBound`, and
    `mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible`.
  - `Papers.arxiv_2508_05033.DownlinkConfig.mrcEnergyEfficiency_eq_eeUpperBound_of_x0_eq`,
    `Papers.arxiv_2508_05033.DownlinkConfig.isMRCFeasible_of_x0_eq_maxChannelGainPos`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.isMaxOn_mrcEnergyEfficiency_of_x0_eq`: exact
    feasibility and attainment of $\mathrm{EE}_{\mathrm{ub}}$ when $x^0 = \bar{x}$.
- **Intended-domain witnesses**:
  - Concrete feasibility, upper bound, and exact attainment witnesses on `twoPathLinkConfig` and
    `table1SimConfig`.

## Source correspondence

Formalizes the MRC reduction, Problem (10), Theorem 1, and Appendix A in Section III and
Appendix A of `MA_EE.tex` (`arXiv:2508.05033v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2508_05033

namespace DownlinkConfig

/-! ### MRC Beamformer and Reduced Optimization Problem -/

/-- Maximum Ratio Combining (MRC) transmit beamformer
$\mathbf{w}(x) = \sqrt{P_{\mathrm{t}}} \frac{\mathbf{h}(x)}{\|\mathbf{h}(x)\|_2}$ at movable
antenna position $x$, defaulting to $0$ when $\mathbf{h}(x) = 0$. -/
noncomputable def mrcBeamformer (cfg : DownlinkConfig) (x : ℝ) :
    EuclideanSpace ℂ (Fin cfg.N) :=
  if channelVec cfg.G cfg.lam cfg.vartheta x = 0 then 0
  else (↑(Real.sqrt cfg.Pt / ‖channelVec cfg.G cfg.lam cfg.vartheta x‖) : ℂ) •
    channelVec cfg.G cfg.lam cfg.vartheta x

/-- Definitional unfolding lemma for `DownlinkConfig.mrcBeamformer`. -/
lemma mrcBeamformer_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcBeamformer x =
      if channelVec cfg.G cfg.lam cfg.vartheta x = 0 then 0
      else (↑(Real.sqrt cfg.Pt / ‖channelVec cfg.G cfg.lam cfg.vartheta x‖) : ℂ) •
        channelVec cfg.G cfg.lam cfg.vartheta x :=
  rfl

/-- Squared Euclidean norm of the MRC beamformer when $P_{\mathrm{t}} \ge 0$ and
$\mathbf{h}(x) \ne 0$. -/
lemma normSq_mrcBeamformer_eq_of_ne_zero (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) {x : ℝ}
    (hx : channelVec cfg.G cfg.lam cfg.vartheta x ≠ 0) :
    ‖cfg.mrcBeamformer x‖ ^ 2 = cfg.Pt := by
  rw [mrcBeamformer_def]
  split_ifs with hzero
  · exact absurd hzero hx
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    have hnorm_pos : 0 < ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ := norm_pos_iff.mpr hx
    rw [div_mul_cancel₀ _ hnorm_pos.ne', Real.sq_sqrt hPt]

/-- Euclidean norm of the MRC beamformer when $P_{\mathrm{t}} \ge 0$ and
$\mathbf{h}(x) \ne 0$. -/
lemma norm_mrcBeamformer_eq_of_ne_zero (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) {x : ℝ}
    (hx : channelVec cfg.G cfg.lam cfg.vartheta x ≠ 0) :
    ‖cfg.mrcBeamformer x‖ = Real.sqrt cfg.Pt := by
  rw [← Real.sqrt_sq (norm_nonneg _), cfg.normSq_mrcBeamformer_eq_of_ne_zero hPt hx]

/-- Squared Euclidean norm of the MRC beamformer never exceeds $P_{\mathrm{t}}$ when
$P_{\mathrm{t}} \ge 0$. -/
lemma normSq_mrcBeamformer_le (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    ‖cfg.mrcBeamformer x‖ ^ 2 ≤ cfg.Pt := by
  by_cases hx : channelVec cfg.G cfg.lam cfg.vartheta x = 0
  · rw [mrcBeamformer_def]
    split_ifs
    simpa using hPt
  · rw [cfg.normSq_mrcBeamformer_eq_of_ne_zero hPt hx]

/-- Signal-to-noise ratio achieved by the MRC beamformer whenever $P_{\mathrm{t}} \ge 0$:
$\Gamma(\mathbf{w}_{\mathrm{MRC}}(x), x) = P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2 / \sigma^2$. -/
lemma snr_mrcBeamformer_eq (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    cfg.snr (cfg.mrcBeamformer x) x =
      cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
  by_cases hx : channelVec cfg.G cfg.lam cfg.vartheta x = 0
  · rw [snr_def, mrcBeamformer_def]
    split_ifs
    simp [hx]
  · rw [snr_def, mrcBeamformer_def]
    split_ifs
    rw [inner_smul_right]
    set h := channelVec cfg.G cfg.lam cfg.vartheta x
    have hinner : ⟪h, h⟫_ℂ = (↑(‖h‖ ^ 2) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hmul :
        (↑(Real.sqrt cfg.Pt / ‖h‖) : ℂ) * ⟪h, h⟫_ℂ =
          (↑(Real.sqrt cfg.Pt / ‖h‖ * ‖h‖ ^ 2) : ℂ) := by
      rw [hinner]
      push_cast
      ring
    have hnonneg : 0 ≤ Real.sqrt cfg.Pt / ‖h‖ * ‖h‖ ^ 2 := by positivity
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hx
    have hsimp : Real.sqrt cfg.Pt / ‖h‖ * ‖h‖ ^ 2 = Real.sqrt cfg.Pt * ‖h‖ := by
      field_simp [hnorm_pos.ne']
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg hnonneg, hsimp, mul_pow, Real.sq_sqrt hPt]

/-- Total energy consumption under MRC beamforming at position $x$:
$E_{\mathrm{MRC}}(x) = E_0 |x - x^0| + P_{\mathrm{t}} (T - |x - x^0| / v)$. -/
noncomputable def mrcTotalEnergy (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.movementEnergy x + cfg.Pt * cfg.commDuration x

/-- Definitional unfolding lemma for `DownlinkConfig.mrcTotalEnergy`. -/
lemma mrcTotalEnergy_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcTotalEnergy x = cfg.movementEnergy x + cfg.Pt * cfg.commDuration x :=
  rfl

/-- Achievable throughput under MRC beamforming at position $x$:
$R_{\mathrm{MRC}}(x) = (T - |x - x^0| / v)
\log_2(1 + P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2 / \sigma^2)$. -/
noncomputable def mrcThroughput (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.commDuration x *
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq)

/-- Definitional unfolding lemma for `DownlinkConfig.mrcThroughput`. -/
lemma mrcThroughput_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcThroughput x =
      cfg.commDuration x *
        Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq) :=
  rfl

/-- System energy efficiency under MRC beamforming at position $x$:
$\mathrm{EE}_{\mathrm{MRC}}(x) = R_{\mathrm{MRC}}(x) / E_{\mathrm{MRC}}(x)$. -/
noncomputable def mrcEnergyEfficiency (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.mrcThroughput x / cfg.mrcTotalEnergy x

/-- Definitional unfolding lemma for `DownlinkConfig.mrcEnergyEfficiency`. -/
lemma mrcEnergyEfficiency_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.mrcEnergyEfficiency x = cfg.mrcThroughput x / cfg.mrcTotalEnergy x :=
  rfl

/-- Feasibility predicate for the MRC position optimization problem:
$x \in [0, A]$ and $R_{\mathrm{TH}} \le R_{\mathrm{MRC}}(x)$. -/
noncomputable def IsMRCFeasible (cfg : DownlinkConfig) (x : ℝ) : Prop :=
  x ∈ movingRegion cfg.A ∧ cfg.Rth ≤ cfg.mrcThroughput x

/-- Definitional unfolding lemma for `DownlinkConfig.IsMRCFeasible`. -/
lemma isMRCFeasible_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.IsMRCFeasible x = (x ∈ movingRegion cfg.A ∧ cfg.Rth ≤ cfg.mrcThroughput x) :=
  rfl

/-- Componentwise characterization of `DownlinkConfig.IsMRCFeasible`. -/
lemma isMRCFeasible_iff (cfg : DownlinkConfig) (x : ℝ) :
    cfg.IsMRCFeasible x ↔ 0 ≤ x ∧ x ≤ cfg.A ∧ cfg.Rth ≤ cfg.mrcThroughput x := by
  rw [isMRCFeasible_def, mem_movingRegion_iff, and_assoc]

/-- MRC total energy is nonnegative whenever $E_0 \ge 0$, $P_{\mathrm{t}} \ge 0$, and the
communication duration is nonnegative. -/
lemma mrcTotalEnergy_nonneg (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0) (hPt : 0 ≤ cfg.Pt)
    (x : ℝ) (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.mrcTotalEnergy x :=
  add_nonneg (cfg.movementEnergy_nonneg hE0 x) (mul_nonneg hPt hcomm)

/-- MRC total energy is strictly positive whenever $E_0 \ge 0$, $P_{\mathrm{t}} > 0$, and the
communication duration is strictly positive. -/
lemma mrcTotalEnergy_pos (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt)
    {x : ℝ} (hcomm : 0 < cfg.commDuration x) :
    0 < cfg.mrcTotalEnergy x :=
  add_pos_of_nonneg_of_pos (cfg.movementEnergy_nonneg hE0 x) (mul_pos hPt hcomm)

/-- MRC throughput is nonnegative whenever $P_{\mathrm{t}} \ge 0$, $\sigma^2 \ge 0$, and the
communication duration is nonnegative. -/
lemma mrcThroughput_nonneg (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (hsigma : 0 ≤ cfg.sigmaSq)
    (x : ℝ) (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.mrcThroughput x := by
  rw [mrcThroughput_def]
  refine mul_nonneg hcomm (Real.logb_nonneg (by norm_num) ?_)
  have hsnr : 0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
    positivity
  linarith

/-- MRC energy efficiency is nonnegative whenever $E_0 \ge 0$, $P_{\mathrm{t}} \ge 0$,
$\sigma^2 \ge 0$, and the communication duration is nonnegative. -/
lemma mrcEnergyEfficiency_nonneg (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 ≤ cfg.Pt) (hsigma : 0 ≤ cfg.sigmaSq) (x : ℝ) (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.mrcEnergyEfficiency x :=
  div_nonneg (cfg.mrcThroughput_nonneg hPt hsigma x hcomm)
    (cfg.mrcTotalEnergy_nonneg hE0 hPt x hcomm)

/-- MRC throughput equals `cfg.throughput (cfg.mrcBeamformer x) x` whenever
$P_{\mathrm{t}} \ge 0$. -/
lemma mrcThroughput_eq_throughput_mrcBeamformer (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt)
    (x : ℝ) :
    cfg.mrcThroughput x = cfg.throughput (cfg.mrcBeamformer x) x := by
  rw [mrcThroughput_def, throughput_def, cfg.snr_mrcBeamformer_eq hPt x]

/-- MRC total energy equals `cfg.totalEnergy (cfg.mrcBeamformer x) x` whenever
$P_{\mathrm{t}} \ge 0$ and $\mathbf{h}(x) \ne 0$. -/
lemma mrcTotalEnergy_eq_totalEnergy_mrcBeamformer (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt)
    {x : ℝ} (hx : channelVec cfg.G cfg.lam cfg.vartheta x ≠ 0) :
    cfg.mrcTotalEnergy x = cfg.totalEnergy (cfg.mrcBeamformer x) x := by
  rw [mrcTotalEnergy_def, totalEnergy_def, cfg.normSq_mrcBeamformer_eq_of_ne_zero hPt hx]

/-- MRC energy efficiency equals `cfg.energyEfficiency (cfg.mrcBeamformer x) x` whenever
$P_{\mathrm{t}} \ge 0$ and $\mathbf{h}(x) \ne 0$. -/
lemma mrcEnergyEfficiency_eq_energyEfficiency_mrcBeamformer (cfg : DownlinkConfig)
    (hPt : 0 ≤ cfg.Pt) {x : ℝ} (hx : channelVec cfg.G cfg.lam cfg.vartheta x ≠ 0) :
    cfg.mrcEnergyEfficiency x = cfg.energyEfficiency (cfg.mrcBeamformer x) x := by
  rw [mrcEnergyEfficiency_def, energyEfficiency_def,
    cfg.mrcThroughput_eq_throughput_mrcBeamformer hPt x,
    cfg.mrcTotalEnergy_eq_totalEnergy_mrcBeamformer hPt hx]

/-- Any MRC-feasible position $x$ together with `cfg.mrcBeamformer x` is jointly feasible
whenever $P_{\mathrm{t}} \ge 0$. -/
lemma isJointFeasible_mrcBeamformer_of_isMRCFeasible (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt)
    {x : ℝ} (hx : cfg.IsMRCFeasible x) :
    cfg.IsJointFeasible (cfg.mrcBeamformer x) x := by
  rw [isMRCFeasible_def] at hx
  rw [isJointFeasible_def, ← cfg.mrcThroughput_eq_throughput_mrcBeamformer hPt x]
  exact ⟨hx.2, cfg.normSq_mrcBeamformer_le hPt x, hx.1⟩

/-- Fixed-power MRC optimality: for any beamformer $\mathbf{w}$ with
$\|\mathbf{w}\|_2^2 = P_{\mathrm{t}}$ and strictly positive communication duration, the MRC
scheme achieves at least as high energy efficiency. -/
lemma energyEfficiency_le_mrcEnergyEfficiency_of_normSq_eq (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hsigma : 0 < cfg.sigmaSq) (hPt : 0 < cfg.Pt)
    {w : EuclideanSpace ℂ (Fin cfg.N)} {x : ℝ} (hcomm : 0 < cfg.commDuration x)
    (hw : ‖w‖ ^ 2 = cfg.Pt) :
    cfg.energyEfficiency w x ≤ cfg.mrcEnergyEfficiency x := by
  rw [energyEfficiency_def, mrcEnergyEfficiency_def, totalEnergy_def, hw, ← mrcTotalEnergy_def,
    throughput_def, mrcThroughput_def]
  have hsnr_le :
      cfg.snr w x ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
    simpa [hw] using cfg.snr_le_mul_normSq_channelVec hsigma.le w x
  have hsnr_nonneg : 0 ≤ cfg.snr w x := cfg.snr_nonneg hsigma.le w x
  have hlog_le :
      Real.logb 2 (1 + cfg.snr w x) ≤
        Real.logb 2
          (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hthru_le :
      cfg.commDuration x * Real.logb 2 (1 + cfg.snr w x) ≤
        cfg.commDuration x *
          Real.logb 2
            (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq) :=
    mul_le_mul_of_nonneg_left hlog_le hcomm.le
  exact div_le_div_of_nonneg_right hthru_le (cfg.mrcTotalEnergy_pos hE0 hPt hcomm).le

/-! ### Channel-Gain Maximizer and Energy Efficiency Upper Bound -/

/-- Existence of a channel-gain maximizer $\bar{x} \in [0, A]$ maximizing $\|\mathbf{h}(x)\|_2^2$
over the compact moving region $[0, A]$ whenever $A \ge 0$. -/
lemma exists_maxChannelGainPos (cfg : DownlinkConfig) (hA : 0 ≤ cfg.A) :
    ∃ xBar ∈ movingRegion cfg.A,
      IsMaxOn (fun x ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2)
        (movingRegion cfg.A) xBar :=
  (isCompact_movingRegion cfg.A).exists_isMaxOn (nonempty_movingRegion hA)
    (continuous_normSq_channelVec cfg.G cfg.lam cfg.vartheta).continuousOn

/-- Upper bound on the energy efficiency at channel-gain maximizer $\bar{x}$:
$\mathrm{EE}_{\mathrm{ub}} =
\frac{\log_2(1 + P_{\mathrm{t}} \|\mathbf{h}(\bar{x})\|_2^2 / \sigma^2)}{P_{\mathrm{t}}}$. -/
noncomputable def eeUpperBound (cfg : DownlinkConfig) (xBar : ℝ) : ℝ :=
  Real.logb 2
    (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq) / cfg.Pt

/-- Definitional unfolding lemma for `DownlinkConfig.eeUpperBound`. -/
lemma eeUpperBound_def (cfg : DownlinkConfig) (xBar : ℝ) :
    cfg.eeUpperBound xBar =
      Real.logb 2
        (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq) /
        cfg.Pt :=
  rfl

/-- The energy efficiency upper bound is nonnegative whenever $P_{\mathrm{t}} > 0$ and
$\sigma^2 > 0$. -/
lemma eeUpperBound_nonneg (cfg : DownlinkConfig) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq)
    (xBar : ℝ) :
    0 ≤ cfg.eeUpperBound xBar := by
  rw [eeUpperBound_def]
  refine div_nonneg (Real.logb_nonneg (by norm_num) ?_) hPt.le
  have hnonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq := by
    positivity
  linarith

/-- Upper bound inequality on MRC energy efficiency over the moving region $[0, A]$ for any
position with nonnegative communication duration. -/
theorem mrcEnergyEfficiency_le_eeUpperBound (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) {x xBar : ℝ}
    (hmax : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar)
    (hx : x ∈ movingRegion cfg.A) (hcomm : 0 ≤ cfg.commDuration x) :
    cfg.mrcEnergyEfficiency x ≤ cfg.eeUpperBound xBar := by
  rcases eq_or_lt_of_le hcomm with hcomm_zero | hcomm_pos
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def, ← hcomm_zero, zero_mul, zero_div]
    exact cfg.eeUpperBound_nonneg hPt hsigma xBar
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def, mrcTotalEnergy_def, eeUpperBound_def]
    set Lx :=
      Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq)
    set LxBar :=
      Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq)
    have hsnr_x_nonneg :
        0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
      positivity
    have hLx_nonneg : 0 ≤ Lx := Real.logb_nonneg (by norm_num) (by linarith)
    have hden_le :
        cfg.Pt * cfg.commDuration x ≤ cfg.movementEnergy x + cfg.Pt * cfg.commDuration x :=
      le_add_of_nonneg_left (cfg.movementEnergy_nonneg hE0 x)
    have hstep1 :
        cfg.commDuration x * Lx / (cfg.movementEnergy x + cfg.Pt * cfg.commDuration x) ≤
          cfg.commDuration x * Lx / (cfg.Pt * cfg.commDuration x) :=
      div_le_div_of_nonneg_left (mul_nonneg hcomm_pos.le hLx_nonneg)
        (mul_pos hPt hcomm_pos) hden_le
    have hcancel :
        cfg.commDuration x * Lx / (cfg.Pt * cfg.commDuration x) = Lx / cfg.Pt := by
      rw [mul_comm cfg.Pt (cfg.commDuration x)]
      exact mul_div_mul_left Lx cfg.Pt hcomm_pos.ne'
    have hgain_le :
        ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 ≤
          ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 :=
      hmax hx
    have hsnr_le :
        1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq ≤
          1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq :=
      add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain_le hPt.le) hsigma.le) 1
    have hLx_le : Lx ≤ LxBar :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hsnr_le
    have hstep2 : Lx / cfg.Pt ≤ LxBar / cfg.Pt :=
      div_le_div_of_nonneg_right hLx_le hPt.le
    linarith [hstep1, hcancel, hstep2]

/-- Upper bound inequality on MRC energy efficiency for any MRC-feasible position when
$R_{\mathrm{TH}} \ge 0$. -/
theorem mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq)
    (hRth : 0 ≤ cfg.Rth) {x xBar : ℝ}
    (hmax : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar)
    (hx : cfg.IsMRCFeasible x) :
    cfg.mrcEnergyEfficiency x ≤ cfg.eeUpperBound xBar := by
  rw [isMRCFeasible_def] at hx
  rcases hx with ⟨hx_mem, hx_rth⟩
  have hthru_nonneg : 0 ≤ cfg.mrcThroughput x := le_trans hRth hx_rth
  rw [mrcThroughput_def] at hthru_nonneg
  set Lx :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq)
  have hsnr_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hLx_nonneg : 0 ≤ Lx := Real.logb_nonneg (by norm_num) (by linarith)
  rcases eq_or_lt_of_le hLx_nonneg with hLx_zero | hLx_pos
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def]
    change cfg.commDuration x * Lx / cfg.mrcTotalEnergy x ≤ cfg.eeUpperBound xBar
    rw [← hLx_zero, mul_zero, zero_div]
    exact cfg.eeUpperBound_nonneg hPt hsigma xBar
  · have hcomm : 0 ≤ cfg.commDuration x :=
      nonneg_of_mul_nonneg_left hthru_nonneg hLx_pos
    exact cfg.mrcEnergyEfficiency_le_eeUpperBound hE0 hPt hsigma hmax hx_mem hcomm

/-- Exact equality between MRC energy efficiency at $\bar{x}$ and `cfg.eeUpperBound xBar`
whenever the initial antenna position satisfies $x^0 = \bar{x}$. -/
theorem mrcEnergyEfficiency_eq_eeUpperBound_of_x0_eq (cfg : DownlinkConfig)
    (hPt : 0 < cfg.Pt) (hT : 0 < cfg.T) {xBar : ℝ} (hx0 : cfg.x0 = xBar) :
    cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar := by
  rw [mrcEnergyEfficiency_def, mrcThroughput_def, mrcTotalEnergy_def, eeUpperBound_def]
  have hmov : cfg.movementEnergy xBar = 0 := by
    simp [movementEnergy_def, hx0]
  have hcomm : cfg.commDuration xBar = cfg.T := by
    simp [commDuration_def, hx0]
  rw [hmov, hcomm, zero_add]
  refine eq_div_of_mul_eq hPt.ne' ?_
  rw [div_mul_eq_mul_div, mul_comm cfg.Pt cfg.T, mul_div_mul_right _ _ hPt.ne',
    mul_div_cancel_left₀ _ hT.ne']

/-- When $x^0 = \bar{x}$ where $\bar{x} \in [0, A]$ maximizes $\|\mathbf{h}(y)\|_2^2$ on
$[0, A]$, the existence of any MRC-feasible position guarantees that $\bar{x}$ itself is
MRC-feasible. -/
theorem isMRCFeasible_of_x0_eq_maxChannelGainPos (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hT : 0 < cfg.T)
    {xBar : ℝ} (hxBar : xBar ∈ movingRegion cfg.A)
    (hmax : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar)
    (hx0 : cfg.x0 = xBar) (hfeas : ∃ y, cfg.IsMRCFeasible y) :
    cfg.IsMRCFeasible xBar := by
  rcases hfeas with ⟨y, hy⟩
  rw [isMRCFeasible_def] at hy ⊢
  refine ⟨hxBar, le_trans hy.2 ?_⟩
  rw [mrcThroughput_def, mrcThroughput_def]
  set Ly :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq)
  set LxBar :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq)
  have hcomm_xBar : cfg.commDuration xBar = cfg.T := by
    simp [commDuration_def, hx0]
  have hcomm_le : cfg.commDuration y ≤ cfg.commDuration xBar := by
    rw [commDuration_def, hcomm_xBar]
    exact sub_le_self cfg.T (div_nonneg (abs_nonneg _) hv.le)
  have hsnr_y_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hsnr_xBar_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hLy_nonneg : 0 ≤ Ly := Real.logb_nonneg (by norm_num) (by linarith)
  have hLxBar_nonneg : 0 ≤ LxBar := Real.logb_nonneg (by norm_num) (by linarith)
  have hsnr_le :
      1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq ≤
        1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq :=
    add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax hy.1) hPt.le) hsigma.le) 1
  have hL_le : Ly ≤ LxBar :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hsnr_le
  rw [hcomm_xBar]
  by_cases hcy : 0 ≤ cfg.commDuration y
  · exact mul_le_mul (by linarith) hL_le hLy_nonneg hT.le
  · push Not at hcy
    have hneg : cfg.commDuration y * Ly ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcy.le hLy_nonneg
    have hpos : 0 ≤ cfg.T * LxBar := mul_nonneg hT.le hLxBar_nonneg
    linarith

/-- Global optimality and upper bound attainment when $x^0 = \bar{x}$: if $\bar{x} \in [0, A]$
maximizes $\|\mathbf{h}(y)\|_2^2$ on $[0, A]$ and the MRC feasible set is nonempty, then
$\bar{x}$ is MRC-feasible, maximizes `cfg.mrcEnergyEfficiency` over `{y | cfg.IsMRCFeasible y}`,
and achieves `cfg.eeUpperBound xBar`. -/
theorem isMaxOn_mrcEnergyEfficiency_of_x0_eq (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq)
    (hT : 0 < cfg.T) (hRth : 0 ≤ cfg.Rth) {xBar : ℝ} (hxBar : xBar ∈ movingRegion cfg.A)
    (hmax : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar)
    (hx0 : cfg.x0 = xBar) (hfeas : ∃ y, cfg.IsMRCFeasible y) :
    cfg.IsMRCFeasible xBar ∧
      IsMaxOn cfg.mrcEnergyEfficiency {y | cfg.IsMRCFeasible y} xBar ∧
      cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar := by
  have hxBar_feas : cfg.IsMRCFeasible xBar :=
    cfg.isMRCFeasible_of_x0_eq_maxChannelGainPos hv hPt hsigma hT hxBar hmax hx0 hfeas
  have heq : cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar :=
    cfg.mrcEnergyEfficiency_eq_eeUpperBound_of_x0_eq hPt hT hx0
  refine ⟨hxBar_feas, fun y hy ↦ ?_, heq⟩
  rw [heq]
  exact cfg.mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible hE0 hPt hsigma hRth hmax hy

end DownlinkConfig

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

private lemma attainment_witness_of_zero_le (cfg0 : DownlinkConfig) (hE0 : 0 ≤ cfg0.E0)
    (hv : 0 < cfg0.v) (hPt : 0 < cfg0.Pt) (hsigma : 0 < cfg0.sigmaSq) (hT : 0 < cfg0.T)
    (hRth : 0 ≤ cfg0.Rth) (hA : 0 ≤ cfg0.A)
    (hzero : cfg0.Rth ≤ cfg0.T * Real.logb 2
      (1 + cfg0.Pt * ‖channelVec cfg0.G cfg0.lam cfg0.vartheta 0‖ ^ 2 / cfg0.sigmaSq)) :
    ∃ xBar ∈ movingRegion cfg0.A,
      let cfg : DownlinkConfig := { cfg0 with x0 := xBar }
      cfg.IsMRCFeasible xBar ∧
      IsMaxOn cfg.mrcEnergyEfficiency {y | cfg.IsMRCFeasible y} xBar ∧
      cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar := by
  obtain ⟨xBar, hxBar, hmax⟩ := cfg0.exists_maxChannelGainPos hA
  refine ⟨xBar, hxBar, ?_⟩
  dsimp only
  set cfg : DownlinkConfig := { cfg0 with x0 := xBar }
  have hmax' :
      IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
        (movingRegion cfg.A) xBar := hmax
  have h0_mem : (0 : ℝ) ∈ movingRegion cfg0.A := (mem_movingRegion_iff cfg0.A 0).mpr ⟨le_rfl, hA⟩
  have hgain_le :
      ‖channelVec cfg0.G cfg0.lam cfg0.vartheta 0‖ ^ 2 ≤
        ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 :=
    hmax h0_mem
  have hsnr0_nonneg :
      0 ≤ cfg0.Pt * ‖channelVec cfg0.G cfg0.lam cfg0.vartheta 0‖ ^ 2 / cfg0.sigmaSq := by
    positivity
  have hsnr_le :
      1 + cfg0.Pt * ‖channelVec cfg0.G cfg0.lam cfg0.vartheta 0‖ ^ 2 / cfg0.sigmaSq ≤
        1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq :=
    add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain_le hPt.le) hsigma.le) 1
  have hlog_le :
      Real.logb 2 (1 + cfg0.Pt * ‖channelVec cfg0.G cfg0.lam cfg0.vartheta 0‖ ^ 2 / cfg0.sigmaSq) ≤
        Real.logb 2
          (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hsnr_le
  have hcomm : cfg.commDuration xBar = cfg.T := by
    simp [cfg, DownlinkConfig.commDuration_def]
  have hfeas : cfg.IsMRCFeasible xBar := by
    refine ⟨hxBar, ?_⟩
    rw [DownlinkConfig.mrcThroughput_def, hcomm]
    exact le_trans hzero (mul_le_mul_of_nonneg_left hlog_le hT.le)
  exact cfg.isMaxOn_mrcEnergyEfficiency_of_x0_eq
    hE0 hv hPt hsigma hT hRth hxBar hmax' rfl ⟨xBar, hfeas⟩

private lemma normSq_channelVec_twoPathLinkConfig_zero :
    ‖channelVec twoPathLinkConfig.G twoPathLinkConfig.lam twoPathLinkConfig.vartheta 0‖ ^ 2 =
      30 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ n : Fin 2, ‖channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
    twoPathLinkConfig.vartheta 0 n‖ ^ 2 = 30
  rw [Fin.sum_univ_two]
  have h0 : channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
      twoPathLinkConfig.vartheta 0 0 = 2 + Complex.I := by
    rw [channelVec_apply]
    change ∑ l : Fin 2, star (twoPathLinkConfig.G l 0) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * twoPathLinkConfig.vartheta l)) = _
    rw [Fin.sum_univ_two]
    simp
    ring
  have h1 : channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
      twoPathLinkConfig.vartheta 0 1 = 5 := by
    rw [channelVec_apply]
    change ∑ l : Fin 2, star (twoPathLinkConfig.G l 1) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * twoPathLinkConfig.vartheta l)) = _
    rw [Fin.sum_univ_two]
    simp
    ring
  rw [h0, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]

private lemma mrc_witness_of_zero (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth) (hA : 0 ≤ cfg.A)
    (hcomm : 0 < cfg.commDuration 0) (htp : 0 < cfg.mrcThroughput 0)
    (hrth : cfg.Rth ≤ cfg.mrcThroughput 0) :
    cfg.IsMRCFeasible 0 ∧
    0 < cfg.mrcEnergyEfficiency 0 ∧
    ∃ xBar ∈ movingRegion cfg.A,
      IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
        (movingRegion cfg.A) xBar ∧
      (∀ x, cfg.IsMRCFeasible x →
        cfg.mrcEnergyEfficiency x ≤ cfg.eeUpperBound xBar) := by
  have hfeas : cfg.IsMRCFeasible 0 := ⟨(mem_movingRegion_iff cfg.A 0).mpr ⟨le_rfl, hA⟩, hrth⟩
  have hee_pos : 0 < cfg.mrcEnergyEfficiency 0 :=
    div_pos htp (cfg.mrcTotalEnergy_pos hE0 hPt hcomm)
  obtain ⟨xBar, hxBar, hmax⟩ := cfg.exists_maxChannelGainPos hA
  refine ⟨hfeas, hee_pos, xBar, hxBar, hmax, fun x hx ↦ ?_⟩
  exact cfg.mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible hE0 hPt hsigma hRth hmax hx

/-- MRC feasibility, strict positivity of MRC energy efficiency, and upper bound witness for
`twoPathLinkConfig`. -/
lemma twoPathLinkConfig_mrc_witness :
    twoPathLinkConfig.IsMRCFeasible 0 ∧
    0 < twoPathLinkConfig.mrcEnergyEfficiency 0 ∧
    ∃ xBar ∈ movingRegion twoPathLinkConfig.A,
      IsMaxOn (fun y ↦ ‖channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
        twoPathLinkConfig.vartheta y‖ ^ 2) (movingRegion twoPathLinkConfig.A) xBar ∧
      (∀ x, twoPathLinkConfig.IsMRCFeasible x →
        twoPathLinkConfig.mrcEnergyEfficiency x ≤ twoPathLinkConfig.eeUpperBound xBar) := by
  have hcomm : twoPathLinkConfig.commDuration 0 = 3 := by
    norm_num [DownlinkConfig.commDuration_def]
  have hlog : 1 ≤ Real.logb 2 (1 + 2 * 30 / 1) := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    exact h2.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  have hrth : twoPathLinkConfig.Rth ≤ twoPathLinkConfig.mrcThroughput 0 := by
    rw [DownlinkConfig.mrcThroughput_def, hcomm, normSq_channelVec_twoPathLinkConfig_zero]
    change (1 : ℝ) ≤ 3 * Real.logb 2 (1 + 2 * 30 / 1)
    linarith
  have htp : 0 < twoPathLinkConfig.mrcThroughput 0 := by
    change (1 : ℝ) ≤ twoPathLinkConfig.mrcThroughput 0 at hrth
    linarith
  exact mrc_witness_of_zero twoPathLinkConfig (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) htp hrth

/-- Exact attainment witness of the energy efficiency upper bound on `twoPathLinkConfig` when
re-centered at its channel-gain maximizer $x^0 = \bar{x}$. -/
lemma twoPathLinkConfig_attainment_witness :
    ∃ xBar ∈ movingRegion twoPathLinkConfig.A,
      let cfg : DownlinkConfig := { twoPathLinkConfig with x0 := xBar }
      cfg.IsMRCFeasible xBar ∧
      IsMaxOn cfg.mrcEnergyEfficiency {y | cfg.IsMRCFeasible y} xBar ∧
      cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar := by
  refine attainment_witness_of_zero_le twoPathLinkConfig
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [normSq_channelVec_twoPathLinkConfig_zero]
  have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
  have hlog : 1 ≤ Real.logb 2 (1 + 2 * 30 / 1) :=
    h2.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  change (1 : ℝ) ≤ 4 * Real.logb 2 (1 + 2 * 30 / 1)
  linarith

private lemma normSq_channelVec_table1SimConfig_zero :
    ‖channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0‖ ^ 2 =
      1 / 5000000 := by
  have hchan : ∀ n : Fin 16,
      channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n =
        (11 - 2 * Complex.I) / 100000 := by
    intro n
    rw [channelVec_apply]
    have hexp : ∀ l : Fin 10,
        Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
          table1SimConfig.vartheta l)) = 1 := by
      intro l
      simp
    change ∑ l : Fin 10, star (table1SimConfig.G l n) *
      Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
        table1SimConfig.vartheta l)) = _
    simp_rw [hexp, mul_one]
    have hg : ∀ l : Fin 10,
        star (table1SimConfig.G l n) = (((l : ℂ) + 1) - Complex.I) / 500000 := by
      intro l
      change starRingEnd ℂ ((((l : ℂ) + 1) + Complex.I) / 500000) = _
      rw [map_div₀, map_add, map_add, Complex.conj_I]
      have h1 : starRingEnd ℂ (l : ℂ) = (l : ℂ) := Complex.conj_natCast l
      have h2 : starRingEnd ℂ (1 : ℂ) = 1 := map_one _
      have h3 : starRingEnd ℂ (500000 : ℂ) = 500000 := Complex.conj_ofReal 500000
      rw [h1, h2, h3]
      ring
    simp_rw [hg, ← Finset.sum_div]
    have hsum : (∑ l : Fin 10, (((l : ℂ) + 1) - Complex.I)) = 55 - 10 * Complex.I := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum]
    ring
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

/-- MRC feasibility, strict positivity of MRC energy efficiency, and upper bound witness for
`table1SimConfig`. -/
lemma table1SimConfig_mrc_witness :
    table1SimConfig.IsMRCFeasible 0 ∧
    0 < table1SimConfig.mrcEnergyEfficiency 0 ∧
    ∃ xBar ∈ movingRegion table1SimConfig.A,
      IsMaxOn (fun y ↦ ‖channelVec table1SimConfig.G table1SimConfig.lam
        table1SimConfig.vartheta y‖ ^ 2) (movingRegion table1SimConfig.A) xBar ∧
      (∀ x, table1SimConfig.IsMRCFeasible x →
        table1SimConfig.mrcEnergyEfficiency x ≤ table1SimConfig.eeUpperBound xBar) := by
  have hcomm : table1SimConfig.commDuration 0 = 99 / 20 := by
    norm_num [DownlinkConfig.commDuration_def]
  have hsnr :
      table1SimConfig.Pt *
        ‖channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0‖ ^ 2 /
        table1SimConfig.sigmaSq = 20 := by
    rw [normSq_channelVec_table1SimConfig_zero]
    norm_num
  have hlog4 : 4 ≤ Real.logb 2 (1 + 20) := by
    have h16 : (4 : ℝ) = Real.logb 2 (2 ^ (4 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    exact h16.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  have hmul : (99 / 20 : ℝ) * 4 ≤ 99 / 20 * Real.logb 2 (1 + 20) :=
    mul_le_mul_of_nonneg_left hlog4 (by norm_num)
  have htp : 0 < table1SimConfig.mrcThroughput 0 := by
    rw [DownlinkConfig.mrcThroughput_def, hcomm, hsnr]
    linarith
  have hrth : table1SimConfig.Rth ≤ table1SimConfig.mrcThroughput 0 := by
    rw [DownlinkConfig.mrcThroughput_def, hcomm, hsnr]
    change (5 : ℝ) ≤ 99 / 20 * Real.logb 2 (1 + 20)
    linarith
  exact mrc_witness_of_zero table1SimConfig (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) htp hrth

/-- Exact attainment witness of the energy efficiency upper bound on `table1SimConfig` when
re-centered at its channel-gain maximizer $x^0 = \bar{x}$. -/
lemma table1SimConfig_attainment_witness :
    ∃ xBar ∈ movingRegion table1SimConfig.A,
      let cfg : DownlinkConfig := { table1SimConfig with x0 := xBar }
      cfg.IsMRCFeasible xBar ∧
      IsMaxOn cfg.mrcEnergyEfficiency {y | cfg.IsMRCFeasible y} xBar ∧
      cfg.mrcEnergyEfficiency xBar = cfg.eeUpperBound xBar := by
  refine attainment_witness_of_zero_le table1SimConfig
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [normSq_channelVec_table1SimConfig_zero]
  have h16 : (4 : ℝ) = Real.logb 2 (2 ^ (4 : ℕ)) := by
    rw [Real.logb_pow]
    norm_num
  have hlog4 : 4 ≤ Real.logb 2 (1 + (1 / 100) * (1 / 5000000) / (1 / 10 ^ 10)) :=
    h16.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  change (5 : ℝ) ≤ 5 * Real.logb 2 (1 + (1 / 100) * (1 / 5000000) / (1 / 10 ^ 10))
  linarith

end Papers.arxiv_2508_05033
