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

public import Papers.arxiv_2508_05033.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Schemes, Monotonicity, and Asymptotic Convergence to Fixed-Position Antennas

This module formalizes the benchmark schemes, FPA dominance and upper-bound ordering,
moving-region size monotonicity, movement-power antitonicity, and asymptotic convergence to
fixed-position antenna (FPA) energy efficiency as driver power grows without bound from
`arXiv:2508.05033v1` ("Energy Efficiency Optimization for Movable Antenna-Aided Communication
Systems" by Jingze Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) under standard Lean axioms.

## Main declarations

- **Benchmark schemes and configuration modifiers**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.fpaEnergyEfficiency`: energy efficiency of the FPA
    benchmark at fixed position $x = x^0$, with closed-form expression `fpaEnergyEfficiency_eq`.
  - `Papers.arxiv_2508_05033.DownlinkConfig.maxThroughputObjective` and
    `Papers.arxiv_2508_05033.DownlinkConfig.maxSNRObjective`: objective functions of the
    Max-Throughput and Max-SNR benchmark schemes.
  - `Papers.arxiv_2508_05033.DownlinkConfig.optimalMAEnergyEfficiency`: supremum of MRC
    energy efficiency over all MRC-feasible positions.
  - `Papers.arxiv_2508_05033.DownlinkConfig.withRegionLength` and
    `Papers.arxiv_2508_05033.DownlinkConfig.withDriverPower`: parameter-variation constructors
    for moving-region length $A$ and driver power $P = E_0 v$.
- **Comparison, monotonicity, and asymptotic convergence theorems**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.fpaEnergyEfficiency_le_optimalMAEnergyEfficiency`,
    `Papers.arxiv_2508_05033.DownlinkConfig.optimalMAEnergyEfficiency_le_eeUpperBound`,
    and `DownlinkConfig.fpaEnergyEfficiency_lt_optimalMAEnergyEfficiency_of_lt`:
    ordering $\mathrm{EE}_{\mathrm{FPA}} \le \mathrm{EE}_{\mathrm{MA}}^\star \le
    \mathrm{EE}_{\mathrm{ub}}$ and strict dominance when an improving feasible position exists.
  - `Papers.arxiv_2508_05033.DownlinkConfig.eeUpperBound_mono_region` and
    `Papers.arxiv_2508_05033.DownlinkConfig.optimalMAEnergyEfficiency_mono_region`:
    monotonicity of both the upper bound and optimal MA energy efficiency with respect to
    moving-region length $A$.
  - `Papers.arxiv_2508_05033.DownlinkConfig.mrcEnergyEfficiency_antitone_driverPower`,
    `Papers.arxiv_2508_05033.DownlinkConfig.optimalMAEnergyEfficiency_antitone_driverPower`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.tendsto_optimalMAEnergyEfficiency_atTop_driverPower`:
    antitonicity in driver power $P$ and convergence $\mathrm{EE}_{\mathrm{MA}}^\star(P) \to
    \mathrm{EE}_{\mathrm{FPA}}$ as $P \to \infty$.
- **Concrete strict-gain witness**:
  - `Papers.arxiv_2508_05033.strictGainLinkConfig`, together with
    `Papers.arxiv_2508_05033.strictGainLinkConfig_fpa_lt_mrc` and
    `Papers.arxiv_2508_05033.strictGainLinkConfig_fpa_lt_optimalMA`, exhibiting destructive
    interference at $x^0 = 0$ ($\mathrm{EE}_{\mathrm{FPA}} = 0$) and strictly higher
    energy efficiency at $x = 1$.

## Source correspondence

Formalizes Section IV (benchmark definitions, region-size monotonicity, movement-power
antitonicity, and large-driver-power convergence to FPA) of
`MA_EE.tex` (`arXiv:2508.05033v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2508_05033

namespace DownlinkConfig

/-! ### Benchmark Schemes and Configuration Modifiers -/

/-- Energy efficiency of the fixed-position antenna (FPA) benchmark scheme at fixed position
$x = x^0$. -/
noncomputable def fpaEnergyEfficiency (cfg : DownlinkConfig) : ℝ :=
  cfg.mrcEnergyEfficiency cfg.x0

/-- Definitional unfolding lemma for `DownlinkConfig.fpaEnergyEfficiency`. -/
lemma fpaEnergyEfficiency_def (cfg : DownlinkConfig) :
    cfg.fpaEnergyEfficiency = cfg.mrcEnergyEfficiency cfg.x0 :=
  rfl

/-- Closed-form expression for the FPA benchmark energy efficiency
$\mathrm{EE}_{\mathrm{FPA}} =
\log_2(1 + P_{\mathrm{t}} \|\mathbf{h}(x^0)\|_2^2 / \sigma^2) / P_{\mathrm{t}}$ when
$T > 0$ and $P_{\mathrm{t}} > 0$. -/
lemma fpaEnergyEfficiency_eq (cfg : DownlinkConfig) (hT : 0 < cfg.T) (hPt : 0 < cfg.Pt) :
    cfg.fpaEnergyEfficiency =
      Real.logb 2
        (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta cfg.x0‖ ^ 2 / cfg.sigmaSq) /
        cfg.Pt := by
  rw [fpaEnergyEfficiency_def, cfg.mrcEnergyEfficiency_eq_eeUpperBound_of_x0_eq hPt hT rfl,
    eeUpperBound_def]

/-- FPA benchmark energy efficiency is nonnegative whenever $E_0 \ge 0$, $P_{\mathrm{t}} \ge 0$,
$\sigma^2 \ge 0$, and $T \ge 0$. -/
lemma fpaEnergyEfficiency_nonneg (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 ≤ cfg.Pt) (hsigma : 0 ≤ cfg.sigmaSq) (hT : 0 ≤ cfg.T) :
    0 ≤ cfg.fpaEnergyEfficiency := by
  rw [fpaEnergyEfficiency_def]
  have hcomm : 0 ≤ cfg.commDuration cfg.x0 := by
    simpa [commDuration_def] using hT
  exact cfg.mrcEnergyEfficiency_nonneg hE0 hPt hsigma cfg.x0 hcomm

/-- Objective function $R_{\mathrm{MRC}}(x)$ of the Max-Throughput benchmark scheme at
movable antenna position $x$. -/
noncomputable def maxThroughputObjective (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.mrcThroughput x

/-- Definitional unfolding lemma for `DownlinkConfig.maxThroughputObjective`. -/
lemma maxThroughputObjective_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.maxThroughputObjective x = cfg.mrcThroughput x :=
  rfl

/-- Equivalence between `DownlinkConfig.maxThroughputObjective` and the throughput achieved by
the MRC beamformer whenever $P_{\mathrm{t}} \ge 0$. -/
lemma maxThroughputObjective_eq_throughput_mrcBeamformer (cfg : DownlinkConfig)
    (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    cfg.maxThroughputObjective x = cfg.throughput (cfg.mrcBeamformer x) x :=
  cfg.mrcThroughput_eq_throughput_mrcBeamformer hPt x

/-- Objective function $P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2 / \sigma^2$ of the Max-SNR
benchmark scheme at movable antenna position $x$. -/
noncomputable def maxSNRObjective (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq

/-- Definitional unfolding lemma for `DownlinkConfig.maxSNRObjective`. -/
lemma maxSNRObjective_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.maxSNRObjective x =
      cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq :=
  rfl

/-- Equivalence between `DownlinkConfig.maxSNRObjective` and the SNR achieved by the MRC
beamformer whenever $P_{\mathrm{t}} \ge 0$. -/
lemma maxSNRObjective_eq_snr_mrcBeamformer (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    cfg.maxSNRObjective x = cfg.snr (cfg.mrcBeamformer x) x :=
  (cfg.snr_mrcBeamformer_eq hPt x).symm

/-- Optimal movable-antenna energy efficiency
$\mathrm{EE}_{\mathrm{MA}}^\star = \sup \{ \mathrm{EE}_{\mathrm{MRC}}(x) \mid
x \in [0, A],\, R_{\mathrm{MRC}}(x) \ge R_{\mathrm{TH}} \}$. -/
noncomputable def optimalMAEnergyEfficiency (cfg : DownlinkConfig) : ℝ :=
  sSup (cfg.mrcEnergyEfficiency '' {x | cfg.IsMRCFeasible x})

/-- Definitional unfolding lemma for `DownlinkConfig.optimalMAEnergyEfficiency`. -/
lemma optimalMAEnergyEfficiency_def (cfg : DownlinkConfig) :
    cfg.optimalMAEnergyEfficiency =
      sSup (cfg.mrcEnergyEfficiency '' {x | cfg.IsMRCFeasible x}) :=
  rfl

/-- Return a copy of `cfg` with moving-region length $A$ replaced by `A'`. -/
def withRegionLength (cfg : DownlinkConfig) (A' : ℝ) : DownlinkConfig :=
  { cfg with A := A' }

/-- Definitional unfolding lemma for `DownlinkConfig.withRegionLength`. -/
lemma withRegionLength_def (cfg : DownlinkConfig) (A' : ℝ) :
    cfg.withRegionLength A' = { cfg with A := A' } :=
  rfl

/-- Number of base-station antennas of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_N (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').N = cfg.N :=
  rfl

/-- Number of propagation paths of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_L (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').L = cfg.L :=
  rfl

/-- Path-response matrix of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_G (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').G = cfg.G :=
  rfl

/-- Carrier wavelength of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_lam (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').lam = cfg.lam :=
  rfl

/-- Virtual angles of arrival of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_vartheta (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').vartheta = cfg.vartheta :=
  rfl

/-- Noise power of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_sigmaSq (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').sigmaSq = cfg.sigmaSq :=
  rfl

/-- Movement energy rate of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_E0 (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').E0 = cfg.E0 :=
  rfl

/-- Moving speed of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_v (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').v = cfg.v :=
  rfl

/-- Transmission block duration of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_T (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').T = cfg.T :=
  rfl

/-- Maximum transmit power of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_Pt (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').Pt = cfg.Pt :=
  rfl

/-- Minimum throughput threshold of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_Rth (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').Rth = cfg.Rth :=
  rfl

/-- Moving-region length of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_A (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').A = A' :=
  rfl

/-- Initial antenna position of `cfg.withRegionLength A'`. -/
@[simp]
lemma withRegionLength_x0 (cfg : DownlinkConfig) (A' : ℝ) :
    (cfg.withRegionLength A').x0 = cfg.x0 :=
  rfl

/-- Return a copy of `cfg` with movement energy rate $E_0 = P' / v$ corresponding to driver power
$P'$. -/
noncomputable def withDriverPower (cfg : DownlinkConfig) (P' : ℝ) : DownlinkConfig :=
  { cfg with E0 := P' / cfg.v }

/-- Definitional unfolding lemma for `DownlinkConfig.withDriverPower`. -/
lemma withDriverPower_def (cfg : DownlinkConfig) (P' : ℝ) :
    cfg.withDriverPower P' = { cfg with E0 := P' / cfg.v } :=
  rfl

/-- Number of base-station antennas of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_N (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').N = cfg.N :=
  rfl

/-- Number of propagation paths of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_L (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').L = cfg.L :=
  rfl

/-- Path-response matrix of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_G (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').G = cfg.G :=
  rfl

/-- Carrier wavelength of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_lam (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').lam = cfg.lam :=
  rfl

/-- Virtual angles of arrival of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_vartheta (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').vartheta = cfg.vartheta :=
  rfl

/-- Noise power of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_sigmaSq (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').sigmaSq = cfg.sigmaSq :=
  rfl

/-- Movement energy rate of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_E0 (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').E0 = P' / cfg.v :=
  rfl

/-- Moving speed of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_v (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').v = cfg.v :=
  rfl

/-- Transmission block duration of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_T (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').T = cfg.T :=
  rfl

/-- Maximum transmit power of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_Pt (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').Pt = cfg.Pt :=
  rfl

/-- Minimum throughput threshold of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_Rth (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').Rth = cfg.Rth :=
  rfl

/-- Moving-region length of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_A (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').A = cfg.A :=
  rfl

/-- Initial antenna position of `cfg.withDriverPower P'`. -/
@[simp]
lemma withDriverPower_x0 (cfg : DownlinkConfig) (P' : ℝ) :
    (cfg.withDriverPower P').x0 = cfg.x0 :=
  rfl

/-- Driver power of `cfg.withDriverPower P'` equals `P'` whenever `cfg.v ≠ 0`. -/
@[simp]
lemma driverPower_withDriverPower (cfg : DownlinkConfig) (hv : cfg.v ≠ 0) (P' : ℝ) :
    (cfg.withDriverPower P').driverPower = P' := by
  rw [driverPower_def, withDriverPower_E0, withDriverPower_v, div_mul_cancel₀ P' hv]

/-! ### FPA Dominance and Upper Bound Ordering -/

/-- Boundedness above of the MRC-feasible energy efficiency image whenever $E_0 \ge 0$,
$P_{\mathrm{t}} > 0$, $\sigma^2 > 0$, and $R_{\mathrm{TH}} \ge 0$. -/
lemma bddAbove_mrcEnergyEfficiency (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth) :
    BddAbove (cfg.mrcEnergyEfficiency '' {x | cfg.IsMRCFeasible x}) := by
  by_cases hne : ({x | cfg.IsMRCFeasible x}).Nonempty
  · rcases hne with ⟨x0, hx0⟩
    have hA : 0 ≤ cfg.A := le_trans hx0.1.1 hx0.1.2
    obtain ⟨xBar, _, hmax⟩ := cfg.exists_maxChannelGainPos hA
    refine ⟨cfg.eeUpperBound xBar, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact cfg.mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible hE0 hPt hsigma hRth hmax hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- FPA dominance: when $x^0$ is MRC-feasible, the optimal MA energy efficiency is at least
the FPA benchmark energy efficiency:
$\mathrm{EE}_{\mathrm{FPA}} \le \mathrm{EE}_{\mathrm{MA}}^\star$. -/
theorem fpaEnergyEfficiency_le_optimalMAEnergyEfficiency (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    (hx0 : cfg.IsMRCFeasible cfg.x0) :
    cfg.fpaEnergyEfficiency ≤ cfg.optimalMAEnergyEfficiency := by
  rw [fpaEnergyEfficiency_def, optimalMAEnergyEfficiency_def]
  exact le_csSup (cfg.bddAbove_mrcEnergyEfficiency hE0 hPt hsigma hRth) ⟨cfg.x0, hx0, rfl⟩

/-- Upper-bound ordering: whenever the MRC-feasible set is nonempty and $\bar{x}$ maximizes
$\|\mathbf{h}(y)\|_2^2$ on $[0, A]$, the optimal MA energy efficiency does not exceed
$\mathrm{EE}_{\mathrm{ub}}(\bar{x})$. -/
theorem optimalMAEnergyEfficiency_le_eeUpperBound (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    (hnonempty : ({x | cfg.IsMRCFeasible x}).Nonempty) {xBar : ℝ}
    (hmax : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion cfg.A) xBar) :
    cfg.optimalMAEnergyEfficiency ≤ cfg.eeUpperBound xBar := by
  rw [optimalMAEnergyEfficiency_def]
  refine csSup_le (hnonempty.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  exact cfg.mrcEnergyEfficiency_le_eeUpperBound_of_isMRCFeasible hE0 hPt hsigma hRth hmax hx

/-- Strict FPA dominance: if there exists an MRC-feasible position $x$ whose MRC energy
efficiency strictly exceeds $\mathrm{EE}_{\mathrm{FPA}}$, then
$\mathrm{EE}_{\mathrm{FPA}} < \mathrm{EE}_{\mathrm{MA}}^\star$. -/
theorem fpaEnergyEfficiency_lt_optimalMAEnergyEfficiency_of_lt (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    {x : ℝ} (hx : cfg.IsMRCFeasible x)
    (hlt : cfg.fpaEnergyEfficiency < cfg.mrcEnergyEfficiency x) :
    cfg.fpaEnergyEfficiency < cfg.optimalMAEnergyEfficiency := by
  have hle : cfg.mrcEnergyEfficiency x ≤ cfg.optimalMAEnergyEfficiency := by
    rw [optimalMAEnergyEfficiency_def]
    exact le_csSup (cfg.bddAbove_mrcEnergyEfficiency hE0 hPt hsigma hRth) ⟨x, hx, rfl⟩
  exact lt_of_lt_of_le hlt hle

/-! ### Moving-Region Size Monotonicity -/

private lemma eeUpperBound_le_eeUpperBound_of_normSq_le (cfg : DownlinkConfig)
    (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) {x₁ x₂ : ℝ}
    (hgain : ‖channelVec cfg.G cfg.lam cfg.vartheta x₁‖ ^ 2 ≤
      ‖channelVec cfg.G cfg.lam cfg.vartheta x₂‖ ^ 2) :
    cfg.eeUpperBound x₁ ≤ cfg.eeUpperBound x₂ := by
  rw [eeUpperBound_def, eeUpperBound_def]
  have hsnr1_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x₁‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hsnr_le :
      1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x₁‖ ^ 2 / cfg.sigmaSq ≤
        1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x₂‖ ^ 2 / cfg.sigmaSq :=
    add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain hPt.le) hsigma.le) 1
  have hlog_le :
      Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x₁‖ ^ 2 / cfg.sigmaSq) ≤
        Real.logb 2
          (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x₂‖ ^ 2 / cfg.sigmaSq) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hsnr_le
  exact div_le_div_of_nonneg_right hlog_le hPt.le

/-- Monotonicity of the energy efficiency upper bound with respect to moving-region length: if
$A_1 \le A_2$, then the upper bound evaluated at a channel-gain maximizer on $[0, A_1]$ is at
most the upper bound evaluated at a channel-gain maximizer on $[0, A_2]$. -/
theorem eeUpperBound_mono_region (cfg : DownlinkConfig) (hPt : 0 < cfg.Pt)
    (hsigma : 0 < cfg.sigmaSq) {A₁ A₂ xBar₁ xBar₂ : ℝ} (hA : A₁ ≤ A₂)
    (hx1 : xBar₁ ∈ movingRegion A₁)
    (hmax1 : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion A₁) xBar₁)
    (hmax2 : IsMaxOn (fun y ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2)
      (movingRegion A₂) xBar₂) :
    cfg.eeUpperBound xBar₁ ≤ cfg.eeUpperBound xBar₂ := by
  have hx1_2 : xBar₁ ∈ movingRegion A₂ :=
    (mem_movingRegion_iff A₂ xBar₁).mpr ⟨hx1.1, le_trans hx1.2 hA⟩
  exact cfg.eeUpperBound_le_eeUpperBound_of_normSq_le hPt hsigma
    (le_trans (hmax1 hx1) (hmax2 hx1_2))

/-- Monotonicity of the optimal MA energy efficiency with respect to moving-region length: if
$A_1 \le A_2$ and the MRC-feasible set for $A_1$ is nonempty, then
$\mathrm{EE}_{\mathrm{MA}}^\star(A_1) \le \mathrm{EE}_{\mathrm{MA}}^\star(A_2)$. -/
theorem optimalMAEnergyEfficiency_mono_region (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    {A₁ A₂ : ℝ} (hA : A₁ ≤ A₂)
    (hnonempty : ({x | (cfg.withRegionLength A₁).IsMRCFeasible x}).Nonempty) :
    (cfg.withRegionLength A₁).optimalMAEnergyEfficiency ≤
      (cfg.withRegionLength A₂).optimalMAEnergyEfficiency := by
  rw [optimalMAEnergyEfficiency_def, optimalMAEnergyEfficiency_def]
  have hbdd :
      BddAbove ((cfg.withRegionLength A₂).mrcEnergyEfficiency ''
        {x | (cfg.withRegionLength A₂).IsMRCFeasible x}) :=
    (cfg.withRegionLength A₂).bddAbove_mrcEnergyEfficiency hE0 hPt hsigma hRth
  refine csSup_le (hnonempty.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  change (cfg.withRegionLength A₁).IsMRCFeasible x at hx
  have hx2 : (cfg.withRegionLength A₂).IsMRCFeasible x :=
    ⟨(mem_movingRegion_iff A₂ x).mpr ⟨hx.1.1, le_trans hx.1.2 hA⟩, hx.2⟩
  exact le_csSup hbdd ⟨x, hx2, rfl⟩

/-! ### Movement-Power Antitonicity and Convergence to FPA -/

/-- Antitonicity of MRC energy efficiency in driver power $P = E_0 v$: for $0 \le P_1 \le P_2$
and nonnegative communication duration, increasing driver power does not increase
$\mathrm{EE}_{\mathrm{MRC}}(x)$. -/
theorem mrcEnergyEfficiency_antitone_driverPower (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq)
    {P₁ P₂ x : ℝ} (hP1 : 0 ≤ P₁) (hP : P₁ ≤ P₂) (hcomm : 0 ≤ cfg.commDuration x) :
    (cfg.withDriverPower P₂).mrcEnergyEfficiency x ≤
      (cfg.withDriverPower P₁).mrcEnergyEfficiency x := by
  rcases eq_or_lt_of_le hcomm with hcomm_zero | hcomm_pos
  · have hcomm1 : (cfg.withDriverPower P₁).commDuration x = 0 := hcomm_zero.symm
    have hcomm2 : (cfg.withDriverPower P₂).commDuration x = 0 := hcomm_zero.symm
    simp [mrcEnergyEfficiency_def, mrcThroughput_def, hcomm1, hcomm2]
  · rw [mrcEnergyEfficiency_def, mrcEnergyEfficiency_def]
    have hthru_nonneg : 0 ≤ (cfg.withDriverPower P₂).mrcThroughput x :=
      (cfg.withDriverPower P₂).mrcThroughput_nonneg hPt.le hsigma.le x hcomm
    have hE0_1 : 0 ≤ (cfg.withDriverPower P₁).E0 := by
      rw [withDriverPower_E0]
      exact div_nonneg hP1 hv.le
    have hden1_pos : 0 < (cfg.withDriverPower P₁).mrcTotalEnergy x :=
      (cfg.withDriverPower P₁).mrcTotalEnergy_pos hE0_1 hPt hcomm_pos
    have hden_le :
        (cfg.withDriverPower P₁).mrcTotalEnergy x ≤
          (cfg.withDriverPower P₂).mrcTotalEnergy x := by
      rw [mrcTotalEnergy_def, mrcTotalEnergy_def, movementEnergy_def, movementEnergy_def,
        withDriverPower_E0, withDriverPower_E0, withDriverPower_x0, withDriverPower_Pt,
        commDuration_def, commDuration_def, withDriverPower_T, withDriverPower_x0,
        withDriverPower_v]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP hv.le) (abs_nonneg _)) le_rfl
    exact div_le_div_of_nonneg_left hthru_nonneg hden1_pos hden_le

private lemma mrcEnergyEfficiency_antitone_driverPower_of_isMRCFeasible (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    {P₁ P₂ x : ℝ} (hP1 : 0 ≤ P₁) (hP : P₁ ≤ P₂)
    (hx : (cfg.withDriverPower P₂).IsMRCFeasible x) :
    (cfg.withDriverPower P₂).mrcEnergyEfficiency x ≤
      (cfg.withDriverPower P₁).mrcEnergyEfficiency x := by
  set Lx :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq)
  have hsnr_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hLx_nonneg : 0 ≤ Lx := Real.logb_nonneg (by norm_num) (by linarith)
  rcases eq_or_lt_of_le hLx_nonneg with hLx_zero | hLx_pos
  · have hthru1 : (cfg.withDriverPower P₁).mrcThroughput x = 0 := by
      rw [mrcThroughput_def]
      change cfg.commDuration x * Lx = 0
      rw [← hLx_zero, mul_zero]
    have hthru2 : (cfg.withDriverPower P₂).mrcThroughput x = 0 := by
      rw [mrcThroughput_def]
      change cfg.commDuration x * Lx = 0
      rw [← hLx_zero, mul_zero]
    simp [mrcEnergyEfficiency_def, hthru1, hthru2]
  · have hthru_nonneg : 0 ≤ cfg.commDuration x * Lx := by
      have h1 : cfg.Rth ≤ (cfg.withDriverPower P₂).mrcThroughput x := hx.2
      have h2 : (cfg.withDriverPower P₂).mrcThroughput x = cfg.commDuration x * Lx := rfl
      linarith
    have hcomm : 0 ≤ cfg.commDuration x := nonneg_of_mul_nonneg_left hthru_nonneg hLx_pos
    exact cfg.mrcEnergyEfficiency_antitone_driverPower hv hPt hsigma hP1 hP hcomm

/-- Antitonicity of the optimal MA energy efficiency in driver power $P$: for $0 \le P_1 \le P_2$,
if the MRC-feasible set under driver power $P_2$ is nonempty, then
$\mathrm{EE}_{\mathrm{MA}}^\star(P_2) \le \mathrm{EE}_{\mathrm{MA}}^\star(P_1)$. -/
theorem optimalMAEnergyEfficiency_antitone_driverPower (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    {P₁ P₂ : ℝ} (hP1 : 0 ≤ P₁) (hP : P₁ ≤ P₂)
    (hnonempty : ({x | (cfg.withDriverPower P₂).IsMRCFeasible x}).Nonempty) :
    (cfg.withDriverPower P₂).optimalMAEnergyEfficiency ≤
      (cfg.withDriverPower P₁).optimalMAEnergyEfficiency := by
  rw [optimalMAEnergyEfficiency_def, optimalMAEnergyEfficiency_def]
  have hE0_1 : 0 ≤ (cfg.withDriverPower P₁).E0 := by
    rw [withDriverPower_E0]
    exact div_nonneg hP1 hv.le
  have hbdd1 :
      BddAbove ((cfg.withDriverPower P₁).mrcEnergyEfficiency ''
        {x | (cfg.withDriverPower P₁).IsMRCFeasible x}) :=
    (cfg.withDriverPower P₁).bddAbove_mrcEnergyEfficiency hE0_1 hPt hsigma hRth
  refine csSup_le (hnonempty.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  have hx1 : (cfg.withDriverPower P₁).IsMRCFeasible x := hx
  have hle_ee :
      (cfg.withDriverPower P₂).mrcEnergyEfficiency x ≤
        (cfg.withDriverPower P₁).mrcEnergyEfficiency x :=
    cfg.mrcEnergyEfficiency_antitone_driverPower_of_isMRCFeasible hv hPt hsigma hRth hP1 hP hx
  exact le_trans hle_ee (le_csSup hbdd1 ⟨x, hx1, rfl⟩)

private lemma continuous_eeUpperBound (cfg : DownlinkConfig) (hPt : 0 < cfg.Pt)
    (hsigma : 0 < cfg.sigmaSq) :
    Continuous cfg.eeUpperBound := by
  let f : ℝ → ℝ := fun y ↦
    1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq
  have hf_cont : Continuous f :=
    continuous_const.add
      ((continuous_const.mul (continuous_normSq_channelVec cfg.G cfg.lam cfg.vartheta)).div_const
        cfg.sigmaSq)
  have hf_ne : ∀ y : ℝ, f y ≠ 0 := by
    intro y
    have hnonneg :
        0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq := by
      positivity
    linarith
  have hee_eq : cfg.eeUpperBound = fun y ↦ Real.log (f y) / Real.log 2 / cfg.Pt := rfl
  rw [hee_eq]
  exact ((hf_cont.log hf_ne).div_const (Real.log 2)).div_const cfg.Pt

private lemma mrcEnergyEfficiency_le_eeUpperBound_self (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (y : ℝ) (hcomm : 0 ≤ cfg.commDuration y) :
    cfg.mrcEnergyEfficiency y ≤ cfg.eeUpperBound y := by
  rcases eq_or_lt_of_le hcomm with hcomm_zero | hcomm_pos
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def, ← hcomm_zero, zero_mul, zero_div]
    exact cfg.eeUpperBound_nonneg hPt hsigma y
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def, mrcTotalEnergy_def, eeUpperBound_def]
    set Ly :=
      Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq)
    have hsnr_nonneg :
        0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq := by
      positivity
    have hLy_nonneg : 0 ≤ Ly := Real.logb_nonneg (by norm_num) (by linarith)
    have hden_le :
        cfg.Pt * cfg.commDuration y ≤ cfg.movementEnergy y + cfg.Pt * cfg.commDuration y :=
      le_add_of_nonneg_left (cfg.movementEnergy_nonneg hE0 y)
    have hstep :
        cfg.commDuration y * Ly / (cfg.movementEnergy y + cfg.Pt * cfg.commDuration y) ≤
          cfg.commDuration y * Ly / (cfg.Pt * cfg.commDuration y) :=
      div_le_div_of_nonneg_left (mul_nonneg hcomm_pos.le hLy_nonneg)
        (mul_pos hPt hcomm_pos) hden_le
    have hcancel :
        cfg.commDuration y * Ly / (cfg.Pt * cfg.commDuration y) = Ly / cfg.Pt := by
      rw [mul_comm cfg.Pt (cfg.commDuration y)]
      exact mul_div_mul_left Ly cfg.Pt hcomm_pos.ne'
    linarith [hstep, hcancel]

private lemma mrcEnergyEfficiency_le_eeUpperBound_self_of_isMRCFeasible (cfg : DownlinkConfig)
    (hE0 : 0 ≤ cfg.E0) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hRth : 0 ≤ cfg.Rth)
    {y : ℝ} (hy : cfg.IsMRCFeasible y) :
    cfg.mrcEnergyEfficiency y ≤ cfg.eeUpperBound y := by
  set Ly :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq)
  have hsnr_nonneg :
      0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq := by
    positivity
  have hLy_nonneg : 0 ≤ Ly := Real.logb_nonneg (by norm_num) (by linarith)
  rcases eq_or_lt_of_le hLy_nonneg with hLy_zero | hLy_pos
  · rw [mrcEnergyEfficiency_def, mrcThroughput_def]
    change cfg.commDuration y * Ly / cfg.mrcTotalEnergy y ≤ cfg.eeUpperBound y
    rw [← hLy_zero, mul_zero, zero_div]
    exact cfg.eeUpperBound_nonneg hPt hsigma y
  · have hthru_nonneg : 0 ≤ cfg.commDuration y * Ly := le_trans hRth hy.2
    have hcomm : 0 ≤ cfg.commDuration y := nonneg_of_mul_nonneg_left hthru_nonneg hLy_pos
    exact cfg.mrcEnergyEfficiency_le_eeUpperBound_self hE0 hPt hsigma y hcomm

private lemma mrcThroughput_le_mul_maxChannelGainPos (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq) (hT : 0 < cfg.T)
    {y xBar : ℝ}
    (hmax : IsMaxOn (fun z ↦ ‖channelVec cfg.G cfg.lam cfg.vartheta z‖ ^ 2)
      (movingRegion cfg.A) xBar)
    (hy : y ∈ movingRegion cfg.A) :
    cfg.mrcThroughput y ≤
      cfg.T * Real.logb 2
        (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq) := by
  rw [mrcThroughput_def]
  set Ly :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq)
  set LxBar :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq)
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
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax hy) hPt.le) hsigma.le) 1
  have hL_le : Ly ≤ LxBar :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hsnr_le
  by_cases hcy : 0 ≤ cfg.commDuration y
  · have hcomm_le : cfg.commDuration y ≤ cfg.T := by
      rw [commDuration_def]
      exact sub_le_self cfg.T (div_nonneg (abs_nonneg _) hv.le)
    exact mul_le_mul hcomm_le hL_le hLy_nonneg hT.le
  · push Not at hcy
    have hneg : cfg.commDuration y * Ly ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcy.le hLy_nonneg
    have hpos : 0 ≤ cfg.T * LxBar := mul_nonneg hT.le hLxBar_nonneg
    linarith

/-- Asymptotic convergence to FPA: when $x^0 \in [0, A]$ satisfies the minimum throughput
requirement, the optimal MA energy efficiency converges to $\mathrm{EE}_{\mathrm{FPA}}$ as
driver power $P \to \infty$. -/
theorem tendsto_optimalMAEnergyEfficiency_atTop_driverPower (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hT : 0 < cfg.T) (hPt : 0 < cfg.Pt) (hsigma : 0 < cfg.sigmaSq)
    (hRth : 0 ≤ cfg.Rth) (hx0_mem : cfg.x0 ∈ movingRegion cfg.A)
    (hx0_rth : cfg.Rth ≤ cfg.T *
      Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta cfg.x0‖ ^ 2 / cfg.sigmaSq)) :
    Filter.Tendsto (fun P ↦ (cfg.withDriverPower P).optimalMAEnergyEfficiency)
      Filter.atTop (nhds cfg.fpaEnergyEfficiency) := by
  have hx0_feas : ∀ P : ℝ, (cfg.withDriverPower P).IsMRCFeasible cfg.x0 := by
    intro P
    refine ⟨hx0_mem, ?_⟩
    change cfg.Rth ≤ (cfg.T - |cfg.x0 - cfg.x0| / cfg.v) * Real.logb 2
      (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta cfg.x0‖ ^ 2 / cfg.sigmaSq)
    rw [sub_self, abs_zero, zero_div, sub_zero]
    exact hx0_rth
  have hfpa_eq :
      ∀ P : ℝ, (cfg.withDriverPower P).mrcEnergyEfficiency cfg.x0 = cfg.fpaEnergyEfficiency := by
    intro P
    rw [fpaEnergyEfficiency_def, mrcEnergyEfficiency_def, mrcEnergyEfficiency_def]
    change cfg.mrcThroughput cfg.x0 /
        ((P / cfg.v) * |cfg.x0 - cfg.x0| + cfg.Pt * (cfg.T - |cfg.x0 - cfg.x0| / cfg.v)) =
      cfg.mrcThroughput cfg.x0 /
        (cfg.E0 * |cfg.x0 - cfg.x0| + cfg.Pt * (cfg.T - |cfg.x0 - cfg.x0| / cfg.v))
    rw [sub_self, abs_zero, mul_zero, mul_zero]
  have hfpa_nonneg : 0 ≤ cfg.fpaEnergyEfficiency := by
    rw [cfg.fpaEnergyEfficiency_eq hT hPt]
    have hsnr0 :
        0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta cfg.x0‖ ^ 2 / cfg.sigmaSq := by
      positivity
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) hPt.le
  have hA : 0 ≤ cfg.A := le_trans hx0_mem.1 hx0_mem.2
  obtain ⟨xBar, _, hmax⟩ := cfg.exists_maxChannelGainPos hA
  set LxBar :=
    Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta xBar‖ ^ 2 / cfg.sigmaSq)
  set M := cfg.T * LxBar
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 2
  have hη : 0 < η := half_pos hε
  have hη_lt : η < ε := half_lt_self hε
  have hcontAt : ContinuousAt cfg.eeUpperBound cfg.x0 :=
    (cfg.continuous_eeUpperBound hPt hsigma).continuousAt
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcontAt η hη
  have hFη_pos : 0 < cfg.fpaEnergyEfficiency + η := by linarith
  have hdv_pos : 0 < δ / cfg.v := div_pos hδ_pos hv
  set P₀ := max 1 (M / ((δ / cfg.v) * (cfg.fpaEnergyEfficiency + η)))
  have hP₀_pos : 0 < P₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨P₀, fun P hP ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le hP₀_pos hP
  have hE0_nonneg : 0 ≤ (cfg.withDriverPower P).E0 := by
    rw [withDriverPower_E0]
    exact div_nonneg hP_pos.le hv.le
  have hlower : cfg.fpaEnergyEfficiency ≤ (cfg.withDriverPower P).optimalMAEnergyEfficiency := by
    rw [← hfpa_eq P]
    exact (cfg.withDriverPower P).fpaEnergyEfficiency_le_optimalMAEnergyEfficiency
      hE0_nonneg hPt hsigma hRth (hx0_feas P)
  have hupper :
      (cfg.withDriverPower P).optimalMAEnergyEfficiency ≤ cfg.fpaEnergyEfficiency + η := by
    rw [optimalMAEnergyEfficiency_def]
    have hne_feas : ({x | (cfg.withDriverPower P).IsMRCFeasible x}).Nonempty :=
      ⟨cfg.x0, hx0_feas P⟩
    refine csSup_le (hne_feas.image _) ?_
    rintro z ⟨y, hy, rfl⟩
    by_cases hdist : |y - cfg.x0| < δ
    · have hee_le :
          (cfg.withDriverPower P).mrcEnergyEfficiency y ≤ (cfg.withDriverPower P).eeUpperBound y :=
        (cfg.withDriverPower P).mrcEnergyEfficiency_le_eeUpperBound_self_of_isMRCFeasible
          hE0_nonneg hPt hsigma hRth hy
      have hee_ub_eq : (cfg.withDriverPower P).eeUpperBound y = cfg.eeUpperBound y := rfl
      rw [hee_ub_eq] at hee_le
      have hball : dist (cfg.eeUpperBound y) (cfg.eeUpperBound cfg.x0) < η :=
        hδ_lt (by simpa [Real.dist_eq] using hdist)
      have hee_x0 : cfg.eeUpperBound cfg.x0 = cfg.fpaEnergyEfficiency := by
        rw [cfg.fpaEnergyEfficiency_eq hT hPt, eeUpperBound_def]
      rw [hee_x0, Real.dist_eq, abs_lt] at hball
      linarith
    · push Not at hdist
      set Ly :=
        Real.logb 2 (1 + cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq)
      have hsnr_y :
          0 ≤ cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta y‖ ^ 2 / cfg.sigmaSq := by
        positivity
      have hLy_nonneg : 0 ≤ Ly := Real.logb_nonneg (by norm_num) (by linarith)
      rcases eq_or_lt_of_le hLy_nonneg with hLy_zero | hLy_pos
      · have hthru0 : (cfg.withDriverPower P).mrcThroughput y = 0 := by
          rw [mrcThroughput_def]
          change cfg.commDuration y * Ly = 0
          rw [← hLy_zero, mul_zero]
        have hee0 : (cfg.withDriverPower P).mrcEnergyEfficiency y = 0 := by
          rw [mrcEnergyEfficiency_def, hthru0, zero_div]
        rw [hee0]
        exact hFη_pos.le
      · have hthru_nonneg : 0 ≤ cfg.commDuration y * Ly := by
          have h1 : cfg.Rth ≤ (cfg.withDriverPower P).mrcThroughput y := hy.2
          have h2 : (cfg.withDriverPower P).mrcThroughput y = cfg.commDuration y * Ly := rfl
          linarith
        have hcomm : 0 ≤ cfg.commDuration y := nonneg_of_mul_nonneg_left hthru_nonneg hLy_pos
        have hthru_le : (cfg.withDriverPower P).mrcThroughput y ≤ M := by
          have h3 : (cfg.withDriverPower P).mrcThroughput y = cfg.mrcThroughput y := rfl
          rw [h3]
          exact cfg.mrcThroughput_le_mul_maxChannelGainPos hv hPt hsigma hT hmax hy.1
        have hdvP_pos : 0 < (δ / cfg.v) * P := mul_pos hdv_pos hP_pos
        have hden_le : (δ / cfg.v) * P ≤ (cfg.withDriverPower P).mrcTotalEnergy y := by
          rw [mrcTotalEnergy_def, movementEnergy_def, withDriverPower_E0, withDriverPower_x0,
            withDriverPower_Pt]
          have hcomm_eq : (cfg.withDriverPower P).commDuration y = cfg.commDuration y := rfl
          rw [hcomm_eq]
          have hpt_comm : 0 ≤ cfg.Pt * cfg.commDuration y := mul_nonneg hPt.le hcomm
          have hmov_le : (δ / cfg.v) * P ≤ (P / cfg.v) * |y - cfg.x0| := by
            have heq : (δ / cfg.v) * P = (P / cfg.v) * δ := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left hdist (div_nonneg hP_pos.le hv.le)
          linarith
        have hee_le_div :
            (cfg.withDriverPower P).mrcEnergyEfficiency y ≤ M / ((δ / cfg.v) * P) := by
          rw [mrcEnergyEfficiency_def]
          have hthru_nonneg' : 0 ≤ (cfg.withDriverPower P).mrcThroughput y := hthru_nonneg
          have hstep1 :
              (cfg.withDriverPower P).mrcThroughput y / (cfg.withDriverPower P).mrcTotalEnergy y ≤
                (cfg.withDriverPower P).mrcThroughput y / ((δ / cfg.v) * P) :=
            div_le_div_of_nonneg_left hthru_nonneg' hdvP_pos hden_le
          have hstep2 :
              (cfg.withDriverPower P).mrcThroughput y / ((δ / cfg.v) * P) ≤
                M / ((δ / cfg.v) * P) :=
            div_le_div_of_nonneg_right hthru_le hdvP_pos.le
          exact le_trans hstep1 hstep2
        have hP_bound : M / ((δ / cfg.v) * (cfg.fpaEnergyEfficiency + η)) ≤ P :=
          le_trans (le_max_right _ _) hP
        have hmul_bound : M ≤ (cfg.fpaEnergyEfficiency + η) * ((δ / cfg.v) * P) := by
          have h1 : M ≤ P * ((δ / cfg.v) * (cfg.fpaEnergyEfficiency + η)) :=
            (div_le_iff₀ (mul_pos hdv_pos hFη_pos)).mp hP_bound
          linarith
        have hdiv_bound : M / ((δ / cfg.v) * P) ≤ cfg.fpaEnergyEfficiency + η :=
          (div_le_iff₀ hdvP_pos).mpr hmul_bound
        exact le_trans hee_le_div hdiv_bound
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Asymptotic decay to zero of MRC energy efficiency at any displaced position $x \ne x^0$ as
driver power $P \to \infty$: because Max-SNR and Max-Throughput disregard movement energy
$(P / v) |x - x^0|$, their energy efficiency vanishes as $P \to \infty$ whenever $x \ne x^0$. -/
theorem tendsto_mrcEnergyEfficiency_atTop_driverPower_of_ne (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) {x : ℝ} (hx : x ≠ cfg.x0) :
    Filter.Tendsto (fun P ↦ (cfg.withDriverPower P).mrcEnergyEfficiency x)
      Filter.atTop (nhds 0) := by
  have hslope : 0 < |x - cfg.x0| / cfg.v := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hv
  have hden :
      Filter.Tendsto (fun P ↦ (cfg.withDriverPower P).mrcTotalEnergy x)
        Filter.atTop Filter.atTop := by
    have heq :
        (fun P ↦ (cfg.withDriverPower P).mrcTotalEnergy x) =
          fun P ↦ (|x - cfg.x0| / cfg.v) * P + cfg.Pt * cfg.commDuration x := by
      ext P
      rw [mrcTotalEnergy_def, movementEnergy_def, withDriverPower_E0, withDriverPower_x0,
        withDriverPower_Pt]
      have hcomm : (cfg.withDriverPower P).commDuration x = cfg.commDuration x := rfl
      rw [hcomm]
      ring
    rw [heq]
    exact Filter.tendsto_atTop_add_const_right Filter.atTop (cfg.Pt * cfg.commDuration x)
      (Filter.Tendsto.const_mul_atTop hslope Filter.tendsto_id)
  have hthru : ∀ P : ℝ, (cfg.withDriverPower P).mrcThroughput x = cfg.mrcThroughput x :=
    fun P ↦ by
      simp only [mrcThroughput_def, commDuration_def, withDriverPower_T, withDriverPower_x0,
        withDriverPower_v, withDriverPower_Pt, withDriverPower_G, withDriverPower_lam,
        withDriverPower_vartheta, withDriverPower_sigmaSq]
      rfl
  have hlim :
      Filter.Tendsto (fun P ↦ cfg.mrcThroughput x / (cfg.withDriverPower P).mrcTotalEnergy x)
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa [mrcEnergyEfficiency_def, hthru] using hlim

/-- Suboptimality of any displaced position $x \ne x^0$ at sufficiently high driver power: if
$\mathrm{EE}_{\mathrm{FPA}} > 0$ and $x \ne x^0$, there exists $P_0 \in \mathbb{R}$ such that
`(cfg.withDriverPower P).mrcEnergyEfficiency x < cfg.fpaEnergyEfficiency` for all $P \ge P_0$.
-/
theorem mrcEnergyEfficiency_lt_fpaEnergyEfficiency_of_large_driverPower (cfg : DownlinkConfig)
    (hv : 0 < cfg.v) (hfpa : 0 < cfg.fpaEnergyEfficiency) {x : ℝ} (hx : x ≠ cfg.x0) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀,
      (cfg.withDriverPower P).mrcEnergyEfficiency x < cfg.fpaEnergyEfficiency := by
  obtain ⟨P₀, hP₀⟩ :=
    Metric.tendsto_atTop.mp (cfg.tendsto_mrcEnergyEfficiency_atTop_driverPower_of_ne hv hx)
      cfg.fpaEnergyEfficiency hfpa
  refine ⟨P₀, fun P hP ↦ ?_⟩
  have hdist := hP₀ P hP
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  exact hdist.2

end DownlinkConfig

/-! ### Concrete Intended-Domain Strict-Gain Witness -/

/-- Concrete two-antenna, two-path downlink configuration (`N = 2`, `L = 2`) exhibiting
destructive interference at initial position $x^0 = 0$ ($\mathbf{h}(0) = 0$, hence
$\mathrm{EE}_{\mathrm{FPA}} = 0$) and constructive interference at $x = 1 \in [0, A]$
($\|\mathbf{h}(1)\|_2^2 = 4$, hence $\mathrm{EE}_{\mathrm{MRC}}(1) > 0$). -/
@[reducible] noncomputable def strictGainLinkConfig : DownlinkConfig where
  N := 2
  L := 2
  G := Matrix.of fun l n : Fin 2 ↦ if n = 0 then (if l = 0 then (1 : ℂ) else -1) else 0
  lam := 2
  vartheta := fun l : Fin 2 ↦ (l : ℝ)
  sigmaSq := 1
  E0 := 2
  v := 1
  T := 4
  Pt := 2
  Rth := 1
  A := 2
  x0 := 0

/-- Physical parameter positivity, operating regime relations, and nondegeneracy of
`strictGainLinkConfig`. -/
lemma strictGainLinkConfig_params_pos :
    0 < strictGainLinkConfig.N ∧
    0 < strictGainLinkConfig.L ∧
    0 < strictGainLinkConfig.lam ∧
    0 < strictGainLinkConfig.sigmaSq ∧
    0 < strictGainLinkConfig.E0 ∧
    0 < strictGainLinkConfig.v ∧
    0 < strictGainLinkConfig.T ∧
    0 < strictGainLinkConfig.Pt ∧
    0 < strictGainLinkConfig.Rth ∧
    0 < strictGainLinkConfig.A ∧
    strictGainLinkConfig.Pt ≤ strictGainLinkConfig.driverPower ∧
    strictGainLinkConfig.x0 ∈ movingRegion strictGainLinkConfig.A ∧
    (1 : ℝ) ∈ movingRegion strictGainLinkConfig.A ∧
    strictGainLinkConfig.vartheta 0 ≠ strictGainLinkConfig.vartheta 1 ∧
    strictGainLinkConfig.G ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [DownlinkConfig.driverPower_def], by norm_num, by norm_num, by norm_num, ?_⟩
  intro hzero
  have h00 : strictGainLinkConfig.G 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congr_fun (congr_fun hzero 0) 0
  norm_num at h00

private lemma normSq_channelVec_strictGainLinkConfig_zero :
    ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 0‖ ^ 2 = 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ n : Fin 2, ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
    strictGainLinkConfig.vartheta 0 n‖ ^ 2 = 0
  rw [Fin.sum_univ_two]
  have h0 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 0 0 = 0 := by
    rw [channelVec_apply, Fin.sum_univ_two]
    simp
  have h1 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 0 1 = 0 := by
    rw [channelVec_apply, Fin.sum_univ_two]
    simp
  rw [h0, h1]
  norm_num

private lemma normSq_channelVec_strictGainLinkConfig_one :
    ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 1‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ n : Fin 2, ‖channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
    strictGainLinkConfig.vartheta 1 n‖ ^ 2 = 4
  rw [Fin.sum_univ_two]
  have hexp : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h0 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 1 0 = 2 := by
    rw [channelVec_apply, Fin.sum_univ_two]
    simp [hexp]
    norm_num
  have h1 : channelVec strictGainLinkConfig.G strictGainLinkConfig.lam
      strictGainLinkConfig.vartheta 1 1 = 0 := by
    rw [channelVec_apply, Fin.sum_univ_two]
    simp
  rw [h0, h1]
  norm_num

/-- At initial position $x^0 = 0$, destructive path interference yields zero FPA energy
efficiency for `strictGainLinkConfig`. -/
lemma strictGainLinkConfig_fpaEnergyEfficiency_eq_zero :
    strictGainLinkConfig.fpaEnergyEfficiency = 0 := by
  rw [strictGainLinkConfig.fpaEnergyEfficiency_eq (by norm_num) (by norm_num),
    normSq_channelVec_strictGainLinkConfig_zero]
  norm_num

/-- Position $x = 1$ is MRC-feasible for `strictGainLinkConfig`. -/
lemma strictGainLinkConfig_isMRCFeasible_one :
    strictGainLinkConfig.IsMRCFeasible 1 := by
  refine ⟨by norm_num, ?_⟩
  have hcomm : strictGainLinkConfig.commDuration 1 = 3 := by
    norm_num [DownlinkConfig.commDuration_def]
  have hlog : 1 ≤ Real.logb 2 (1 + 2 * 4 / 1) := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    exact h2.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  rw [DownlinkConfig.mrcThroughput_def, hcomm, normSq_channelVec_strictGainLinkConfig_one]
  change (1 : ℝ) ≤ 3 * Real.logb 2 (1 + 2 * 4 / 1)
  linarith

/-- Strict improvement of MRC energy efficiency at $x = 1$ over FPA energy efficiency for
`strictGainLinkConfig`. -/
theorem strictGainLinkConfig_fpa_lt_mrc :
    strictGainLinkConfig.fpaEnergyEfficiency < strictGainLinkConfig.mrcEnergyEfficiency 1 := by
  rw [strictGainLinkConfig_fpaEnergyEfficiency_eq_zero]
  have hcomm : strictGainLinkConfig.commDuration 1 = 3 := by
    norm_num [DownlinkConfig.commDuration_def]
  have henergy : strictGainLinkConfig.mrcTotalEnergy 1 = 8 := by
    norm_num [DownlinkConfig.mrcTotalEnergy_def, DownlinkConfig.movementEnergy_def,
      DownlinkConfig.commDuration_def]
  have hlog : 1 ≤ Real.logb 2 (1 + 2 * 4 / 1) := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    exact h2.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  rw [DownlinkConfig.mrcEnergyEfficiency_def, DownlinkConfig.mrcThroughput_def, hcomm, henergy,
    normSq_channelVec_strictGainLinkConfig_one]
  change 0 < 3 * Real.logb 2 (1 + 2 * 4 / 1) / 8
  linarith

/-- Strict FPA dominance on `strictGainLinkConfig`:
$\mathrm{EE}_{\mathrm{FPA}} < \mathrm{EE}_{\mathrm{MA}}^\star$. -/
theorem strictGainLinkConfig_fpa_lt_optimalMA :
    strictGainLinkConfig.fpaEnergyEfficiency <
      strictGainLinkConfig.optimalMAEnergyEfficiency :=
  strictGainLinkConfig.fpaEnergyEfficiency_lt_optimalMAEnergyEfficiency_of_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    strictGainLinkConfig_isMRCFeasible_one strictGainLinkConfig_fpa_lt_mrc

/-! ### Concrete Max-SNR and Max-Throughput Suboptimality Witness -/

/-- Concrete single-antenna, two-path downlink configuration (`N = 1`, `L = 2`) with high driver
power $P = E_0 v = 1000 \gg P_{\mathrm{t}} = 1$, where the boundary position $x = 1/2$
simultaneously maximizes both `maxSNRObjective` and `maxThroughputObjective` over $[0, A]$ while
incurring a movement energy penalty that drops its MRC energy efficiency strictly below
$\mathrm{EE}_{\mathrm{FPA}}$. -/
@[reducible] noncomputable def mobilityPenaltyLinkConfig : DownlinkConfig where
  N := 1
  L := 2
  G := Matrix.of fun l (_ : Fin 1) ↦ if l = 0 then (1 : ℂ) else Complex.I
  lam := 4
  vartheta := fun l : Fin 2 ↦ (l : ℝ)
  sigmaSq := 1
  E0 := 100
  v := 10
  T := 4
  Pt := 1
  Rth := 1
  A := 1 / 2
  x0 := 0

/-- Physical parameter positivity, operating regime relations, and nondegeneracy of
`mobilityPenaltyLinkConfig`. -/
lemma mobilityPenaltyLinkConfig_params_pos :
    0 < mobilityPenaltyLinkConfig.N ∧
    0 < mobilityPenaltyLinkConfig.L ∧
    0 < mobilityPenaltyLinkConfig.lam ∧
    0 < mobilityPenaltyLinkConfig.sigmaSq ∧
    0 < mobilityPenaltyLinkConfig.E0 ∧
    0 < mobilityPenaltyLinkConfig.v ∧
    0 < mobilityPenaltyLinkConfig.T ∧
    0 < mobilityPenaltyLinkConfig.Pt ∧
    0 < mobilityPenaltyLinkConfig.Rth ∧
    0 < mobilityPenaltyLinkConfig.A ∧
    mobilityPenaltyLinkConfig.Pt ≤ mobilityPenaltyLinkConfig.driverPower ∧
    mobilityPenaltyLinkConfig.x0 ∈ movingRegion mobilityPenaltyLinkConfig.A ∧
    (1 / 2 : ℝ) ∈ movingRegion mobilityPenaltyLinkConfig.A ∧
    mobilityPenaltyLinkConfig.vartheta 0 ≠ mobilityPenaltyLinkConfig.vartheta 1 ∧
    mobilityPenaltyLinkConfig.G ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [DownlinkConfig.driverPower_def], by norm_num, by norm_num, by norm_num, ?_⟩
  intro hzero
  have h00 : mobilityPenaltyLinkConfig.G 0 0 = (0 : Matrix (Fin 2) (Fin 1) ℂ) 0 0 :=
    congr_fun (congr_fun hzero 0) 0
  norm_num at h00

private lemma normSq_channelVec_mobilityPenaltyLinkConfig (y : ℝ) :
    ‖channelVec mobilityPenaltyLinkConfig.G mobilityPenaltyLinkConfig.lam
      mobilityPenaltyLinkConfig.vartheta y‖ ^ 2 =
      2 + 2 * Real.sin (Real.pi / 2 * y) := by
  set s : ℝ := Real.sin (Real.pi / 2 * y)
  set c : ℝ := Real.cos (Real.pi / 2 * y)
  have h0 : channelVec mobilityPenaltyLinkConfig.G mobilityPenaltyLinkConfig.lam
      mobilityPenaltyLinkConfig.vartheta y 0 =
      ↑(1 + s) + ↑(-c) * Complex.I := by
    rw [channelVec_apply, Fin.sum_univ_two]
    have harg0 :
        Complex.I * ↑(2 * Real.pi / mobilityPenaltyLinkConfig.lam * y *
          mobilityPenaltyLinkConfig.vartheta 0) = 0 := by
      simp
    have harg1 :
        Complex.I * ↑(2 * Real.pi / mobilityPenaltyLinkConfig.lam * y *
          mobilityPenaltyLinkConfig.vartheta 1) = ↑(Real.pi / 2 * y) * Complex.I := by
      have hlam : mobilityPenaltyLinkConfig.lam = 4 := rfl
      have hv1 : mobilityPenaltyLinkConfig.vartheta 1 = 1 := by simp
      rw [hlam, hv1]
      push_cast
      ring
    have hg0 : star (mobilityPenaltyLinkConfig.G 0 0) = (1 : ℂ) := by simp
    have hg1 : star (mobilityPenaltyLinkConfig.G 1 0) = -Complex.I := by simp
    have hexp :
        Complex.exp (↑(Real.pi / 2 * y) * Complex.I) = ↑c + ↑s * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hg0, hg1, harg0, harg1, Complex.exp_zero, hexp]
    apply Complex.ext <;> simp
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ n : Fin 1, ‖channelVec mobilityPenaltyLinkConfig.G mobilityPenaltyLinkConfig.lam
    mobilityPenaltyLinkConfig.vartheta y n‖ ^ 2 = 2 + 2 * s
  rw [Fin.sum_univ_one, h0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (↑(1 + s) + ↑(-c) * Complex.I).re = 1 + s := by simp
  have him : (↑(1 + s) + ↑(-c) * Complex.I).im = -c := by simp
  rw [hre, him]
  have htrig : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / 2 * y)
  linarith [show (1 + s) * (1 + s) + -c * -c = 1 + 2 * s + (s ^ 2 + c ^ 2) by ring]

private lemma mobilityPenaltyLinkConfig_isMaxOn_maxSNR :
    IsMaxOn mobilityPenaltyLinkConfig.maxSNRObjective
      (movingRegion mobilityPenaltyLinkConfig.A) (1 / 2) := by
  have hA : mobilityPenaltyLinkConfig.A = 1 / 2 := rfl
  have hPt : mobilityPenaltyLinkConfig.Pt = 1 := rfl
  have hsigma : mobilityPenaltyLinkConfig.sigmaSq = 1 := rfl
  have hsnr_eq : ∀ y : ℝ,
      mobilityPenaltyLinkConfig.maxSNRObjective y = 2 + 2 * Real.sin (Real.pi / 2 * y) := by
    intro y
    rw [DownlinkConfig.maxSNRObjective_def, normSq_channelVec_mobilityPenaltyLinkConfig, hPt,
      hsigma, one_mul, div_one]
  intro y hy
  rw [mem_movingRegion_iff, hA] at hy
  change mobilityPenaltyLinkConfig.maxSNRObjective y ≤
    mobilityPenaltyLinkConfig.maxSNRObjective (1 / 2)
  rw [hsnr_eq y, hsnr_eq (1 / 2)]
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  have hle1 : -(Real.pi / 2) ≤ Real.pi / 2 * y := by nlinarith [hy.1]
  have hle2 : Real.pi / 2 * y ≤ Real.pi / 2 * (1 / 2) := by nlinarith [hy.2]
  have hle3 : Real.pi / 2 * (1 / 2) ≤ Real.pi / 2 := by nlinarith
  linarith [Real.sin_le_sin_of_le_of_le_pi_div_two hle1 hle3 hle2]

private lemma mobilityPenaltyLinkConfig_isMaxOn_maxThroughput :
    IsMaxOn mobilityPenaltyLinkConfig.maxThroughputObjective
      (movingRegion mobilityPenaltyLinkConfig.A) (1 / 2) := by
  have hA : mobilityPenaltyLinkConfig.A = 1 / 2 := rfl
  have hx0 : mobilityPenaltyLinkConfig.x0 = 0 := rfl
  have hPt : mobilityPenaltyLinkConfig.Pt = 1 := rfl
  have hsigma : mobilityPenaltyLinkConfig.sigmaSq = 1 := rfl
  have hv : mobilityPenaltyLinkConfig.v = 10 := rfl
  have hT : mobilityPenaltyLinkConfig.T = 4 := rfl
  have hmem_half : (1 / 2 : ℝ) ∈ movingRegion mobilityPenaltyLinkConfig.A := by
    rw [mem_movingRegion_iff, hA]
    norm_num
  have hsin_quarter : Real.sin (Real.pi / 2 * (1 / 2)) = Real.sqrt 2 / 2 := by
    have harg : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
  have hsqrt2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hthru_eq : ∀ y ∈ movingRegion mobilityPenaltyLinkConfig.A,
      mobilityPenaltyLinkConfig.maxThroughputObjective y =
        (4 - y / 10) * Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * y)) := by
    intro y hy
    rw [mem_movingRegion_iff, hA] at hy
    rw [DownlinkConfig.maxThroughputObjective_def, DownlinkConfig.mrcThroughput_def,
      DownlinkConfig.commDuration_def, normSq_channelVec_mobilityPenaltyLinkConfig,
      hT, hx0, hv, hPt, hsigma, sub_zero, abs_of_nonneg hy.1, one_mul, div_one]
    have hadd : (1 : ℝ) + (2 + 2 * Real.sin (Real.pi / 2 * y)) =
        3 + 2 * Real.sin (Real.pi / 2 * y) := by
      ring
    rw [hadd]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlt := Real.log_lt_log (by norm_num) hexp_gt
    rwa [Real.log_exp] at hlt
  have hlog_half_lt : Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) < 3 := by
    rw [hsin_quarter]
    have h8 : (3 : ℝ) = Real.logb 2 (2 ^ (3 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    nth_rw 2 [h8]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> linarith
  intro y hy
  change mobilityPenaltyLinkConfig.maxThroughputObjective y ≤
    mobilityPenaltyLinkConfig.maxThroughputObjective (1 / 2)
  rw [hthru_eq y hy, hthru_eq (1 / 2) hmem_half]
  rw [mem_movingRegion_iff, hA] at hy
  set θ₁ : ℝ := Real.pi / 2 * y
  set θ₂ : ℝ := Real.pi / 2 * (1 / 2)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  have hsin1_nn : 0 ≤ Real.sin θ₁ := by
    dsimp only [θ₁]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hy.1]) (by nlinarith [hy.2])
  have hsin_sub :
      (7 / 10 : ℝ) * (1 / 2 - y) ≤ Real.sin θ₂ - Real.sin θ₁ := by
    rw [Real.sin_sub_sin]
    have hdiff_eq : (θ₂ - θ₁) / 2 = Real.pi / 4 * (1 / 2 - y) := by
      dsimp only [θ₁, θ₂]
      ring
    have hdiff_nn : 0 ≤ (θ₂ - θ₁) / 2 := by
      rw [hdiff_eq]
      nlinarith [hy.2]
    have hdiff_le_half : (θ₂ - θ₁) / 2 ≤ 1 / 2 := by
      rw [hdiff_eq]
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      nlinarith [hy.1, hy.2]
    have hsin_lb : (1 / 2 : ℝ) * (1 / 2 - y) ≤ Real.sin ((θ₂ - θ₁) / 2) := by
      have hcube := Real.sin_ge_sub_cube hdiff_nn
      have hsq : ((θ₂ - θ₁) / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hcub_le : ((θ₂ - θ₁) / 2) ^ 3 / 6 ≤ ((θ₂ - θ₁) / 2) * (1 / 24) := by
        have h1 : ((θ₂ - θ₁) / 2) ^ 3 = ((θ₂ - θ₁) / 2) * ((θ₂ - θ₁) / 2) ^ 2 := by ring
        rw [h1]
        nlinarith
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hlin : (1 / 2 : ℝ) * (1 / 2 - y) ≤ (23 / 24) * ((θ₂ - θ₁) / 2) := by
        rw [hdiff_eq]
        nlinarith [hy.2]
      linarith
    have hsum_eq : (θ₂ + θ₁) / 2 = Real.pi / 8 + Real.pi / 4 * y := by
      dsimp only [θ₁, θ₂]
      ring
    have hsum_nn : 0 ≤ (θ₂ + θ₁) / 2 := by
      rw [hsum_eq]
      nlinarith [hy.1]
    have hsum_le_quarter : (θ₂ + θ₁) / 2 ≤ Real.pi / 4 := by
      rw [hsum_eq]
      nlinarith [hy.2]
    have hcos_lb : (7 / 10 : ℝ) ≤ Real.cos ((θ₂ + θ₁) / 2) := by
      have hanti := Real.cos_le_cos_of_nonneg_of_le_pi hsum_nn
        (by linarith : Real.pi / 4 ≤ Real.pi) hsum_le_quarter
      rw [Real.cos_pi_div_four] at hanti
      linarith
    have hprod := mul_le_mul hsin_lb hcos_lb (by norm_num) (by linarith [hy.2])
    linarith
  set a : ℝ := 3 + 2 * Real.sin θ₁
  set b : ℝ := 3 + 2 * Real.sin θ₂
  have ha_ge : 3 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_eq : b = 3 + Real.sqrt 2 := by
    dsimp only [b, θ₂]
    rw [hsin_quarter]
    ring
  have hb_le : b ≤ 9 / 2 := by linarith
  have hb_pos : 0 < b := by linarith
  have hba_sub : (7 / 5 : ℝ) * (1 / 2 - y) ≤ b - a := by
    dsimp only [a, b]
    linarith
  have hlog_inv : 1 - a / b ≤ Real.log (b / a) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
    rwa [inv_div] at h
  have hlog_ba_lb : (14 / 45 : ℝ) * (1 / 2 - y) ≤ Real.log (b / a) := by
    have hdiv_ge : (7 / 5 : ℝ) * (1 / 2 - y) / (9 / 2) ≤ (b - a) / b := by
      have h1 : (7 / 5 : ℝ) * (1 / 2 - y) / (9 / 2) ≤ (b - a) / (9 / 2) :=
        div_le_div_of_nonneg_right hba_sub (by norm_num)
      have h2 : (b - a) / (9 / 2) ≤ (b - a) / b :=
        div_le_div_of_nonneg_left (by nlinarith [hy.2]) hb_pos hb_le
      exact h1.trans h2
    have hid1 : 1 - a / b = (b - a) / b := by
      field_simp [hb_pos.ne']
    have hid2 : (7 / 5 : ℝ) * (1 / 2 - y) / (9 / 2) = (14 / 45 : ℝ) * (1 / 2 - y) := by
      ring
    linarith
  have hlogb_sub : (14 / 45 : ℝ) * (1 / 2 - y) ≤ Real.logb 2 b - Real.logb 2 a := by
    have hdiv_log2 : (14 / 45 : ℝ) * (1 / 2 - y) ≤ Real.log (b / a) / Real.log 2 := by
      have h1 : (14 / 45 : ℝ) * (1 / 2 - y) ≤ ((14 / 45 : ℝ) * (1 / 2 - y)) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by nlinarith [hy.2])
      have h2 : ((14 / 45 : ℝ) * (1 / 2 - y)) / Real.log 2 ≤ Real.log (b / a) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_ba_lb hlog2_pos.le
      exact h1.trans h2
    rw [Real.log_div_log, Real.logb_div hb_pos.ne' ha_pos.ne'] at hdiv_log2
    exact hdiv_log2
  have hlogb_a_le : Real.logb 2 a ≤ Real.logb 2 b :=
    Real.logb_le_logb_of_le (by norm_num) ha_pos (by linarith)
  have hdur_eq : (4 : ℝ) - y / 10 = 79 / 20 + 1 / 10 * (1 / 2 - y) := by ring
  have hdur_half : (4 : ℝ) - (1 / 2 : ℝ) / 10 = 79 / 20 := by norm_num
  rw [hdur_eq, hdur_half]
  have hprod1 : (79 / 20 : ℝ) * ((14 / 45) * (1 / 2 - y)) ≤
      (79 / 20) * (Real.logb 2 b - Real.logb 2 a) :=
    mul_le_mul_of_nonneg_left hlogb_sub (by norm_num)
  have hprod2 : (1 / 10 : ℝ) * (1 / 2 - y) * Real.logb 2 a ≤
      (1 / 10) * (1 / 2 - y) * 3 :=
    mul_le_mul_of_nonneg_left (le_trans hlogb_a_le hlog_half_lt.le) (by nlinarith [hy.2])
  linarith

/-- **Suboptimality of Max-SNR and Max-Throughput under high movement overhead**: on
`mobilityPenaltyLinkConfig` ($P = 1000\,\mathrm{W} \gg P_{\mathrm{t}} = 1\,\mathrm{W}$),
$x = 1/2 \in [0, A]$ simultaneously maximizes both `maxSNRObjective` and
`maxThroughputObjective` over $[0, A]$ and satisfies `IsMRCFeasible (1 / 2)`, yet incurs a
movement penalty reducing `mrcEnergyEfficiency (1 / 2)` strictly below
$\mathrm{EE}_{\mathrm{FPA}} = \log_2 3$. -/
theorem maxSNR_maxThroughput_suboptimal_witness :
    (1 / 2 : ℝ) ∈ movingRegion mobilityPenaltyLinkConfig.A ∧
    IsMaxOn mobilityPenaltyLinkConfig.maxSNRObjective
      (movingRegion mobilityPenaltyLinkConfig.A) (1 / 2) ∧
    IsMaxOn mobilityPenaltyLinkConfig.maxThroughputObjective
      (movingRegion mobilityPenaltyLinkConfig.A) (1 / 2) ∧
    mobilityPenaltyLinkConfig.IsMRCFeasible (1 / 2) ∧
    mobilityPenaltyLinkConfig.mrcEnergyEfficiency (1 / 2) ≤ 237 / 1079 ∧
    (237 / 1079 : ℝ) < 1 ∧
    (1 : ℝ) < Real.logb 2 3 ∧
    Real.logb 2 3 = mobilityPenaltyLinkConfig.fpaEnergyEfficiency ∧
    mobilityPenaltyLinkConfig.mrcEnergyEfficiency (1 / 2) <
      mobilityPenaltyLinkConfig.fpaEnergyEfficiency := by
  have hA : mobilityPenaltyLinkConfig.A = 1 / 2 := rfl
  have hx0 : mobilityPenaltyLinkConfig.x0 = 0 := rfl
  have hPt : mobilityPenaltyLinkConfig.Pt = 1 := rfl
  have hsigma : mobilityPenaltyLinkConfig.sigmaSq = 1 := rfl
  have hmem_half : (1 / 2 : ℝ) ∈ movingRegion mobilityPenaltyLinkConfig.A := by
    rw [mem_movingRegion_iff, hA]
    norm_num
  have hsin_quarter : Real.sin (Real.pi / 2 * (1 / 2)) = Real.sqrt 2 / 2 := by
    have harg : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
  have hsqrt2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog_half_lt : Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) < 3 := by
    rw [hsin_quarter]
    have h8 : (3 : ℝ) = Real.logb 2 (2 ^ (3 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    nth_rw 2 [h8]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> linarith
  have hcomm_half : mobilityPenaltyLinkConfig.commDuration (1 / 2) = 79 / 20 := by
    norm_num [DownlinkConfig.commDuration_def]
  have henergy_half : mobilityPenaltyLinkConfig.mrcTotalEnergy (1 / 2) = 1079 / 20 := by
    norm_num [DownlinkConfig.mrcTotalEnergy_def, DownlinkConfig.movementEnergy_def,
      DownlinkConfig.commDuration_def]
  have hlog_half_gt : (1 : ℝ) < Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) := by
    rw [hsin_quarter]
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    nth_rw 1 [h2]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> linarith
  have hfeas_half : mobilityPenaltyLinkConfig.IsMRCFeasible (1 / 2) := by
    refine ⟨hmem_half, ?_⟩
    rw [DownlinkConfig.mrcThroughput_def, hcomm_half, normSq_channelVec_mobilityPenaltyLinkConfig,
      hPt, hsigma, one_mul, div_one]
    have h1 : (1 : ℝ) + (2 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) =
        3 + 2 * Real.sin (Real.pi / 2 * (1 / 2)) := by
      ring
    rw [h1]
    change (1 : ℝ) ≤ (79 / 20) * Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2)))
    linarith
  have hee_half_le : mobilityPenaltyLinkConfig.mrcEnergyEfficiency (1 / 2) ≤ 237 / 1079 := by
    rw [DownlinkConfig.mrcEnergyEfficiency_def, DownlinkConfig.mrcThroughput_def, hcomm_half,
      henergy_half, normSq_channelVec_mobilityPenaltyLinkConfig, hPt, hsigma, one_mul, div_one]
    have h1 : (1 : ℝ) + (2 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) =
        3 + 2 * Real.sin (Real.pi / 2 * (1 / 2)) := by
      ring
    rw [h1]
    have hnum_le :
        (79 / 20 : ℝ) * Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) ≤
          (79 / 20) * 3 := by
      linarith
    have hdiv_le :
        (79 / 20 : ℝ) * Real.logb 2 (3 + 2 * Real.sin (Real.pi / 2 * (1 / 2))) / (1079 / 20) ≤
          (79 / 20 : ℝ) * 3 / (1079 / 20) :=
      div_le_div_of_nonneg_right hnum_le (by norm_num)
    have hrat : (79 / 20 : ℝ) * 3 / (1079 / 20) = 237 / 1079 := by norm_num
    linarith
  have hlog3_gt : (1 : ℝ) < Real.logb 2 3 := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    nth_rw 1 [h2]
    refine Real.logb_lt_logb ?_ ?_ ?_ <;> norm_num
  have hfpa_eq : Real.logb 2 3 = mobilityPenaltyLinkConfig.fpaEnergyEfficiency := by
    rw [mobilityPenaltyLinkConfig.fpaEnergyEfficiency_eq (by norm_num) (by norm_num),
      hx0, normSq_channelVec_mobilityPenaltyLinkConfig, hPt, hsigma]
    simp
    norm_num
  refine ⟨hmem_half, mobilityPenaltyLinkConfig_isMaxOn_maxSNR,
    mobilityPenaltyLinkConfig_isMaxOn_maxThroughput, hfeas_half, hee_half_le,
    by norm_num, hlog3_gt, hfpa_eq, ?_⟩
  linarith

end Papers.arxiv_2508_05033
