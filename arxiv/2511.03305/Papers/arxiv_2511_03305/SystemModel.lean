module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoqin Zhao, Zan Li, Jiangbo Si, Rui Huang,
   Hang Hu, Tony Q. S. Quek, Naofal Al-Dhahir, "DRL-Based Robust Multi-Timescale Anti-Jamming
   Approaches under State Uncertainty", arXiv:2511.03305 (v1), https://arxiv.org/abs/2511.03305.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Timescale Anti-Jamming System Model, UM-MDP, and Modulation Efficiency

Formalizes Section II (System Model, Problem Formulation, and Uncertain State Multi-timescale
Markov Decision Process) and Appendix A (Gaussian Q-function, M-PSK/M-QAM bit error rates, and
modulation scaling factor $\psi(v_z, \beta_t)$) of Haoqin Zhao, Zan Li, Jiangbo Si, Rui Huang,
Hang Hu, Tony Q. S. Quek, and Naofal Al-Dhahir,
"DRL-Based Robust Multi-Timescale Anti-Jamming Approaches under State Uncertainty"
(`arXiv:2511.03305v1`).

## Main declarations

- `Papers.arxiv_2511_03305.channelGain`: block-fading path-loss and Rayleigh small-scale
  channel gain $g = (d / d_0)^{-\tau} |h|^2$ (Eq. (1)).
- `Papers.arxiv_2511_03305.jammerTruePower`, `Papers.arxiv_2511_03305.IsBoundedJammerError`,
  `Papers.arxiv_2511_03305.sjnr`: bounded jammer power perturbation model and signal-to-jamming-
  plus-noise ratio $\beta_t$ (Eq. (2)–(4)), with worst-case lower bound under bounded error.
- `Papers.arxiv_2511_03305.MultiTimescaleHorizon`,
  `Papers.arxiv_2511_03305.MultiTimescaleHorizon.totalThroughput`,
  `Papers.arxiv_2511_03305.slotThroughput`,
  `Papers.arxiv_2511_03305.totalMultiTimescaleThroughput`: multi-timescale communication
  structure ($M = k \cdot l$ short slots across $k$ long slots) and throughput objective (Eq. (5)).
- `Papers.arxiv_2511_03305.freqObservedState`, `Papers.arxiv_2511_03305.freqReward`,
  `Papers.arxiv_2511_03305.powerObservedState`, `Papers.arxiv_2511_03305.powerReward`,
  `Papers.arxiv_2511_03305.modObservedState`, `Papers.arxiv_2511_03305.modShapedReward`:
  decoupled UM-MDP state spaces and reward functions (Eq. (6)–(8)).
- `Papers.arxiv_2511_03305.appendixA_gaussianQ_eq`, `Papers.arxiv_2511_03305.berMPSK`,
  `Papers.arxiv_2511_03305.berMQAM`, `Papers.arxiv_2511_03305.snrDbOfEbN0`,
  `Papers.arxiv_2511_03305.modulationEfficiency`: Appendix A BER and modulation efficiency
  formulas (Eq. (A.1)–(A.4)) on `ProbabilityTheory.gaussianQ`, including the 64QAM/BPSK
  efficiency ratio $1/6$.

## Source correspondence

- `arXiv:2511.03305`:
  `DRL-Based_Robust_Multi-Timescale_Anti-Jamming_Approaches_under_State_Uncertainty.tex`:
  - Section II-A: `channelGain`, `MultiTimescaleHorizon`.
  - Section II-B:
    `jammerTruePower`, `IsBoundedJammerError`, `receivedPower`, `jammerPerceivedPower`, `sjnr`,
    `receptionIndicator`, `slotThroughput`, `totalMultiTimescaleThroughput`,
    `MultiTimescaleHorizon.receptionIndicator`, `MultiTimescaleHorizon.totalThroughput`.
  - Section II-C:
    `freqObservedState`, `freqReward`, `powerObservedState`, `powerReward`, `modObservedState`,
    `sjnrDb`, `modulationRewardFactor`, `modShapedReward`.
  - Section V: `wattsToDbm`, `dbmToWatts`, `wattsToDbm_dbmToWatts`.
  - Appendix A: `appendixA_gaussianQ_eq`, `berMPSK`, `berMQAM`, `snrDbOfEbN0`,
    `modulationEfficiency`, `modulationEfficiency_bpsk_of_64qam`.

## Formalization Notes

None in Section II or Appendix A.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_03305

/-! ### Section II-A: Multi-Timescale Structure and Channel Gain -/

section ChannelAndTimescale

/-- Block-fading channel gain $g = (d / d_0)^{-\tau} \cdot |h|^2$ (Eq. (1)), where $d_0$ is the
reference distance, $d$ is the transmitter-to-receiver or jammer-to-receiver distance, $\tau$ is
the path-loss exponent, and $h \in \mathbb{C}$ is the small-scale Rayleigh fading coefficient. -/
def channelGain (d d₀ τ : ℝ) (h : ℂ) : ℝ :=
  (d / d₀) ^ (-τ) * ‖h‖ ^ 2

lemma channelGain_def (d d₀ τ : ℝ) (h : ℂ) :
    channelGain d d₀ τ h = (d / d₀) ^ (-τ) * ‖h‖ ^ 2 := by
  unfold channelGain; rfl

/-- Channel gain is always non-negative when $0 \le d$ and $0 \le d_0$. -/
theorem channelGain_nonneg {d d₀ : ℝ} (hd : 0 ≤ d) (hd₀ : 0 ≤ d₀) (τ : ℝ) (h : ℂ) :
    0 ≤ channelGain d d₀ τ h := by
  rw [channelGain_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hd hd₀) _) (sq_nonneg _)

/-- Channel gain is strictly positive when $0 < d$, $0 < d_0$, and $h \ne 0$. -/
theorem channelGain_pos {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 0 < d₀) (τ : ℝ) {h : ℂ} (hh : h ≠ 0) :
    0 < channelGain d d₀ τ h := by
  rw [channelGain_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hd hd₀) _) (sq_pos_of_pos (norm_pos_iff.mpr hh))

/-- Multi-timescale communication parameters partitioning $M = k \cdot l$ short slots of duration
$t$ into $k$ long slots of duration $T = l \cdot t$ across $n$ orthogonal subchannels of
bandwidth $B$ (Section II-A, Fig. 2). -/
structure MultiTimescaleHorizon where
  /-- Number of long-timescale slots $k$. -/
  numLongSlots : ℕ
  /-- Number of short-timescale slots $l$ per long slot. -/
  shortSlotsPerLong : ℕ
  /-- Number of orthogonal frequency subchannels $n$. -/
  numChannels : ℕ
  /-- Subchannel bandwidth $B > 0$. -/
  bandwidth : ℝ
  /-- Minimum throughput threshold $\mu_{\mathrm{th}} > 0$ for successful reception. -/
  throughputThreshold : ℝ
  /-- Positivity of subchannel bandwidth. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of throughput threshold. -/
  throughputThreshold_pos : 0 < throughputThreshold

/-- Total number of short-timescale slots $M = k \cdot l$ over the communication period. -/
def MultiTimescaleHorizon.totalShortSlots (H : MultiTimescaleHorizon) : ℕ :=
  H.numLongSlots * H.shortSlotsPerLong

@[simp]
lemma MultiTimescaleHorizon.totalShortSlots_eq (H : MultiTimescaleHorizon) :
    H.totalShortSlots = H.numLongSlots * H.shortSlotsPerLong := by
  unfold MultiTimescaleHorizon.totalShortSlots; rfl

end ChannelAndTimescale

/-! ### Section II-B: Jammer Uncertainty, SJNR, and Throughput Objective -/

section ProblemFormulation

/-- Received signal power $p_r = p_u \cdot g_{tr, t}^{f_n}$ at subchannel $f_n$ and short slot
$t$. -/
def receivedPower (txPower gainTR : ℝ) : ℝ := txPower * gainTR

@[simp]
lemma receivedPower_apply (txPower gainTR : ℝ) :
    receivedPower txPower gainTR = txPower * gainTR := by
  unfold receivedPower; rfl

/-- Perceived jamming power $\hat{p}_{j,i} = p_{j,tr,i} g_{j,t}^{f_j} \delta(f_j = f_n)$ on
subchannel $f_n$ (Section II-B). -/
def jammerPerceivedPower {F : Type*} [DecidableEq F]
    (jammerEmitPower jammerGain : ℝ) (jammerChan txChan : F) : ℝ :=
  if jammerChan = txChan then jammerEmitPower * jammerGain else 0

@[simp]
lemma jammerPerceivedPower_of_eq {F : Type*} [DecidableEq F]
    (p g : ℝ) (f : F) : jammerPerceivedPower p g f f = p * g := by
  unfold jammerPerceivedPower
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
lemma jammerPerceivedPower_of_ne {F : Type*} [DecidableEq F]
    (p g : ℝ) {f₁ f₂ : F} (h : f₁ ≠ f₂) : jammerPerceivedPower p g f₁ f₂ = 0 := by
  unfold jammerPerceivedPower
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- True jamming power $p_{j,i} = \hat{p}_{j,i} + \Delta p_{j,i}$ of the $i$-th jammer under
sensing error $\Delta p_{j,i}$ (Eq. (2)). -/
def jammerTruePower {I : ℕ} (pHat deltaP : Fin I → ℝ) (i : Fin I) : ℝ :=
  pHat i + deltaP i

@[simp]
lemma jammerTruePower_apply {I : ℕ} (pHat deltaP : Fin I → ℝ) (i : Fin I) :
    jammerTruePower pHat deltaP i = pHat i + deltaP i := by
  unfold jammerTruePower; rfl

/-- Bounded jammer power detection error $\|\Delta p_{j,i}\|_2 \le \varepsilon$ for every jammer
$i \in \{1, \dots, I\}$ (Eq. (3)). -/
def IsBoundedJammerError {I : ℕ} (ε : ℝ) (deltaP : Fin I → ℝ) : Prop :=
  ∀ i : Fin I, ‖deltaP i‖ ≤ ε

lemma isBoundedJammerError_iff {I : ℕ} (ε : ℝ) (deltaP : Fin I → ℝ) :
    IsBoundedJammerError ε deltaP ↔ ∀ i : Fin I, ‖deltaP i‖ ≤ ε := Iff.rfl

/-- Total jammer power perturbation across $I$ jammers is bounded in magnitude by
$\varepsilon' = I \cdot \varepsilon$ (Eq. (3) and Eq. (13)). -/
theorem abs_sum_deltaP_le {I : ℕ} {ε : ℝ} {deltaP : Fin I → ℝ}
    (herr : IsBoundedJammerError ε deltaP) :
    |∑ i : Fin I, deltaP i| ≤ (I : ℝ) * ε := by
  calc
    |∑ i : Fin I, deltaP i| ≤ ∑ i : Fin I, |deltaP i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin I, ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [Real.norm_eq_abs] using herr i
    _ = (I : ℝ) * ε := by simp

/-- Signal-to-jamming-plus-noise ratio (SJNR) $\beta_t = p_r / (\sum_{i=1}^I p_{j,i} + \sigma^2)$
in short slot $t$ (Eq. (4)). -/
def sjnr {I : ℕ} (pR : ℝ) (pJ : Fin I → ℝ) (sigmaSq : ℝ) : ℝ :=
  pR / (∑ i : Fin I, pJ i + sigmaSq)

lemma sjnr_def {I : ℕ} (pR : ℝ) (pJ : Fin I → ℝ) (sigmaSq : ℝ) :
    sjnr pR pJ sigmaSq = pR / (∑ i : Fin I, pJ i + sigmaSq) := by
  unfold sjnr; rfl

/-- SJNR is strictly positive when received power $p_r > 0$, each jammer power $p_{j,i} \ge 0$,
and receiver noise power $\sigma^2 > 0$. -/
theorem sjnr_pos {I : ℕ} {pR sigmaSq : ℝ} {pJ : Fin I → ℝ}
    (hpR : 0 < pR) (hpJ : ∀ i, 0 ≤ pJ i) (hσ : 0 < sigmaSq) :
    0 < sjnr pR pJ sigmaSq := by
  rw [sjnr_def]
  have hden : 0 < ∑ i : Fin I, pJ i + sigmaSq :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hpJ i) hσ
  exact div_pos hpR hden

/-- Under bounded jammer power errors $\|\Delta p_{j,i}\|_2 \le \varepsilon$, the true SJNR is
bounded below by the worst-case perturbed SJNR with $\hat{p}_{j,i} + \varepsilon$. -/
theorem sjnr_worstCase_lower_bound {I : ℕ} {pR ε sigmaSq : ℝ} {pHat deltaP : Fin I → ℝ}
    (hpR : 0 ≤ pR) (herr : IsBoundedJammerError ε deltaP)
    (htrue : ∀ i, 0 ≤ jammerTruePower pHat deltaP i) (hσ : 0 < sigmaSq) :
    sjnr pR (fun i ↦ pHat i + ε) sigmaSq ≤ sjnr pR (jammerTruePower pHat deltaP) sigmaSq := by
  rw [sjnr_def, sjnr_def]
  have hden₁ : 0 < ∑ i : Fin I, jammerTruePower pHat deltaP i + sigmaSq :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ htrue i) hσ
  have hsum_le : ∑ i : Fin I, jammerTruePower pHat deltaP i ≤ ∑ i : Fin I, (pHat i + ε) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : deltaP i ≤ ε := (le_abs_self (deltaP i)).trans (herr i)
    simp only [jammerTruePower_apply]
    linarith
  exact div_le_div_of_nonneg_left hpR hden₁ (by linarith)

/-- Successful reception indicator $\mu \in \{0, 1\}$, equal to $1$ iff raw link rate
$B \log_2(1 + \beta_t)$ exceeds threshold $\mu_{\mathrm{th}}$ (Eq. (5c)). -/
def receptionIndicator (B β μTh : ℝ) : ℝ :=
  if μTh < B * Real.logb 2 (1 + β) then 1 else 0

lemma receptionIndicator_mem_zero_one (B β μTh : ℝ) :
    receptionIndicator B β μTh = 0 ∨ receptionIndicator B β μTh = 1 := by
  unfold receptionIndicator
  split_ifs <;> simp

lemma receptionIndicator_nonneg (B β μTh : ℝ) : 0 ≤ receptionIndicator B β μTh := by
  rcases receptionIndicator_mem_zero_one B β μTh with h0 | h1 <;> linarith

lemma receptionIndicator_le_one (B β μTh : ℝ) : receptionIndicator B β μTh ≤ 1 := by
  rcases receptionIndicator_mem_zero_one B β μTh with h0 | h1 <;> linarith

/-- Instantaneous achievable throughput $\mu \cdot \psi(v_z, \beta_t) \cdot B \log_2(1 + \beta_t)$
in short slot $t$ (Eq. (5a)). -/
def slotThroughput (μ ψ B β : ℝ) : ℝ :=
  μ * ψ * B * Real.logb 2 (1 + β)

lemma slotThroughput_nonneg {μ ψ B β : ℝ}
    (hμ : 0 ≤ μ) (hψ : 0 ≤ ψ) (hB : 0 ≤ B) (hβ : 0 ≤ β) :
    0 ≤ slotThroughput μ ψ B β := by
  unfold slotThroughput
  have hlog : 0 ≤ Real.logb 2 (1 + β) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  positivity

/-- Total multi-timescale throughput objective over $k$ long slots and $l$ short slots per long
slot (Eq. (5a)). -/
def totalMultiTimescaleThroughput {k l : ℕ}
    (μ ψ : Fin k → Fin l → ℝ) (B : ℝ) (β : Fin k → Fin l → ℝ) : ℝ :=
  ∑ T : Fin k, ∑ t : Fin l, slotThroughput (μ T t) (ψ T t) B (β T t)

/-- Reception indicator $\mu \in \{0, 1\}$ evaluated on a `MultiTimescaleHorizon` `H` at SJNR
$\beta_t$ (Eq. (5c)). -/
def MultiTimescaleHorizon.receptionIndicator (H : MultiTimescaleHorizon) (β : ℝ) : ℝ :=
  Papers.arxiv_2511_03305.receptionIndicator H.bandwidth β H.throughputThreshold

/-- Total multi-timescale throughput objective (Eq. (5a)) evaluated across the $k$ long slots and
$l$ short slots of a `MultiTimescaleHorizon` `H`. -/
def MultiTimescaleHorizon.totalThroughput (H : MultiTimescaleHorizon)
    (ψ β : Fin H.numLongSlots → Fin H.shortSlotsPerLong → ℝ) : ℝ :=
  totalMultiTimescaleThroughput (fun T t ↦ H.receptionIndicator (β T t)) ψ H.bandwidth β

/-- Total multi-timescale throughput on `H` is non-negative when modulation efficiencies and
SJNRs are non-negative. -/
theorem MultiTimescaleHorizon.totalThroughput_nonneg (H : MultiTimescaleHorizon)
    {ψ β : Fin H.numLongSlots → Fin H.shortSlotsPerLong → ℝ}
    (hψ : ∀ T t, 0 ≤ ψ T t) (hβ : ∀ T t, 0 ≤ β T t) :
    0 ≤ H.totalThroughput ψ β := by
  unfold MultiTimescaleHorizon.totalThroughput totalMultiTimescaleThroughput
  refine Finset.sum_nonneg fun T _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  exact slotThroughput_nonneg (receptionIndicator_nonneg _ _ _) (hψ T t)
    (le_of_lt H.bandwidth_pos) (hβ T t)

/-- Total multi-timescale throughput over the $M = k \cdot l$ short slots of `H` is bounded above
by $M \cdot B \log_2(1 + \beta_{\max})$ when $\psi(v_z, \beta_t) \in [0, 1]$ and
$0 \le \beta_t \le \beta_{\max}$ (Eq. (5a)–(5d)). -/
theorem MultiTimescaleHorizon.totalThroughput_le (H : MultiTimescaleHorizon)
    {ψ β : Fin H.numLongSlots → Fin H.shortSlotsPerLong → ℝ} {βMax : ℝ}
    (hβMax0 : 0 ≤ βMax) (hψ₁ : ∀ T t, ψ T t ≤ 1)
    (hβ₀ : ∀ T t, 0 ≤ β T t) (hβMax : ∀ T t, β T t ≤ βMax) :
    H.totalThroughput ψ β ≤
      (H.totalShortSlots : ℝ) * H.bandwidth * Real.logb 2 (1 + βMax) := by
  unfold MultiTimescaleHorizon.totalThroughput totalMultiTimescaleThroughput
  have hB : 0 ≤ H.bandwidth := le_of_lt H.bandwidth_pos
  have hlogMax : 0 ≤ Real.logb 2 (1 + βMax) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  calc
    ∑ T : Fin H.numLongSlots, ∑ t : Fin H.shortSlotsPerLong,
        slotThroughput (H.receptionIndicator (β T t)) (ψ T t) H.bandwidth (β T t)
      ≤ ∑ _T : Fin H.numLongSlots, ∑ _t : Fin H.shortSlotsPerLong,
          H.bandwidth * Real.logb 2 (1 + βMax) := by
        refine Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        unfold slotThroughput
        have hμ0 : 0 ≤ H.receptionIndicator (β T t) := receptionIndicator_nonneg _ _ _
        have hμ1 : H.receptionIndicator (β T t) ≤ 1 := receptionIndicator_le_one _ _ _
        have hlog0 : 0 ≤ Real.logb 2 (1 + β T t) :=
          Real.logb_nonneg (by norm_num) (by linarith [hβ₀ T t])
        have hlogLe : Real.logb 2 (1 + β T t) ≤ Real.logb 2 (1 + βMax) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith [hβ₀ T t]) (by linarith [hβMax T t])
        have h1 : H.receptionIndicator (β T t) * ψ T t ≤ 1 := by
          nlinarith [hψ₁ T t]
        have h2 : H.receptionIndicator (β T t) * ψ T t * H.bandwidth ≤ H.bandwidth := by
          nlinarith
        exact mul_le_mul h2 hlogLe hlog0 hB
    _ = (H.totalShortSlots : ℝ) * H.bandwidth * Real.logb 2 (1 + βMax) := by
        simp [MultiTimescaleHorizon.totalShortSlots_eq, Nat.cast_mul]
        ring

end ProblemFormulation

/-! ### Section II-C: Uncertain-State Multi-Timescale MDP (UM-MDP) -/

section UMMDP

/-- Frequency network observed state component $\tilde{s}_n = \frac{1}{l} \sum_{t=1}^l
(\sum_{i=1}^I p_{j,i}(f_n) + \sigma^2)$ for subchannel $f_n$ (Section II-C, Eq. (6)). -/
def freqObservedState {l I : ℕ} (pJChan : Fin l → Fin I → ℝ) (sigmaSq : ℝ) : ℝ :=
  (1 / (l : ℝ)) * ∑ t : Fin l, (∑ i : Fin I, pJChan t i + sigmaSq)

/-- Frequency network long-timescale reward $r_T^f(\tilde{s}_T^f, a_T^f)$ summing short-slot
throughputs across $t = 1, \dots, l$ (Eq. (6)). -/
def freqReward {l : ℕ}
    (μ ψ : Fin l → ℝ) (B : ℝ) (β : Fin l → ℝ) : ℝ :=
  ∑ t : Fin l, slotThroughput (μ t) (ψ t) B (β t)

/-- Power network observed state $\tilde{s}_t^p = (t_{\mathrm{index}}, \sum_{i=1}^I
p_{j,i}(a_T^f) + \sigma^2)$ (Section II-C). -/
def powerObservedState {I : ℕ} (tIndex : ℕ) (pJ : Fin I → ℝ) (sigmaSq : ℝ) : ℕ × ℝ :=
  (tIndex, ∑ i : Fin I, pJ i + sigmaSq)

/-- Power network short-timescale immediate reward $r_t^p(\tilde{s}_t^p, a_t^p)$ (Eq. (7)). -/
def powerReward (μ ψ B β : ℝ) : ℝ :=
  slotThroughput μ ψ B β

/-- Modulation network observed state $\tilde{s}_t^v = (t_{\mathrm{index}}, \sum_{i=1}^I
p_{j,i}(a_T^f) + \sigma^2, a_t^p)$ (Section II-C). -/
def modObservedState {I : ℕ} (tIndex : ℕ) (pJ : Fin I → ℝ) (sigmaSq txPower : ℝ) :
    ℕ × ℝ × ℝ :=
  (tIndex, ∑ i : Fin I, pJ i + sigmaSq, txPower)

/-- Logarithmic SJNR in decibels $\beta_t' = 10 \cdot \log_{10}(\beta_t)$ (Section II-C). -/
def sjnrDb (β : ℝ) : ℝ := 10 * Real.logb 10 β

/-- Modulation reward factor $\Omega(a_t^v) = \log_2(\mathrm{Or}(a_t^v)) /
\log_2(\mathrm{Or}(v_{\max}^{\mathrm{valid}}))$ (Section II-C). -/
def modulationRewardFactor (orderAction orderMaxValid : ℝ) : ℝ :=
  Real.logb 2 orderAction / Real.logb 2 orderMaxValid

/-- Shaped reward function $r_t^v(\tilde{s}_t^v, a_t^v)$ for the four-level modulation action
space $\{v_1, v_2, v_3, v_4\}$ ordered from highest to lowest modulation order (`Fin 4`, with
`0 ↦ v₁`, `1 ↦ v₂`, `2 ↦ v₃`, `3 ↦ v₄`) under demodulation thresholds $\eta_1 > \eta_2 > \eta_3$
and suboptimal penalty factor $\lambda$ (Eq. (8)). -/
def modShapedReward (βDb η₁ η₂ η₃ lam : ℝ) (orders : Fin 4 → ℝ)
    (a : Fin 4) : ℝ :=
  if η₁ < βDb then
    2000 * lam * modulationRewardFactor (orders a) (orders 0)
  else if η₂ < βDb ∧ βDb < η₁ then
    if a = 1 ∨ a = 2 ∨ a = 3 then
      1000 * lam * modulationRewardFactor (orders a) (orders 1)
    else 0
  else if η₃ < βDb ∧ βDb < η₂ then
    if a = 2 ∨ a = 3 then
      500 * lam * modulationRewardFactor (orders a) (orders 2)
    else 0
  else if βDb < η₃ then
    if a = 3 then 200 else 0
  else 0

/-- Below the lowest demodulation threshold $\eta_3$, only the lowest-order scheme `v₄` (`3`)
receives positive reward $200$, and all higher-order schemes receive $0$ (Eq. (8)). -/
theorem modShapedReward_below_eta3 {βDb η₁ η₂ η₃ lam : ℝ}
    (h12 : η₂ < η₁) (h23 : η₃ < η₂) (hβ : βDb < η₃) (orders : Fin 4 → ℝ) (a : Fin 4) :
    modShapedReward βDb η₁ η₂ η₃ lam orders a = if a = 3 then 200 else 0 := by
  unfold modShapedReward
  have h1 : ¬ (η₁ < βDb) := by linarith
  have h2 : ¬ (η₂ < βDb ∧ βDb < η₁) := fun h ↦ by linarith [h.1]
  have h3 : ¬ (η₃ < βDb ∧ βDb < η₂) := fun h ↦ by linarith [h.1]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
    ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]

/-- Convert power in watts $P_W$ to decibel-milliwatts $P_{\mathrm{dBm}} = 10 \log_{10}(1000 P_W)$
(Section V). -/
def wattsToDbm (pW : ℝ) : ℝ := 10 * Real.logb 10 (1000 * pW)

/-- Convert power in decibel-milliwatts $P_{\mathrm{dBm}}$ back to watts
$P_W = 10^{P_{\mathrm{dBm}} / 10} / 1000$. -/
def dbmToWatts (pDbm : ℝ) : ℝ := ((10 : ℝ) ^ (pDbm / 10)) / 1000

/-- Round-trip identity `wattsToDbm (dbmToWatts pDbm) = pDbm`. -/
theorem wattsToDbm_dbmToWatts (pDbm : ℝ) : wattsToDbm (dbmToWatts pDbm) = pDbm := by
  unfold wattsToDbm dbmToWatts
  have h1000 : (1000 : ℝ) * ((10 : ℝ) ^ (pDbm / 10) / 1000) = (10 : ℝ) ^ (pDbm / 10) := by ring
  rw [h1000, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

end UMMDP

/-! ### Appendix A: Gaussian Q-Function, BER, and Modulation Scaling $\psi(v_z, \beta_t)$ -/

section AppendixA

/-- Appendix A Eq. (A.1) identity expressing `ProbabilityTheory.gaussianQ` via
`TauCeti.Real.erfc`: $Q(x) = \frac{1}{2} \mathrm{erfc}(x / \sqrt{2})$. -/
theorem appendixA_gaussianQ_eq (x : ℝ) :
    ProbabilityTheory.gaussianQ x = (1 / 2 : ℝ) * TauCeti.Real.erfc (x / Real.sqrt 2) := by
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two]
  ring

/-- Bit error rate (BER) formula for $M$-PSK at $E_b / N_0$ (Eq. (A.2)), using the canonical
Gaussian tail function `ProbabilityTheory.gaussianQ`. -/
def berMPSK (M ebN0 : ℝ) : ℝ :=
  (2 / Real.logb 2 M) *
    ProbabilityTheory.gaussianQ
      (Real.sqrt (2 * Real.logb 2 M * ebN0) * Real.sin (Real.pi / M))

/-- Bit error rate (BER) approximation for square $M$-QAM at $E_b / N_0$ (Eq. (A.3)), using the
canonical Gaussian tail function `ProbabilityTheory.gaussianQ`. -/
def berMQAM (M ebN0 : ℝ) : ℝ :=
  (4 / Real.logb 2 M) * (1 - 1 / Real.sqrt M) *
    ProbabilityTheory.gaussianQ (Real.sqrt (3 * Real.logb 2 M * ebN0 / (M - 1)))

/-- Signal-to-noise ratio in dB from $E_b / N_0$ (dB) and constellation size $M$ (Eq. (A.4)). -/
def snrDbOfEbN0 (ebN0Db M : ℝ) : ℝ :=
  ebN0Db + 10 * Real.logb 10 (Real.logb 2 M)

/-- Modulation scaling factor $\psi(v_z, \beta_t) \in [0, 1]$ (Eq. (5d) and Appendix A): returns
$0$ when $\beta_t < \mathrm{SNR}_{\mathrm{th}}(v_z)$, and otherwise the normalized goodput
$\log_2(M_z)(1 - \mathrm{BER}_z) / (\log_2(M_{\max})(1 - \mathrm{BER}_{\max}))$. -/
def modulationEfficiency (β snrTh orderZ berZ orderMax berMax : ℝ) : ℝ :=
  if β < snrTh then 0
  else (Real.logb 2 orderZ * (1 - berZ)) / (Real.logb 2 orderMax * (1 - berMax))

/-- When $\beta_t \ge \mathrm{SNR}_{\mathrm{th}}(v_{\max})$ and $v_z = v_{\max}$ with
$1 < M_{\max}$ and $\mathrm{BER}_{\max} < 1$, $\psi(v_{\max}, \beta_t) = 1$ (Appendix A). -/
theorem modulationEfficiency_self {β snrTh orderMax berMax : ℝ}
    (hβ : snrTh ≤ β) (hord : 1 < orderMax) (hber : berMax < 1) :
    modulationEfficiency β snrTh orderMax berMax orderMax berMax = 1 := by
  unfold modulationEfficiency
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hβ))]
  have hlog : Real.logb 2 orderMax ≠ 0 :=
    ne_of_gt (Real.logb_pos (by norm_num) hord)
  have h1b : 1 - berMax ≠ 0 := by linarith
  exact div_self (mul_ne_zero hlog h1b)

/-- Appendix A worked example: when $v_{\max}$ is 64-QAM ($M_{\max} = 64$) and $v_z$ is BPSK
($M_z = 2$) at target $\mathrm{BER} = 10^{-5}$ above threshold, $\psi = 1/6$. -/
theorem modulationEfficiency_bpsk_of_64qam {β snrTh : ℝ} (hβ : snrTh ≤ β) :
    modulationEfficiency β snrTh 2 ((10 : ℝ) ^ (-5 : ℤ)) 64 ((10 : ℝ) ^ (-5 : ℤ)) = 1 / 6 := by
  unfold modulationEfficiency
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hβ))]
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h64 : Real.logb 2 64 = 6 := by
    have hpow : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [hpow, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [h2, h64]
  norm_num

end AppendixA

end Papers.arxiv_2511_03305
