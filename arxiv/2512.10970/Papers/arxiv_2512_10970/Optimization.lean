module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulei Wang, Yalin Liu, Yaru Fu, Yuanwei
   Liu, "Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter
   Communication", arXiv:2512.10970 (v1), https://arxiv.org/abs/2512.10970v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10970.Defs

/-!
# Joint Power and Pinching-Antenna Position Optimization

This module formalizes Section IV and the indoor room benchmark
geometry of Section V of Yulei Wang, Yalin Liu, Yaru Fu, and Yuanwei Liu,
*"Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter Communication"*,
`arXiv:2512.10970v1`.

## Main declarations

- `Papers.arxiv_2512_10970.p1UplinkSNR`, `Papers.arxiv_2512_10970.IsFeasibleP1`: end-to-end
  uplink SNR and joint feasibility predicate for transmit power `P_0` and transmit pinching
  antenna (TPA) coordinate `x_t` under reliability, worst-case covertness, transmit power budget,
  and waveguide range constraints.
- `Papers.arxiv_2512_10970.uplinkRate_strictMonoOn_Ioi`,
  `Papers.arxiv_2512_10970.max_uplinkRate_iff_max_uplinkSNR`: strict monotonicity of Shannon
  uplink rate in uplink SNR and equivalence of rate and SNR maximization.
- `Papers.arxiv_2512_10970.covertSlack`, `Papers.arxiv_2512_10970.minPowerSNR`,
  `Papers.arxiv_2512_10970.maxPowerCovert`, `Papers.arxiv_2512_10970.sourceMinPowerSNR`,
  `Papers.arxiv_2512_10970.sourceMaxPowerCovert`: covertness noise-uncertainty slack `ξ` and
  closed-form power bounds for general backscattering efficiency `ζ` and unit `ζ = 1`.
- `Papers.arxiv_2512_10970.isFeasibleP1_iff_power_mem_Icc`,
  `Papers.arxiv_2512_10970.optimalTransmitPower_isGreatest`: constraint equivalence for fixed
  TPA position and optimality of `P_0* = min(P̂, P̂_Covert)` (Theorem 1).
- `Papers.arxiv_2512_10970.transverseOffsetSq`, `Papers.arxiv_2512_10970.sourceDelta3`,
  `Papers.arxiv_2512_10970.snrRadiusSq`, `Papers.arxiv_2512_10970.covertRadiusSq`,
  `Papers.arxiv_2512_10970.rCheckSNR`, `Papers.arxiv_2512_10970.rHatSNR`,
  `Papers.arxiv_2512_10970.rCheckCovert`, `Papers.arxiv_2512_10970.rHatCovert`: corrected
  transverse-vertical squared offset and TPA feasibility/exclusion interval endpoints.
- `Papers.arxiv_2512_10970.isFeasibleP1_iff_position_constraints`,
  `Papers.arxiv_2512_10970.optimalPosition_exterior_left`,
  `Papers.arxiv_2512_10970.optimalPosition_exterior_right`,
  `Papers.arxiv_2512_10970.optimalPosition_interior`,
  `Papers.arxiv_2512_10970.optimalTPAPosition`: complete repaired position optimization
  characterization covering both exterior exclusion-zone boundaries and the interior regime
  `covertRadiusSq ≤ 0` (Theorem 2).
- `Papers.arxiv_2512_10970.ao_step_monotone`: monotonicity and feasibility preservation of one
  alternating optimization iteration over `(P_0, x_t)`.
- `Papers.arxiv_2512_10970.theo_power_zeta_omission_counterexample`,
  `Papers.arxiv_2512_10970.sourceDelta3_counterexample`,
  `Papers.arxiv_2512_10970.theo_position_interior_counterexample`,
  `Papers.arxiv_2512_10970.theo_position_overlap_and_boundary_counterexample`: genuine-carrier
  counterexamples documenting source statement discrepancies in Section IV.
- `Papers.arxiv_2512_10970.joint_nonvacuity_room_benchmark`: joint satisfiability witness on a
  non-degenerate 3D indoor room satisfying all hypotheses of the optimization theorems.

## Source correspondence

- Section IV-A (`\label{Sec-Problem}`, lines 298–319): joint problem
  formulation `P1` and monotonicity reduction from `R_b` to `γ_a`.
- Section IV-B (`\label{Eq-Goal-2}`, lines 321–359): transmit power
  subproblem `P2`, covertness slack `ξ`, power interval `[max(0, P̌_SNR), min(P̂, P̂_Covert)]`,
  and optimal power `P_0* = min(P̂, P̂_Covert)`.
- Section IV-C (`\label{Eq-Goal-3}`, lines 361–401): TPA position
  subproblem `P3`, interval endpoints `ř_SNR, r̂_SNR, ř_Covert, r̂_Covert`, and optimal TPA
  placement `x_p^{t*}`.
- Section V (`\label{Sec-Ana}`, lines 427–448): default square room `L = D = 20 m`, `H = 3 m`,
  `y_w^t = -1 m`, `y_w^r = 1 m`, central backscatter device `(L/2, 0, 0)`, and central RPA
  `x_p^r = L/2`.

## Formalization Notes

See `README.md#formalization-notes` for detailed analysis of the three Section IV discrepancies
proven below: (i) omission of `ζ` in `P̌_SNR` when `ζ < 1`, (ii) the sign error
`Δ₃ = (y_w^t + y_b)² - H²` instead of `(y_w^t - y_b)² + H²`, and (iii) unguarded boundary
conditions, overlapping branches, and the unstated interior regime `covertRadiusSq ≤ 0` in the
optimal TPA position formula.
-/

public section

namespace Papers.arxiv_2512_10970

open Real Set

/-! ### Joint Optimization Problem Formulation (Section IV-A) -/

/-- End-to-end uplink signal-to-noise ratio `γ_a(P_0, x_t)` at the receive pinching antenna for
transmit power `P_0` and transmit pinching antenna x-coordinate `x_t`. -/
noncomputable def p1UplinkSNR (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq P_0 x_t : ℝ) : ℝ :=
  uplinkSNR
    (receivedSignalPower zeta kappa
      (harvestedPower P_0
        (downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
          (floorPoint x_b y_b)))
      (uplinkChannel lam n_eff (floorPoint x_b y_b) (rpaPoint room x_r)
        (rpaFeedPoint room)))
    sigma_p_sq

@[simp]
lemma p1UplinkSNR_apply (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq P_0 x_t : ℝ) :
    p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t =
      uplinkSNR
        (receivedSignalPower zeta kappa
          (harvestedPower P_0
            (downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
              (floorPoint x_b y_b)))
          (uplinkChannel lam n_eff (floorPoint x_b y_b) (rpaPoint room x_r)
            (rpaFeedPoint room)))
        sigma_p_sq := by rfl

/-- Joint feasibility of transmit power `P_0` and transmit pinching antenna coordinate `x_t`
under the uplink SNR reliability threshold, worst-case covertness requirement, transmit power
budget, and waveguide length bounds. -/
noncomputable def IsFeasibleP1 (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t : ℝ) : Prop :=
  gamma_th ≤
      uplinkSNR
        (receivedSignalPower zeta kappa
          (harvestedPower P_0
            (downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
              (floorPoint x_b y_b)))
          (uplinkChannel lam n_eff (floorPoint x_b y_b) (rpaPoint room x_r)
            (rpaFeedPoint room)))
        sigma_p_sq ∧
    1 - eps ≤
      worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0
        (‖downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
            (floorPoint x_b y_b)‖ ^ 2)
        h_hat_be_sq ∧
    0 ≤ P_0 ∧ P_0 ≤ P_hat ∧
    0 ≤ x_t ∧ x_t ≤ room.length

lemma isFeasibleP1_iff (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t : ℝ) :
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t ↔
      gamma_th ≤ p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ∧
        1 - eps ≤
          worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0
            (‖downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
                (floorPoint x_b y_b)‖ ^ 2)
            h_hat_be_sq ∧
        0 ≤ P_0 ∧ P_0 ≤ P_hat ∧
        0 ≤ x_t ∧ x_t ≤ room.length := by rfl

/-- For positive bandwidth `B`, the Shannon uplink rate `B log₂(1 + γ_a)` is strictly
increasing for `γ_a > -1`. -/
theorem uplinkRate_strictMonoOn_Ioi {B : ℝ} (hB : 0 < B) :
    StrictMonoOn (uplinkRate B) (Ioi (-1)) := by
  intro x hx y hy hxy
  rw [uplinkRate_apply, uplinkRate_apply, Real.logb, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
  have hy1 : 0 < 1 + y := by linarith [mem_Ioi.mp hy]
  have hlog : Real.log (1 + x) < Real.log (1 + y) := Real.log_lt_log hx1 (by linarith)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog hlog2) hB

/-- Non-strict order equivalence between achievable uplink rate and uplink SNR for `B > 0` and
`γ₁, γ₂ > -1`. -/
theorem uplinkRate_le_iff_of_pos {B gamma₁ gamma₂ : ℝ} (hB : 0 < B)
    (hg₁ : -1 < gamma₁) (hg₂ : -1 < gamma₂) :
    uplinkRate B gamma₁ ≤ uplinkRate B gamma₂ ↔ gamma₁ ≤ gamma₂ :=
  (uplinkRate_strictMonoOn_Ioi hB).le_iff_le hg₁ hg₂

/-- For positive bandwidth `B`, comparing achievable uplink rates between two nonnegative SNR
values is equivalent to comparing their uplink SNRs. -/
theorem max_uplinkRate_iff_max_uplinkSNR {B snr₁ snr₂ : ℝ} (hB : 0 < B)
    (h₁ : 0 ≤ snr₁) (h₂ : 0 ≤ snr₂) :
    uplinkRate B snr₁ ≤ uplinkRate B snr₂ ↔ snr₁ ≤ snr₂ :=
  uplinkRate_le_iff_of_pos hB (by linarith) (by linarith)

/-! ### Transmit Power Optimization Subproblem (Section IV-B) -/

/-- Covertness noise-uncertainty slack `ξ = x̂ ϱ^{-2(1 - ε)} - x̌` governing the maximum
allowable eavesdropper signal power increment. -/
noncomputable def covertSlack (sigma_tilde_sq varrho eps : ℝ) : ℝ :=
  noiseUpper sigma_tilde_sq varrho * varrho ^ (-2 * (1 - eps)) -
    noiseLower sigma_tilde_sq varrho

@[simp]
lemma covertSlack_apply (sigma_tilde_sq varrho eps : ℝ) :
    covertSlack sigma_tilde_sq varrho eps =
      noiseUpper sigma_tilde_sq varrho * varrho ^ (-2 * (1 - eps)) -
        noiseLower sigma_tilde_sq varrho := by rfl

lemma covertSlack_eq_mul_sub {sigma_tilde_sq varrho eps : ℝ} (hv : 0 < varrho) :
    covertSlack sigma_tilde_sq varrho eps =
      sigma_tilde_sq * (varrho ^ (2 * eps - 1) - varrho ^ (-1 : ℝ)) := by
  rw [covertSlack_apply, noiseUpper_apply, noiseLower_apply, div_eq_mul_inv,
    ← Real.rpow_neg_one varrho]
  have h1 : varrho * sigma_tilde_sq * varrho ^ (-2 * (1 - eps)) =
      sigma_tilde_sq * (varrho ^ (1 : ℝ) * varrho ^ (-2 * (1 - eps))) := by
    rw [Real.rpow_one]
    ring
  rw [h1, ← Real.rpow_add hv]
  have hexp : (1 : ℝ) + -2 * (1 - eps) = 2 * eps - 1 := by ring
  rw [hexp]
  ring

/-- For `σ̃_e² > 0` and `ϱ > 1`, the covertness slack `ξ` is strictly positive if and only if
the covertness tolerance `ε` is strictly positive. -/
theorem covertSlack_pos_iff {sigma_tilde_sq varrho eps : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    0 < covertSlack sigma_tilde_sq varrho eps ↔ 0 < eps := by
  have hv0 : 0 < varrho := by linarith
  rw [covertSlack_eq_mul_sub hv0, mul_pos_iff_of_pos_left hs, sub_pos,
    Real.rpow_lt_rpow_left_iff hv]
  constructor <;> intro h <;> linarith

/-- For `σ̃_e² > 0` and `ϱ > 1`, the covertness slack `ξ` is nonnegative if and only if
the covertness tolerance `ε` is nonnegative. -/
theorem covertSlack_nonneg_iff {sigma_tilde_sq varrho eps : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    0 ≤ covertSlack sigma_tilde_sq varrho eps ↔ 0 ≤ eps := by
  have hv0 : 0 < varrho := by linarith
  rw [covertSlack_eq_mul_sub hv0, mul_nonneg_iff_of_pos_left hs, sub_nonneg,
    Real.rpow_le_rpow_left_iff hv]
  constructor <;> intro h <;> linarith

/-- Inversion of the minimum total detection error probability bound `1 - ε ≤ 𝒫_total^*`
into a linear upper bound `δΔ ≤ ξ` on the eavesdropper signal power increment. -/
lemma one_sub_eps_le_minTotalDEPFormula_iff {sigma_tilde_sq varrho deltaDelta eps : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hden : 0 < noiseLower sigma_tilde_sq varrho + deltaDelta) :
    1 - eps ≤ minTotalDEPFormula sigma_tilde_sq varrho deltaDelta ↔
      deltaDelta ≤ covertSlack sigma_tilde_sq varrho eps := by
  have hv0 : 0 < varrho := by linarith
  have hlog : 0 < Real.log varrho := Real.log_pos hv
  have h2log : 0 < 2 * Real.log varrho := by positivity
  have hxhat : 0 < noiseUpper sigma_tilde_sq varrho := by
    rw [noiseUpper_apply]
    positivity
  have hrpow_pos : 0 < varrho ^ (2 * (1 - eps)) := Real.rpow_pos_of_pos hv0 _
  rw [minTotalDEPFormula_apply, one_div, inv_mul_eq_div, le_div_iff₀ h2log,
    ← Real.exp_le_exp, Real.exp_log (div_pos hxhat hden)]
  have hexp : Real.exp ((1 - eps) * (2 * Real.log varrho)) = varrho ^ (2 * (1 - eps)) := by
    rw [Real.rpow_def_of_pos hv0]
    ring_nf
  rw [hexp, le_div_iff₀ hden, ← le_div_iff₀' hrpow_pos, div_eq_mul_inv, ← Real.rpow_neg hv0.le,
    ← neg_mul, covertSlack_apply]
  constructor <;> intro h <;> linarith

/-- Minimum transmit power `P̌_SNR` required to meet the uplink SNR threshold `γ_th` for
general backscattering efficiency `ζ`. -/
noncomputable def minPowerSNR (zeta kappa gamma_th sigma_p_sq d_pTb d_bpR eta : ℝ) : ℝ :=
  gamma_th / (zeta * kappa) * (sigma_p_sq * d_pTb ^ 2 * d_bpR ^ 2 / eta ^ 2)

@[simp]
lemma minPowerSNR_apply (zeta kappa gamma_th sigma_p_sq d_pTb d_bpR eta : ℝ) :
    minPowerSNR zeta kappa gamma_th sigma_p_sq d_pTb d_bpR eta =
      gamma_th / (zeta * kappa) * (sigma_p_sq * d_pTb ^ 2 * d_bpR ^ 2 / eta ^ 2) := by rfl

/-- Maximum transmit power `P̂_Covert` permitted by the worst-case covertness constraint for
general backscattering efficiency `ζ`. -/
noncomputable def maxPowerCovert (zeta kappa xi d_pTb eta h_hat_be_sq : ℝ) : ℝ :=
  xi * d_pTb ^ 2 / (zeta * kappa * eta * h_hat_be_sq)

@[simp]
lemma maxPowerCovert_apply (zeta kappa xi d_pTb eta h_hat_be_sq : ℝ) :
    maxPowerCovert zeta kappa xi d_pTb eta h_hat_be_sq =
      xi * d_pTb ^ 2 / (zeta * kappa * eta * h_hat_be_sq) := by rfl

/-- Literal minimum transmit power formula written in the source under unit backscattering
efficiency (`ζ = 1`). -/
noncomputable def sourceMinPowerSNR (kappa gamma_th sigma_p d_pTb d_bpR eta : ℝ) : ℝ :=
  gamma_th * kappa⁻¹ * (sigma_p * d_pTb * d_bpR * eta⁻¹) ^ 2

@[simp]
lemma sourceMinPowerSNR_apply (kappa gamma_th sigma_p d_pTb d_bpR eta : ℝ) :
    sourceMinPowerSNR kappa gamma_th sigma_p d_pTb d_bpR eta =
      gamma_th * kappa⁻¹ * (sigma_p * d_pTb * d_bpR * eta⁻¹) ^ 2 := by rfl

/-- Literal maximum covert transmit power formula written in the source under unit
backscattering efficiency (`ζ = 1`). -/
noncomputable def sourceMaxPowerCovert (kappa xi d_pTb eta h_hat_be_sq : ℝ) : ℝ :=
  xi * d_pTb ^ 2 * (kappa * eta * h_hat_be_sq)⁻¹

@[simp]
lemma sourceMaxPowerCovert_apply (kappa xi d_pTb eta h_hat_be_sq : ℝ) :
    sourceMaxPowerCovert kappa xi d_pTb eta h_hat_be_sq =
      xi * d_pTb ^ 2 * (kappa * eta * h_hat_be_sq)⁻¹ := by rfl

/-- Setting `ζ = 1` and `σ_p² = σ_p^2` in `minPowerSNR` recovers the source's literal
`P̌_SNR` expression. -/
lemma minPowerSNR_one_eq_source (kappa gamma_th sigma_p d_pTb d_bpR eta : ℝ) :
    minPowerSNR 1 kappa gamma_th (sigma_p ^ 2) d_pTb d_bpR eta =
      sourceMinPowerSNR kappa gamma_th sigma_p d_pTb d_bpR eta := by
  simp only [minPowerSNR_apply, sourceMinPowerSNR_apply]
  ring

/-- Setting `ζ = 1` in `maxPowerCovert` recovers the source's literal `P̂_Covert` expression. -/
lemma maxPowerCovert_one_eq_source (kappa xi d_pTb eta h_hat_be_sq : ℝ) :
    maxPowerCovert 1 kappa xi d_pTb eta h_hat_be_sq =
      sourceMaxPowerCovert kappa xi d_pTb eta h_hat_be_sq := by
  simp only [maxPowerCovert_apply, sourceMaxPowerCovert_apply]
  ring

private lemma p1UplinkSNR_eq_closed (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq P_0 x_t : ℝ) (hlam : 0 ≤ refPathLoss lam) :
    p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t =
      zeta * kappa * P_0 * refPathLoss lam ^ 2 /
        ((dist (tpaPoint room x_t) (floorPoint x_b y_b) *
          dist (floorPoint x_b y_b) (rpaPoint room x_r)) ^ 2 * sigma_p_sq) := by
  rw [p1UplinkSNR_apply, uplinkSNR_apply, receivedSignalPower_eq _ _ _ _ _ hlam, div_div]

private lemma p1UplinkSNR_nonneg (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq P_0 x_t : ℝ) (hlam : 0 ≤ refPathLoss lam) (hzeta : 0 ≤ zeta)
    (hkappa : 0 ≤ kappa) (hsp : 0 < sigma_p_sq) (hP0 : 0 ≤ P_0) :
    0 ≤ p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t := by
  rw [p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ hlam]
  positivity

private lemma worstCaseMinDEP_eq_closed (room : RoomGeometry) (x_b y_b lam n_eff zeta kappa
    sigma_tilde_sq varrho h_hat_be_sq P_0 x_t : ℝ) (hlam : 0 ≤ refPathLoss lam) :
    worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0
        (‖downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
            (floorPoint x_b y_b)‖ ^ 2)
        h_hat_be_sq =
      minTotalDEPFormula sigma_tilde_sq varrho
        (zeta * kappa * P_0 *
          (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
          h_hat_be_sq) := by
  rw [worstCaseMinDEP_apply, norm_sq_downlinkChannel hlam, zpow_neg, zpow_two, sq, div_eq_mul_inv]

/-- Equivalence between joint problem feasibility for fixed TPA coordinate `x_t` and membership
of `P_0` in `[max(0, P̌_SNR), min(P̂, P̂_Covert)]`. -/
theorem isFeasibleP1_iff_power_mem_Icc (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq) :
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t ↔
      x_t ∈ Icc 0 room.length ∧
        P_0 ∈ Icc
          (max 0 (minPowerSNR zeta kappa gamma_th sigma_p_sq
            (dist (tpaPoint room x_t) (floorPoint x_b y_b))
            (dist (floorPoint x_b y_b) (rpaPoint room x_r))
            (refPathLoss lam)))
          (min P_hat (maxPowerCovert zeta kappa (covertSlack sigma_tilde_sq varrho eps)
            (dist (tpaPoint room x_t) (floorPoint x_b y_b))
            (refPathLoss lam) h_hat_be_sq)) := by
  have heta : 0 < refPathLoss lam := refPathLoss_pos hlam
  have hd1 : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) :=
    dist_tpa_floor_pos room x_t x_b y_b
  have hd2 : 0 < dist (floorPoint x_b y_b) (rpaPoint room x_r) :=
    dist_floor_rpa_pos room x_b y_b x_r
  rw [isFeasibleP1_iff, p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ heta.le,
    worstCaseMinDEP_eq_closed _ _ _ _ _ _ _ _ _ _ _ _ heta.le]
  have hsnr_iff :
      gamma_th ≤ zeta * kappa * P_0 * refPathLoss lam ^ 2 /
          ((dist (tpaPoint room x_t) (floorPoint x_b y_b) *
            dist (floorPoint x_b y_b) (rpaPoint room x_r)) ^ 2 * sigma_p_sq) ↔
        minPowerSNR zeta kappa gamma_th sigma_p_sq
          (dist (tpaPoint room x_t) (floorPoint x_b y_b))
          (dist (floorPoint x_b y_b) (rpaPoint room x_r))
          (refPathLoss lam) ≤ P_0 := by
    have hd_pos : 0 < (dist (tpaPoint room x_t) (floorPoint x_b y_b) *
        dist (floorPoint x_b y_b) (rpaPoint room x_r)) ^ 2 * sigma_p_sq := by positivity
    have hzk_pos : 0 < zeta * kappa := by positivity
    have heta2_pos : 0 < refPathLoss lam ^ 2 := sq_pos_of_pos heta
    rw [minPowerSNR_apply, le_div_iff₀ hd_pos, div_mul_eq_mul_div,
      div_le_iff₀ hzk_pos, mul_div_assoc', div_le_iff₀ heta2_pos]
    constructor <;> intro h <;> nlinarith
  have hcov_iff (hP0 : 0 ≤ P_0) :
      1 - eps ≤ minTotalDEPFormula sigma_tilde_sq varrho
          (zeta * kappa * P_0 *
            (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
            h_hat_be_sq) ↔
        P_0 ≤ maxPowerCovert zeta kappa (covertSlack sigma_tilde_sq varrho eps)
          (dist (tpaPoint room x_t) (floorPoint x_b y_b))
          (refPathLoss lam) h_hat_be_sq := by
    have hden : 0 < noiseLower sigma_tilde_sq varrho +
        zeta * kappa * P_0 *
          (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
          h_hat_be_sq := by
      have hnl : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hst hv
      have hinc : 0 ≤ zeta * kappa * P_0 *
          (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
          h_hat_be_sq := by positivity
      linarith
    rw [one_sub_eps_le_minTotalDEPFormula_iff hst hv hden, maxPowerCovert_apply,
      le_div_iff₀ (by positivity)]
    have hd1sq : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 := sq_pos_of_pos hd1
    have hmul_eq : zeta * kappa * P_0 *
        (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
        h_hat_be_sq * dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 =
        zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq := by
      field_simp [hd1sq.ne']
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_right h hd1sq.le
      linarith
    · intro h
      have hdiv : zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq /
          dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 ≤
          covertSlack sigma_tilde_sq varrho eps :=
        (div_le_iff₀ hd1sq).mpr (by linarith)
      have hrew : zeta * kappa * P_0 *
          (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
          h_hat_be_sq =
          zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq /
            dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 := by ring
      linarith
  constructor
  · rintro ⟨hsnr, hcov, hP0, hPhat, hxt0, hxtL⟩
    refine ⟨⟨hxt0, hxtL⟩, ⟨max_le hP0 (hsnr_iff.mp hsnr), le_min hPhat ((hcov_iff hP0).mp hcov)⟩⟩
  · rintro ⟨⟨hxt0, hxtL⟩, ⟨hlow, hhigh⟩⟩
    have hP0 : 0 ≤ P_0 := (le_max_left _ _).trans hlow
    exact ⟨hsnr_iff.mpr ((le_max_right _ _).trans hlow),
      (hcov_iff hP0).mpr (hhigh.trans (min_le_right _ _)),
      hP0, hhigh.trans (min_le_left _ _), hxt0, hxtL⟩

/-- Optimality of `P_0* = min(P̂, P̂_Covert)` for fixed TPA position `x_t ∈ [0, L]`: whenever
`P̌_SNR ≤ min(P̂, P̂_Covert)` and `0 ≤ γ_th`, `P_0*` is feasible and maximizes both the uplink SNR
and the achievable uplink rate (for `B > 0`) over all feasible transmit powers. -/
theorem optimalTransmitPower_isGreatest (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat x_t : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (hgth : 0 ≤ gamma_th) (hxt : x_t ∈ Icc 0 room.length)
    (hfeas_int :
      minPowerSNR zeta kappa gamma_th sigma_p_sq
        (dist (tpaPoint room x_t) (floorPoint x_b y_b))
        (dist (floorPoint x_b y_b) (rpaPoint room x_r))
        (refPathLoss lam) ≤
      min P_hat (maxPowerCovert zeta kappa (covertSlack sigma_tilde_sq varrho eps)
        (dist (tpaPoint room x_t) (floorPoint x_b y_b))
        (refPathLoss lam) h_hat_be_sq)) :
    let P_star := min P_hat (maxPowerCovert zeta kappa (covertSlack sigma_tilde_sq varrho eps)
      (dist (tpaPoint room x_t) (floorPoint x_b y_b))
      (refPathLoss lam) h_hat_be_sq)
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_star x_t ∧
      ∀ P_0 : ℝ,
        IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
          sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t →
        P_0 ≤ P_star ∧
          p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ≤
            p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_star x_t ∧
          ∀ {B : ℝ}, 0 < B →
            uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) ≤
              uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_star x_t) := by
  intro P_star
  have heta : 0 < refPathLoss lam := refPathLoss_pos hlam
  have hmin_nonneg : 0 ≤ minPowerSNR zeta kappa gamma_th sigma_p_sq
      (dist (tpaPoint room x_t) (floorPoint x_b y_b))
      (dist (floorPoint x_b y_b) (rpaPoint room x_r))
      (refPathLoss lam) := by
    rw [minPowerSNR_apply]
    positivity
  have hstar_feas : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_star x_t := by
    rw [isFeasibleP1_iff_power_mem_Icc room hzeta hkappa hlam hsp hst hv hhbe]
    exact ⟨hxt, ⟨max_le (hmin_nonneg.trans hfeas_int) hfeas_int, le_rfl⟩⟩
  refine ⟨hstar_feas, fun P_0 hP0 ↦ ?_⟩
  have hmem := (isFeasibleP1_iff_power_mem_Icc room hzeta hkappa hlam hsp hst hv hhbe).mp hP0
  have hle : P_0 ≤ P_star := hmem.2.2
  have hP0_nonneg : 0 ≤ P_0 := (le_max_left _ _).trans hmem.2.1
  have hsnr_le :
      p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ≤
        p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_star x_t := by
    rw [p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ heta.le,
      p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ heta.le]
    gcongr
  have hsnr0_nonneg := p1UplinkSNR_nonneg room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t
    heta.le hzeta.le hkappa.le hsp hP0_nonneg
  refine ⟨hle, hsnr_le, fun {B} hB ↦ ?_⟩
  exact (max_uplinkRate_iff_max_uplinkSNR hB hsnr0_nonneg (hsnr0_nonneg.trans hsnr_le)).mpr hsnr_le

/-! ### TPA Position Optimization Subproblem (Section IV-C) -/

/-- Transverse-vertical squared distance `(y_w^t - y_b)^2 + H^2` between the transmit waveguide
and the floor backscatter device. -/
def transverseOffsetSq (room : RoomGeometry) (y_b : ℝ) : ℝ :=
  (room.yTransmit - y_b) ^ 2 + room.height ^ 2

@[simp]
lemma transverseOffsetSq_apply (room : RoomGeometry) (y_b : ℝ) :
    transverseOffsetSq room y_b = (room.yTransmit - y_b) ^ 2 + room.height ^ 2 := by rfl

lemma transverseOffsetSq_pos (room : RoomGeometry) (y_b : ℝ) :
    0 < transverseOffsetSq room y_b := by
  rw [transverseOffsetSq_apply]
  have hH : 0 < room.height ^ 2 := sq_pos_of_pos room.height_pos
  nlinarith [sq_nonneg (room.yTransmit - y_b)]

lemma dist_sq_tpa_floor_eq_add_transverseOffsetSq (room : RoomGeometry) (x_t x_b y_b : ℝ) :
    dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 =
      (x_t - x_b) ^ 2 + transverseOffsetSq room y_b := by
  rw [dist_sq_tpa_floor, transverseOffsetSq_apply, add_assoc]

/-- Literal transverse-vertical offset expression `Δ₃ = (y_w^t + y_b)^2 - H^2` written in the
source's position optimization subproblem. -/
def sourceDelta3 (y_wt y_b H : ℝ) : ℝ :=
  (y_wt + y_b) ^ 2 - H ^ 2

@[simp]
lemma sourceDelta3_apply (y_wt y_b H : ℝ) :
    sourceDelta3 y_wt y_b H = (y_wt + y_b) ^ 2 - H ^ 2 := by rfl

/-- Squared x-axis SNR feasibility radius
`ζ κ P_0 η² / (γ_th σ_p² (d_b^{p_R})²) - ((y_w^t - y_b)² + H²)`. -/
noncomputable def snrRadiusSq (room : RoomGeometry) (y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) : ℝ :=
  zeta * kappa * P_0 * refPathLoss lam ^ 2 / (gamma_th * sigma_p_sq * d_bpR ^ 2) -
    transverseOffsetSq room y_b

@[simp]
lemma snrRadiusSq_apply (room : RoomGeometry) (y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) :
    snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR =
      zeta * kappa * P_0 * refPathLoss lam ^ 2 / (gamma_th * sigma_p_sq * d_bpR ^ 2) -
        transverseOffsetSq room y_b := by rfl

/-- Squared x-axis covertness exclusion radius
`ζ κ η P_0 |ĥ_b^e|² / ξ - ((y_w^t - y_b)² + H²)`. -/
noncomputable def covertRadiusSq (room : RoomGeometry) (y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) : ℝ :=
  zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq / xi -
    transverseOffsetSq room y_b

@[simp]
lemma covertRadiusSq_apply (room : RoomGeometry) (y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) :
    covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi =
      zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq / xi -
        transverseOffsetSq room y_b := by rfl

/-- Left SNR feasibility endpoint `ř_SNR = x_b - √(snrRadiusSq)`. -/
noncomputable def rCheckSNR (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) : ℝ :=
  x_b - √(snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR)

@[simp]
lemma rCheckSNR_apply (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) :
    rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR =
      x_b - √(snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) := by rfl

/-- Right SNR feasibility endpoint `r̂_SNR = x_b + √(snrRadiusSq)`. -/
noncomputable def rHatSNR (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) : ℝ :=
  x_b + √(snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR)

@[simp]
lemma rHatSNR_apply (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam gamma_th
    sigma_p_sq d_bpR : ℝ) :
    rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR =
      x_b + √(snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) := by rfl

/-- Left covertness exclusion endpoint `ř_Covert = x_b - √(covertRadiusSq)`. -/
noncomputable def rCheckCovert (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) : ℝ :=
  x_b - √(covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi)

@[simp]
lemma rCheckCovert_apply (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) :
    rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi =
      x_b - √(covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi) := by rfl

/-- Right covertness exclusion endpoint `r̂_Covert = x_b + √(covertRadiusSq)`. -/
noncomputable def rHatCovert (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) : ℝ :=
  x_b + √(covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi)

@[simp]
lemma rHatCovert_apply (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    h_hat_be_sq xi : ℝ) :
    rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi =
      x_b + √(covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi) := by rfl

private lemma sub_sq_le_iff_mem_Icc {x x_b R : ℝ} (hR : 0 ≤ R) :
    (x - x_b) ^ 2 ≤ R ↔ x ∈ Icc (x_b - √R) (x_b + √R) := by
  have hsq : (x - x_b) ^ 2 ≤ (√R) ^ 2 ↔ |x - x_b| ≤ √R := by
    rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg R)]
  conv_lhs => rw [← Real.sq_sqrt hR]
  rw [hsq, abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma le_sub_sq_iff_le_or_ge {x x_b R : ℝ} (hR : 0 ≤ R) :
    R ≤ (x - x_b) ^ 2 ↔ x ≤ x_b - √R ∨ x_b + √R ≤ x := by
  have hsq : (√R) ^ 2 ≤ (x - x_b) ^ 2 ↔ √R ≤ |x - x_b| := by
    rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg R)]
  conv_lhs => rw [← Real.sq_sqrt hR]
  rw [hsq, le_abs]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

private lemma snr_ge_iff_sub_sq_le (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th P_0 x_t : ℝ}
    (hlam : 0 ≤ refPathLoss lam) (hsp : 0 < sigma_p_sq) (hgth : 0 < gamma_th) :
    gamma_th ≤ p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ↔
      (x_t - x_b) ^ 2 ≤
        snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
          (dist (floorPoint x_b y_b) (rpaPoint room x_r)) := by
  have hd1 : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) :=
    dist_tpa_floor_pos room x_t x_b y_b
  have hd2 : 0 < dist (floorPoint x_b y_b) (rpaPoint room x_r) :=
    dist_floor_rpa_pos room x_b y_b x_r
  have hd1sq : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 := sq_pos_of_pos hd1
  have hd2sq : 0 < dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 := sq_pos_of_pos hd2
  have hden1 : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 *
      dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq := by positivity
  have hden2 : 0 < gamma_th * sigma_p_sq *
      dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 := by positivity
  rw [p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ hlam, mul_pow,
    le_div_iff₀ hden1, snrRadiusSq_apply, le_sub_iff_add_le,
    ← dist_sq_tpa_floor_eq_add_transverseOffsetSq, le_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

private lemma covert_ge_iff_sub_sq_ge (room : RoomGeometry) (n_eff : ℝ) {x_b y_b lam zeta kappa
    sigma_tilde_sq varrho h_hat_be_sq eps P_0 x_t : ℝ}
    (hlam : 0 ≤ refPathLoss lam) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (heps : 0 < eps) (hP0 : 0 ≤ P_0) (hzeta : 0 ≤ zeta) (hkappa : 0 ≤ kappa)
    (hhbe : 0 ≤ h_hat_be_sq) :
    1 - eps ≤
        worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0
          (‖downlinkChannel lam n_eff (tpaFeedPoint room) (tpaPoint room x_t)
              (floorPoint x_b y_b)‖ ^ 2)
          h_hat_be_sq ↔
      covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ≤
        (x_t - x_b) ^ 2 := by
  have hd1 : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) :=
    dist_tpa_floor_pos room x_t x_b y_b
  have hd1sq : 0 < dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 := sq_pos_of_pos hd1
  have hxi : 0 < covertSlack sigma_tilde_sq varrho eps :=
    (covertSlack_pos_iff hst hv).mpr heps
  have hden : 0 < noiseLower sigma_tilde_sq varrho +
      zeta * kappa * P_0 *
        (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
        h_hat_be_sq := by
    have hnl : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hst hv
    have hinc : 0 ≤ zeta * kappa * P_0 *
        (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
        h_hat_be_sq := by positivity
    linarith
  rw [worstCaseMinDEP_eq_closed _ _ _ _ _ _ _ _ _ _ _ _ hlam,
    one_sub_eps_le_minTotalDEPFormula_iff hst hv hden, covertRadiusSq_apply, sub_le_iff_le_add,
    ← dist_sq_tpa_floor_eq_add_transverseOffsetSq, div_le_iff₀ hxi]
  have hmul_eq : zeta * kappa * P_0 *
      (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
      h_hat_be_sq * dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 =
      zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq := by
    field_simp [hd1sq.ne']
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_right h hd1sq.le
    linarith
  · intro h
    have hdiv : zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq /
        dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 ≤
        covertSlack sigma_tilde_sq varrho eps :=
      (div_le_iff₀ hd1sq).mpr (by linarith)
    have hrew : zeta * kappa * P_0 *
        (refPathLoss lam / dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2) *
        h_hat_be_sq =
        zeta * kappa * refPathLoss lam * P_0 * h_hat_be_sq /
          dist (tpaPoint room x_t) (floorPoint x_b y_b) ^ 2 := by ring
    linarith

/-- Equivalence between joint problem feasibility for fixed `P_0` and the interval/exterior
position constraints on `x_t` when the covertness exclusion radius squared is nonnegative. -/
theorem isFeasibleP1_iff_position_constraints (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta
    kappa sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps)
    (hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    (hcov_rad : 0 ≤ covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps)) :
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t ↔
      P_0 ∈ Icc 0 P_hat ∧
        x_t ∈ Icc 0 room.length ∧
        x_t ∈ Icc
          (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
          (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r))) ∧
        (x_t ≤ rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
            (covertSlack sigma_tilde_sq varrho eps) ∨
          rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
            (covertSlack sigma_tilde_sq varrho eps) ≤ x_t) := by
  have heta : 0 ≤ refPathLoss lam := (refPathLoss_pos hlam).le
  rw [isFeasibleP1_iff, snr_ge_iff_sub_sq_le room heta hsp hgth,
    sub_sq_le_iff_mem_Icc hsnr_rad]
  constructor
  · rintro ⟨hsnr, hcov, hP0, hPhat, hxt0, hxtL⟩
    have hcov' := (covert_ge_iff_sub_sq_ge room n_eff heta hst hv heps hP0 hzeta.le hkappa.le
      hhbe.le).mp hcov
    rw [le_sub_sq_iff_le_or_ge hcov_rad] at hcov'
    exact ⟨⟨hP0, hPhat⟩, ⟨hxt0, hxtL⟩, hsnr, hcov'⟩
  · rintro ⟨⟨hP0, hPhat⟩, ⟨hxt0, hxtL⟩, hsnr, hcov'⟩
    rw [rCheckCovert_apply, rHatCovert_apply, ← le_sub_sq_iff_le_or_ge hcov_rad] at hcov'
    have hcov := (covert_ge_iff_sub_sq_ge room n_eff heta hst hv heps hP0 hzeta.le hkappa.le
      hhbe.le).mpr hcov'
    exact ⟨hsnr, hcov, hP0, hPhat, hxt0, hxtL⟩

/-- Interior-regime equivalence when `covertRadiusSq ≤ 0`: covertness holds unconditionally
for every TPA position `x_t : ℝ`, so feasibility reduces to `x_t ∈ [0, L] ∩ [ř_SNR, r̂_SNR]`. -/
theorem isFeasibleP1_iff_position_constraints_of_covertRadiusSq_nonpos (room : RoomGeometry)
    {x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq
      eps P_hat P_0 x_t : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps)
    (hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    (hcov_rad : covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps) ≤ 0) :
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t ↔
      P_0 ∈ Icc 0 P_hat ∧
        x_t ∈ Icc 0 room.length ∧
        x_t ∈ Icc
          (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
          (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r))) := by
  have heta : 0 ≤ refPathLoss lam := (refPathLoss_pos hlam).le
  rw [isFeasibleP1_iff, snr_ge_iff_sub_sq_le room heta hsp hgth,
    sub_sq_le_iff_mem_Icc hsnr_rad]
  constructor
  · rintro ⟨hsnr, _, hP0, hPhat, hxt0, hxtL⟩
    exact ⟨⟨hP0, hPhat⟩, ⟨hxt0, hxtL⟩, hsnr⟩
  · rintro ⟨⟨hP0, hPhat⟩, ⟨hxt0, hxtL⟩, hsnr⟩
    have hquad : covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) ≤ (x_t - x_b) ^ 2 :=
      hcov_rad.trans (sq_nonneg _)
    have hcov := (covert_ge_iff_sub_sq_ge room n_eff heta hst hv heps hP0 hzeta.le hkappa.le
      hhbe.le).mpr hquad
    exact ⟨hsnr, hcov, hP0, hPhat, hxt0, hxtL⟩

private lemma p1UplinkSNR_le_iff_sub_sq_ge (room : RoomGeometry) (y_b x_r n_eff : ℝ) {x_b lam zeta
    kappa sigma_p_sq P_0 x₁ x₂ : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hP0 : 0 < P_0) :
    p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₁ ≤
        p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₂ ↔
      (x₂ - x_b) ^ 2 ≤ (x₁ - x_b) ^ 2 := by
  have heta : 0 < refPathLoss lam := refPathLoss_pos hlam
  have hd1 : 0 < dist (tpaPoint room x₁) (floorPoint x_b y_b) :=
    dist_tpa_floor_pos room x₁ x_b y_b
  have hd2 : 0 < dist (tpaPoint room x₂) (floorPoint x_b y_b) :=
    dist_tpa_floor_pos room x₂ x_b y_b
  have hbp : 0 < dist (floorPoint x_b y_b) (rpaPoint room x_r) :=
    dist_floor_rpa_pos room x_b y_b x_r
  rw [p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ heta.le,
    p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ heta.le, mul_pow, mul_pow,
    div_le_div_iff₀ (by positivity) (by positivity),
    dist_sq_tpa_floor_eq_add_transverseOffsetSq, dist_sq_tpa_floor_eq_add_transverseOffsetSq]
  have hnum : 0 < zeta * kappa * P_0 * refPathLoss lam ^ 2 := by positivity
  have hden_pos : 0 < dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq := by
    positivity
  constructor
  · intro h
    have h1 : ((x₂ - x_b) ^ 2 + transverseOffsetSq room y_b) *
        (dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq) ≤
        ((x₁ - x_b) ^ 2 + transverseOffsetSq room y_b) *
        (dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq) := by
      nlinarith
    have h2 := le_of_mul_le_mul_right h1 hden_pos
    linarith
  · intro h
    have h1 : (x₂ - x_b) ^ 2 + transverseOffsetSq room y_b ≤
        (x₁ - x_b) ^ 2 + transverseOffsetSq room y_b := by linarith
    have h2 : ((x₂ - x_b) ^ 2 + transverseOffsetSq room y_b) *
        (dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq) ≤
        ((x₁ - x_b) ^ 2 + transverseOffsetSq room y_b) *
        (dist (floorPoint x_b y_b) (rpaPoint room x_r) ^ 2 * sigma_p_sq) :=
      mul_le_mul_of_nonneg_right h1 hden_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 hnum.le
    linarith

private lemma p1UplinkSNR_and_rate_le_of_sub_sq_ge (room : RoomGeometry) (y_b x_r n_eff : ℝ)
    {x_b lam zeta kappa sigma_p_sq P_0 x₁ x₂ : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hP0 : 0 < P_0) (hquad : (x₂ - x_b) ^ 2 ≤ (x₁ - x_b) ^ 2) :
    p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₁ ≤
        p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₂ ∧
      ∀ {B : ℝ}, 0 < B →
        uplinkRate B
            (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₁) ≤
          uplinkRate B
            (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₂) := by
  have heta : 0 < refPathLoss lam := refPathLoss_pos hlam
  have hsnr := (p1UplinkSNR_le_iff_sub_sq_ge room y_b x_r n_eff hzeta hkappa hlam hsp hP0).mpr hquad
  have hsnr_nonneg := p1UplinkSNR_nonneg room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x₁
    heta.le hzeta.le hkappa.le hsp hP0.le
  exact ⟨hsnr, fun {B} hB ↦
    (max_uplinkRate_iff_max_uplinkSNR hB hsnr_nonneg (hsnr_nonneg.trans hsnr)).mpr hsnr⟩

/-- Left boundary optimality for TPA placement: when `0 ≤ covertRadiusSq` and
`ř_Covert ∈ [max(0, ř_SNR), min(L, r̂_SNR)]`, `x_t* = ř_Covert` is feasible for fixed `P_0`
and globally minimizes `(x_t - x_b)^2` (hence maximizes uplink SNR and rate) over all feasible
TPA positions. -/
theorem optimalPosition_exterior_left (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps) (hP0 : 0 < P_0) (hPhat : P_0 ≤ P_hat)
    (hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    (hcov_rad : 0 ≤ covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps))
    (hleft_low :
      max 0 (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
          (dist (floorPoint x_b y_b) (rpaPoint room x_r))) ≤
        rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps))
    (hleft_high :
      rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ≤
        min room.length (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
          (dist (floorPoint x_b y_b) (rpaPoint room x_r)))) :
    let x_star := rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps)
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_star ∧
      (x_star - x_b) ^ 2 =
        covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ∧
      ∀ x_t : ℝ,
        IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
          sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t →
        (x_star - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 ∧
          p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ≤
            p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_star ∧
          ∀ {B : ℝ}, 0 < B →
            uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) ≤
              uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_star) := by
  intro x_star
  have hfeas : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_star := by
    rw [isFeasibleP1_iff_position_constraints room hzeta hkappa hlam hsp hgth hst hv hhbe heps
      hsnr_rad hcov_rad]
    exact ⟨⟨hP0.le, hPhat⟩,
      ⟨(le_max_left _ _).trans hleft_low, hleft_high.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans hleft_low, hleft_high.trans (min_le_right _ _)⟩,
      Or.inl le_rfl⟩
  have hobj : (x_star - x_b) ^ 2 =
      covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) := by
    dsimp only [x_star]
    rw [rCheckCovert_apply, sub_sub_cancel_left, neg_sq, Real.sq_sqrt hcov_rad]
  refine ⟨hfeas, hobj, fun x_t hxt ↦ ?_⟩
  have hpos := (isFeasibleP1_iff_position_constraints room hzeta hkappa hlam hsp hgth hst hv hhbe
    heps hsnr_rad hcov_rad).mp hxt
  have hquad : (x_star - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 := by
    rw [hobj, le_sub_sq_iff_le_or_ge hcov_rad]
    exact hpos.2.2.2
  exact ⟨hquad, p1UplinkSNR_and_rate_le_of_sub_sq_ge room y_b x_r n_eff hzeta hkappa hlam hsp
    hP0 hquad⟩

/-- Right boundary optimality for TPA placement: when `0 ≤ covertRadiusSq` and
`r̂_Covert ∈ [max(0, ř_SNR), min(L, r̂_SNR)]`, `x_t* = r̂_Covert` is feasible for fixed `P_0`
and globally minimizes `(x_t - x_b)^2` (hence maximizes uplink SNR and rate) over all feasible
TPA positions. -/
theorem optimalPosition_exterior_right (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps) (hP0 : 0 < P_0) (hPhat : P_0 ≤ P_hat)
    (hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    (hcov_rad : 0 ≤ covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps))
    (hright_low :
      max 0 (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
          (dist (floorPoint x_b y_b) (rpaPoint room x_r))) ≤
        rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps))
    (hright_high :
      rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ≤
        min room.length (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq
          (dist (floorPoint x_b y_b) (rpaPoint room x_r)))) :
    let x_star := rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps)
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_star ∧
      (x_star - x_b) ^ 2 =
        covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ∧
      ∀ x_t : ℝ,
        IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
          sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t →
        (x_star - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 ∧
          p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ≤
            p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_star ∧
          ∀ {B : ℝ}, 0 < B →
            uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) ≤
              uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_star) := by
  intro x_star
  have hfeas : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_star := by
    rw [isFeasibleP1_iff_position_constraints room hzeta hkappa hlam hsp hgth hst hv hhbe heps
      hsnr_rad hcov_rad]
    exact ⟨⟨hP0.le, hPhat⟩,
      ⟨(le_max_left _ _).trans hright_low, hright_high.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans hright_low, hright_high.trans (min_le_right _ _)⟩,
      Or.inr le_rfl⟩
  have hobj : (x_star - x_b) ^ 2 =
      covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) := by
    dsimp only [x_star]
    rw [rHatCovert_apply, add_sub_cancel_left, Real.sq_sqrt hcov_rad]
  refine ⟨hfeas, hobj, fun x_t hxt ↦ ?_⟩
  have hpos := (isFeasibleP1_iff_position_constraints room hzeta hkappa hlam hsp hgth hst hv hhbe
    heps hsnr_rad hcov_rad).mp hxt
  have hquad : (x_star - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 := by
    rw [hobj, le_sub_sq_iff_le_or_ge hcov_rad]
    exact hpos.2.2.2
  exact ⟨hquad, p1UplinkSNR_and_rate_le_of_sub_sq_ge room y_b x_r n_eff hzeta hkappa hlam hsp
    hP0 hquad⟩

/-- Interior optimality for TPA placement: when `covertRadiusSq ≤ 0`, `0 ≤ snrRadiusSq`, and
`x_b ∈ [0, L]`, positioning the TPA directly above the backscatter device at `x_t* = x_b` is
feasible and uniquely minimizes `(x_t - x_b)^2` to `0` (maximizing uplink SNR and rate). -/
theorem optimalPosition_interior (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps) (hP0 : 0 < P_0) (hPhat : P_0 ≤ P_hat)
    (hxb : x_b ∈ Icc 0 room.length)
    (hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    (hcov_rad : covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps) ≤ 0) :
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_b ∧
      ∀ x_t : ℝ,
        IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
          sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t →
        (x_b - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 ∧
          p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t ≤
            p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_b ∧
          ∀ {B : ℝ}, 0 < B →
            uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) ≤
              uplinkRate B
                (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_b) := by
  have hsqrt_nonneg : 0 ≤ √(snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r))) := Real.sqrt_nonneg _
  have hfeas : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_b := by
    rw [isFeasibleP1_iff_position_constraints_of_covertRadiusSq_nonpos room hzeta hkappa hlam
      hsp hgth hst hv hhbe heps hsnr_rad hcov_rad]
    refine ⟨⟨hP0.le, hPhat⟩, hxb, ?_⟩
    rw [rCheckSNR_apply, rHatSNR_apply, mem_Icc]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hfeas, fun x_t _ ↦ ?_⟩
  have hquad : (x_b - x_b) ^ 2 ≤ (x_t - x_b) ^ 2 := by
    rw [sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  exact ⟨hquad, p1UplinkSNR_and_rate_le_of_sub_sq_ge room y_b x_r n_eff hzeta hkappa hlam hsp
    hP0 hquad⟩

/-- Complete repaired optimal TPA position selector handling the interior regime
`covertRadiusSq ≤ 0` and both bounded exterior exclusion-zone boundaries. -/
noncomputable def optimalTPAPosition (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    gamma_th sigma_p_sq d_bpR h_hat_be_sq xi : ℝ) : ℝ :=
  if covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi ≤ 0 then
    x_b
  else if
      max 0 (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) ≤
          rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ∧
        rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ≤
          min room.length
            (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) then
    rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi
  else
    rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi

lemma optimalTPAPosition_def (room : RoomGeometry) (x_b y_b zeta kappa P_0 lam
    gamma_th sigma_p_sq d_bpR h_hat_be_sq xi : ℝ) :
    optimalTPAPosition room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR h_hat_be_sq xi =
      if covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq xi ≤ 0 then
        x_b
      else if
          max 0 (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) ≤
              rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ∧
            rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ≤
              min room.length
                (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) then
        rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi
      else
        rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi := by rfl

/-! ### Alternating Optimization Monotonicity -/

/-- One alternating optimization step `(P_0, x_t) ↦ (P_0', x_t')` updating transmit power via
`min(P̂, P̂_Covert)` and TPA position via `optimalTPAPosition` preserves joint feasibility and
monotonically non-decreases the achievable uplink transmission rate. -/
theorem ao_step_monotone (room : RoomGeometry) {x_b y_b x_r lam n_eff zeta kappa
    sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat B P_0 x_t : ℝ}
    (hzeta : 0 < zeta) (hkappa : 0 < kappa) (hlam : 0 < lam) (hsp : 0 < sigma_p_sq)
    (hgth : 0 < gamma_th) (hst : 0 < sigma_tilde_sq) (hv : 1 < varrho) (hhbe : 0 < h_hat_be_sq)
    (heps : 0 < eps) (hB : 0 < B) (hxb : x_b ∈ Icc 0 room.length)
    (hfeas : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t) :
    let P_0' := min P_hat (maxPowerCovert zeta kappa (covertSlack sigma_tilde_sq varrho eps)
      (dist (tpaPoint room x_t) (floorPoint x_b y_b))
      (refPathLoss lam) h_hat_be_sq)
    let x_t' := optimalTPAPosition room x_b y_b zeta kappa P_0' lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r))
      h_hat_be_sq (covertSlack sigma_tilde_sq varrho eps)
    IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0' x_t' ∧
      uplinkRate B
          (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) ≤
        uplinkRate B
          (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0' x_t) ∧
      uplinkRate B
          (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0' x_t) ≤
        uplinkRate B
          (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0' x_t') := by
  intro P_0' x_t'
  have heta : 0 < refPathLoss lam := refPathLoss_pos hlam
  have hmem := (isFeasibleP1_iff_power_mem_Icc room hzeta hkappa hlam hsp hst hv hhbe).mp hfeas
  have hfeas_int :
      minPowerSNR zeta kappa gamma_th sigma_p_sq
        (dist (tpaPoint room x_t) (floorPoint x_b y_b))
        (dist (floorPoint x_b y_b) (rpaPoint room x_r))
        (refPathLoss lam) ≤ P_0' :=
    ((le_max_right _ _).trans hmem.2.1).trans hmem.2.2
  have hpow := optimalTransmitPower_isGreatest room (n_eff := n_eff) hzeta hkappa hlam hsp hst hv
    hhbe hgth.le hmem.1 hfeas_int
  have hfeas' : IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
      sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0' x_t := hpow.1
  have hrate1 := (hpow.2 P_0 hfeas).2.2 hB
  have hmin_pos : 0 < minPowerSNR zeta kappa gamma_th sigma_p_sq
      (dist (tpaPoint room x_t) (floorPoint x_b y_b))
      (dist (floorPoint x_b y_b) (rpaPoint room x_r))
      (refPathLoss lam) := by
    have hd1 := dist_tpa_floor_pos room x_t x_b y_b
    have hd2 := dist_floor_rpa_pos room x_b y_b x_r
    rw [minPowerSNR_apply]
    positivity
  have hP0'_pos : 0 < P_0' := hmin_pos.trans_le hfeas_int
  have hP0'_le_Phat : P_0' ≤ P_hat := min_le_left _ _
  have hsnr_rad : 0 ≤ snrRadiusSq room y_b zeta kappa P_0' lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r)) := by
    have hquad := (snr_ge_iff_sub_sq_le room heta.le hsp hgth).mp hfeas'.1
    exact (sq_nonneg _).trans hquad
  have hsqrt_snr_nonneg : 0 ≤ √(snrRadiusSq room y_b zeta kappa P_0' lam gamma_th sigma_p_sq
      (dist (floorPoint x_b y_b) (rpaPoint room x_r))) := Real.sqrt_nonneg _
  by_cases hcov_sign : covertRadiusSq room y_b zeta kappa P_0' lam h_hat_be_sq
      (covertSlack sigma_tilde_sq varrho eps) ≤ 0
  · have hxt'_eq : x_t' = x_b := by
      dsimp only [x_t']
      rw [optimalTPAPosition_def]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hcov_sign h)
    have hint := optimalPosition_interior room (n_eff := n_eff) hzeta hkappa hlam hsp hgth hst hv
      hhbe heps hP0'_pos hP0'_le_Phat hxb hsnr_rad hcov_sign
    rw [hxt'_eq]
    exact ⟨hint.1, hrate1, (hint.2 x_t hfeas').2.2 hB⟩
  · push Not at hcov_sign
    have hpos_cons := (isFeasibleP1_iff_position_constraints room hzeta hkappa hlam hsp hgth hst
      hv hhbe heps hsnr_rad hcov_sign.le).mp hfeas'
    have hsqrt_cov_nonneg : 0 ≤ √(covertRadiusSq room y_b zeta kappa P_0' lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps)) := Real.sqrt_nonneg _
    by_cases hbranch :
        max 0 (rCheckSNR room x_b y_b zeta kappa P_0' lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r))) ≤
          rCheckCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
            (covertSlack sigma_tilde_sq varrho eps) ∧
        rCheckCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
            (covertSlack sigma_tilde_sq varrho eps) ≤
          min room.length (rHatSNR room x_b y_b zeta kappa P_0' lam gamma_th sigma_p_sq
            (dist (floorPoint x_b y_b) (rpaPoint room x_r)))
    · have hxt'_eq : x_t' = rCheckCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) := by
        dsimp only [x_t']
        rw [optimalTPAPosition_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hcov_sign))]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hbranch h)
      have hleft := optimalPosition_exterior_left room (n_eff := n_eff) hzeta hkappa hlam hsp hgth
        hst hv hhbe heps hP0'_pos hP0'_le_Phat hsnr_rad hcov_sign.le hbranch.1 hbranch.2
      rw [hxt'_eq]
      exact ⟨hleft.1, hrate1, (hleft.2.2 x_t hfeas').2.2 hB⟩
    · have hxt'_eq : x_t' = rHatCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) := by
        dsimp only [x_t']
        rw [optimalTPAPosition_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hcov_sign))]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hbranch)
      have hright_branch : rHatCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
          (covertSlack sigma_tilde_sq varrho eps) ≤ x_t := by
        rcases hpos_cons.2.2.2 with hle_left | hge_right
        · exfalso
          apply hbranch
          refine ⟨max_le (hpos_cons.2.1.1.trans hle_left) (hpos_cons.2.2.1.1.trans hle_left),
            le_min ?_ ?_⟩
          · rw [rCheckCovert_apply]
            linarith [hxb.2]
          · rw [rCheckCovert_apply, rHatSNR_apply]
            linarith
        · exact hge_right
      have hright_low :
          max 0 (rCheckSNR room x_b y_b zeta kappa P_0' lam gamma_th sigma_p_sq
              (dist (floorPoint x_b y_b) (rpaPoint room x_r))) ≤
            rHatCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
              (covertSlack sigma_tilde_sq varrho eps) := by
        refine max_le ?_ ?_
        · rw [rHatCovert_apply]
          linarith [hxb.1]
        · rw [rCheckSNR_apply, rHatCovert_apply]
          linarith
      have hright_high :
          rHatCovert room x_b y_b zeta kappa P_0' lam h_hat_be_sq
              (covertSlack sigma_tilde_sq varrho eps) ≤
            min room.length (rHatSNR room x_b y_b zeta kappa P_0' lam gamma_th sigma_p_sq
              (dist (floorPoint x_b y_b) (rpaPoint room x_r))) :=
        le_min (hright_branch.trans hpos_cons.2.1.2) (hright_branch.trans hpos_cons.2.2.1.2)
      have hright := optimalPosition_exterior_right room (n_eff := n_eff) hzeta hkappa hlam hsp hgth
        hst hv hhbe heps hP0'_pos hP0'_le_Phat hsnr_rad hcov_sign.le hright_low hright_high
      rw [hxt'_eq]
      exact ⟨hright.1, hrate1, (hright.2.2 x_t hfeas').2.2 hB⟩

/-! ### Section V Benchmark Geometry and Source Discrepancy Counterexamples -/

/-- Default indoor rectangular service room from Section V (`L = 20 m`, `D = 20 m`, `H = 3 m`,
`y_w^t = -1 m`, `y_w^r = 1 m`). -/
noncomputable def benchmarkRoom : RoomGeometry where
  length := 20
  width := 20
  height := 3
  yTransmit := -1
  yReceive := 1
  length_pos := by norm_num
  width_pos := by norm_num
  height_pos := by norm_num
  yTransmit_mem := by norm_num
  yReceive_mem := by norm_num

private lemma refPathLoss_four_pi : refPathLoss (4 * Real.pi) = 1 := by
  rw [refPathLoss_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma benchmark_covertSlack : covertSlack (1 / 10) 2 (1 / 2) = 1 / 20 := by
  rw [covertSlack_eq_mul_sub (by norm_num)]
  have h2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  rw [h2, Real.rpow_zero, Real.rpow_neg_one]
  norm_num

private lemma benchmark_transverseOffsetSq : transverseOffsetSq benchmarkRoom 0 = 10 := by
  rw [transverseOffsetSq_apply]
  dsimp only [benchmarkRoom]
  norm_num

/-- Counterexample showing that omitting the backscattering efficiency factor `ζ ∈ (0, 1)` in
`sourceMinPowerSNR` underestimates the minimum transmit power needed to satisfy `γ_a ≥ γ_th`. -/
theorem theo_power_zeta_omission_counterexample :
    ∃ (room : RoomGeometry) (x_b y_b x_r lam n_eff zeta kappa sigma_p gamma_th x_t : ℝ),
      0 < zeta ∧ zeta < 1 ∧ 0 < kappa ∧ kappa < 1 ∧ 0 < lam ∧ 0 < sigma_p ∧ 0 < gamma_th ∧
      IsInRoomFloor room x_b y_b ∧ x_r ∈ Icc 0 room.length ∧ x_t ∈ Icc 0 room.length ∧
      let d_pTb := dist (tpaPoint room x_t) (floorPoint x_b y_b)
      let d_bpR := dist (floorPoint x_b y_b) (rpaPoint room x_r)
      let P_source := sourceMinPowerSNR kappa gamma_th sigma_p d_pTb d_bpR (refPathLoss lam)
      0 < P_source ∧
        p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa (sigma_p ^ 2) P_source x_t <
          gamma_th := by
  let room : RoomGeometry := {
    length := 2
    width := 2
    height := 1
    yTransmit := 0
    yReceive := 0
    length_pos := by norm_num
    width_pos := by norm_num
    height_pos := by norm_num
    yTransmit_mem := by norm_num
    yReceive_mem := by norm_num
  }
  refine ⟨room, 1, 0, 1, 4 * Real.pi, 7 / 5, 1 / 2, 3 / 8, 1, 1, 1, ?_⟩
  have hd1 : dist (tpaPoint room 1) (floorPoint 1 0) = 1 := by
    have hsq : dist (tpaPoint room 1) (floorPoint 1 0) ^ 2 = 1 := by
      rw [dist_sq_tpa_floor]
      dsimp only [room]
      norm_num
    nlinarith [dist_tpa_floor_pos room 1 1 0]
  have hd2 : dist (floorPoint 1 0) (rpaPoint room 1) = 1 := by
    have hsq : dist (floorPoint 1 0) (rpaPoint room 1) ^ 2 = 1 := by
      rw [dist_sq_floor_rpa]
      dsimp only [room]
      norm_num
    nlinarith [dist_floor_rpa_pos room 1 0 1]
  rw [isInRoomFloor_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by positivity, by norm_num,
    by norm_num, ⟨by dsimp only [room]; norm_num, by dsimp only [room]; norm_num⟩,
    by dsimp only [room]; norm_num, by dsimp only [room]; norm_num, ?_⟩
  dsimp only
  rw [refPathLoss_four_pi, hd1, hd2, sourceMinPowerSNR_apply]
  refine ⟨by norm_num, ?_⟩
  rw [p1UplinkSNR_eq_closed _ _ _ _ _ _ _ _ _ _ _ (by rw [refPathLoss_four_pi]; norm_num),
    refPathLoss_four_pi, hd1, hd2]
  norm_num

/-- Counterexample on the Section V benchmark geometry (`L = 20, D = 20, H = 3, y_w^t = -1,
y_b = 0`) showing that `sourceDelta3 = (y_w^t + y_b)^2 - H^2 = -8` disagrees with the true
transverse-vertical offset `(y_w^t - y_b)^2 + H^2 = 10`. -/
theorem sourceDelta3_counterexample :
    transverseOffsetSq benchmarkRoom 0 = 10 ∧
      sourceDelta3 benchmarkRoom.yTransmit 0 benchmarkRoom.height = -8 ∧
      transverseOffsetSq benchmarkRoom 0 ≠
        sourceDelta3 benchmarkRoom.yTransmit 0 benchmarkRoom.height := by
  dsimp only [benchmarkRoom]
  rw [transverseOffsetSq_apply, sourceDelta3_apply]
  norm_num

/-- Counterexample showing that when `covertRadiusSq < 0` on the symmetric benchmark room
(`x_b = L / 2 = 10`), the covertness exclusion zone is empty and the interior point `x_t* = x_b`
is strictly feasible and uniquely maximizes the uplink rate. -/
theorem theo_position_interior_counterexample :
    let room := benchmarkRoom
    let x_b : ℝ := 10
    let y_b : ℝ := 0
    let x_r : ℝ := 10
    let lam : ℝ := 4 * Real.pi
    let n_eff : ℝ := 7 / 5
    let zeta : ℝ := 4 / 5
    let kappa : ℝ := 3 / 8
    let sigma_p_sq : ℝ := 1 / 100
    let gamma_th : ℝ := 1 / 2
    let sigma_tilde_sq : ℝ := 1 / 10
    let varrho : ℝ := 2
    let h_hat_be_sq : ℝ := 1 / 6
    let eps : ℝ := 1 / 2
    let P_hat : ℝ := 10
    let P_0 : ℝ := 5
    covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) < 0 ∧
      0 < snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
        (dist (floorPoint x_b y_b) (rpaPoint room x_r)) ∧
      IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_b := by
  dsimp only
  have hbp : dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10) ^ 2 = 10 := by
    rw [dist_sq_floor_rpa]
    dsimp only [benchmarkRoom]
    norm_num
  have hcov : covertRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (1 / 6)
      (covertSlack (1 / 10) 2 (1 / 2)) = -5 := by
    rw [covertRadiusSq_apply, refPathLoss_four_pi, benchmark_covertSlack,
      benchmark_transverseOffsetSq]
    norm_num
  have hsnr : snrRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (1 / 2) (1 / 100)
      (dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10)) = 20 := by
    rw [snrRadiusSq_apply, refPathLoss_four_pi, hbp, benchmark_transverseOffsetSq]
    norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  exact (optimalPosition_interior benchmarkRoom (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by dsimp only [benchmarkRoom]; norm_num) (by linarith)
    (by linarith)).1

/-- Counterexample showing (a) overlapping branches in the symmetric room where both `ř_Covert`
and `r̂_Covert` simultaneously satisfy the interval bounds and attain the exact same optimal
rate, and (b) an asymmetric BD placement (`x_b = 1, x_r = 1`) where `ř_SNR ≤ ř_Covert` holds
while `ř_Covert < 0` lies outside the waveguide `[0, L]`. -/
theorem theo_position_overlap_and_boundary_counterexample :
    (let room := benchmarkRoom
     let x_b : ℝ := 10
     let y_b : ℝ := 0
     let x_r : ℝ := 10
     let lam : ℝ := 4 * Real.pi
     let zeta : ℝ := 4 / 5
     let kappa : ℝ := 3 / 8
     let sigma_p_sq : ℝ := 1 / 100
     let gamma_th : ℝ := 1 / 2
     let sigma_tilde_sq : ℝ := 1 / 10
     let varrho : ℝ := 2
     let h_hat_be_sq : ℝ := 7 / 15
     let eps : ℝ := 1 / 2
     let P_0 : ℝ := 5
     let xi := covertSlack sigma_tilde_sq varrho eps
     let d_bpR := dist (floorPoint x_b y_b) (rpaPoint room x_r)
     max 0 (rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) ≤
         rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ∧
       rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ≤
         min room.length (rHatSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR) ∧
       rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ≠
         rHatCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi) ∧
    (let room := benchmarkRoom
     let x_b : ℝ := 1
     let y_b : ℝ := 0
     let x_r : ℝ := 1
     let lam : ℝ := 4 * Real.pi
     let zeta : ℝ := 4 / 5
     let kappa : ℝ := 3 / 8
     let sigma_p_sq : ℝ := 1 / 100
     let gamma_th : ℝ := 1 / 2
     let sigma_tilde_sq : ℝ := 1 / 10
     let varrho : ℝ := 2
     let h_hat_be_sq : ℝ := 7 / 15
     let eps : ℝ := 1 / 2
     let P_0 : ℝ := 5
     let xi := covertSlack sigma_tilde_sq varrho eps
     let d_bpR := dist (floorPoint x_b y_b) (rpaPoint room x_r)
     rCheckSNR room x_b y_b zeta kappa P_0 lam gamma_th sigma_p_sq d_bpR ≤
         rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi ∧
       rCheckCovert room x_b y_b zeta kappa P_0 lam h_hat_be_sq xi < 0) := by
  have hcov : covertRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (7 / 15)
      (covertSlack (1 / 10) 2 (1 / 2)) = 4 := by
    rw [covertRadiusSq_apply, refPathLoss_four_pi, benchmark_covertSlack,
      benchmark_transverseOffsetSq]
    norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt20_ge4 : (4 : ℝ) ≤ √20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor
  · dsimp only
    have hbp : dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10) ^ 2 = 10 := by
      rw [dist_sq_floor_rpa]
      dsimp only [benchmarkRoom]
      norm_num
    have hsnr : snrRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (1 / 2) (1 / 100)
        (dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10)) = 20 := by
      rw [snrRadiusSq_apply, refPathLoss_four_pi, hbp, benchmark_transverseOffsetSq]
      norm_num
    rw [rCheckSNR_apply, rHatSNR_apply, rCheckCovert_apply, rHatCovert_apply, hsnr, hcov, hsqrt4]
    dsimp only [benchmarkRoom]
    exact ⟨max_le (by norm_num) (by linarith [Real.sqrt_nonneg 20]),
      le_min (by norm_num) (by linarith), by norm_num⟩
  · dsimp only
    have hbp : dist (floorPoint 1 0) (rpaPoint benchmarkRoom 1) ^ 2 = 10 := by
      rw [dist_sq_floor_rpa]
      dsimp only [benchmarkRoom]
      norm_num
    have hsnr : snrRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (1 / 2) (1 / 100)
        (dist (floorPoint 1 0) (rpaPoint benchmarkRoom 1)) = 20 := by
      rw [snrRadiusSq_apply, refPathLoss_four_pi, hbp, benchmark_transverseOffsetSq]
      norm_num
    rw [rCheckSNR_apply, rCheckCovert_apply, hsnr, hcov, hsqrt4]
    exact ⟨by linarith, by norm_num⟩

/-- Joint non-vacuity witness on the 3D indoor room benchmark (`L = 20, D = 20, H = 3`) with
interior floor BD `(10, 0)` and Eve `(15, 0)`, demonstrating simultaneous satisfaction of all
standing assumptions, strict separation `0 < covertRadiusSq < snrRadiusSq`, and joint feasibility
of the closed-form power and position optimizers. -/
theorem joint_nonvacuity_room_benchmark :
    ∃ (room : RoomGeometry) (x_b y_b x_e y_e x_r lam n_eff zeta kappa
      sigma_p_sq gamma_th sigma_tilde_sq varrho h_hat_be_sq eps P_hat B P_0 x_t : ℝ),
      IsInRoomFloor room x_b y_b ∧ IsInRoomFloor room x_e y_e ∧ x_r ∈ Icc 0 room.length ∧
      0 < lam ∧ 0 < n_eff ∧ 0 < zeta ∧ zeta ≤ 1 ∧ 0 < kappa ∧ kappa < 1 ∧
      0 < sigma_p_sq ∧ 0 < gamma_th ∧ 0 < sigma_tilde_sq ∧ 1 < varrho ∧
      0 < h_hat_be_sq ∧ 0 < eps ∧ eps < 1 ∧ 0 < P_hat ∧ 0 < B ∧
      0 < covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) ∧
      covertRadiusSq room y_b zeta kappa P_0 lam h_hat_be_sq
        (covertSlack sigma_tilde_sq varrho eps) <
      snrRadiusSq room y_b zeta kappa P_0 lam gamma_th sigma_p_sq
        (dist (floorPoint x_b y_b) (rpaPoint room x_r)) ∧
      IsFeasibleP1 room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq gamma_th
        sigma_tilde_sq varrho h_hat_be_sq eps P_hat P_0 x_t ∧
      0 < uplinkRate B
        (p1UplinkSNR room x_b y_b x_r lam n_eff zeta kappa sigma_p_sq P_0 x_t) := by
  refine ⟨benchmarkRoom, 10, 0, 15, 0, 10, 4 * Real.pi, 7 / 5, 4 / 5, 3 / 8,
    1 / 100, 1 / 2, 1 / 10, 2, 7 / 15, 1 / 2, 10, 10000, 5, 8, ?_⟩
  have hlam : 0 < 4 * Real.pi := by positivity
  have hbp : dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10) ^ 2 = 10 := by
    rw [dist_sq_floor_rpa]
    dsimp only [benchmarkRoom]
    norm_num
  have hcov : covertRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (7 / 15)
      (covertSlack (1 / 10) 2 (1 / 2)) = 4 := by
    rw [covertRadiusSq_apply, refPathLoss_four_pi, benchmark_covertSlack,
      benchmark_transverseOffsetSq]
    norm_num
  have hsnr : snrRadiusSq benchmarkRoom 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (1 / 2) (1 / 100)
      (dist (floorPoint 10 0) (rpaPoint benchmarkRoom 10)) = 20 := by
    rw [snrRadiusSq_apply, refPathLoss_four_pi, hbp, benchmark_transverseOffsetSq]
    norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt20_ge4 : (4 : ℝ) ≤ √20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfeas : IsFeasibleP1 benchmarkRoom 10 0 10 (4 * Real.pi) (7 / 5) (4 / 5) (3 / 8)
      (1 / 100) (1 / 2) (1 / 10) 2 (7 / 15) (1 / 2) 10 5 8 := by
    have hleft := @optimalPosition_exterior_left benchmarkRoom 10 0 10 (4 * Real.pi) (7 / 5)
      (4 / 5) (3 / 8) (1 / 100) (1 / 2) (1 / 10) 2 (7 / 15) (1 / 2) 10 5
      (by norm_num) (by norm_num) hlam (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
      (by rw [rCheckSNR_apply, rCheckCovert_apply, hsnr, hcov, hsqrt4]
          exact max_le (by norm_num) (by linarith [Real.sqrt_nonneg 20]))
      (by rw [rHatSNR_apply, rCheckCovert_apply, hsnr, hcov, hsqrt4]
          dsimp only [benchmarkRoom]
          exact le_min (by norm_num) (by linarith))
    have hrc : rCheckCovert benchmarkRoom 10 0 (4 / 5) (3 / 8) 5 (4 * Real.pi) (7 / 15)
        (covertSlack (1 / 10) 2 (1 / 2)) = 8 := by
      rw [rCheckCovert_apply, hcov, hsqrt4]
      norm_num
    rw [hrc] at hleft
    exact hleft.1
  have hrate_pos : 0 < uplinkRate 10000
      (p1UplinkSNR benchmarkRoom 10 0 10 (4 * Real.pi) (7 / 5) (4 / 5) (3 / 8)
        (1 / 100) 5 8) := by
    have hsnr_ge : 1 / 2 ≤
        p1UplinkSNR benchmarkRoom 10 0 10 (4 * Real.pi) (7 / 5) (4 / 5) (3 / 8)
          (1 / 100) 5 8 := hfeas.1
    have hrate_mono := (max_uplinkRate_iff_max_uplinkSNR (by norm_num : (0 : ℝ) < 10000)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)).mpr hsnr_ge
    have hrate_half : 0 < uplinkRate 10000 (1 / 2) := by
      rw [uplinkRate_apply, Real.logb]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32 : 0 < Real.log (1 + 1 / 2) := Real.log_pos (by norm_num)
      positivity
    linarith
  rw [isInRoomFloor_iff, isInRoomFloor_iff]
  refine ⟨⟨by dsimp only [benchmarkRoom]; norm_num, by dsimp only [benchmarkRoom]; norm_num⟩,
    ⟨by dsimp only [benchmarkRoom]; norm_num, by dsimp only [benchmarkRoom]; norm_num⟩,
    by dsimp only [benchmarkRoom]; norm_num,
    hlam, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, hfeas, hrate_pos⟩

end Papers.arxiv_2512_10970

end
