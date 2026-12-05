module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Rugui Yao, Alexandros-Apostolos
   A. Boulogeorgos, Theodoros A. Tsiftsis, "Fairness vs. Equality: RSMA-Based Multi-Target and
   Multi-User Integrated Sensing and Communications", arXiv:2504.03361 (v1),
   https://arxiv.org/abs/2504.03361. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_03361.SensingCrb

/-!
# RSMA-ISAC Optimization Formulations P1–P4 and Analytical Equivalence Lemmas

Formalizes the physical RSMA-ISAC network carrier `RsmaIsacNetwork`, the multi-objective waveform
optimization problem **P1** (in both exact-CSI nominal form and worst-case bounded-CSI robust form),
the weighted Chebyshev epigraph scalarization **P2**, the Schur-complement / geometric-mean tangent
majorant / SCNR-interval reformulation **P3**, the normalized Hermitian rank-one penalty relaxation
**P4**, and the analytical Appendix A equivalence lemmas from Section III and Appendix A of
`arXiv:2504.03361v1`.

## Main declarations

- `RsmaIsacNetwork`, `WaveformDesign`, `P3Slack`, `TaylorAnchor`: Physical array/channel/target
  network carrier, matrix-lifted waveform variables, slack variables, and Taylor expansion points.
- `IsP1NominalFeasible`, `IsP1Feasible`, `p1Objective`, `IsP1ParetoEfficient`: Exact-CSI and
  worst-case robust Problem **P1** feasibility and Pareto efficiency via
  `Multiobjective.IsEfficient`.
- `IsP2Feasible`, `p2_weakly_efficient_of_isMinOn`, `p2_epigraph_min_weakly_efficient`: Problem
  **P2** Chebyshev epigraph feasibility and weak Pareto efficiency under simplex weights
  `λ₁ + λ₂ = 1`, `0 < λ₁ < 1`.
- `IsP3FixedFeasible`: Problem **P3** feasibility with corrected tangent majorant `geomMeanTangent`,
  exact `rank = 1` constraints, `channelLowerMat` signal numerators, and `channelUpperMat`
  interference denominators.
- `rankOnePenaltyTerm`, `p4LeftHandSide`, `IsP4Feasible`: Problem **P4** normalized Hermitian
  rank-one penalty relaxation.
- `crb_diag_eq_quadOverLin`, `schur_lmi_iff_crb_diag_le`, `sum_le_iff_exists_schur`: Exact Schur
  complement LMI characterization of CRB diagonal entries and trace.
- `logb_two_sinr_ge_iff_bilinear_nonneg`, `robustCommonRate_ge_iff_bilinear_nonneg`,
  `robustCommonRate_ge_iff_bilinear_pos`, `robustPrivateRate_ge_iff_bilinear_pos`: Exact
  SINR-to-bilinear epigraph equivalences.
- `geomMeanTangent`, `geomMeanTangent_pos`, `sqrt_mul_le_geomMeanTangent`,
  `geomMeanTangent_sub_sqrt_eq`, `sqrt_mul_le_iff_exists_geomMeanTangent_le`: Repaired concave
  tangent upper bound for `√(x * y)` and exact AM-GM sum-of-squares residual.
- `scnr_diff_le_iff_interval`, `scnr_interval_iff_power_interval`: Exact equivalence between
  pairwise echo SCNR fairness and sensing power allocation intervals.

## Source correspondence

- Section III-A (`ref_MTMU_RSMA_ISAC.tex`, eq. (26a)–(26f), `\label{P1}`): `RsmaIsacNetwork`,
  `WaveformDesign`, `IsP1NominalFeasible`, `IsP1Feasible`, `p1Objective`, `IsP1ParetoEfficient`.
- Section III-B (`ref_MTMU_RSMA_ISAC.tex`, eq. (27a)–(27d), `\label{P1_supp}`): `IsP2Feasible`,
  `p2_weakly_efficient_of_isMinOn`, `p2_epigraph_min_weakly_efficient`.
- Section III-B (`ref_MTMU_RSMA_ISAC.tex`, eq. (28a)–(28d), `\label{P2}`): `P3Slack`,
  `TaylorAnchor`, `IsP3FixedFeasible`.
- Section III-B (`ref_MTMU_RSMA_ISAC.tex`, eqs. (29)–(30), `\label{CRB_penalty}`,
  `\label{P3_pro}`): `rankOnePenaltyTerm`, `p4LeftHandSide`, `IsP4Feasible`.
- Appendix A (`ref_MTMU_RSMA_ISAC.tex`, eqs. (32)–(51), `\label{P1_a}`–`\label{gamma_4}`):
  `crb_diag_eq_quadOverLin`, `schur_lmi_iff_crb_diag_le`, `sum_le_iff_exists_schur`,
  `logb_two_sinr_ge_iff_bilinear_nonneg`, `geomMeanTangent`, `sqrt_mul_le_geomMeanTangent`,
  `geomMeanTangent_sub_sqrt_eq`, `scnr_diff_le_iff_interval`, `scnr_interval_iff_power_interval`.

## Formalization notes

- Eqs. (44)–(49) interchange the partial-derivative exponents of `√(c₁ c₂)`; `geomMeanTangent`
  restores the exact gradient factors `√(x₀⁻¹ y₀)` and `√(x₀ y₀⁻¹)`.
- Eq. (29) omits the outer trace, leaves the reference vector unnormalized, and writes `(...)ᵀ`
  instead of Hermitian inner product; `rankOnePenaltyTerm` uses `Re Tr(U) - Re Tr((v₀ v₀ᴴ) U)`.
- Eq. (27b) writes matrix `λ₁ C_CRB ≤ a` where scalar `λ₁ Tr(C_CRB) ≤ a` is intended (as in
  eq. (28b) and Appendix A), and eq. (35) writes base-`e` `e^{∑ r_{c,m}}` where base-`2`
  `2^{∑ r_{c,j}}` is intended (as in eq. (38b)). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_03361

open scoped Matrix MatrixOrder ComplexOrder

/-! ### Physical RSMA-ISAC Network Carrier and Decision Variables -/

/-- Physical RSMA-ISAC network configuration with `nt` transmit antennas, `nr` receive antennas,
`M` downlink communication users with estimated CSI and error bounds, and `K` radar sensing targets
with array steering matrices, angular derivatives, and reflection parameters. -/
@[ext]
structure RsmaIsacNetwork (nt nr M K : ℕ) where
  /-- Number of coherent transmission and radar pulse blocks. -/
  coherentBlocks : ℕ
  /-- Receiver additive white Gaussian noise variance. -/
  noiseVar : ℝ
  /-- Maximum total transmit power budget at the base station. -/
  maxPower : ℝ
  /-- Minimum common-stream achievable rate threshold across users. -/
  commonRateThresh : ℝ
  /-- Minimum private-stream achievable rate threshold across users. -/
  privateRateThresh : ℝ
  /-- Pairwise target echo SCNR fairness tolerance. -/
  scnrTol : ℝ
  /-- Sensing weight in the Chebyshev scalarization objective. -/
  weightSensing : ℝ
  /-- Communication weight in the Chebyshev scalarization objective. -/
  weightComm : ℝ
  /-- Estimated downlink channel vector for each communication user. -/
  hes : Fin M → Fin nt → ℂ
  /-- Euclidean norm bound on the CSI estimation error for each user. -/
  eh : Fin M → ℝ
  /-- Receive steering matrix whose columns correspond to the `K` targets. -/
  Qr : Matrix (Fin nr) (Fin K) ℂ
  /-- Angular derivative of the receive steering matrix with respect to target angles. -/
  dQr : Matrix (Fin nr) (Fin K) ℂ
  /-- Transmit steering matrix whose columns correspond to the `K` targets. -/
  Qt : Matrix (Fin nt) (Fin K) ℂ
  /-- Angular derivative of the transmit steering matrix with respect to target angles. -/
  dQt : Matrix (Fin nt) (Fin K) ℂ
  /-- Complex reflection and round-trip path-loss coefficient for each target. -/
  targetGain : Fin K → ℂ
  /-- Expected squared magnitude of target reflection coefficients. -/
  rcsMeanSq : ℝ

/-- Matrix-lifted waveform and resource allocation variables `(U_c, U, r_c, o)` over `nt` transmit
antennas, `M` communication users, and `K` sensing targets. -/
@[ext]
structure WaveformDesign (nt M K : ℕ) where
  /-- Common stream transmit covariance matrix `U_c`. -/
  Uc : Matrix (Fin nt) (Fin nt) ℂ
  /-- Private stream transmit covariance matrices `U_m`. -/
  U : Fin M → Matrix (Fin nt) (Fin nt) ℂ
  /-- Common rate portion vector `r_c` allocated across users. -/
  rc : Fin M → ℝ
  /-- Target sensing power allocation weights `o`. -/
  o : Fin K → ℝ

/-- Auxiliary epigraph and bilinear slack variables `(v, c1, ..., c6)` for the convexified waveform
design problem. -/
@[ext]
structure P3Slack (M K : ℕ) where
  /-- Epigraph upper bounds on the `3K` diagonal entries of the CRB matrix. -/
  v : Fin K ⊕ (Fin K ⊕ Fin K) → ℝ
  /-- Common-sum-rate exponential auxiliary variable for each user. -/
  c1 : Fin M → ℝ
  /-- Common-sum-rate interference-plus-noise auxiliary variable for each user. -/
  c2 : Fin M → ℝ
  /-- Common-threshold exponential auxiliary variable for each user. -/
  c3 : Fin M → ℝ
  /-- Common-threshold interference-plus-noise auxiliary variable for each user. -/
  c4 : Fin M → ℝ
  /-- Private-threshold exponential auxiliary variable for each user. -/
  c5 : Fin M → ℝ
  /-- Private-threshold interference-plus-noise auxiliary variable for each user. -/
  c6 : Fin M → ℝ

/-- Positive expansion point `(c1₀, ..., c6₀)` for first-order concave geometric-mean tangent
linearization. -/
@[ext]
structure TaylorAnchor (M : ℕ) where
  /-- Expansion point for `c1`. -/
  c1₀ : Fin M → ℝ
  /-- Expansion point for `c2`. -/
  c2₀ : Fin M → ℝ
  /-- Expansion point for `c3`. -/
  c3₀ : Fin M → ℝ
  /-- Expansion point for `c4`. -/
  c4₀ : Fin M → ℝ
  /-- Expansion point for `c5`. -/
  c5₀ : Fin M → ℝ
  /-- Expansion point for `c6`. -/
  c6₀ : Fin M → ℝ

/-! ### Derived Network Channel Bounds, Fisher Information, Power, and Rate Metrics -/

/-- Worst-case lower effective channel matrix `channelLowerMat (net.hes m) (net.eh m)` for user
`m`. -/
noncomputable def RsmaIsacNetwork.lowerChannel {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (m : Fin M) : Matrix (Fin nt) (Fin nt) ℂ :=
  channelLowerMat (net.hes m) (net.eh m)

theorem RsmaIsacNetwork.lowerChannel_def {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (m : Fin M) :
    net.lowerChannel m = channelLowerMat (net.hes m) (net.eh m) := by rfl

/-- Worst-case upper effective channel matrix `channelUpperMat (net.hes m) (net.eh m)` for user
`m`. -/
noncomputable def RsmaIsacNetwork.upperChannel {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (m : Fin M) : Matrix (Fin nt) (Fin nt) ℂ :=
  channelUpperMat (net.hes m) (net.eh m)

theorem RsmaIsacNetwork.upperChannel_def {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (m : Fin M) :
    net.upperChannel m = channelUpperMat (net.hes m) (net.eh m) := by rfl

/-- Positive semidefiniteness of `net.upperChannel m` whenever `0 ≤ net.eh m`. -/
theorem RsmaIsacNetwork.upperChannel_posSemidef {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) {m : Fin M} (heh : 0 ≤ net.eh m) :
    (net.upperChannel m).PosSemidef := by
  rw [RsmaIsacNetwork.upperChannel_def]
  exact channelUpperMat_posSemidef (net.hes m) heh

/-- Unit-power echo SCNR `echoUnitScnr` for target `k` computed from column `k` of `net.Qr` and
column `k` of `net.Qt`. -/
noncomputable def RsmaIsacNetwork.unitScnr {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (k : Fin K) : ℝ :=
  echoUnitScnr (fun r ↦ net.Qr r k) (fun t ↦ net.Qt t k) net.rcsMeanSq net.noiseVar

theorem RsmaIsacNetwork.unitScnr_def {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (k : Fin K) :
    net.unitScnr k =
      echoUnitScnr (fun r ↦ net.Qr r k) (fun t ↦ net.Qt t k) net.rcsMeanSq net.noiseVar := by rfl

/-- Real `3K × 3K` Fisher information matrix induced by waveform `w` on `net`, evaluated on the
statistical transmit covariance `transmitCov w.Uc w.U`. -/
noncomputable def RsmaIsacNetwork.fim {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (w : WaveformDesign nt M K) :
    Matrix (Fin K ⊕ (Fin K ⊕ Fin K)) (Fin K ⊕ (Fin K ⊕ Fin K)) ℝ :=
  radarFisherInfo net.coherentBlocks net.noiseVar net.Qr net.dQr net.Qt net.dQt
    w.o net.targetGain (transmitCov w.Uc w.U)

theorem RsmaIsacNetwork.fim_def {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) (w : WaveformDesign nt M K) :
    net.fim w =
      radarFisherInfo net.coherentBlocks net.noiseVar net.Qr net.dQr net.Qt net.dQt
        w.o net.targetGain (transmitCov w.Uc w.U) := by rfl

/-- Unconditional positive semidefiniteness of `net.fim w` whenever `0 < net.noiseVar`,
`w.Uc.PosSemidef`, and `∀ m, (w.U m).PosSemidef`. -/
theorem RsmaIsacNetwork.fim_posSemidef {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) {w : WaveformDesign nt M K}
    (hσ : 0 < net.noiseVar) (hUc : w.Uc.PosSemidef) (hU : ∀ m, (w.U m).PosSemidef) :
    (net.fim w).PosSemidef := by
  rw [RsmaIsacNetwork.fim_def]
  exact radarFisherInfo_posSemidef net.coherentBlocks hσ net.Qr net.dQr net.Qt net.dQt
    w.o net.targetGain (transmitCov_posSemidef hUc hU)

/-- Standard basis column matrix `e_i` of size `|ι| × 1` over `ℝ`. -/
def stdBasisCol {ι : Type*} [DecidableEq ι] (i : ι) : Matrix ι (Fin 1) ℝ :=
  Matrix.of fun j (_ : Fin 1) ↦ Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j

@[simp]
theorem stdBasisCol_apply {ι : Type*} [DecidableEq ι] (i j : ι) (k : Fin 1) :
    stdBasisCol i j k = Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j := by rfl

/-- First-order concave tangent majorant at `(x₀, y₀)` for the geometric mean `√(x * y)`:
`√(x₀ y₀) + (x - x₀) √(x₀⁻¹ y₀) / 2 + (y - y₀) √(x₀ y₀⁻¹) / 2`. -/
noncomputable def geomMeanTangent (x₀ y₀ x y : ℝ) : ℝ :=
  Real.sqrt (x₀ * y₀) +
    ((x - x₀) * Real.sqrt (x₀⁻¹ * y₀)) / 2 +
    ((y - y₀) * Real.sqrt (x₀ * y₀⁻¹)) / 2

theorem geomMeanTangent_def (x₀ y₀ x y : ℝ) :
    geomMeanTangent x₀ y₀ x y =
      Real.sqrt (x₀ * y₀) +
        ((x - x₀) * Real.sqrt (x₀⁻¹ * y₀)) / 2 +
        ((y - y₀) * Real.sqrt (x₀ * y₀⁻¹)) / 2 := by rfl

/-- Total transmit power `Re Tr(U_c) + ∑ m, Re Tr(U_m)` in matrix-lifted form. -/
def totalTransmitPower {nt M K : ℕ} (w : WaveformDesign nt M K) : ℝ :=
  w.Uc.trace.re + ∑ m : Fin M, (w.U m).trace.re

theorem totalTransmitPower_def {nt M K : ℕ} (w : WaveformDesign nt M K) :
    totalTransmitPower w = w.Uc.trace.re + ∑ m : Fin M, (w.U m).trace.re := by rfl

/-- Real trace of `transmitCov w.Uc w.U` equals `totalTransmitPower w`. -/
theorem re_trace_transmitCov_eq_totalTransmitPower {nt M K : ℕ} (w : WaveformDesign nt M K) :
    (transmitCov w.Uc w.U).trace.re = totalTransmitPower w := by
  rw [re_trace_transmitCov, totalTransmitPower_def]

/-- Total transmit power equals `∑ i, ‖u_c i‖^2 + ∑ m, ∑ i, ‖u_m i‖^2` on rank-one outer
products. -/
theorem totalTransmitPower_rankOne {nt M K : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (rc : Fin M → ℝ) (o : Fin K → ℝ) :
    totalTransmitPower ⟨rankOneHermitian uc, fun m ↦ rankOneHermitian (u m), rc, o⟩ =
      (∑ i : Fin nt, ‖uc i‖ ^ 2) + ∑ m : Fin M, ∑ i : Fin nt, ‖u m i‖ ^ 2 := by
  simp only [totalTransmitPower_def, re_trace_rankOneHermitian]

/-- Worst-case total communication rate `r_{c,m} + robustPrivateRate` of user `m`. -/
noncomputable def userTotalRate {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) (m : Fin M) : ℝ :=
  w.rc m + robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m

theorem userTotalRate_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) (m : Fin M) :
    userTotalRate net w m =
      w.rc m +
        robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m := by rfl

/-- Exact-CSI total communication rate `r_{c,m} + privateRateMat (h_m h_mᴴ)` of user `m` on channel
realization `h`. -/
noncomputable def nominalUserTotalRate {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) (m : Fin M) : ℝ :=
  w.rc m + privateRateMat (rankOneHermitian (h m)) w.U net.noiseVar m

theorem nominalUserTotalRate_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) (m : Fin M) :
    nominalUserTotalRate net h w m =
      w.rc m + privateRateMat (rankOneHermitian (h m)) w.U net.noiseVar m := by rfl

/-- Sum of `nominalUserTotalRate` across all users equals `sumRateMat`. -/
theorem sum_nominalUserTotalRate_eq_sumRateMat {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) :
    (∑ m : Fin M, nominalUserTotalRate net h w m) =
      sumRateMat (fun m ↦ rankOneHermitian (h m)) w.U w.rc net.noiseVar := by
  simp only [nominalUserTotalRate_def, sumRateMat_def]

/-- Trace of the Cramér-Rao bound matrix `Tr((net.fim w)⁻¹)`. -/
noncomputable def crbTrace {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) : ℝ :=
  (crbMatrix (net.fim w)).trace

theorem crbTrace_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) :
    crbTrace net w = (crbMatrix (net.fim w)).trace := by rfl

/-- Worst-case minimum user communication rate `min_m userTotalRate net w m` across `M > 0`
users. -/
noncomputable def minUserRate {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (userTotalRate net w)

theorem minUserRate_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) :
    minUserRate net w = Finset.univ.inf' Finset.univ_nonempty (userTotalRate net w) := by rfl

/-- Exact-CSI minimum user communication rate across `M > 0` users on channel realization `h`. -/
noncomputable def nominalMinUserRate {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (nominalUserTotalRate net h w)

theorem nominalMinUserRate_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) :
    nominalMinUserRate net h w =
      Finset.univ.inf' Finset.univ_nonempty (nominalUserTotalRate net h w) := by rfl

/-! ### Feasibility Predicates and Pareto Efficiency for Formulations P1–P4 -/

/-- Exact-CSI nominal feasibility of waveform `w` on channel realization `h : Fin M → Fin nt → ℂ`,
requiring rank-at-most-one positive semidefinite beamformer covariances, positive-definite FIM,
common/private rate thresholds, total power budget, nonnegative sensing weights, and pairwise echo
SCNR fairness. -/
def IsP1NominalFeasible {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) : Prop :=
  w.Uc.PosSemidef ∧ w.Uc.rank ≤ 1 ∧
  (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank ≤ 1) ∧
  (net.fim w).PosDef ∧
  (∀ m, ∑ j : Fin M, w.rc j ≤
    commonRateMat (rankOneHermitian (h m)) w.Uc w.U net.noiseVar) ∧
  (∀ m, net.commonRateThresh ≤
    commonRateMat (rankOneHermitian (h m)) w.Uc w.U net.noiseVar) ∧
  (∀ m, net.privateRateThresh ≤
    privateRateMat (rankOneHermitian (h m)) w.U net.noiseVar m) ∧
  totalTransmitPower w ≤ net.maxPower ∧
  (∀ k, 0 ≤ w.o k) ∧
  (∀ i j, |w.o i * net.unitScnr i - w.o j * net.unitScnr j| ≤ net.scnrTol)

theorem isP1NominalFeasible_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (h : Fin M → Fin nt → ℂ) (w : WaveformDesign nt M K) :
    IsP1NominalFeasible net h w ↔
      w.Uc.PosSemidef ∧ w.Uc.rank ≤ 1 ∧
      (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank ≤ 1) ∧
      (net.fim w).PosDef ∧
      (∀ m, ∑ j : Fin M, w.rc j ≤
        commonRateMat (rankOneHermitian (h m)) w.Uc w.U net.noiseVar) ∧
      (∀ m, net.commonRateThresh ≤
        commonRateMat (rankOneHermitian (h m)) w.Uc w.U net.noiseVar) ∧
      (∀ m, net.privateRateThresh ≤
        privateRateMat (rankOneHermitian (h m)) w.U net.noiseVar m) ∧
      totalTransmitPower w ≤ net.maxPower ∧
      (∀ k, 0 ≤ w.o k) ∧
      (∀ i j, |w.o i * net.unitScnr i - w.o j * net.unitScnr j| ≤ net.scnrTol) := by rfl

/-- Worst-case robust feasibility of waveform `w` under bounded CSI uncertainty, evaluating signal
numerators on `net.lowerChannel m` (guarded nonnegative) and interference denominators on
`net.upperChannel m`. -/
def IsP1Feasible {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) : Prop :=
  w.Uc.PosSemidef ∧ w.Uc.rank ≤ 1 ∧
  (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank ≤ 1) ∧
  (net.fim w).PosDef ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
  (∀ m, ∑ j : Fin M, w.rc j ≤
    robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar) ∧
  (∀ m, net.commonRateThresh ≤
    robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar) ∧
  (∀ m, net.privateRateThresh ≤
    robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m) ∧
  totalTransmitPower w ≤ net.maxPower ∧
  (∀ k, 0 ≤ w.o k) ∧
  (∀ i j, |w.o i * net.unitScnr i - w.o j * net.unitScnr j| ≤ net.scnrTol)

theorem isP1Feasible_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (w : WaveformDesign nt M K) :
    IsP1Feasible net w ↔
      w.Uc.PosSemidef ∧ w.Uc.rank ≤ 1 ∧
      (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank ≤ 1) ∧
      (net.fim w).PosDef ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
      (∀ m, ∑ j : Fin M, w.rc j ≤
        robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar) ∧
      (∀ m, net.commonRateThresh ≤
        robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar) ∧
      (∀ m, net.privateRateThresh ≤
        robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m) ∧
      totalTransmitPower w ≤ net.maxPower ∧
      (∀ k, 0 ≤ w.o k) ∧
      (∀ i j, |w.o i * net.unitScnr i - w.o j * net.unitScnr j| ≤ net.scnrTol) := by rfl

/-- Two-criterion cost vector `![crbTrace net w, -minUserRate net w]` jointly minimized in the
multi-objective ISAC problem. -/
noncomputable def p1Objective {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) : Fin 2 → ℝ :=
  ![crbTrace net w, -minUserRate net w]

theorem p1Objective_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) :
    p1Objective net w = ![crbTrace net w, -minUserRate net w] := by rfl

@[simp]
theorem p1Objective_zero {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) :
    p1Objective net w 0 = crbTrace net w := by rfl

@[simp]
theorem p1Objective_one {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) :
    p1Objective net w 1 = -minUserRate net w := by rfl

/-- Pareto efficiency of waveform `w` for `p1Objective` over `{u | IsP1Feasible net u}` via
`Multiobjective.IsEfficient`. -/
def IsP1ParetoEfficient {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) : Prop :=
  Multiobjective.IsEfficient {u | IsP1Feasible net u} (p1Objective net) w

theorem isP1ParetoEfficient_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) :
    IsP1ParetoEfficient net w ↔
      Multiobjective.IsEfficient {u | IsP1Feasible net u} (p1Objective net) w := by rfl

/-- Chebyshev epigraph feasibility of `(w, a)` bounding both `weightSensing * crbTrace net w ≤ a`
and `-weightComm * minUserRate net w ≤ a`. -/
def IsP2Feasible {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) (a : ℝ) : Prop :=
  IsP1Feasible net w ∧
  net.weightSensing * crbTrace net w ≤ a ∧
  -net.weightComm * minUserRate net w ≤ a

theorem isP2Feasible_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K) [NeZero M]
    (w : WaveformDesign nt M K) (a : ℝ) :
    IsP2Feasible net w a ↔
      IsP1Feasible net w ∧
      net.weightSensing * crbTrace net w ≤ a ∧
      -net.weightComm * minUserRate net w ≤ a := by rfl

/-- Fixed-anchor SCA feasibility with Schur-complement LMI CRB bounds, concave geometric-mean
tangent majorants on `(net.lowerChannel, net.upperChannel)`, SCNR power intervals, and exact
`rank = 1` constraints on `w.Uc` and `w.U m`. -/
def IsP3FixedFeasible {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M) (w : WaveformDesign nt M K) (s : P3Slack M K) (a : ℝ) : Prop :=
  w.Uc.PosSemidef ∧ w.Uc.rank = 1 ∧
  (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank = 1) ∧
  (net.fim w).PosDef ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
  net.weightSensing * (∑ i, s.v i) ≤ a ∧
  -net.weightComm * minUserRate net w ≤ a ∧
  totalTransmitPower w ≤ net.maxPower ∧
  (∀ i,
    (Matrix.fromBlocks (net.fim w) (stdBasisCol i)
      (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ s.v i)).PosSemidef) ∧
  (∀ m, 0 < anchor.c1₀ m ∧ 0 < anchor.c2₀ m ∧
    0 < anchor.c3₀ m ∧ 0 < anchor.c4₀ m ∧
    0 < anchor.c5₀ m ∧ 0 < anchor.c6₀ m) ∧
  (∀ m, 0 ≤ s.c1 m ∧ 0 < s.c2 m ∧
    (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤ s.c1 m ∧
    (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c2 m ∧
    geomMeanTangent (anchor.c1₀ m) (anchor.c2₀ m) (s.c1 m) (s.c2 m) ≤
      Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
  (∀ m, 0 ≤ s.c3 m ∧ 0 < s.c4 m ∧
    (2 : ℝ) ^ net.commonRateThresh - 1 ≤ s.c3 m ∧
    (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c4 m ∧
    geomMeanTangent (anchor.c3₀ m) (anchor.c4₀ m) (s.c3 m) (s.c4 m) ≤
      Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
  (∀ m, 0 ≤ s.c5 m ∧ 0 < s.c6 m ∧
    (2 : ℝ) ^ net.privateRateThresh - 1 ≤ s.c5 m ∧
    (∑ j ∈ Finset.univ.erase m, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c6 m ∧
    geomMeanTangent (anchor.c5₀ m) (anchor.c6₀ m) (s.c5 m) (s.c6 m) ≤
      Real.sqrt ((net.lowerChannel m * w.U m).trace.re)) ∧
  (∀ k, 0 ≤ w.o k) ∧
  (let scnrMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ w.o k * net.unitScnr k)
   ∀ k, scnrMin / net.unitScnr k ≤ w.o k ∧
     w.o k ≤ (scnrMin + net.scnrTol) / net.unitScnr k)

theorem isP3FixedFeasible_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M) (w : WaveformDesign nt M K) (s : P3Slack M K) (a : ℝ) :
    IsP3FixedFeasible net anchor w s a ↔
      w.Uc.PosSemidef ∧ w.Uc.rank = 1 ∧
      (∀ m, (w.U m).PosSemidef ∧ (w.U m).rank = 1) ∧
      (net.fim w).PosDef ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
      net.weightSensing * (∑ i, s.v i) ≤ a ∧
      -net.weightComm * minUserRate net w ≤ a ∧
      totalTransmitPower w ≤ net.maxPower ∧
      (∀ i,
        (Matrix.fromBlocks (net.fim w) (stdBasisCol i)
          (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ s.v i)).PosSemidef) ∧
      (∀ m, 0 < anchor.c1₀ m ∧ 0 < anchor.c2₀ m ∧
        0 < anchor.c3₀ m ∧ 0 < anchor.c4₀ m ∧
        0 < anchor.c5₀ m ∧ 0 < anchor.c6₀ m) ∧
      (∀ m, 0 ≤ s.c1 m ∧ 0 < s.c2 m ∧
        (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤ s.c1 m ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c2 m ∧
        geomMeanTangent (anchor.c1₀ m) (anchor.c2₀ m) (s.c1 m) (s.c2 m) ≤
          Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
      (∀ m, 0 ≤ s.c3 m ∧ 0 < s.c4 m ∧
        (2 : ℝ) ^ net.commonRateThresh - 1 ≤ s.c3 m ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c4 m ∧
        geomMeanTangent (anchor.c3₀ m) (anchor.c4₀ m) (s.c3 m) (s.c4 m) ≤
          Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
      (∀ m, 0 ≤ s.c5 m ∧ 0 < s.c6 m ∧
        (2 : ℝ) ^ net.privateRateThresh - 1 ≤ s.c5 m ∧
        (∑ j ∈ Finset.univ.erase m, (net.upperChannel m * w.U j).trace.re) +
          net.noiseVar ≤ s.c6 m ∧
        geomMeanTangent (anchor.c5₀ m) (anchor.c6₀ m) (s.c5 m) (s.c6 m) ≤
          Real.sqrt ((net.lowerChannel m * w.U m).trace.re)) ∧
      (∀ k, 0 ≤ w.o k) ∧
      (let scnrMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ w.o k * net.unitScnr k)
       ∀ k, scnrMin / net.unitScnr k ≤ w.o k ∧
         w.o k ≤ (scnrMin + net.scnrTol) / net.unitScnr k) := by rfl

/-- Normalized Hermitian rank-one penalty functional `Re Tr(U) - Re Tr((v₀ v₀ᴴ) U)`. -/
noncomputable def rankOnePenaltyTerm {nt : ℕ} (v₀ : Fin nt → ℂ)
    (U : Matrix (Fin nt) (Fin nt) ℂ) : ℝ :=
  U.trace.re - (rankOneHermitian v₀ * U).trace.re

theorem rankOnePenaltyTerm_def {nt : ℕ} (v₀ : Fin nt → ℂ)
    (U : Matrix (Fin nt) (Fin nt) ℂ) :
    rankOnePenaltyTerm v₀ U = U.trace.re - (rankOneHermitian v₀ * U).trace.re := by rfl

/-- Penalized sensing CRB epigraph left-hand side combining `weightSensing * ∑ v_i` with rank-one
penalties on `w.Uc` and `w.U m`. -/
noncomputable def p4LeftHandSide {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (vc : Fin nt → ℂ) (vm : Fin M → Fin nt → ℂ)
    (ξc : ℝ) (ξm : Fin M → ℝ) (w : WaveformDesign nt M K) (s : P3Slack M K) : ℝ :=
  net.weightSensing * (∑ i, s.v i) +
    ξc * rankOnePenaltyTerm vc w.Uc +
    ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m)

theorem p4LeftHandSide_def {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    (vc : Fin nt → ℂ) (vm : Fin M → Fin nt → ℂ)
    (ξc : ℝ) (ξm : Fin M → ℝ) (w : WaveformDesign nt M K) (s : P3Slack M K) :
    p4LeftHandSide net vc vm ξc ξm w s =
      net.weightSensing * (∑ i, s.v i) +
        ξc * rankOnePenaltyTerm vc w.Uc +
        ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m) := by rfl

/-- Rank-relaxed convexified penalty problem feasibility, dropping `rank = 1` on `w.Uc` and
`w.U m` while enforcing `p4LeftHandSide net vc vm ξc ξm w s ≤ a`. -/
def IsP4Feasible {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    (vc : Fin nt → ℂ) (vm : Fin M → Fin nt → ℂ)
    (ξc : ℝ) (ξm : Fin M → ℝ)
    (w : WaveformDesign nt M K) (s : P3Slack M K) (a : ℝ) : Prop :=
  w.Uc.PosSemidef ∧
  (∀ m, (w.U m).PosSemidef) ∧
  (net.fim w).PosDef ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
  (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
  p4LeftHandSide net vc vm ξc ξm w s ≤ a ∧
  -net.weightComm * minUserRate net w ≤ a ∧
  totalTransmitPower w ≤ net.maxPower ∧
  (∀ i,
    (Matrix.fromBlocks (net.fim w) (stdBasisCol i)
      (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ s.v i)).PosSemidef) ∧
  (∀ m, 0 < anchor.c1₀ m ∧ 0 < anchor.c2₀ m ∧
    0 < anchor.c3₀ m ∧ 0 < anchor.c4₀ m ∧
    0 < anchor.c5₀ m ∧ 0 < anchor.c6₀ m) ∧
  (∀ m, 0 ≤ s.c1 m ∧ 0 < s.c2 m ∧
    (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤ s.c1 m ∧
    (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c2 m ∧
    geomMeanTangent (anchor.c1₀ m) (anchor.c2₀ m) (s.c1 m) (s.c2 m) ≤
      Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
  (∀ m, 0 ≤ s.c3 m ∧ 0 < s.c4 m ∧
    (2 : ℝ) ^ net.commonRateThresh - 1 ≤ s.c3 m ∧
    (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c4 m ∧
    geomMeanTangent (anchor.c3₀ m) (anchor.c4₀ m) (s.c3 m) (s.c4 m) ≤
      Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
  (∀ m, 0 ≤ s.c5 m ∧ 0 < s.c6 m ∧
    (2 : ℝ) ^ net.privateRateThresh - 1 ≤ s.c5 m ∧
    (∑ j ∈ Finset.univ.erase m, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c6 m ∧
    geomMeanTangent (anchor.c5₀ m) (anchor.c6₀ m) (s.c5 m) (s.c6 m) ≤
      Real.sqrt ((net.lowerChannel m * w.U m).trace.re)) ∧
  (∀ k, 0 ≤ w.o k) ∧
  (let scnrMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ w.o k * net.unitScnr k)
   ∀ k, scnrMin / net.unitScnr k ≤ w.o k ∧
     w.o k ≤ (scnrMin + net.scnrTol) / net.unitScnr k)

theorem isP4Feasible_iff {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    (vc : Fin nt → ℂ) (vm : Fin M → Fin nt → ℂ)
    (ξc : ℝ) (ξm : Fin M → ℝ)
    (w : WaveformDesign nt M K) (s : P3Slack M K) (a : ℝ) :
    IsP4Feasible net anchor vc vm ξc ξm w s a ↔
      w.Uc.PosSemidef ∧
      (∀ m, (w.U m).PosSemidef) ∧
      (net.fim w).PosDef ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.Uc).trace.re) ∧
      (∀ m, 0 ≤ (net.lowerChannel m * w.U m).trace.re) ∧
      p4LeftHandSide net vc vm ξc ξm w s ≤ a ∧
      -net.weightComm * minUserRate net w ≤ a ∧
      totalTransmitPower w ≤ net.maxPower ∧
      (∀ i,
        (Matrix.fromBlocks (net.fim w) (stdBasisCol i)
          (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ s.v i)).PosSemidef) ∧
      (∀ m, 0 < anchor.c1₀ m ∧ 0 < anchor.c2₀ m ∧
        0 < anchor.c3₀ m ∧ 0 < anchor.c4₀ m ∧
        0 < anchor.c5₀ m ∧ 0 < anchor.c6₀ m) ∧
      (∀ m, 0 ≤ s.c1 m ∧ 0 < s.c2 m ∧
        (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤ s.c1 m ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c2 m ∧
        geomMeanTangent (anchor.c1₀ m) (anchor.c2₀ m) (s.c1 m) (s.c2 m) ≤
          Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
      (∀ m, 0 ≤ s.c3 m ∧ 0 < s.c4 m ∧
        (2 : ℝ) ^ net.commonRateThresh - 1 ≤ s.c3 m ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ s.c4 m ∧
        geomMeanTangent (anchor.c3₀ m) (anchor.c4₀ m) (s.c3 m) (s.c4 m) ≤
          Real.sqrt ((net.lowerChannel m * w.Uc).trace.re)) ∧
      (∀ m, 0 ≤ s.c5 m ∧ 0 < s.c6 m ∧
        (2 : ℝ) ^ net.privateRateThresh - 1 ≤ s.c5 m ∧
        (∑ j ∈ Finset.univ.erase m, (net.upperChannel m * w.U j).trace.re) +
          net.noiseVar ≤ s.c6 m ∧
        geomMeanTangent (anchor.c5₀ m) (anchor.c6₀ m) (s.c5 m) (s.c6 m) ≤
          Real.sqrt ((net.lowerChannel m * w.U m).trace.re)) ∧
      (∀ k, 0 ≤ w.o k) ∧
      (let scnrMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ w.o k * net.unitScnr k)
       ∀ k, scnrMin / net.unitScnr k ≤ w.o k ∧
         w.o k ≤ (scnrMin + net.scnrTol) / net.unitScnr k) := by rfl

/-! ### Weak Pareto Efficiency of Chebyshev Epigraph Scalarization -/

/-- Minimizing the weighted Chebyshev maximum objective over `{w | IsP1Feasible net w}` with
strictly positive weights `0 < weightSensing` and `0 < weightComm` yields a weakly Pareto-efficient
waveform (`Multiobjective.IsWeaklyEfficient`). -/
theorem p2_weakly_efficient_of_isMinOn {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] (hlam1 : 0 < net.weightSensing) (hlam2 : 0 < net.weightComm)
    {wStar : WaveformDesign nt M K} (hwStar : IsP1Feasible net wStar)
    (hmin : IsMinOn
      (fun w ↦ max (net.weightSensing * crbTrace net w) (-net.weightComm * minUserRate net w))
      {w | IsP1Feasible net w} wStar) :
    Multiobjective.IsWeaklyEfficient {w | IsP1Feasible net w} (p1Objective net) wStar := by
  refine ⟨hwStar, fun w hw hdom ↦ ?_⟩
  have h0 : crbTrace net w < crbTrace net wStar := by
    simpa using hdom 0
  have h1 : -minUserRate net w < -minUserRate net wStar := by
    simpa using hdom 1
  have hm0 : net.weightSensing * crbTrace net w < net.weightSensing * crbTrace net wStar :=
    mul_lt_mul_of_pos_left h0 hlam1
  have hm1 : -net.weightComm * minUserRate net w < -net.weightComm * minUserRate net wStar := by
    have hmul : net.weightComm * (-minUserRate net w) < net.weightComm * (-minUserRate net wStar) :=
      mul_lt_mul_of_pos_left h1 hlam2
    linarith
  have hmax : max (net.weightSensing * crbTrace net w) (-net.weightComm * minUserRate net w) <
      max (net.weightSensing * crbTrace net wStar) (-net.weightComm * minUserRate net wStar) :=
    max_lt_iff.mpr ⟨lt_of_lt_of_le hm0 (le_max_left _ _),
      lt_of_lt_of_le hm1 (le_max_right _ _)⟩
  exact not_lt_of_ge (hmin hw) hmax

/-- Direct epigraph scalarization theorem under normalized simplex weights
`weightSensing + weightComm = 1` with `0 < weightSensing` and `weightSensing < 1`: if
`(wStar, aStar)` minimizes the auxiliary upper bound `a` over all `(w, a)` satisfying
`IsP2Feasible net w a`, then `aStar` attains the exact Chebyshev maximum and `wStar` is weakly
Pareto efficient. -/
theorem p2_epigraph_min_weakly_efficient {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] (hsum : net.weightSensing + net.weightComm = 1)
    (hlam1 : 0 < net.weightSensing) (hlam1_lt : net.weightSensing < 1)
    {wStar : WaveformDesign nt M K} {aStar : ℝ}
    (hfeas : IsP2Feasible net wStar aStar)
    (hmin : ∀ w a, IsP2Feasible net w a → aStar ≤ a) :
    aStar = max (net.weightSensing * crbTrace net wStar)
        (-net.weightComm * minUserRate net wStar) ∧
      Multiobjective.IsWeaklyEfficient {w | IsP1Feasible net w} (p1Objective net) wStar := by
  have hlam2 : 0 < net.weightComm := by linarith
  rcases hfeas with ⟨hwStar, hc1, hc2⟩
  have hge : max (net.weightSensing * crbTrace net wStar)
      (-net.weightComm * minUserRate net wStar) ≤ aStar := max_le hc1 hc2
  have hle : aStar ≤ max (net.weightSensing * crbTrace net wStar)
      (-net.weightComm * minUserRate net wStar) :=
    hmin wStar _ ⟨hwStar, le_max_left _ _, le_max_right _ _⟩
  have ha_eq : aStar = max (net.weightSensing * crbTrace net wStar)
      (-net.weightComm * minUserRate net wStar) := le_antisymm hle hge
  refine ⟨ha_eq, p2_weakly_efficient_of_isMinOn net hlam1 hlam2 hwStar ?_⟩
  intro w hw
  dsimp only
  rw [← ha_eq]
  exact hmin w _ ⟨hw, le_max_left _ _, le_max_right _ _⟩

/-! ### Schur Complement LMI Characterization of CRB Diagonal Entries -/

/-- The `i`-th diagonal entry of `F⁻¹` equals the `(0, 0)` entry of
`Matrix.quadOverLin (stdBasisCol i) F`. -/
theorem crb_diag_eq_quadOverLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (i : ι) :
    F⁻¹ i i = Matrix.quadOverLin (stdBasisCol i) F 0 0 := by
  rw [Matrix.quadOverLin_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, stdBasisCol_apply, Matrix.conjTranspose_apply, star_trivial]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Schur-complement LMI equivalence `(fromBlocks F e_i e_iᵀ [v]).PosSemidef ↔ F⁻¹ i i ≤ v` for
positive definite `F`. -/
theorem schur_lmi_iff_crb_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.PosDef) (i : ι) (v : ℝ) :
    (Matrix.fromBlocks F (stdBasisCol i)
      (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ v)).PosSemidef ↔
      F⁻¹ i i ≤ v := by
  have hT : (stdBasisCol i)ᴴ = (stdBasisCol i)ᵀ := by
    ext j k
    simp
  rw [← hT, hF.posSemidef_fromBlocks_iff_quadOverLin_le, Matrix.le_iff]
  constructor
  · intro h
    have h00 := h.diag_nonneg (i := (0 : Fin 1))
    have hsub : ((Matrix.of (fun (_ _ : Fin 1) ↦ v)) -
        Matrix.quadOverLin (stdBasisCol i) F) 0 0 =
        v - F⁻¹ i i := by
      simp [crb_diag_eq_quadOverLin F i]
    rw [hsub] at h00
    linarith
  · intro hv
    have hIsSymm : ((Matrix.of (fun (_ _ : Fin 1) ↦ v)) -
        Matrix.quadOverLin (stdBasisCol i) F).IsSymm := by
      ext j k
      fin_cases j; fin_cases k; rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hIsSymm ?_
    intro x
    have hsub : ((Matrix.of (fun (_ _ : Fin 1) ↦ v)) -
        Matrix.quadOverLin (stdBasisCol i) F) 0 0 =
        v - F⁻¹ i i := by
      simp [crb_diag_eq_quadOverLin F i]
    have hquad :
        (star x ⬝ᵥ
          ((Matrix.of (fun (_ _ : Fin 1) ↦ v)) -
            Matrix.quadOverLin (stdBasisCol i) F) *ᵥ x) =
        x 0 * (v - F⁻¹ i i) * x 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, star_trivial, hsub]
      ring
    rw [hquad]
    have hx : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    nlinarith

/-- Equivalence between `lam1 * Tr(F⁻¹) ≤ a` and the existence of Schur-complement LMI slack
variables `v` satisfying `lam1 * ∑ i, v i ≤ a` when `0 < lam1` and `F.PosDef`. -/
theorem sum_le_iff_exists_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.PosDef) {lam1 a : ℝ} (hlam1 : 0 < lam1) :
    lam1 * F⁻¹.trace ≤ a ↔
      ∃ v : ι → ℝ,
        (∀ i,
          (Matrix.fromBlocks F (stdBasisCol i)
            (stdBasisCol i)ᵀ (Matrix.of fun _ _ ↦ v i)).PosSemidef) ∧
        lam1 * (∑ i, v i) ≤ a := by
  constructor
  · intro ha
    refine ⟨fun i ↦ F⁻¹ i i, fun i ↦ (schur_lmi_iff_crb_diag_le hF i (F⁻¹ i i)).mpr le_rfl, ?_⟩
    simpa [Matrix.trace, Matrix.diag_apply] using ha
  · rintro ⟨v, hv, ha⟩
    have hvle : ∀ i, F⁻¹ i i ≤ v i := fun i ↦ (schur_lmi_iff_crb_diag_le hF i (v i)).mp (hv i)
    have hsum : F⁻¹.trace ≤ ∑ i, v i := by
      simpa [Matrix.trace, Matrix.diag_apply] using Finset.sum_le_sum fun i _ ↦ hvle i
    exact (mul_le_mul_of_nonneg_left hsum hlam1.le).trans ha

/-! ### SINR-to-Bilinear Epigraph Equivalences -/

/-- Exact equivalence between `r ≤ log₂(1 + A / B)` (for `0 ≤ A`, `0 < B`) and the bilinear
decomposition `∃ c₁ c₂, 0 ≤ c₁ ∧ 0 < c₂ ∧ 2^r - 1 ≤ c₁ ∧ B ≤ c₂ ∧ c₁ * c₂ ≤ A`, valid for arbitrary
real `r` (positive, zero, or negative). -/
theorem logb_two_sinr_ge_iff_bilinear_nonneg {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    r ≤ Real.logb 2 (1 + A / B) ↔
      ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 < c₂ ∧
        (2 : ℝ) ^ r - 1 ≤ c₁ ∧ B ≤ c₂ ∧ c₁ * c₂ ≤ A := by
  have h1AB : 0 < 1 + A / B := by positivity
  have hlog : r ≤ Real.logb 2 (1 + A / B) ↔ (2 : ℝ) ^ r - 1 ≤ A / B := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) h1AB]
    constructor <;> intro h <;> linarith
  rw [hlog, le_div_iff₀ hB]
  constructor
  · intro hr
    by_cases hnn : 0 ≤ (2 : ℝ) ^ r - 1
    · exact ⟨(2 : ℝ) ^ r - 1, B, hnn, hB, le_rfl, le_rfl, hr⟩
    · refine ⟨0, B, le_rfl, hB, ?_, le_rfl, by simpa using hA⟩
      linarith
  · rintro ⟨c₁, c₂, hc₁, hc₂, h1, h2, hmul⟩
    have hprod : ((2 : ℝ) ^ r - 1) * B ≤ c₁ * c₂ := by
      calc
        ((2 : ℝ) ^ r - 1) * B ≤ c₁ * B := mul_le_mul_of_nonneg_right h1 hB.le
        _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_left h2 hc₁
    exact hprod.trans hmul

/-- When `0 < r` (`1 < 2^r`), the bilinear auxiliary variable `c₁` is strictly positive. -/
theorem logb_two_sinr_ge_iff_bilinear_pos {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hr_pos : 0 < r) :
    r ≤ Real.logb 2 (1 + A / B) ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        (2 : ℝ) ^ r - 1 ≤ c₁ ∧ B ≤ c₂ ∧ c₁ * c₂ ≤ A := by
  have hpow : 1 < (2 : ℝ) ^ r := by
    simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hr_pos
  have hsub : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr hpow
  constructor
  · intro h
    obtain ⟨c₁, c₂, _, hc₂, h1, h2, hmul⟩ := (logb_two_sinr_ge_iff_bilinear_nonneg hA hB).mp h
    exact ⟨c₁, c₂, lt_of_lt_of_le hsub h1, hc₂, h1, h2, hmul⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, h1, h2, hmul⟩
    exact (logb_two_sinr_ge_iff_bilinear_nonneg hA hB).mpr
      ⟨c₁, c₂, hc₁.le, hc₂, h1, h2, hmul⟩

/-- Bilinear epigraph characterization of `r ≤ robustCommonRate Hmin Hmax Uc U σSq` for any real
target `r` whenever `0 ≤ Re Tr(Hmin Uc)`, `Hmax.PosSemidef`, `∀ j, (U j).PosSemidef`, and
`0 < σSq`. -/
theorem robustCommonRate_ge_iff_bilinear_nonneg {nt M : ℕ}
    {Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ}
    (hA : 0 ≤ (Hmin * Uc).trace.re) (hHmax : Hmax.PosSemidef)
    (hU : ∀ j, (U j).PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) (r : ℝ) :
    r ≤ robustCommonRate Hmin Hmax Uc U σSq ↔
      ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 < c₂ ∧
        (2 : ℝ) ^ r - 1 ≤ c₁ ∧
        (∑ j : Fin M, (Hmax * U j).trace.re) + σSq ≤ c₂ ∧
        Real.sqrt (c₁ * c₂) ≤ Real.sqrt ((Hmin * Uc).trace.re) := by
  have hsum : 0 ≤ ∑ j : Fin M, (Hmax * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦ re_trace_posSemidef_mul_nonneg hHmax (hU j)
  have hB : 0 < (∑ j : Fin M, (Hmax * U j).trace.re) + σSq := by linarith
  rw [robustCommonRate_def, robustCommonSinr_def, logb_two_sinr_ge_iff_bilinear_nonneg hA hB]
  refine exists₂_congr fun c₁ c₂ ↦ ?_
  constructor
  · rintro ⟨hc1, hc2, h1, h2, hmul⟩
    exact ⟨hc1, hc2, h1, h2, Real.sqrt_le_sqrt hmul⟩
  · rintro ⟨hc1, hc2, h1, h2, hsq⟩
    have hmul : c₁ * c₂ ≤ (Hmin * Uc).trace.re := by
      have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
      rwa [Real.mul_self_sqrt (mul_nonneg hc1 hc2.le), Real.mul_self_sqrt hA] at hsq'
    exact ⟨hc1, hc2, h1, h2, hmul⟩

/-- Bilinear epigraph characterization of `Ic ≤ robustCommonRate Hmin Hmax Uc U σSq` with strictly
positive `(c₃, c₄)` when `0 < Ic`. -/
theorem robustCommonRate_ge_iff_bilinear_pos {nt M : ℕ}
    {Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ}
    (hA : 0 ≤ (Hmin * Uc).trace.re) (hHmax : Hmax.PosSemidef)
    (hU : ∀ j, (U j).PosSemidef) {σSq Ic : ℝ} (hσ : 0 < σSq) (hIc : 0 < Ic) :
    Ic ≤ robustCommonRate Hmin Hmax Uc U σSq ↔
      ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
        (2 : ℝ) ^ Ic - 1 ≤ c₃ ∧
        (∑ j : Fin M, (Hmax * U j).trace.re) + σSq ≤ c₄ ∧
        Real.sqrt (c₃ * c₄) ≤ Real.sqrt ((Hmin * Uc).trace.re) := by
  have hsum : 0 ≤ ∑ j : Fin M, (Hmax * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦ re_trace_posSemidef_mul_nonneg hHmax (hU j)
  have hB : 0 < (∑ j : Fin M, (Hmax * U j).trace.re) + σSq := by linarith
  rw [robustCommonRate_def, robustCommonSinr_def, logb_two_sinr_ge_iff_bilinear_pos hA hB hIc]
  refine exists₂_congr fun c₃ c₄ ↦ ?_
  constructor
  · rintro ⟨hc3, hc4, h1, h2, hmul⟩
    exact ⟨hc3, hc4, h1, h2, Real.sqrt_le_sqrt hmul⟩
  · rintro ⟨hc3, hc4, h1, h2, hsq⟩
    have hmul : c₃ * c₄ ≤ (Hmin * Uc).trace.re := by
      have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
      rwa [Real.mul_self_sqrt (mul_nonneg hc3.le hc4.le), Real.mul_self_sqrt hA] at hsq'
    exact ⟨hc3, hc4, h1, h2, hmul⟩

/-- Bilinear epigraph characterization of `Ip ≤ robustPrivateRate Hmin Hmax U σSq m` with strictly
positive `(c₅, c₆)` when `0 < Ip`. -/
theorem robustPrivateRate_ge_iff_bilinear_pos {nt M : ℕ}
    {Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (m : Fin M)
    (hA : 0 ≤ (Hmin * U m).trace.re) (hHmax : Hmax.PosSemidef)
    (hU : ∀ j, (U j).PosSemidef) {σSq Ip : ℝ} (hσ : 0 < σSq) (hIp : 0 < Ip) :
    Ip ≤ robustPrivateRate Hmin Hmax U σSq m ↔
      ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧
        (2 : ℝ) ^ Ip - 1 ≤ c₅ ∧
        (∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq ≤ c₆ ∧
        Real.sqrt (c₅ * c₆) ≤ Real.sqrt ((Hmin * U m).trace.re) := by
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦ re_trace_posSemidef_mul_nonneg hHmax (hU j)
  have hB : 0 < (∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq := by linarith
  rw [robustPrivateRate_def, robustPrivateSinr_def, logb_two_sinr_ge_iff_bilinear_pos hA hB hIp]
  refine exists₂_congr fun c₅ c₆ ↦ ?_
  constructor
  · rintro ⟨hc5, hc6, h1, h2, hmul⟩
    exact ⟨hc5, hc6, h1, h2, Real.sqrt_le_sqrt hmul⟩
  · rintro ⟨hc5, hc6, h1, h2, hsq⟩
    have hmul : c₅ * c₆ ≤ (Hmin * U m).trace.re := by
      have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
      rwa [Real.mul_self_sqrt (mul_nonneg hc5.le hc6.le), Real.mul_self_sqrt hA] at hsq'
    exact ⟨hc5, hc6, h1, h2, hmul⟩

/-! ### Concave Geometric-Mean Tangent Majorant -/

/-- Exact value `geomMeanTangent x₀ y₀ x₀ y₀ = √(x₀ * y₀)` at the expansion point. -/
@[simp]
theorem geomMeanTangent_self (x₀ y₀ : ℝ) :
    geomMeanTangent x₀ y₀ x₀ y₀ = Real.sqrt (x₀ * y₀) := by
  simp [geomMeanTangent_def]

private lemma sqrt_inv_mul_eq_div {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) :
    Real.sqrt (x₀⁻¹ * y₀) = Real.sqrt (x₀ * y₀) / x₀ := by
  have hsq : x₀⁻¹ * y₀ = (x₀ * y₀) * (x₀⁻¹) ^ 2 := by
    field_simp [hx₀.ne']
  rw [hsq, Real.sqrt_mul (mul_nonneg hx₀.le hy₀), Real.sqrt_sq (by positivity), div_eq_mul_inv]

private lemma sqrt_mul_inv_eq_div {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 < y₀) :
    Real.sqrt (x₀ * y₀⁻¹) = Real.sqrt (x₀ * y₀) / y₀ := by
  have hsq : x₀ * y₀⁻¹ = (x₀ * y₀) * (y₀⁻¹) ^ 2 := by
    field_simp [hy₀.ne']
  rw [hsq, Real.sqrt_mul (mul_nonneg hx₀ hy₀.le), Real.sqrt_sq (by positivity), div_eq_mul_inv]

/-- Strict positivity of `geomMeanTangent x₀ y₀ x y` whenever `0 < x₀`, `0 < y₀`, `0 ≤ x`, and
`0 < y`. -/
theorem geomMeanTangent_pos {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : 0 ≤ x) (hy : 0 < y) :
    0 < geomMeanTangent x₀ y₀ x y := by
  rw [geomMeanTangent_def, sqrt_inv_mul_eq_div hx₀ hy₀.le, sqrt_mul_inv_eq_div hx₀.le hy₀]
  have h_rhs :
      Real.sqrt (x₀ * y₀) + (x - x₀) * (Real.sqrt (x₀ * y₀) / x₀) / 2 +
          (y - y₀) * (Real.sqrt (x₀ * y₀) / y₀) / 2 =
        Real.sqrt (x₀ * y₀) * (x / x₀ + y / y₀) / 2 := by
    field_simp [hx₀.ne', hy₀.ne']
    ring
  rw [h_rhs]
  have hsq : 0 < Real.sqrt (x₀ * y₀) := Real.sqrt_pos.mpr (mul_pos hx₀ hy₀)
  have hdivx : 0 ≤ x / x₀ := div_nonneg hx hx₀.le
  have hdivy : 0 < y / y₀ := div_pos hy hy₀
  positivity

/-- Global concave tangent upper bound `√(x * y) ≤ geomMeanTangent x₀ y₀ x y` for `0 < x₀`,
`0 < y₀`, `0 ≤ x`, and `0 ≤ y`. -/
theorem sqrt_mul_le_geomMeanTangent {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ geomMeanTangent x₀ y₀ x y := by
  rw [geomMeanTangent_def, sqrt_inv_mul_eq_div hx₀ hy₀.le, sqrt_mul_inv_eq_div hx₀.le hy₀]
  have h_amgm :
      2 * Real.sqrt ((x / x₀) * (y / y₀)) ≤ x / x₀ + y / y₀ := by
    have hsq : 0 ≤ (Real.sqrt (x / x₀) - Real.sqrt (y / y₀)) ^ 2 := sq_nonneg _
    have hmul :
        Real.sqrt ((x / x₀) * (y / y₀)) = Real.sqrt (x / x₀) * Real.sqrt (y / y₀) :=
      Real.sqrt_mul (div_nonneg hx hx₀.le) (y / y₀)
    have ha : Real.sqrt (x / x₀) ^ 2 = x / x₀ := Real.sq_sqrt (div_nonneg hx hx₀.le)
    have hb : Real.sqrt (y / y₀) ^ 2 = y / y₀ := Real.sq_sqrt (div_nonneg hy hy₀.le)
    nlinarith
  have h_prod : Real.sqrt (x * y) = Real.sqrt (x₀ * y₀) * Real.sqrt ((x / x₀) * (y / y₀)) := by
    rw [← Real.sqrt_mul (mul_nonneg hx₀.le hy₀.le)]
    congr 1
    field_simp [hx₀.ne', hy₀.ne']
  have hscale : 0 ≤ Real.sqrt (x₀ * y₀) := Real.sqrt_nonneg _
  rw [h_prod]
  have h_step :
      Real.sqrt (x₀ * y₀) * (2 * Real.sqrt ((x / x₀) * (y / y₀))) ≤
        Real.sqrt (x₀ * y₀) * (x / x₀ + y / y₀) :=
    mul_le_mul_of_nonneg_left h_amgm hscale
  have h_rhs :
      Real.sqrt (x₀ * y₀) + (x - x₀) * (Real.sqrt (x₀ * y₀) / x₀) / 2 +
          (y - y₀) * (Real.sqrt (x₀ * y₀) / y₀) / 2 =
        Real.sqrt (x₀ * y₀) * (x / x₀ + y / y₀) / 2 := by
    field_simp [hx₀.ne', hy₀.ne']
    ring
  rw [h_rhs]
  linarith

/-- Sum-of-squares residual identity
`geomMeanTangent x₀ y₀ x y - √(x * y) = (√(x₀ y₀) / 2) * (√(x / x₀) - √(y / y₀))^2`. -/
theorem geomMeanTangent_sub_sqrt_eq {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geomMeanTangent x₀ y₀ x y - Real.sqrt (x * y) =
      (Real.sqrt (x₀ * y₀) / 2) * (Real.sqrt (x / x₀) - Real.sqrt (y / y₀)) ^ 2 := by
  rw [geomMeanTangent_def, sqrt_inv_mul_eq_div hx₀ hy₀.le, sqrt_mul_inv_eq_div hx₀.le hy₀]
  have h_prod : Real.sqrt (x * y) =
      Real.sqrt (x₀ * y₀) * (Real.sqrt (x / x₀) * Real.sqrt (y / y₀)) := by
    rw [← Real.sqrt_mul (div_nonneg hx hx₀.le), ← Real.sqrt_mul (mul_nonneg hx₀.le hy₀.le)]
    congr 1
    field_simp [hx₀.ne', hy₀.ne']
  rw [h_prod, sub_sq, Real.sq_sqrt (div_nonneg hx hx₀.le),
    Real.sq_sqrt (div_nonneg hy hy₀.le)]
  field_simp [hx₀.ne', hy₀.ne']
  ring

/-- Soundness of the linearized tangent bound: `geomMeanTangent x₀ y₀ x y ≤ L` implies
`√(x * y) ≤ L` whenever `0 < x₀`, `0 < y₀`, `0 ≤ x`, and `0 ≤ y`. -/
theorem sqrt_mul_le_of_geomMeanTangent_le {x₀ y₀ x y L : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : geomMeanTangent x₀ y₀ x y ≤ L) :
    Real.sqrt (x * y) ≤ L :=
  (sqrt_mul_le_geomMeanTangent hx₀ hy₀ hx hy).trans h

/-- Existential characterization: `√(x * y) ≤ L` (for `0 < x`, `0 < y`) holds if and only if
there exist positive expansion points `0 < x₀`, `0 < y₀` with `geomMeanTangent x₀ y₀ x y ≤ L`. -/
theorem sqrt_mul_le_iff_exists_geomMeanTangent_le {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) ≤ L ↔
      ∃ x₀ y₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ geomMeanTangent x₀ y₀ x y ≤ L := by
  constructor
  · intro h
    refine ⟨x, y, hx, hy, ?_⟩
    simpa [geomMeanTangent_self] using h
  · rintro ⟨x₀, y₀, hx₀, hy₀, h⟩
    exact sqrt_mul_le_of_geomMeanTangent_le hx₀ hy₀ hx.le hy.le h

/-! ### Sensing Echo SCNR Fairness Interval Equivalence -/

/-- Equivalence between pairwise echo SCNR difference bounds `|γ i - γ j| ≤ ρ₀` and the
minimum-SCNR fairness interval `γMin ≤ γ k ∧ γ k ≤ γMin + ρ₀`. -/
theorem scnr_diff_le_iff_interval {K : ℕ} [NeZero K] (γ : Fin K → ℝ) (ρ₀ : ℝ) :
    (∀ i j : Fin K, |γ i - γ j| ≤ ρ₀) ↔
      let γMin := Finset.univ.inf' Finset.univ_nonempty γ
      ∀ k : Fin K, γMin ≤ γ k ∧ γ k ≤ γMin + ρ₀ := by
  dsimp only
  set γMin := Finset.univ.inf' Finset.univ_nonempty γ
  constructor
  · intro h k
    refine ⟨Finset.inf'_le γ (Finset.mem_univ k), ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ
    have hdiff := h k i₀
    have habs : γ k - γ i₀ ≤ ρ₀ := (abs_le.mp hdiff).2
    have hi₀_eq : γMin = γ i₀ := hi₀
    linarith
  · intro h i j
    have hi := h i
    have hj := h j
    rw [abs_le]
    constructor <;> linarith

/-- Equivalence between pairwise echo SCNR fairness `|o i * unitScnr i - o j * unitScnr j| ≤ ρ₀`
and the sensing power allocation interval `γMin / unitScnr k ≤ o k ≤ (γMin + ρ₀) / unitScnr k`
whenever `∀ k, 0 < unitScnr k`. -/
theorem scnr_interval_iff_power_interval {K : ℕ} [NeZero K]
    (o unitScnr : Fin K → ℝ) (hUnit : ∀ k, 0 < unitScnr k) (ρ₀ : ℝ) :
    (∀ i j : Fin K, |o i * unitScnr i - o j * unitScnr j| ≤ ρ₀) ↔
      let γMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ o k * unitScnr k)
      ∀ k : Fin K, γMin / unitScnr k ≤ o k ∧ o k ≤ (γMin + ρ₀) / unitScnr k := by
  dsimp only
  rw [scnr_diff_le_iff_interval (fun k ↦ o k * unitScnr k) ρ₀]
  refine forall_congr' fun k ↦ ?_
  have hk := hUnit k
  rw [div_le_iff₀ hk, le_div_iff₀ hk]

end Papers.arxiv_2504_03361
