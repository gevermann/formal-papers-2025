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

public import Papers.arxiv_2504_03361.MainTheorems

/-!
# Multi-Antenna Imperfect-CSI Feasibility Witness and Formal Source Discrepancy Counterexamples

Provides:

1. **Non-degenerate multi-antenna imperfect-CSI feasibility witness** (`exampleNetwork`,
   `exampleWaveform`, `exampleSlack`, `exampleAnchor`, `exampleBound`, together with
   `exampleNetwork_lowerChannel_not_posSemidef`, `exampleNetwork_fim_eq`,
   `exampleNetwork_fim_posDef`, `witness_p3_feasible`, `witness_p2_feasible`,
   `witness_p1_feasible`, `witness_p4_feasible`, and `witness_p1_nominal_all_errors`):
   constructs a concrete `nt = 2`, `nr = 4`, `M = 2`, `K = 2` RSMA-ISAC network with strictly
   positive CSI estimation error bounds (`eh m = 1 / 10 > 0`, making `channelLowerMat` genuinely
   indefinite), nontrivial complex steering matrices `(Qr, dQr, Qt, dQt)` whose Slepian-Bangs
   `radarFisherInfo` evaluates to `diag(40, 45, 36, 9/2, 36, 9/2)`, positive `echoUnitScnr =
   ![2, 4]`, and rank-one common/private beamformers simultaneously inhabiting all four
   formulations (`IsP1Feasible`, `IsP2Feasible`, `IsP3FixedFeasible`, `IsP4Feasible`) as well as
   `IsP1NominalFeasible` across all channel error realizations `‖her m‖₂ ≤ 1 / 10`.
2. **Formal counterexamples for `README.md#formalization-notes`**
   (`paper_tangent_upper_bound_fails`,
   `geomMeanTangent_strict_at_mismatch`, `theorem1_fixed_anchor_not_equivalent`,
   `paper_fimBlock12_not_posSemidef`, `paper_fimBlock22_transpose_zero_on_ula`,
   `paper_unnormalized_penalty_negative`, `paper_transpose_penalty_mismatch`,
   `csi_lower_bound_strict_on_rankOne`, `echoMeanMatrix_omitting_weights_ne`): machine-checked
   witnesses on genuine domain objects demonstrating each mathematical discrepancy documented in
   `README.md#formalization-notes`.

## Main declarations

- `exampleNetwork`, `exampleWaveform`, `exampleSlack`, `exampleAnchor`, `exampleBound`: Concrete
  `nt = 2, nr = 4, M = 2, K = 2` imperfect-CSI RSMA-ISAC instance.
- `exampleNetwork_lowerChannel_not_posSemidef`, `exampleNetwork_fim_eq`,
  `exampleNetwork_fim_posDef`: Indefiniteness of `channelLowerMat` for `eh > 0` and exact `6 × 6`
  diagonal Slepian-Bangs FIM evaluation.
- `witness_p3_feasible`, `witness_p2_feasible`, `witness_p1_feasible`, `witness_p4_feasible`,
  `witness_p1_nominal_all_errors`: Joint non-vacuity across all formulations and all bounded CSI
  error realizations.
- `paper_tangent_upper_bound_fails`, `geomMeanTangent_strict_at_mismatch`,
  `theorem1_fixed_anchor_not_equivalent`: Counterexamples for the swapped Taylor gradient exponents
  and fixed-anchor vs existential-anchor distinction.
- `paper_fimBlock12_not_posSemidef`, `paper_fimBlock22_transpose_zero_on_ula`,
  `echoMeanMatrix_omitting_weights_ne`: Counterexamples for the printed FIM block formulas and
  target sensing weight omission.
- `paper_unnormalized_penalty_negative`, `paper_transpose_penalty_mismatch`: Counterexamples for
  unnormalized and transposed rank-one penalty expressions.
- `csi_lower_bound_strict_on_rankOne`: Counterexample showing `channelLowerMat` is a strict lower
  bound over rank-one perturbed channels when `nt ≥ 2, eh > 0`.

## Source correspondence

- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eqs. (10)–(13)):
  `exampleNetwork_lowerChannel_not_posSemidef`, `csi_lower_bound_strict_on_rankOne`.
- Section II-C (`ref_MTMU_RSMA_ISAC.tex`, eqs. (15)–(25)): `exampleNetwork_fim_eq`,
  `paper_fimBlock12_not_posSemidef`, `paper_fimBlock22_transpose_zero_on_ula`,
  `echoMeanMatrix_omitting_weights_ne`.
- Section III & Appendix A (`ref_MTMU_RSMA_ISAC.tex`, eqs. (26)–(51)): `witness_p3_feasible`,
  `witness_p2_feasible`, `witness_p1_feasible`, `witness_p4_feasible`,
  `witness_p1_nominal_all_errors`, `paper_tangent_upper_bound_fails`,
  `geomMeanTangent_strict_at_mismatch`, `theorem1_fixed_anchor_not_equivalent`,
  `paper_unnormalized_penalty_negative`, `paper_transpose_penalty_mismatch`.
-/

public section

namespace Papers.arxiv_2504_03361

open scoped Matrix MatrixOrder ComplexOrder

/-! ### Multi-Antenna Imperfect-CSI Witness (`nt = 2, nr = 4, M = 2, K = 2, eh = 1 / 10`) -/

/-- Receive steering matrix of dimension `4 × 2` with orthogonal columns `(1, 0, 0, 0)` and
`(0, 1, 1, 0)` of squared norms `1` and `2`. -/
def exampleQr : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun r k ↦
    if k = 0 then (if r = 0 then 1 else 0)
    else (if r = 1 ∨ r = 2 then 1 else 0)

/-- Angular derivative receive steering matrix of dimension `4 × 2` with columns `(0, 0, 0, 1)`
and `(0, 1, -1, 0)` orthogonal to `exampleQr`. -/
def exampleDQr : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun r k ↦
    if k = 0 then (if r = 3 then 1 else 0)
    else (if r = 1 then 1 else if r = 2 then -1 else 0)

/-- Transmit steering matrix of dimension `2 × 2` with columns `(1, 1)` and `(1, -1)`. -/
def exampleQt : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun t k ↦
    if k = 0 then 1 else (if t = 0 then 1 else -1)

/-- Angular derivative transmit steering matrix of dimension `2 × 2` with columns `(1, -1)` and
`(1, 1)`. -/
def exampleDQt : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun t k ↦
    if k = 0 then (if t = 0 then 1 else -1) else 1

/-- Concrete two-user, two-target, multi-antenna RSMA-ISAC network (`nt = 2, nr = 4, M = 2, K = 2`)
with strictly positive CSI error bound `eh m = 1 / 10` on orthogonal estimated channels `(10, 0)`
and `(0, 10)`, coherent block length `1`, unit noise variance, power budget `10`, rate thresholds
`1`, SCNR tolerance `1 / 2`, and normalized Chebyshev weights `(1 / 2, 1 / 2)`. -/
noncomputable def exampleNetwork : RsmaIsacNetwork 2 4 2 2 where
  coherentBlocks := 1
  noiseVar := 1
  maxPower := 10
  commonRateThresh := 1
  privateRateThresh := 1
  scnrTol := 1 / 2
  weightSensing := 1 / 2
  weightComm := 1 / 2
  hes m i := if i = m then (10 : ℂ) else 0
  eh _ := 1 / 10
  Qr := exampleQr
  dQr := exampleDQr
  Qt := exampleQt
  dQt := exampleDQt
  targetGain _ := 1
  rcsMeanSq := 1

/-- Unit-norm common beamforming vector `(1 / √2, 1 / √2)`. -/
noncomputable def exampleUcDir : Fin 2 → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Common beamforming vector `(2, 2)` carrying transmit power `8`. -/
def exampleUcVec : Fin 2 → ℂ :=
  fun _ ↦ (2 : ℂ)

/-- Private beamforming vectors `u_0 = (1, 0)` and `u_1 = (0, 1)` carrying transmit power `1`
each. -/
def exampleUVec (m : Fin 2) : Fin 2 → ℂ :=
  fun i ↦ if i = m then (1 : ℂ) else 0

/-- Concrete waveform allocation `(U_c, U, r_c, o)` with rank-one beamformers of total power `10`,
common rate split `(3 / 4, 3 / 4)`, and target sensing weights `(1, 9 / 16)` yielding target echo
SCNRs `(2, 9 / 4)` within tolerance `1 / 2`. -/
noncomputable def exampleWaveform : WaveformDesign 2 2 2 where
  Uc := rankOneHermitian exampleUcVec
  U m := rankOneHermitian (exampleUVec m)
  rc _ := 3 / 4
  o k := if k = 0 then 1 else 9 / 16

/-- Slack variables matching `exampleWaveform` under worst-case CSI error `eh = 1 / 10`. -/
noncomputable def exampleSlack : P3Slack 2 2 where
  v _ := 1 / 4
  c1 _ := 3
  c2 _ := 106
  c3 _ := 1
  c4 _ := 106
  c5 _ := 1
  c6 _ := 4

/-- Positive Taylor expansion point coinciding with the bilinear slack coordinates of
`exampleSlack`. -/
noncomputable def exampleAnchor : TaylorAnchor 2 where
  c1₀ _ := 3
  c2₀ _ := 106
  c3₀ _ := 1
  c4₀ _ := 106
  c5₀ _ := 1
  c6₀ _ := 4

/-- Epigraph bound `a = 1`. -/
def exampleBound : ℝ := 1

/-- Exact diagonal entries `(40, 45, 36, 9 / 2, 36, 9 / 2)` of `exampleNetwork.fim
exampleWaveform`. -/
noncomputable def exampleFimDiag : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℝ :=
  Sum.elim ![40, 45] (Sum.elim ![36, 9 / 2] ![36, 9 / 2])

private lemma exampleNetwork_csiMaxError (m : Fin 2) :
    csiMaxError (exampleNetwork.hes m) (exampleNetwork.eh m) = 201 / 100 := by
  rw [csiMaxError_def]
  have hnorm : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (exampleNetwork.hes m)‖ = 10 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsum : ‖exampleNetwork.hes m 0‖ ^ 2 + ‖exampleNetwork.hes m 1‖ ^ 2 = (10 : ℝ) ^ 2 := by
      fin_cases m <;> simp [exampleNetwork]
    change Real.sqrt (‖exampleNetwork.hes m 0‖ ^ 2 + ‖exampleNetwork.hes m 1‖ ^ 2) = 10
    rw [hsum, Real.sqrt_sq (by norm_num)]
  rw [hnorm]
  change (1 / 10 : ℝ) ^ 2 + 2 * (1 / 10 : ℝ) * 10 = 201 / 100
  norm_num

/-- Because `nt = 2` and `eh = 1 / 10 > 0`, `exampleNetwork.lowerChannel 0` has negative quadratic
form `-201 / 100 < 0` along `(0, 1)` and is therefore not positive semidefinite. -/
theorem exampleNetwork_lowerChannel_not_posSemidef :
    ¬ (exampleNetwork.lowerChannel 0).PosSemidef := by
  intro hpsd
  let v : Fin 2 → ℂ := ![0, 1]
  have hnn : (0 : ℂ) ≤ star v ⬝ᵥ (exampleNetwork.lowerChannel 0 *ᵥ v) :=
    hpsd.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (exampleNetwork.lowerChannel 0 *ᵥ v) = ((-201 / 100 : ℝ) : ℂ) := by
    rw [RsmaIsacNetwork.lowerChannel_def, channelLowerMat_def, exampleNetwork_csiMaxError 0]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, v,
      Matrix.sub_apply, rankOneHermitian_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      exampleNetwork, ↓reduceIte, one_ne_zero]
    norm_num
  rw [hval] at hnn
  have hre : (0 : ℝ) ≤ -201 / 100 := (Complex.nonneg_iff.mp hnn).1
  linarith

private lemma example_lowerChannel_mul_Uc (m : Fin 2) :
    (exampleNetwork.lowerChannel m * exampleWaveform.Uc).trace.re = 38392 / 100 := by
  rw [RsmaIsacNetwork.lowerChannel_def, channelLowerMat_def, exampleNetwork_csiMaxError m,
    Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have h1 : (rankOneHermitian (exampleNetwork.hes m) * exampleWaveform.Uc).trace.re = 400 := by
    change (rankOneHermitian (exampleNetwork.hes m) *
      rankOneHermitian exampleUcVec).trace.re = 400
    rw [re_trace_rankOneHermitian_mul]
    fin_cases m <;> simp [dotProduct, exampleNetwork, exampleUcVec] <;> norm_num
  have h2 : (((201 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      exampleWaveform.Uc).trace.re = (201 / 100) * 8 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul]
    change (((201 / 100 : ℝ) : ℂ) * (rankOneHermitian exampleUcVec).trace).re = (201 / 100) * 8
    have him : (rankOneHermitian exampleUcVec).trace.im = 0 := by
      simp [Matrix.trace, rankOneHermitian_apply, exampleUcVec]
    have hre : (rankOneHermitian exampleUcVec).trace.re = 8 := by
      rw [re_trace_rankOneHermitian, Fin.sum_univ_two]
      simp [exampleUcVec]
      norm_num
    simp [Complex.mul_re, him, hre]
  rw [h1, h2]
  norm_num

private lemma example_lowerChannel_mul_U (m : Fin 2) :
    (exampleNetwork.lowerChannel m * exampleWaveform.U m).trace.re = 9799 / 100 := by
  rw [RsmaIsacNetwork.lowerChannel_def, channelLowerMat_def, exampleNetwork_csiMaxError m,
    Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have h1 : (rankOneHermitian (exampleNetwork.hes m) * exampleWaveform.U m).trace.re = 100 := by
    change (rankOneHermitian (exampleNetwork.hes m) *
      rankOneHermitian (exampleUVec m)).trace.re = 100
    rw [re_trace_rankOneHermitian_mul]
    fin_cases m <;> simp [dotProduct, exampleNetwork, exampleUVec] <;> norm_num
  have h2 : (((201 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      exampleWaveform.U m).trace.re = 201 / 100 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul]
    change (((201 / 100 : ℝ) : ℂ) * (rankOneHermitian (exampleUVec m)).trace).re = 201 / 100
    have him : (rankOneHermitian (exampleUVec m)).trace.im = 0 := by
      fin_cases m <;> simp [Matrix.trace, rankOneHermitian_apply, exampleUVec]
    have hre : (rankOneHermitian (exampleUVec m)).trace.re = 1 := by
      rw [re_trace_rankOneHermitian, Fin.sum_univ_two]
      fin_cases m <;> simp [exampleUVec]
    simp [Complex.mul_re, him, hre]
  rw [h1, h2]
  norm_num

private lemma example_upperChannel_mul_U (m j : Fin 2) :
    (exampleNetwork.upperChannel m * exampleWaveform.U j).trace.re =
      if j = m then 10201 / 100 else 201 / 100 := by
  rw [RsmaIsacNetwork.upperChannel_def, channelUpperMat_def, exampleNetwork_csiMaxError m,
    Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have h1 : (rankOneHermitian (exampleNetwork.hes m) * exampleWaveform.U j).trace.re =
      if j = m then 100 else 0 := by
    change (rankOneHermitian (exampleNetwork.hes m) *
      rankOneHermitian (exampleUVec j)).trace.re = _
    rw [re_trace_rankOneHermitian_mul]
    fin_cases m <;> fin_cases j <;> simp [dotProduct, exampleNetwork, exampleUVec] <;> norm_num
  have h2 : (((201 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      exampleWaveform.U j).trace.re = 201 / 100 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul]
    change (((201 / 100 : ℝ) : ℂ) * (rankOneHermitian (exampleUVec j)).trace).re = 201 / 100
    have him : (rankOneHermitian (exampleUVec j)).trace.im = 0 := by
      fin_cases j <;> simp [Matrix.trace, rankOneHermitian_apply, exampleUVec]
    have hre : (rankOneHermitian (exampleUVec j)).trace.re = 1 := by
      rw [re_trace_rankOneHermitian, Fin.sum_univ_two]
      fin_cases j <;> simp [exampleUVec]
    simp [Complex.mul_re, him, hre]
  rw [h1, h2]
  fin_cases m <;> fin_cases j <;> norm_num

private lemma example_sum_upperChannel_U (m : Fin 2) :
    (∑ j : Fin 2, (exampleNetwork.upperChannel m * exampleWaveform.U j).trace.re) =
      10402 / 100 := by
  rw [Fin.sum_univ_two, example_upperChannel_mul_U m 0, example_upperChannel_mul_U m 1]
  fin_cases m <;> norm_num

private lemma example_sum_erase_upperChannel_U (m : Fin 2) :
    (∑ j ∈ Finset.univ.erase m,
      (exampleNetwork.upperChannel m * exampleWaveform.U j).trace.re) = 201 / 100 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m), example_sum_upperChannel_U m,
    example_upperChannel_mul_U m m]
  simp only [↓reduceIte]
  norm_num

private lemma example_unitScnr_eq (k : Fin 2) :
    exampleNetwork.unitScnr k = if k = 0 then 2 else 4 := by
  rw [RsmaIsacNetwork.unitScnr_def, echoUnitScnr_def, re_trace_steering_eq_norm_sq,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases k <;> simp [exampleNetwork, exampleQr, exampleQt] <;> norm_num

private lemma example_unitScnr_pos (k : Fin 2) : 0 < exampleNetwork.unitScnr k := by
  rw [example_unitScnr_eq k]
  fin_cases k <;> norm_num

private lemma example_transmitCov_apply (i j : Fin 2) :
    transmitCov exampleWaveform.Uc exampleWaveform.U i j = if i = j then 5 else 4 := by
  rw [transmitCov_apply, Fin.sum_univ_two]
  change rankOneHermitian exampleUcVec i j +
    (rankOneHermitian (exampleUVec 0) i j + rankOneHermitian (exampleUVec 1) i j) = _
  fin_cases i <;> fin_cases j <;>
    simp [rankOneHermitian_apply, exampleUcVec, exampleUVec] <;> norm_num

/-- Exact closed-form evaluation of `exampleNetwork.fim exampleWaveform` from the Slepian-Bangs
Hadamard block formulas, yielding `Matrix.diagonal exampleFimDiag` with positive diagonal entries
`(40, 45, 36, 9 / 2, 36, 9 / 2)`. -/
theorem exampleNetwork_fim_eq :
    exampleNetwork.fim exampleWaveform = Matrix.diagonal exampleFimDiag := by
  let RX := transmitCov exampleWaveform.Uc exampleWaveform.U
  have hRX : ∀ i j : Fin 2, RX i j = if i = j then 5 else 4 := example_transmitCov_apply
  have hQrQr : exampleQrᴴ * exampleQr = Matrix.diagonal ![1, 2] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exampleQr]; norm_num
  have hdQrdQr : exampleDQrᴴ * exampleDQr = Matrix.diagonal ![1, 2] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exampleDQr]; norm_num
  have hdQrQr : exampleDQrᴴ * exampleQr = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exampleQr, exampleDQr]
  have hQrdQr : exampleQrᴴ * exampleDQr = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exampleQr, exampleDQr]
  have hQtRXQt : (exampleQtᴴ * RX * exampleQt)ᵀ = Matrix.diagonal ![18, 2] := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, hRX]
    fin_cases i <;> fin_cases j <;> simp [exampleQt] <;> norm_num
  have hdQtRXdQt : (exampleDQtᴴ * RX * exampleDQt)ᵀ = Matrix.diagonal ![2, 18] := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, hRX]
    fin_cases i <;> fin_cases j <;> simp [exampleDQt] <;> norm_num
  have hQtRXdQt_diag : ∀ i : Fin 2, ((exampleQtᴴ * RX * exampleDQt)ᵀ) i i = 0 := fun i ↦ by
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, hRX]
    fin_cases i <;> simp [exampleQt, exampleDQt]; norm_num
  have hsqrt916 : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDo : sensingWeightDiag exampleWaveform.o = Matrix.diagonal ![1, 3 / 4] := by
    ext i j
    rw [sensingWeightDiag_def]
    fin_cases i <;> fin_cases j <;> simp [exampleWaveform, hsqrt916]
  have hPo : effectiveTargetDiag exampleWaveform.o (fun _ ↦ 1) =
      Matrix.diagonal ![1, 3 / 4] := by
    ext i j
    rw [effectiveTargetDiag_def]
    fin_cases i <;> fin_cases j <;> simp [exampleWaveform, hsqrt916]
  have hPoH : (Matrix.diagonal ![(1 : ℂ), 3 / 4])ᴴ = Matrix.diagonal ![1, 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hF12 : fimBlock12 1 exampleQr exampleDQr exampleQt exampleDQt
      exampleWaveform.o (fun _ ↦ 1) RX = 0 := by
    ext i j
    rw [fimBlock12_def, hdQrQr, hQrQr, hPo, hPoH, hDo]
    simp only [Nat.cast_one, one_smul, smul_zero, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.zero_apply, zero_mul, zero_add]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hQtRXdQt_diag]
      fin_cases i <;> norm_num
    · simp [hij]
  have hF22 : fimBlock22 1 exampleQr exampleQt exampleWaveform.o RX =
      Matrix.diagonal ![18, 9 / 4] := by
    ext i j
    rw [fimBlock22_def, hQrQr, hDo, hQtRXQt]
    simp only [Nat.cast_one, one_smul, Matrix.hadamard_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp; norm_num
  have hF11 : fimBlock11 1 exampleQr exampleDQr exampleQt exampleDQt
      exampleWaveform.o (fun _ ↦ 1) RX = Matrix.diagonal ![20, 45 / 2] := by
    ext i j
    rw [fimBlock11_def, hdQrdQr, hdQrQr, hQrQr, hQrdQr, hPo, hPoH, hQtRXQt, hdQtRXdQt]
    simp only [Nat.cast_one, one_smul, smul_zero, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.zero_apply, zero_mul, add_zero, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [RsmaIsacNetwork.fim_def]
  change radarFisherInfo 1 1 exampleQr exampleDQr exampleQt exampleDQt
    exampleWaveform.o (fun _ ↦ 1) RX = Matrix.diagonal exampleFimDiag
  rw [radarFisherInfo_def, hF11, hF12, hF22]
  ext a b
  (rcases a with i | (i | i) <;> rcases b with j | (j | j) <;>
    fin_cases i <;> fin_cases j) <;>
    simp [exampleFimDiag] <;> norm_num

private lemma exampleFimDiag_pos (a : Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) : 0 < exampleFimDiag a := by
  (rcases a with i | (i | i) <;> fin_cases i) <;> norm_num [exampleFimDiag]

/-- Strict positive definiteness of `exampleNetwork.fim exampleWaveform`. -/
theorem exampleNetwork_fim_posDef : (exampleNetwork.fim exampleWaveform).PosDef := by
  rw [exampleNetwork_fim_eq]
  have hsymm : (Matrix.diagonal exampleFimDiag).IsSymm := by
    ext a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm ?_
  intro x hx
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, x a₀ ≠ 0 := Function.ne_iff.mp hx
  have hdot : star x ⬝ᵥ (Matrix.diagonal exampleFimDiag *ᵥ x) =
      ∑ a, exampleFimDiag a * (x a) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hdot]
  have hpos₀ : 0 < exampleFimDiag a₀ * (x a₀) ^ 2 :=
    mul_pos (exampleFimDiag_pos a₀) (sq_pos_of_ne_zero ha₀)
  exact lt_of_lt_of_le hpos₀
    (Finset.single_le_sum (fun a _ ↦ mul_nonneg (exampleFimDiag_pos a).le (sq_nonneg _))
      (Finset.mem_univ a₀))

/-- Joint non-vacuity of `IsP3FixedFeasible` on `exampleNetwork`, `exampleAnchor`,
`exampleWaveform`, `exampleSlack`, and `exampleBound` with `nt = 2, nr = 4, M = 2, K = 2` and
strictly positive CSI error bound `eh = 1 / 10`. -/
theorem witness_p3_feasible :
    IsP3FixedFeasible exampleNetwork exampleAnchor exampleWaveform exampleSlack exampleBound := by
  rw [isP3FixedFeasible_iff]
  have hUc_ne : exampleUcVec ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [exampleUcVec] at h0
  have hU_ne : ∀ m : Fin 2, exampleUVec m ≠ 0 := fun m h ↦ by
    have hm := congrFun h m
    simp [exampleUVec] at hm
  refine ⟨rankOneHermitian_posSemidef _,
    (rankOneHermitian_rank_eq_one_iff exampleUcVec).mpr hUc_ne,
    fun m ↦ ⟨rankOneHermitian_posSemidef _,
      (rankOneHermitian_rank_eq_one_iff (exampleUVec m)).mpr (hU_ne m)⟩,
    exampleNetwork_fim_posDef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [example_lowerChannel_mul_Uc m]
    norm_num
  · intro m
    rw [example_lowerChannel_mul_U m]
    norm_num
  · have hsum : (∑ i : Fin 2 ⊕ (Fin 2 ⊕ Fin 2), exampleSlack.v i) = 6 / 4 := by
      simp [exampleSlack]
      norm_num
    rw [hsum]
    change (1 / 2 : ℝ) * (6 / 4) ≤ 1
    norm_num
  · have hrate_nn : ∀ m : Fin 2, 0 ≤ userTotalRate exampleNetwork exampleWaveform m := by
      intro m
      rw [userTotalRate_def, robustPrivateRate_def, robustPrivateSinr_def,
        example_lowerChannel_mul_U m, example_sum_erase_upperChannel_U m]
      have hlog : 0 ≤ Real.logb 2 (1 + (9799 / 100 : ℝ) / (201 / 100 + 1)) :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      change 0 ≤ (3 / 4 : ℝ) + Real.logb 2 (1 + (9799 / 100 : ℝ) / (201 / 100 + 1))
      linarith
    have hmin_nn : 0 ≤ minUserRate exampleNetwork exampleWaveform := by
      rw [minUserRate_def, Finset.le_inf'_iff]
      intro m _
      exact hrate_nn m
    change -(1 / 2 : ℝ) * minUserRate exampleNetwork exampleWaveform ≤ 1
    linarith
  · rw [totalTransmitPower_def]
    have hUc : exampleWaveform.Uc.trace.re = 8 := by
      change (rankOneHermitian exampleUcVec).trace.re = 8
      rw [re_trace_rankOneHermitian, Fin.sum_univ_two]
      simp [exampleUcVec]
      norm_num
    have hU : ∀ m : Fin 2, (exampleWaveform.U m).trace.re = 1 := fun m ↦ by
      change (rankOneHermitian (exampleUVec m)).trace.re = 1
      rw [re_trace_rankOneHermitian, Fin.sum_univ_two]
      fin_cases m <;> simp [exampleUVec]
    rw [hUc, Fin.sum_univ_two, hU 0, hU 1]
    change (8 : ℝ) + (1 + 1) ≤ 10
    norm_num
  · intro i
    rw [schur_lmi_iff_crb_diag_le exampleNetwork_fim_posDef]
    have hinv : (exampleNetwork.fim exampleWaveform)⁻¹ =
        Matrix.diagonal (fun a ↦ (exampleFimDiag a)⁻¹) := by
      rw [exampleNetwork_fim_eq]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun a ↦ exampleFimDiag a * (exampleFimDiag a)⁻¹) = fun _ ↦ (1 : ℝ) := by
        ext a
        exact mul_inv_cancel₀ (exampleFimDiag_pos a).ne'
      rw [h1, Matrix.diagonal_one]
    rw [hinv]
    (rcases i with i | (i | i) <;> fin_cases i) <;>
      simp [exampleFimDiag, exampleSlack] <;> norm_num
  · intro m
    simp [exampleAnchor]
  · intro m
    refine ⟨by simp [exampleSlack], by simp [exampleSlack], ?_, ?_, ?_⟩
    · have hrc : (∑ j : Fin 2, exampleWaveform.rc j) = 3 / 2 := by
        rw [Fin.sum_univ_two]
        simp [exampleWaveform]
        norm_num
      rw [hrc]
      have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc
          (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      change (2 : ℝ) ^ (3 / 2 : ℝ) - 1 ≤ 3
      linarith
    · rw [example_sum_upperChannel_U m]
      change (10402 / 100 : ℝ) + 1 ≤ 106
      norm_num
    · rw [example_lowerChannel_mul_Uc m]
      simp only [exampleAnchor, exampleSlack, geomMeanTangent_self]
      exact Real.sqrt_le_sqrt (by norm_num)
  · intro m
    refine ⟨by simp [exampleSlack], by simp [exampleSlack], ?_, ?_, ?_⟩
    · change (2 : ℝ) ^ (1 : ℝ) - 1 ≤ 1
      norm_num
    · rw [example_sum_upperChannel_U m]
      change (10402 / 100 : ℝ) + 1 ≤ 106
      norm_num
    · rw [example_lowerChannel_mul_Uc m]
      simp only [exampleAnchor, exampleSlack, geomMeanTangent_self]
      exact Real.sqrt_le_sqrt (by norm_num)
  · intro m
    refine ⟨by simp [exampleSlack], by simp [exampleSlack], ?_, ?_, ?_⟩
    · change (2 : ℝ) ^ (1 : ℝ) - 1 ≤ 1
      norm_num
    · rw [example_sum_erase_upperChannel_U m]
      change (201 / 100 : ℝ) + 1 ≤ 4
      norm_num
    · rw [example_lowerChannel_mul_U m]
      simp only [exampleAnchor, exampleSlack, geomMeanTangent_self]
      exact Real.sqrt_le_sqrt (by norm_num)
  · intro k
    fin_cases k <;> simp [exampleWaveform]; norm_num
  · dsimp only
    have hscnr : ∀ i j : Fin 2,
        |exampleWaveform.o i * exampleNetwork.unitScnr i -
          exampleWaveform.o j * exampleNetwork.unitScnr j| ≤ exampleNetwork.scnrTol := by
      intro i j
      rw [example_unitScnr_eq i, example_unitScnr_eq j]
      fin_cases i <;> fin_cases j <;> simp [exampleWaveform, exampleNetwork] <;> norm_num
    exact (scnr_interval_iff_power_interval exampleWaveform.o exampleNetwork.unitScnr
      example_unitScnr_pos exampleNetwork.scnrTol).mp hscnr

/-- Joint feasibility of `IsP2Feasible` on `exampleNetwork`, `exampleWaveform`, and `exampleBound`
via `theorem_1_fixed_anchor_soundness`. -/
theorem witness_p2_feasible :
    IsP2Feasible exampleNetwork exampleWaveform exampleBound :=
  theorem_1_fixed_anchor_soundness exampleNetwork
    (by norm_num [exampleNetwork])
    (by simp [exampleNetwork])
    (fun _ ↦ by norm_num [exampleNetwork])
    example_unitScnr_pos exampleAnchor witness_p3_feasible

/-- Joint feasibility of `IsP1Feasible` on `exampleNetwork` and `exampleWaveform`. -/
theorem witness_p1_feasible :
    IsP1Feasible exampleNetwork exampleWaveform :=
  ((isP2Feasible_iff exampleNetwork exampleWaveform exampleBound).mp witness_p2_feasible).1

/-- Joint feasibility of `IsP4Feasible` on `exampleNetwork` with unit-norm directions
`exampleUcDir` and `exampleUVec`, achieving exact zero rank-one penalty. -/
theorem witness_p4_feasible :
    IsP4Feasible exampleNetwork exampleAnchor exampleUcDir exampleUVec 10 (fun _ ↦ 10)
      exampleWaveform exampleSlack exampleBound := by
  have hpen_c : rankOnePenaltyTerm exampleUcDir exampleWaveform.Uc = 0 := by
    have hvc : ∑ i : Fin 2, ‖exampleUcDir i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simp only [exampleUcDir, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2)]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hUc_eq : exampleWaveform.Uc = (8 : ℝ) • rankOneHermitian exampleUcDir := by
      change rankOneHermitian exampleUcVec = (8 : ℝ) • rankOneHermitian exampleUcDir
      ext i j
      simp only [rankOneHermitian_apply, Matrix.smul_apply, Complex.real_smul, exampleUcVec,
        exampleUcDir]
      have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc
        (2 : ℂ) * star (2 : ℂ) = (8 : ℂ) * (1 / 2 : ℂ) := by norm_num
        _ = (8 : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ)) := by rw [hsq]
        _ = (8 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
              simp [one_div]
    rw [hUc_eq]
    exact rankOnePenaltyTerm_eq_zero_of_aligned hvc 8
  have hpen_m : ∀ m : Fin 2, rankOnePenaltyTerm (exampleUVec m) (exampleWaveform.U m) = 0 := by
    intro m
    have hvm : ∑ i : Fin 2, ‖exampleUVec m i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      fin_cases m <;> simp [exampleUVec]
    have hU_eq : exampleWaveform.U m = (1 : ℝ) • rankOneHermitian (exampleUVec m) := by
      simp [exampleWaveform]
    rw [hU_eq]
    exact rankOnePenaltyTerm_eq_zero_of_aligned hvm 1
  exact isP4Feasible_of_zero_penalty exampleNetwork exampleAnchor 10 (fun _ ↦ 10)
    hpen_c hpen_m witness_p3_feasible

/-- Uniform exact-CSI nominal feasibility of `exampleWaveform` across every channel error
realization `her : Fin 2 → Fin 2 → ℂ` satisfying `‖her m‖₂ ≤ 1 / 10`. -/
theorem witness_p1_nominal_all_errors {her : Fin 2 → Fin 2 → ℂ}
    (herr : ∀ m, ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (her m)‖ ≤ 1 / 10) :
    IsP1NominalFeasible exampleNetwork (fun m ↦ exampleNetwork.hes m + her m) exampleWaveform ∧
      minUserRate exampleNetwork exampleWaveform ≤
        nominalMinUserRate exampleNetwork (fun m ↦ exampleNetwork.hes m + her m)
          exampleWaveform :=
  isP1NominalFeasible_of_isP3FixedFeasible exampleNetwork
    (by norm_num [exampleNetwork])
    (by simp [exampleNetwork])
    example_unitScnr_pos herr exampleAnchor witness_p3_feasible

/-! ### Formal Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Literal tangent expression with swapped partial-derivative exponents `√(x₀ y₀⁻¹)` and
`√(x₀⁻¹ y₀)`. -/
noncomputable def paperMisprintedTangent (x₀ y₀ x y : ℝ) : ℝ :=
  Real.sqrt (x₀ * y₀) +
    ((x - x₀) * Real.sqrt (x₀ * y₀⁻¹)) / 2 +
    ((y - y₀) * Real.sqrt (x₀⁻¹ * y₀)) / 2

/-- Counterexample showing `paperMisprintedTangent` violates the concave upper-bound property
`√(x * y) ≤ paperMisprintedTangent x₀ y₀ x y` at `(x₀, y₀) = (1, 4)` and `(x, y) = (2, 2)`,
where `paperMisprintedTangent 1 4 2 2 = 1 / 4 < 2 = √(2 * 2)`. -/
theorem paper_tangent_upper_bound_fails :
    ∃ x₀ y₀ x y : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ 0 < x ∧ 0 < y ∧
      paperMisprintedTangent x₀ y₀ x y < Real.sqrt (x * y) := by
  refine ⟨1, 4, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [paperMisprintedTangent]
  have hsq1 : Real.sqrt ((1 : ℝ) * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt ((1 : ℝ) * (4 : ℝ)⁻¹) = 1 / 2 := by
    rw [show (1 : ℝ) * (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3 : Real.sqrt ((1 : ℝ)⁻¹ * 4) = 2 := by
    rw [show (1 : ℝ)⁻¹ * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq1, hsq2, hsq3]
  have hlt : (2 : ℝ) + ((2 - 1) * (1 / 2)) / 2 + ((2 - 4) * 2) / 2 = 1 / 4 := by norm_num
  rw [hlt]
  calc
    (1 / 4 : ℝ) < Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    _ = Real.sqrt ((2 : ℝ) * 2) := by norm_num

/-- Exact value `geomMeanTangent 1 4 2 2 = 5 / 2 > 2 = √(2 * 2)`, showing a strict positive gap
when `(x, y)` is not proportional to `(x₀, y₀)`. -/
theorem geomMeanTangent_strict_at_mismatch :
    geomMeanTangent 1 4 2 2 = 5 / 2 ∧ Real.sqrt ((2 : ℝ) * 2) < geomMeanTangent 1 4 2 2 := by
  have hval : geomMeanTangent 1 4 2 2 = 5 / 2 := by
    rw [geomMeanTangent_def]
    have hsq1 : Real.sqrt ((1 : ℝ) * 4) = 2 := by
      rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt ((1 : ℝ)⁻¹ * 4) = 2 := by
      rw [show (1 : ℝ)⁻¹ * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq3 : Real.sqrt ((1 : ℝ) * (4 : ℝ)⁻¹) = 1 / 2 := by
      rw [show (1 : ℝ) * (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq1, hsq2, hsq3]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Genuine waveform counterexample showing that when the Taylor remainder is omitted and the
expansion point `anchor` is held fixed rather than existentially chosen (`theorem_1_exact_equiv`),
`IsP3FixedFeasible` is strictly stronger than `IsP2Feasible`: `(exampleWaveform, exampleBound)` is
`IsP2Feasible` on `exampleNetwork`, yet no slack `s` satisfies `IsP3FixedFeasible` at the strictly
positive anchor `c1₀ = 1, c2₀ = 10000`. -/
theorem theorem1_fixed_anchor_not_equivalent :
    ∃ anchor : TaylorAnchor 2,
      (∀ m, 0 < anchor.c1₀ m ∧ 0 < anchor.c2₀ m ∧
        0 < anchor.c3₀ m ∧ 0 < anchor.c4₀ m ∧
        0 < anchor.c5₀ m ∧ 0 < anchor.c6₀ m) ∧
      IsP2Feasible exampleNetwork exampleWaveform exampleBound ∧
      ¬ ∃ s : P3Slack 2 2,
        IsP3FixedFeasible exampleNetwork anchor exampleWaveform s exampleBound := by
  let badAnchor : TaylorAnchor 2 :=
    { c1₀ := fun _ ↦ 1
      c2₀ := fun _ ↦ 10000
      c3₀ := fun _ ↦ 1
      c4₀ := fun _ ↦ 1
      c5₀ := fun _ ↦ 1
      c6₀ := fun _ ↦ 1 }
  refine ⟨badAnchor, fun _ ↦ by simp [badAnchor], witness_p2_feasible, ?_⟩
  rintro ⟨s, hp3⟩
  rcases (isP3FixedFeasible_iff exampleNetwork badAnchor exampleWaveform s exampleBound).mp hp3 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hC12, _, _, _, _⟩
  rcases hC12 0 with ⟨_, hc2_pos, h1, _, htan⟩
  have hrc : (∑ j : Fin 2, exampleWaveform.rc j) = 3 / 2 := by
    rw [Fin.sum_univ_two]
    simp [exampleWaveform]
    norm_num
  rw [hrc] at h1
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hc1_ge : 1 ≤ s.c1 0 := by linarith
  have htan_eq : geomMeanTangent (badAnchor.c1₀ 0) (badAnchor.c2₀ 0) (s.c1 0) (s.c2 0) =
      50 * s.c1 0 + s.c2 0 / 200 := by
    rw [geomMeanTangent_def]
    simp only [badAnchor]
    have hsq1 : Real.sqrt ((1 : ℝ) * 10000) = 100 := by
      rw [show (1 : ℝ) * 10000 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt ((1 : ℝ)⁻¹ * 10000) = 100 := by
      rw [show (1 : ℝ)⁻¹ * 10000 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq3 : Real.sqrt ((1 : ℝ) * (10000 : ℝ)⁻¹) = 1 / 100 := by
      rw [show (1 : ℝ) * (10000 : ℝ)⁻¹ = (1 / 100 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq1, hsq2, hsq3]
    ring
  rw [htan_eq, example_lowerChannel_mul_Uc 0] at htan
  have hrhs : Real.sqrt (38392 / 100 : ℝ) ≤ 20 := by
    calc
      Real.sqrt (38392 / 100 : ℝ) ≤ Real.sqrt (20 ^ 2 : ℝ) :=
        Real.sqrt_le_sqrt (by norm_num)
      _ = 20 := Real.sqrt_sq (by norm_num)
  linarith

/-- Counterexample to the doubled angular derivative `dQtᴴ * RXᵀ * dQt` in the printed `F_{12}`
formula: on `1 × 1` real data (`σSq = 1, Qr = Qt = P = RX = 1, dQr = 0, dQt = 2 • 1`) with
positive semidefinite `RX`, the resulting `3 × 3` Fisher matrix has quadratic form `-16 < 0` on
`z = (1, -2, 0)` and fails `PosSemidef`. -/
theorem paper_fimBlock12_not_posSemidef :
    let Qr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let dQr : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Qt : Matrix (Fin 1) (Fin 1) ℂ := 1
    let dQt : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let RX : Matrix (Fin 1) (Fin 1) ℂ := 1
    let F12_printed : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.hadamard (dQrᵀ * Qr) (P * (Qtᵀ * RXᵀ * Qt)) +
        Matrix.hadamard (Qrᵀ * Qr) (P * (dQtᵀ * RXᵀ * dQt))
    let F22 : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.hadamard (Qrᵀ * Qr) (Qtᵀ * RXᵀ * Qt)
    let F11 : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.hadamard (dQrᵀ * dQr) (P * (Qtᵀ * RXᵀ * Qt) * Pᵀ) +
        Matrix.hadamard (Qrᵀ * Qr) (P * (dQtᵀ * RXᵀ * dQt) * Pᵀ)
    RX.PosSemidef ∧ ¬ (fisherInfoMatrix 1 F11 F12_printed F22).PosSemidef := by
  intro Qr dQr Qt dQt P RX F12_printed F22 F11
  refine ⟨Matrix.PosDef.one.posSemidef, fun hpsd ↦ ?_⟩
  let z : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![1] (Sum.elim ![-2] ![0])
  have hnn : 0 ≤ star z ⬝ᵥ (fisherInfoMatrix 1 F11 F12_printed F22 *ᵥ z) :=
    hpsd.dotProduct_mulVec_nonneg z
  have hF12 : F12_printed 0 0 = 4 := by
    simp [F12_printed, Qr, dQr, Qt, dQt, P, RX, Matrix.hadamard_apply]
    norm_num
  have hF22 : F22 0 0 = 1 := by
    simp [F22, Qr, Qt, RX, Matrix.hadamard_apply]
  have hF11 : F11 0 0 = 4 := by
    simp [F11, Qr, dQr, Qt, dQt, P, RX, Matrix.hadamard_apply]
    norm_num
  have hval : star z ⬝ᵥ (fisherInfoMatrix 1 F11 F12_printed F22 *ᵥ z) = -16 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, z, hF11, hF12, hF22]
    norm_num
  linarith

/-- Counterexample on a two-antenna uniform linear array steering vector `Qt = [1, I]ᵀ` with
matched rank-one transmit covariance `RX = rankOneHermitian ![1, I]`: both `Qtᵀ * RXᵀ * Qt` and
`Qtᴴ * RXᵀ * Qt` collapse to `0`, whereas the Slepian-Bangs expression `(Qtᴴ * RX * Qt)ᵀ`
evaluates to `4 • 1`. -/
theorem paper_fimBlock22_transpose_zero_on_ula :
    let q : Fin 2 → ℂ := ![1, Complex.I]
    let Qt : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ q i
    let RX : Matrix (Fin 2) (Fin 2) ℂ := rankOneHermitian q
    RX.PosSemidef ∧
      Qtᵀ * RXᵀ * Qt = 0 ∧
      Qtᴴ * RXᵀ * Qt = 0 ∧
      (Qtᴴ * RX * Qt)ᵀ = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro q Qt RX
  refine ⟨rankOneHermitian_posSemidef q, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Qt, RX, rankOneHermitian_apply, q,
        Function.swap]
  · ext i j
    fin_cases i; fin_cases j
    apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Qt, RX, rankOneHermitian_apply, q]
  · ext i j
    fin_cases i; fin_cases j
    apply Complex.ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Qt, RX, rankOneHermitian_apply, q]
      norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Qt, RX, rankOneHermitian_apply, q]

/-- Counterexample showing that `echoMeanMatrix` depends nontrivially on target sensing weights
`o_k` (`o = 4` vs unweighted `o = 1`). -/
theorem echoMeanMatrix_omitting_weights_ne :
    echoMeanMatrix (fun _ : Fin 1 ↦ (4 : ℝ)) (fun _ ↦ (1 : ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠
      echoMeanMatrix (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ (1 : ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [echoMeanMatrix_def, effectiveTargetDiag_def, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.diagonal_apply, ↓reduceIte, mul_one, hsq4, Real.sqrt_one,
    Complex.ofReal_one] at h00
  norm_num at h00

/-- Counterexample showing that for unnormalized `v₀ = (2, 0)` (`∑ ‖v₀ i‖^2 = 4 > 1`) and
`U = rankOneHermitian v₀`, `rankOnePenaltyTerm v₀ U = -12 < 0`. -/
theorem paper_unnormalized_penalty_negative :
    let v₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) else 0
    let U : Matrix (Fin 2) (Fin 2) ℂ := rankOneHermitian v₀
    U.PosSemidef ∧ rankOnePenaltyTerm v₀ U < 0 := by
  intro v₀ U
  refine ⟨rankOneHermitian_posSemidef _, ?_⟩
  rw [rankOnePenaltyTerm_def, re_trace_rankOneHermitian, re_trace_rankOneHermitian_mul]
  have h1 : (∑ i : Fin 2, ‖v₀ i‖ ^ 2) = 4 := by
    rw [Fin.sum_univ_two]
    simp [v₀]
    norm_num
  have h2 : ‖star v₀ ⬝ᵥ v₀‖ ^ 2 = 16 := by
    have hdot : star v₀ ⬝ᵥ v₀ = (4 : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, v₀, Fin.isValue, ↓reduceIte,
        one_ne_zero, star_zero, mul_zero, add_zero]
      norm_num
    rw [hdot]
    norm_num
  rw [h1, h2]
  norm_num

/-- Counterexample showing that replacing `(v₀ v₀ᴴ) * U` with `((v₀ v₀ᴴ)ᵀ * U)` on complex
unit-norm `v₀ = (1 / √2, I / √2)` and `U = rankOneHermitian v₀` yields `1 ≠ 0` instead of `0`. -/
theorem paper_transpose_penalty_mismatch :
    let v₀ : Fin 2 → ℂ := fun i ↦
      if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let U : Matrix (Fin 2) (Fin 2) ℂ := rankOneHermitian v₀
    (∑ i : Fin 2, ‖v₀ i‖ ^ 2 = 1) ∧
      rankOnePenaltyTerm v₀ U = 0 ∧
      U.trace.re - ((rankOneHermitian v₀)ᵀ * U).trace.re = 1 := by
  intro v₀ U
  have hv₀ : ∑ i : Fin 2, ‖v₀ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [v₀, Fin.isValue, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2), one_ne_zero, norm_mul,
      Complex.norm_I, one_mul]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hv₀, ?_, ?_⟩
  · simpa [U] using rankOnePenaltyTerm_eq_zero_of_aligned hv₀ 1
  · have htrU : U.trace.re = 1 := by
      change (rankOneHermitian v₀).trace.re = 1
      rw [re_trace_rankOneHermitian, hv₀]
    have htrT : ((rankOneHermitian v₀)ᵀ * U).trace.re = 0 := by
      have hdot : star (fun i ↦ star (v₀ i)) ⬝ᵥ v₀ = 0 := by
        simp only [dotProduct, Pi.star_apply, star_star, Fin.sum_univ_two, v₀, Fin.isValue,
          ↓reduceIte, one_ne_zero]
        have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          norm_num
        have hlhs : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
              (Complex.I * Complex.I) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
        rw [hlhs, hsq, Complex.I_mul_I]
        norm_num
      have hT : (rankOneHermitian v₀)ᵀ = rankOneHermitian (fun i ↦ star (v₀ i)) := by
        ext i j
        simp [rankOneHermitian_apply, mul_comm]
      rw [hT, show U = rankOneHermitian v₀ from rfl, re_trace_rankOneHermitian_mul, hdot]
      simp
    rw [htrU, htrT, sub_zero]

/-- Counterexample showing that for `nt = 2`, `hes = (1, 0)`, `eh = 1`, and `U = 1`, the spectral
lower bound `Re Tr(channelLowerMat hes eh * U) = -5 < 0` is strictly smaller than
`Re Tr(rankOneHermitian (hes + her) * U) ≥ 0` for every perturbed channel vector `her`. -/
theorem csi_lower_bound_strict_on_rankOne :
    let hes : Fin 2 → ℂ := ![1, 0]
    let eh : ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    U.PosSemidef ∧
      (channelLowerMat hes eh * U).trace.re = -5 ∧
      ∀ her : Fin 2 → ℂ, 0 ≤ (rankOneHermitian (hes + her) * U).trace.re := by
  intro hes eh U
  refine ⟨Matrix.PosDef.one.posSemidef, ?_, fun her ↦
    re_trace_posSemidef_mul_nonneg (rankOneHermitian_posSemidef _) Matrix.PosDef.one.posSemidef⟩
  have hmax : csiMaxError hes eh = 3 := by
    rw [csiMaxError_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsum : ‖hes 0‖ ^ 2 + ‖hes 1‖ ^ 2 = 1 := by
      simp [hes]
    change (1 : ℝ) ^ 2 + 2 * 1 * Real.sqrt (‖hes 0‖ ^ 2 + ‖hes 1‖ ^ 2) = 3
    rw [hsum, Real.sqrt_one]
    norm_num
  rw [channelLowerMat_def, hmax]
  simp only [U, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    Matrix.sub_apply, rankOneHermitian_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, hes, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Papers.arxiv_2504_03361
