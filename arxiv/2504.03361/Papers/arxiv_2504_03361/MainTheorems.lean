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

public import Papers.arxiv_2504_03361.OptimizationProblem

/-!
# End-to-End Convexification Equivalence, Imperfect-CSI Robustness, and Rank-One Penalty

Formalizes the main analytical theorems of Section III and Appendix A of `arXiv:2504.03361v1`:

1. **Exact Rank-One Beamformers under Positive Rate Thresholds (`p1_feasible_rank_eq_one`)**:
   Under positive noise variance and positive common/private QoS thresholds, every worst-case
   feasible waveform automatically has nonzero `Uc` and `U m`, hence exact matrix rank `1`.
2. **Fixed-Anchor SCA Soundness and Existential P2 ↔ P3 Equivalence
   (`theorem_1_fixed_anchor_soundness`, `theorem_1_exact_equiv`)**: Proves that for every fixed
   positive Taylor expansion point `anchor`, `IsP3FixedFeasible` implies `IsP2Feasible` on any
   imperfect-CSI multi-antenna network (`0 ≤ net.eh m`), and `IsP2Feasible` holds if and only if
   there exist positive expansion points `anchor` and slack variables `s` satisfying
   `IsP3FixedFeasible` — with zero rank-`≤ 1` weakening, zero PSD assumption on `channelLowerMat`,
   and zero sign restriction on `w.rc`.
3. **Imperfect-CSI Exact-Channel Soundness (`robustCommonRate_le_actual`,
   `robustPrivateRate_le_actual`, `robust_csi_commonRate_ge`, `robust_csi_privateRate_ge`,
   `isP1NominalFeasible_of_robust`, `isP1NominalFeasible_of_isP3FixedFeasible`,
   `isP1Feasible_iff_nominal_of_eh_zero`)**: Connects robust `(channelLowerMat, channelUpperMat)`
   feasibility directly to exact-CSI nominal feasibility simultaneously across all perturbed
   channels `h m = hes m + her m` with `‖her m‖₂ ≤ eh m`, and recovers nominal feasibility when
   `eh = 0`.
4. **Rank-One Penalty Relaxation (`rankOnePenaltyTerm_nonneg`, `rankOnePenaltyTerm_rankOne`,
   `rankOnePenaltyTerm_eq_zero_of_aligned`, `rank_le_one_of_rankOnePenaltyTerm_eq_zero`,
   `p4_relaxes_p3`, `isP4Feasible_of_zero_penalty`, `isP4Feasible_shift_of_isP3FixedFeasible`,
   `p4_zero_penalty_implies_p3`)**: Establishes nonnegativity, unit-eigenvector alignment,
   callback-free **P3 → P4** relaxation, and exact rank-`1` **P4 → P3** recovery when the penalty
   vanishes.

## Source correspondence

- Section III-B, Theorem 1 & Appendix A (`ref_MTMU_RSMA_ISAC.tex`, eqs. (28), (32)–(51),
  `\label{theorem_1}`, `\label{P2}`): `p1_feasible_rank_eq_one`,
  `theorem_1_fixed_anchor_soundness`, `theorem_1_exact_equiv`.
- Section II-B & Appendix A imperfect-CSI guarantees (`ref_MTMU_RSMA_ISAC.tex`, eqs. (6)–(13),
  (38)–(40), (47)–(49)): `robustCommonRate_le_actual`, `robustPrivateRate_le_actual`,
  `robust_csi_commonRate_ge`, `robust_csi_privateRate_ge`, `isP1NominalFeasible_of_robust`,
  `isP1NominalFeasible_of_isP3FixedFeasible`, `isP1Feasible_iff_nominal_of_eh_zero`.
- Section III-B, Problem **P4** (`ref_MTMU_RSMA_ISAC.tex`, eqs. (29)–(30), `\label{CRB_penalty}`,
  `\label{P3_pro}`): `rankOnePenaltyTerm_nonneg`, `rankOnePenaltyTerm_rankOne`,
  `rankOnePenaltyTerm_eq_zero_of_aligned`, `rank_le_one_of_rankOnePenaltyTerm_eq_zero`,
  `p4_relaxes_p3`, `isP4Feasible_of_zero_penalty`, `isP4Feasible_shift_of_isP3FixedFeasible`,
  `p4_zero_penalty_implies_p3`.
-/

public section

namespace Papers.arxiv_2504_03361

open scoped Matrix MatrixOrder ComplexOrder

/-! ### Exact Rank-One Beamformers and Convexification Equivalence -/

private lemma robustPrivateRate_ge_of_bilinear_nonneg {nt M : ℕ}
    {Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (m : Fin M)
    (hA : 0 ≤ (Hmin * U m).trace.re) (hHmax : Hmax.PosSemidef)
    (hU : ∀ j, (U j).PosSemidef) {σSq r c₅ c₆ : ℝ} (hσ : 0 < σSq)
    (hc₅ : 0 ≤ c₅) (hc₆ : 0 < c₆) (h5 : (2 : ℝ) ^ r - 1 ≤ c₅)
    (h6 : (∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq ≤ c₆)
    (hsq : Real.sqrt (c₅ * c₆) ≤ Real.sqrt ((Hmin * U m).trace.re)) :
    r ≤ robustPrivateRate Hmin Hmax U σSq m := by
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦ re_trace_posSemidef_mul_nonneg hHmax (hU j)
  have hB : 0 < (∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq := by linarith
  have hmul : c₅ * c₆ ≤ (Hmin * U m).trace.re := by
    have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
    rwa [Real.mul_self_sqrt (mul_nonneg hc₅ hc₆.le), Real.mul_self_sqrt hA] at hsq'
  rw [robustPrivateRate_def, robustPrivateSinr_def]
  exact (logb_two_sinr_ge_iff_bilinear_nonneg hA hB).mpr ⟨c₅, c₆, hc₅, hc₆, h5, h6, hmul⟩

/-- Under positive noise variance and strictly positive common and private QoS rate thresholds,
every robust feasible waveform has nonzero common and private beamformer matrices, hence exact
matrix rank `1` (`w.Uc.rank = 1` and `∀ m, (w.U m).rank = 1`). -/
theorem p1_feasible_rank_eq_one {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] (hσ : 0 < net.noiseVar) (hIc : 0 < net.commonRateThresh)
    (hIp : 0 < net.privateRateThresh) (heh : ∀ m, 0 ≤ net.eh m)
    {w : WaveformDesign nt M K} (hp1 : IsP1Feasible net w) :
    w.Uc.rank = 1 ∧ ∀ m, (w.U m).rank = 1 := by
  rcases (isP1Feasible_iff net w).mp hp1 with
    ⟨hUc, hUcRank, hU, _, hLowUc, hLowU, _, hCommonThresh, hPrivateThresh, _, _, _⟩
  have hUc1 : w.Uc.rank = 1 := by
    let m₀ : Fin M := 0
    obtain ⟨c₃, c₄, hc₃, hc₄, _, _, hsq⟩ :=
      (robustCommonRate_ge_iff_bilinear_pos (hLowUc m₀)
        (net.upperChannel_posSemidef (heh m₀)) (fun j ↦ (hU j).1) hσ hIc).mp (hCommonThresh m₀)
    have hpos : 0 < Real.sqrt ((net.lowerChannel m₀ * w.Uc).trace.re) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hc₃ hc₄)) hsq
    have hne : w.Uc ≠ 0 := by
      intro hzero
      rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero] at hpos
      exact lt_irrefl 0 hpos
    exact posSemidef_rank_eq_one_of_ne_zero hUc hUcRank hne
  refine ⟨hUc1, fun m ↦ ?_⟩
  obtain ⟨c₅, c₆, hc₅, hc₆, _, _, hsq⟩ :=
    (robustPrivateRate_ge_iff_bilinear_pos m (hLowU m)
      (net.upperChannel_posSemidef (heh m)) (fun j ↦ (hU j).1) hσ hIp).mp (hPrivateThresh m)
  have hpos : 0 < Real.sqrt ((net.lowerChannel m * w.U m).trace.re) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hc₅ hc₆)) hsq
  have hne : w.U m ≠ 0 := by
    intro hzero
    rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero] at hpos
    exact lt_irrefl 0 hpos
  exact posSemidef_rank_eq_one_of_ne_zero (hU m).1 (hU m).2 hne

/-- Fixed-anchor SCA soundness: for any positive Taylor expansion point `anchor`, every `(w, s, a)`
satisfying `IsP3FixedFeasible net anchor w s a` satisfies `IsP2Feasible net w a` (and hence
`IsP1Feasible net w`), assuming only `0 < net.weightSensing`, `0 < net.noiseVar`,
`∀ m, 0 ≤ net.eh m`, and `∀ k, 0 < net.unitScnr k`. -/
theorem theorem_1_fixed_anchor_soundness {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (hlam1 : 0 < net.weightSensing)
    (hσ : 0 < net.noiseVar)
    (heh : ∀ m, 0 ≤ net.eh m)
    (hUnit : ∀ k, 0 < net.unitScnr k)
    (anchor : TaylorAnchor M)
    {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hp3 : IsP3FixedFeasible net anchor w s a) :
    IsP2Feasible net w a := by
  rcases (isP3FixedFeasible_iff net anchor w s a).mp hp3 with
    ⟨hUc, hUcRank, hU, hFim, hLowUc, hLowU, hCRB, hRateObj, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩
  have hCRB_tr : net.weightSensing * crbTrace net w ≤ a := by
    rw [crbTrace_def, crbMatrix_def]
    exact (sum_le_iff_exists_schur hFim hlam1).mpr ⟨s.v, hSchur, hCRB⟩
  have hU_psd : ∀ j, (w.U j).PosSemidef := fun j ↦ (hU j).1
  have hCommonSum : ∀ m, ∑ j : Fin M, w.rc j ≤
      robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar := by
    intro m
    rcases hAnch m with ⟨ha1, ha2, _, _, _, _⟩
    rcases hC12 m with ⟨hc1, hc2, h1, h2, htan⟩
    have hsq := sqrt_mul_le_of_geomMeanTangent_le ha1 ha2 hc1 hc2.le htan
    exact (robustCommonRate_ge_iff_bilinear_nonneg (hLowUc m)
      (net.upperChannel_posSemidef (heh m)) hU_psd hσ _).mpr ⟨s.c1 m, s.c2 m, hc1, hc2, h1, h2, hsq⟩
  have hCommonThresh : ∀ m, net.commonRateThresh ≤
      robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar := by
    intro m
    rcases hAnch m with ⟨_, _, ha3, ha4, _, _⟩
    rcases hC34 m with ⟨hc3, hc4, h3, h4, htan⟩
    have hsq := sqrt_mul_le_of_geomMeanTangent_le ha3 ha4 hc3 hc4.le htan
    exact (robustCommonRate_ge_iff_bilinear_nonneg (hLowUc m)
      (net.upperChannel_posSemidef (heh m)) hU_psd hσ _).mpr ⟨s.c3 m, s.c4 m, hc3, hc4, h3, h4, hsq⟩
  have hPrivateThresh : ∀ m, net.privateRateThresh ≤
      robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m := by
    intro m
    rcases hAnch m with ⟨_, _, _, _, ha5, ha6⟩
    rcases hC56 m with ⟨hc5, hc6, h5, h6, htan⟩
    have hsq := sqrt_mul_le_of_geomMeanTangent_le ha5 ha6 hc5 hc6.le htan
    exact robustPrivateRate_ge_of_bilinear_nonneg m (hLowU m)
      (net.upperChannel_posSemidef (heh m)) hU_psd hσ hc5 hc6 h5 h6 hsq
  have hScnrDiff : ∀ i j,
      |w.o i * net.unitScnr i - w.o j * net.unitScnr j| ≤ net.scnrTol :=
    (scnr_interval_iff_power_interval w.o net.unitScnr hUnit net.scnrTol).mpr hScnr
  rw [isP2Feasible_iff, isP1Feasible_iff]
  exact ⟨⟨hUc, le_of_eq hUcRank, fun m ↦ ⟨(hU m).1, le_of_eq (hU m).2⟩, hFim, hLowUc, hLowU,
    hCommonSum, hCommonThresh, hPrivateThresh, hPow, hONN, hScnrDiff⟩, hCRB_tr, hRateObj⟩

/-- Exact existential convexification equivalence: under `0 < net.weightSensing`,
`0 < net.noiseVar`, `0 < net.commonRateThresh`, `0 < net.privateRateThresh`, `∀ m, 0 ≤ net.eh m`,
and `∀ k, 0 < net.unitScnr k`, `(w, a)` satisfies `IsP2Feasible net w a` if and only if there exist
positive Taylor expansion points `anchor` and slack variables `s` satisfying
`IsP3FixedFeasible net anchor w s a`. -/
theorem theorem_1_exact_equiv {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (hlam1 : 0 < net.weightSensing)
    (hσ : 0 < net.noiseVar)
    (hIc : 0 < net.commonRateThresh)
    (hIp : 0 < net.privateRateThresh)
    (heh : ∀ m, 0 ≤ net.eh m)
    (hUnit : ∀ k, 0 < net.unitScnr k)
    {w : WaveformDesign nt M K} {a : ℝ} :
    IsP2Feasible net w a ↔
      ∃ (anchor : TaylorAnchor M) (s : P3Slack M K),
        IsP3FixedFeasible net anchor w s a := by
  constructor
  · intro hp2
    rcases (isP2Feasible_iff net w a).mp hp2 with ⟨hp1, hCRB, hRateObj⟩
    have ⟨hUcRank1, hURank1⟩ := p1_feasible_rank_eq_one net hσ hIc hIp heh hp1
    rcases (isP1Feasible_iff net w).mp hp1 with
      ⟨hUc, _, hU, hFim, hLowUc, hLowU, hCommonSum, hCommonThresh, hPrivateThresh,
        hPow, hONN, hScnr⟩
    have hU_psd : ∀ j, (w.U j).PosSemidef := fun j ↦ (hU j).1
    have hCRB' : net.weightSensing * (net.fim w)⁻¹.trace ≤ a := by
      rwa [crbTrace_def, crbMatrix_def] at hCRB
    obtain ⟨v, hSchur, hSumV⟩ := (sum_le_iff_exists_schur hFim hlam1).mp hCRB'
    have hex34 : ∀ m : Fin M, ∃ c34 : ℝ × ℝ,
        0 < c34.1 ∧ 0 < c34.2 ∧
        (2 : ℝ) ^ net.commonRateThresh - 1 ≤ c34.1 ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ c34.2 ∧
        Real.sqrt (c34.1 * c34.2) ≤ Real.sqrt ((net.lowerChannel m * w.Uc).trace.re) := by
      intro m
      obtain ⟨c3, c4, hc3, hc4, h3, h4, hsq⟩ :=
        (robustCommonRate_ge_iff_bilinear_pos (hLowUc m) (net.upperChannel_posSemidef (heh m))
          hU_psd hσ hIc).mp (hCommonThresh m)
      exact ⟨(c3, c4), hc3, hc4, h3, h4, hsq⟩
    have hex12 : ∀ m : Fin M, ∃ c12 : ℝ × ℝ,
        0 < c12.1 ∧ 0 < c12.2 ∧
        (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤ c12.1 ∧
        (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar ≤ c12.2 ∧
        Real.sqrt (c12.1 * c12.2) ≤ Real.sqrt ((net.lowerChannel m * w.Uc).trace.re) := by
      intro m
      obtain ⟨⟨c3, c4⟩, hc3, hc4, _, _, hsq34⟩ := hex34 m
      have hA_pos : 0 < (net.lowerChannel m * w.Uc).trace.re :=
        Real.sqrt_pos.mp (lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hc3 hc4)) hsq34)
      let B := (∑ j : Fin M, (net.upperChannel m * w.U j).trace.re) + net.noiseVar
      have hsum_nn : 0 ≤ ∑ j : Fin M, (net.upperChannel m * w.U j).trace.re :=
        Finset.sum_nonneg fun j _ ↦
          re_trace_posSemidef_mul_nonneg (net.upperChannel_posSemidef (heh m)) (hU_psd j)
      have hB_pos : 0 < B := by dsimp only [B]; linarith
      have hrate := hCommonSum m
      rw [robustCommonRate_def, robustCommonSinr_def] at hrate
      have h1AB : 0 < 1 + (net.lowerChannel m * w.Uc).trace.re / B := by positivity
      have hrpow := (Real.le_logb_iff_rpow_le (by norm_num) h1AB).mp hrate
      have hsub_le : (2 : ℝ) ^ (∑ j : Fin M, w.rc j) - 1 ≤
          (net.lowerChannel m * w.Uc).trace.re / B := by linarith
      refine ⟨((net.lowerChannel m * w.Uc).trace.re / B, B),
        div_pos hA_pos hB_pos, hB_pos, hsub_le, le_rfl, ?_⟩
      dsimp only
      rw [div_mul_cancel₀ _ hB_pos.ne']
    have hex56 : ∀ m : Fin M, ∃ c56 : ℝ × ℝ,
        0 < c56.1 ∧ 0 < c56.2 ∧
        (2 : ℝ) ^ net.privateRateThresh - 1 ≤ c56.1 ∧
        (∑ j ∈ Finset.univ.erase m, (net.upperChannel m * w.U j).trace.re) +
          net.noiseVar ≤ c56.2 ∧
        Real.sqrt (c56.1 * c56.2) ≤ Real.sqrt ((net.lowerChannel m * w.U m).trace.re) := by
      intro m
      obtain ⟨c5, c6, hc5, hc6, h5, h6, hsq⟩ :=
        (robustPrivateRate_ge_iff_bilinear_pos m (hLowU m) (net.upperChannel_posSemidef (heh m))
          hU_psd hσ hIp).mp (hPrivateThresh m)
      exact ⟨(c5, c6), hc5, hc6, h5, h6, hsq⟩
    choose c12 hc12 using hex12
    choose c34 hc34 using hex34
    choose c56 hc56 using hex56
    let anchor : TaylorAnchor M :=
      { c1₀ := fun m ↦ (c12 m).1
        c2₀ := fun m ↦ (c12 m).2
        c3₀ := fun m ↦ (c34 m).1
        c4₀ := fun m ↦ (c34 m).2
        c5₀ := fun m ↦ (c56 m).1
        c6₀ := fun m ↦ (c56 m).2 }
    let s : P3Slack M K :=
      { v := v
        c1 := fun m ↦ (c12 m).1
        c2 := fun m ↦ (c12 m).2
        c3 := fun m ↦ (c34 m).1
        c4 := fun m ↦ (c34 m).2
        c5 := fun m ↦ (c56 m).1
        c6 := fun m ↦ (c56 m).2 }
    refine ⟨anchor, s, (isP3FixedFeasible_iff net anchor w s a).mpr ?_⟩
    refine ⟨hUc, hUcRank1, fun m ↦ ⟨(hU m).1, hURank1 m⟩, hFim, hLowUc, hLowU,
      hSumV, hRateObj, hPow, hSchur, ?_, ?_, ?_, ?_, hONN,
      (scnr_interval_iff_power_interval w.o net.unitScnr hUnit net.scnrTol).mp hScnr⟩
    · intro m
      exact ⟨(hc12 m).1, (hc12 m).2.1, (hc34 m).1, (hc34 m).2.1, (hc56 m).1, (hc56 m).2.1⟩
    · intro m
      rcases hc12 m with ⟨hc1, hc2, h1, h2, hsq⟩
      refine ⟨hc1.le, hc2, h1, h2, ?_⟩
      simpa [anchor, s, geomMeanTangent_self] using hsq
    · intro m
      rcases hc34 m with ⟨hc3, hc4, h3, h4, hsq⟩
      refine ⟨hc3.le, hc4, h3, h4, ?_⟩
      simpa [anchor, s, geomMeanTangent_self] using hsq
    · intro m
      rcases hc56 m with ⟨hc5, hc6, h5, h6, hsq⟩
      refine ⟨hc5.le, hc6, h5, h6, ?_⟩
      simpa [anchor, s, geomMeanTangent_self] using hsq
  · rintro ⟨anchor, s, hp3⟩
    exact theorem_1_fixed_anchor_soundness net hlam1 hσ heh hUnit anchor hp3

/-! ### Imperfect-CSI Worst-Case Soundness and Exact-Channel Guarantees -/

/-- Worst-case `robustCommonRate` on `(channelLowerMat hes eh, channelUpperMat hes eh)` lower-bounds
the exact `commonRateMat` on `rankOneHermitian (hes + her)` for every perturbation
`‖her‖₂ ≤ eh`. -/
theorem robustCommonRate_le_actual {nt M : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh)
    {Uc : Matrix (Fin nt) (Fin nt) ℂ} (hUc : Uc.PosSemidef)
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (hU : ∀ j, (U j).PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq)
    (hLowNN : 0 ≤ (channelLowerMat hes eh * Uc).trace.re) :
    robustCommonRate (channelLowerMat hes eh) (channelUpperMat hes eh) Uc U σSq ≤
      commonRateMat (rankOneHermitian (hes + her)) Uc U σSq := by
  have hNum := (re_trace_csi_bounds hes her h_err hUc).1
  have hDen : ∀ j, (rankOneHermitian (hes + her) * U j).trace.re ≤
      (channelUpperMat hes eh * U j).trace.re :=
    fun j ↦ (re_trace_csi_bounds hes her h_err (hU j)).2
  have hsum_le : ∑ j : Fin M, (rankOneHermitian (hes + her) * U j).trace.re ≤
      ∑ j : Fin M, (channelUpperMat hes eh * U j).trace.re :=
    Finset.sum_le_sum fun j _ ↦ hDen j
  have hActNN : 0 ≤ ∑ j : Fin M, (rankOneHermitian (hes + her) * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦
      re_trace_posSemidef_mul_nonneg (rankOneHermitian_posSemidef _) (hU j)
  have hDenPos : 0 < (∑ j : Fin M, (rankOneHermitian (hes + her) * U j).trace.re) + σSq := by
    linarith
  have hsinr : robustCommonSinr (channelLowerMat hes eh) (channelUpperMat hes eh) Uc U σSq ≤
      commonSinrMat (rankOneHermitian (hes + her)) Uc U σSq := by
    rw [robustCommonSinr_def, commonSinrMat_def]
    exact div_le_div₀ (hLowNN.trans hNum) hNum hDenPos (by linarith)
  have hsinr_nn : 0 ≤
      robustCommonSinr (channelLowerMat hes eh) (channelUpperMat hes eh) Uc U σSq := by
    rw [robustCommonSinr_def]
    exact div_nonneg hLowNN (by linarith)
  rw [robustCommonRate_def, commonRateMat_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Worst-case `robustPrivateRate` on `(channelLowerMat hes eh, channelUpperMat hes eh)`
lower-bounds the exact `privateRateMat` on `rankOneHermitian (hes + her)` for every perturbation
`‖her‖₂ ≤ eh`. -/
theorem robustPrivateRate_le_actual {nt M : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh)
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (hU : ∀ j, (U j).PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) (m : Fin M)
    (hLowNN : 0 ≤ (channelLowerMat hes eh * U m).trace.re) :
    robustPrivateRate (channelLowerMat hes eh) (channelUpperMat hes eh) U σSq m ≤
      privateRateMat (rankOneHermitian (hes + her)) U σSq m := by
  have hNum := (re_trace_csi_bounds hes her h_err (hU m)).1
  have hsum_le : ∑ j ∈ Finset.univ.erase m, (rankOneHermitian (hes + her) * U j).trace.re ≤
      ∑ j ∈ Finset.univ.erase m, (channelUpperMat hes eh * U j).trace.re :=
    Finset.sum_le_sum fun j _ ↦ (re_trace_csi_bounds hes her h_err (hU j)).2
  have hActNN : 0 ≤ ∑ j ∈ Finset.univ.erase m, (rankOneHermitian (hes + her) * U j).trace.re :=
    Finset.sum_nonneg fun j _ ↦
      re_trace_posSemidef_mul_nonneg (rankOneHermitian_posSemidef _) (hU j)
  have hDenPos : 0 < (∑ j ∈ Finset.univ.erase m,
      (rankOneHermitian (hes + her) * U j).trace.re) + σSq := by linarith
  have hsinr : robustPrivateSinr (channelLowerMat hes eh) (channelUpperMat hes eh) U σSq m ≤
      privateSinrMat (rankOneHermitian (hes + her)) U σSq m := by
    rw [robustPrivateSinr_def, privateSinrMat_def]
    exact div_le_div₀ (hLowNN.trans hNum) hNum hDenPos (by linarith)
  have hsinr_nn : 0 ≤
      robustPrivateSinr (channelLowerMat hes eh) (channelUpperMat hes eh) U σSq m := by
    rw [robustPrivateSinr_def]
    exact div_nonneg hLowNN (by linarith)
  rw [robustPrivateRate_def, privateRateMat_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Direct imperfect-CSI tangent-to-rate guarantee for the common stream: if `geomMeanTangent`
is bounded by `√(Re Tr(channelLowerMat hes eh * Uc))` and `c₂` upper-bounds the worst-case
interference on `channelUpperMat hes eh`, then `r ≤ commonRateMat (rankOneHermitian (hes + her))`
holds for every `‖her‖₂ ≤ eh` (with nonnegativity of `Re Tr(channelLowerMat hes eh * Uc)` deduced
automatically from `geomMeanTangent_pos`). -/
theorem robust_csi_commonRate_ge {nt M : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh)
    {Uc : Matrix (Fin nt) (Fin nt) ℂ} (hUc : Uc.PosSemidef)
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (hU : ∀ j, (U j).PosSemidef)
    {σSq r c₁ c₂ c₁₀ c₂₀ : ℝ} (hσ : 0 < σSq) (hc₁₀ : 0 < c₁₀) (hc₂₀ : 0 < c₂₀)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (h1 : (2 : ℝ) ^ r - 1 ≤ c₁)
    (h2 : (∑ j : Fin M, (channelUpperMat hes eh * U j).trace.re) + σSq ≤ c₂)
    (htan : geomMeanTangent c₁₀ c₂₀ c₁ c₂ ≤
      Real.sqrt ((channelLowerMat hes eh * Uc).trace.re)) :
    r ≤ commonRateMat (rankOneHermitian (hes + her)) Uc U σSq := by
  have heh : 0 ≤ eh := (norm_nonneg _).trans h_err
  have hpos : 0 < Real.sqrt ((channelLowerMat hes eh * Uc).trace.re) :=
    lt_of_lt_of_le (geomMeanTangent_pos hc₁₀ hc₂₀ hc₁ hc₂) htan
  have hLowNN : 0 ≤ (channelLowerMat hes eh * Uc).trace.re := (Real.sqrt_pos.mp hpos).le
  have hrob : r ≤ robustCommonRate (channelLowerMat hes eh) (channelUpperMat hes eh) Uc U σSq :=
    (robustCommonRate_ge_iff_bilinear_nonneg hLowNN (channelUpperMat_posSemidef hes heh)
      hU hσ r).mpr
      ⟨c₁, c₂, hc₁, hc₂, h1, h2, sqrt_mul_le_of_geomMeanTangent_le hc₁₀ hc₂₀ hc₁ hc₂.le htan⟩
  exact hrob.trans (robustCommonRate_le_actual hes her h_err hUc hU hσ hLowNN)

/-- Direct imperfect-CSI tangent-to-rate guarantee for private stream `m`, deducing nonnegativity
of `Re Tr(channelLowerMat hes eh * U m)` automatically from `geomMeanTangent_pos`. -/
theorem robust_csi_privateRate_ge {nt M : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh)
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ} (hU : ∀ j, (U j).PosSemidef)
    {σSq r c₅ c₆ c₅₀ c₆₀ : ℝ} (hσ : 0 < σSq) (hc₅₀ : 0 < c₅₀) (hc₆₀ : 0 < c₆₀)
    (hc₅ : 0 ≤ c₅) (hc₆ : 0 < c₆) (m : Fin M)
    (h5 : (2 : ℝ) ^ r - 1 ≤ c₅)
    (h6 : (∑ j ∈ Finset.univ.erase m, (channelUpperMat hes eh * U j).trace.re) + σSq ≤ c₆)
    (htan : geomMeanTangent c₅₀ c₆₀ c₅ c₆ ≤
      Real.sqrt ((channelLowerMat hes eh * U m).trace.re)) :
    r ≤ privateRateMat (rankOneHermitian (hes + her)) U σSq m := by
  have heh : 0 ≤ eh := (norm_nonneg _).trans h_err
  have hpos : 0 < Real.sqrt ((channelLowerMat hes eh * U m).trace.re) :=
    lt_of_lt_of_le (geomMeanTangent_pos hc₅₀ hc₆₀ hc₅ hc₆) htan
  have hLowNN : 0 ≤ (channelLowerMat hes eh * U m).trace.re := (Real.sqrt_pos.mp hpos).le
  have hrob : r ≤ robustPrivateRate (channelLowerMat hes eh) (channelUpperMat hes eh) U σSq m :=
    robustPrivateRate_ge_of_bilinear_nonneg m hLowNN (channelUpperMat_posSemidef hes heh)
      hU hσ hc₅ hc₆ h5 h6 (sqrt_mul_le_of_geomMeanTangent_le hc₅₀ hc₆₀ hc₅ hc₆.le htan)
  exact hrob.trans (robustPrivateRate_le_actual hes her h_err hU hσ m hLowNN)

/-- Every robust feasible waveform (`IsP1Feasible net w`) simultaneously satisfies exact-CSI
nominal feasibility `IsP1NominalFeasible net (fun m ↦ net.hes m + her m) w` and lower-bounds the
nominal minimum user rate for every channel error realization `‖her m‖₂ ≤ net.eh m`. -/
theorem isP1NominalFeasible_of_robust {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] (hσ : 0 < net.noiseVar)
    {her : Fin M → Fin nt → ℂ}
    (herr : ∀ m, ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm (her m)‖ ≤ net.eh m)
    {w : WaveformDesign nt M K} (hp1 : IsP1Feasible net w) :
    IsP1NominalFeasible net (fun m ↦ net.hes m + her m) w ∧
      minUserRate net w ≤ nominalMinUserRate net (fun m ↦ net.hes m + her m) w := by
  rcases (isP1Feasible_iff net w).mp hp1 with
    ⟨hUc, hUcRank, hU, hFim, hLowUc, hLowU, hCommonSum, hCommonThresh, hPrivateThresh,
      hPow, hONN, hScnr⟩
  have hU_psd : ∀ j, (w.U j).PosSemidef := fun j ↦ (hU j).1
  have hComLe : ∀ m,
      robustCommonRate (net.lowerChannel m) (net.upperChannel m) w.Uc w.U net.noiseVar ≤
        commonRateMat (rankOneHermitian (net.hes m + her m)) w.Uc w.U net.noiseVar := fun m ↦ by
    rw [RsmaIsacNetwork.lowerChannel_def, RsmaIsacNetwork.upperChannel_def]
    exact robustCommonRate_le_actual (net.hes m) (her m) (herr m) hUc hU_psd hσ
      (by simpa [RsmaIsacNetwork.lowerChannel_def] using hLowUc m)
  have hPrivLe : ∀ m,
      robustPrivateRate (net.lowerChannel m) (net.upperChannel m) w.U net.noiseVar m ≤
        privateRateMat (rankOneHermitian (net.hes m + her m)) w.U net.noiseVar m := fun m ↦ by
    rw [RsmaIsacNetwork.lowerChannel_def, RsmaIsacNetwork.upperChannel_def]
    exact robustPrivateRate_le_actual (net.hes m) (her m) (herr m) hU_psd hσ m
      (by simpa [RsmaIsacNetwork.lowerChannel_def] using hLowU m)
  refine ⟨(isP1NominalFeasible_iff net _ w).mpr
    ⟨hUc, hUcRank, hU, hFim,
      fun m ↦ (hCommonSum m).trans (hComLe m),
      fun m ↦ (hCommonThresh m).trans (hComLe m),
      fun m ↦ (hPrivateThresh m).trans (hPrivLe m),
      hPow, hONN, hScnr⟩, ?_⟩
  rw [minUserRate_def, nominalMinUserRate_def, Finset.le_inf'_iff]
  intro m _
  refine (Finset.inf'_le (userTotalRate net w) (Finset.mem_univ m)).trans ?_
  rw [userTotalRate_def, nominalUserTotalRate_def]
  linarith [hPrivLe m]

/-- End-to-end imperfect-CSI guarantee for convexified waveform solutions: every `(w, s, a)`
satisfying `IsP3FixedFeasible net anchor w s a` satisfies exact-CSI `IsP1NominalFeasible` and
guarantees `minUserRate net w ≤ nominalMinUserRate net (fun m ↦ net.hes m + her m) w` across all
channel realizations `‖her m‖₂ ≤ net.eh m`. -/
theorem isP1NominalFeasible_of_isP3FixedFeasible {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) [NeZero M] [NeZero K]
    (hlam1 : 0 < net.weightSensing) (hσ : 0 < net.noiseVar)
    (hUnit : ∀ k, 0 < net.unitScnr k)
    {her : Fin M → Fin nt → ℂ}
    (herr : ∀ m, ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm (her m)‖ ≤ net.eh m)
    (anchor : TaylorAnchor M) {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hp3 : IsP3FixedFeasible net anchor w s a) :
    IsP1NominalFeasible net (fun m ↦ net.hes m + her m) w ∧
      minUserRate net w ≤ nominalMinUserRate net (fun m ↦ net.hes m + her m) w := by
  have heh : ∀ m, 0 ≤ net.eh m := fun m ↦ (norm_nonneg _).trans (herr m)
  have hp2 := theorem_1_fixed_anchor_soundness net hlam1 hσ heh hUnit anchor hp3
  exact isP1NominalFeasible_of_robust net hσ herr ((isP2Feasible_iff net w a).mp hp2).1

/-- Under perfect CSI (`∀ m, net.eh m = 0`), worst-case robust feasibility `IsP1Feasible net w` is
equivalent to exact-CSI nominal feasibility `IsP1NominalFeasible net net.hes w`, and
`minUserRate net w = nominalMinUserRate net net.hes w`. -/
theorem isP1Feasible_iff_nominal_of_eh_zero {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] (heh : ∀ m, net.eh m = 0) (w : WaveformDesign nt M K) :
    (IsP1Feasible net w ↔ IsP1NominalFeasible net net.hes w) ∧
      minUserRate net w = nominalMinUserRate net net.hes w := by
  have hlow : ∀ m, net.lowerChannel m = rankOneHermitian (net.hes m) := fun m ↦ by
    rw [RsmaIsacNetwork.lowerChannel_def, heh m, channelLowerMat_zero]
  have hupp : ∀ m, net.upperChannel m = rankOneHermitian (net.hes m) := fun m ↦ by
    rw [RsmaIsacNetwork.upperChannel_def, heh m, channelUpperMat_zero]
  refine ⟨?_, ?_⟩
  · rw [isP1Feasible_iff, isP1NominalFeasible_iff]
    constructor
    · rintro ⟨hUc, hUcR, hU, hFim, _, _, hCS, hCT, hPT, hPow, hO, hScnr⟩
      refine ⟨hUc, hUcR, hU, hFim, ?_, ?_, ?_, hPow, hO, hScnr⟩
      · intro m; simpa [hlow m, hupp m] using hCS m
      · intro m; simpa [hlow m, hupp m] using hCT m
      · intro m; simpa [hlow m, hupp m] using hPT m
    · rintro ⟨hUc, hUcR, hU, hFim, hCS, hCT, hPT, hPow, hO, hScnr⟩
      refine ⟨hUc, hUcR, hU, hFim, ?_, ?_, ?_, ?_, ?_, hPow, hO, hScnr⟩
      · intro m
        rw [hlow m]
        exact re_trace_posSemidef_mul_nonneg (rankOneHermitian_posSemidef _) hUc
      · intro m
        rw [hlow m]
        exact re_trace_posSemidef_mul_nonneg (rankOneHermitian_posSemidef _) (hU m).1
      · intro m; simpa [hlow m, hupp m] using hCS m
      · intro m; simpa [hlow m, hupp m] using hCT m
      · intro m; simpa [hlow m, hupp m] using hPT m
  · rw [minUserRate_def, nominalMinUserRate_def]
    congr 1
    ext m
    simp [userTotalRate_def, nominalUserTotalRate_def, hlow m, hupp m]

/-! ### Normalized Hermitian Rank-One Penalty Relaxation -/

private lemma conj_rankOneHermitian_unitary {nt : ℕ} (W : Matrix (Fin nt) (Fin nt) ℂ)
    (v₀ : Fin nt → ℂ) :
    star W * rankOneHermitian v₀ * W = rankOneHermitian (Wᴴ *ᵥ v₀) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneHermitian_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Matrix.star_apply, star_sum, star_mul', star_star]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma unitary_mulVec_norm_sq {nt : ℕ} {W : Matrix (Fin nt) (Fin nt) ℂ}
    (hW : Wᴴ * W = 1) (v₀ : Fin nt → ℂ) :
    (∑ i : Fin nt, ‖(Wᴴ *ᵥ v₀) i‖ ^ 2) = ∑ i : Fin nt, ‖v₀ i‖ ^ 2 := by
  have heq : (∑ i : Fin nt, ‖(Wᴴ *ᵥ v₀) i‖ ^ 2) = (star (Wᴴ *ᵥ v₀) ⬝ᵥ (Wᴴ *ᵥ v₀)).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hunit' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hdot : star (Wᴴ *ᵥ v₀) ⬝ᵥ (Wᴴ *ᵥ v₀) = star v₀ ⬝ᵥ v₀ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ y : Fin nt, ∑ x : Fin nt, ∑ i : Fin nt,
        (W y x * star (v₀ y)) * (star (W i x) * v₀ i)) =
        ∑ y : Fin nt, ∑ i : Fin nt,
          (∑ x : Fin nt, W y x * star (W i x)) * (star (v₀ y) * v₀ i) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrow : ∀ i : Fin nt, (∑ x : Fin nt, W y x * star (W i x)) =
        (1 : Matrix (Fin nt) (Fin nt) ℂ) y i := fun i ↦ by
      have hcell := congrFun (congrFun hunit' y) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hcell
    simp_rw [hrow, Matrix.one_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro i _ hiy; simp [Ne.symm hiy]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  have hv_dot : (star v₀ ⬝ᵥ v₀).re = ∑ i : Fin nt, ‖v₀ i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [heq, hdot, hv_dot]

private lemma spectral_rankOne_mul_trace {nt : ℕ} {U : Matrix (Fin nt) (Fin nt) ℂ}
    (hHU : U.IsHermitian) (v₀ : Fin nt → ℂ) :
    let W : Matrix (Fin nt) (Fin nt) ℂ := (hHU.eigenvectorUnitary : Matrix (Fin nt) (Fin nt) ℂ)
    (rankOneHermitian v₀ * U).trace.re =
      ∑ i : Fin nt, hHU.eigenvalues i * ‖(Wᴴ *ᵥ v₀) i‖ ^ 2 := by
  intro W
  have hspec := hHU.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcyc : (rankOneHermitian v₀ *
      (W * Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ) * star W)).trace =
      ((star W * rankOneHermitian v₀ * W) *
        Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ)).trace := by
    have hassoc : rankOneHermitian v₀ *
        (W * Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ) * star W) =
        (rankOneHermitian v₀ * W *
          Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ)) * star W := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [hspec]
  rw [hcyc, conj_rankOneHermitian_unitary W v₀]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, rankOneHermitian_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hsq : ((Wᴴ *ᵥ v₀) i * star ((Wᴴ *ᵥ v₀) i)) = ((‖(Wᴴ *ᵥ v₀) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change ((Wᴴ *ᵥ v₀) i * star ((Wᴴ *ᵥ v₀) i) * (hHU.eigenvalues i : ℂ)).re =
      hHU.eigenvalues i * ‖(Wᴴ *ᵥ v₀) i‖ ^ 2
    rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Nonnegativity of `rankOnePenaltyTerm v₀ U = Re Tr(U) - Re Tr((v₀ v₀ᴴ) U)` whenever
`∑ i, ‖v₀ i‖^2 ≤ 1` and `U.PosSemidef`. -/
theorem rankOnePenaltyTerm_nonneg {nt : ℕ} {v₀ : Fin nt → ℂ}
    (hv₀ : ∑ i : Fin nt, ‖v₀ i‖ ^ 2 ≤ 1)
    {U : Matrix (Fin nt) (Fin nt) ℂ} (hU : U.PosSemidef) :
    0 ≤ rankOnePenaltyTerm v₀ U := by
  rw [rankOnePenaltyTerm_def]
  let hHU : U.IsHermitian := hU.1
  let W : Matrix (Fin nt) (Fin nt) ℂ := (hHU.eigenvectorUnitary : Matrix (Fin nt) (Fin nt) ℂ)
  have hU_tr : U.trace.re = ∑ i : Fin nt, hHU.eigenvalues i := by
    have htr := hHU.trace_eq_sum_eigenvalues
    rw [htr, Complex.re_sum]
    simp
  have hW_unit : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hHU.eigenvectorUnitary.2
  have hz_sum := unitary_mulVec_norm_sq hW_unit v₀
  have hprod := spectral_rankOne_mul_trace hHU v₀
  rw [hU_tr, hprod, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have heig : 0 ≤ hHU.eigenvalues i := hU.eigenvalues_nonneg i
  have hv_le : ‖(Wᴴ *ᵥ v₀) i‖ ^ 2 ≤ 1 := by
    have hterm : ‖(Wᴴ *ᵥ v₀) i‖ ^ 2 ≤ ∑ j : Fin nt, ‖(Wᴴ *ᵥ v₀) j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖(Wᴴ *ᵥ v₀) j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    linarith [hterm, hz_sum, hv₀]
  have hdiff : 0 ≤ 1 - ‖(Wᴴ *ᵥ v₀) i‖ ^ 2 := sub_nonneg.mpr hv_le
  nlinarith

/-- Closed-form identity `rankOnePenaltyTerm v₀ (rankOneHermitian u) = ∑ ‖u i‖^2 - ‖v₀ᴴ u‖^2`. -/
theorem rankOnePenaltyTerm_rankOne {nt : ℕ} (v₀ u : Fin nt → ℂ) :
    rankOnePenaltyTerm v₀ (rankOneHermitian u) =
      (∑ i : Fin nt, ‖u i‖ ^ 2) - ‖star v₀ ⬝ᵥ u‖ ^ 2 := by
  rw [rankOnePenaltyTerm_def, re_trace_rankOneHermitian, re_trace_rankOneHermitian_mul]

/-- Exact vanishing of `rankOnePenaltyTerm` on aligned scalar multiples `c • rankOneHermitian v₀`
for unit-norm `v₀` (`∑ i, ‖v₀ i‖^2 = 1`). -/
theorem rankOnePenaltyTerm_eq_zero_of_aligned {nt : ℕ} {v₀ : Fin nt → ℂ}
    (hv₀ : ∑ i : Fin nt, ‖v₀ i‖ ^ 2 = 1) (c : ℝ) :
    rankOnePenaltyTerm v₀ (c • rankOneHermitian v₀) = 0 := by
  have him_zero : ∀ A : Matrix (Fin nt) (Fin nt) ℂ, A.IsHermitian → A.trace.im = 0 := by
    intro A hA
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : star (A i i) = A i i := by simpa using congrFun (congrFun hA i) i
    have him := congrArg Complex.im hi
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have htr : (c • rankOneHermitian v₀).trace.re = c := by
    have h1 : (c • rankOneHermitian v₀).trace = (c : ℂ) * (rankOneHermitian v₀).trace := by
      rw [Matrix.trace_smul, Complex.real_smul]
    rw [h1]
    have him := him_zero _ (rankOneHermitian_isHermitian v₀)
    simp [Complex.mul_re, him, re_trace_rankOneHermitian, hv₀]
  have hmul : (rankOneHermitian v₀ * (c • rankOneHermitian v₀)).trace.re = c := by
    have h1 : (rankOneHermitian v₀ * (c • rankOneHermitian v₀)).trace =
        (c : ℂ) * (rankOneHermitian v₀ * rankOneHermitian v₀).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    rw [h1]
    have hdot : ‖star v₀ ⬝ᵥ v₀‖ = 1 := by
      have hval : star v₀ ⬝ᵥ v₀ = ((∑ i : Fin nt, ‖v₀ i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hval, hv₀, Complex.ofReal_one, norm_one]
    have hre : (rankOneHermitian v₀ * rankOneHermitian v₀).trace.re = 1 := by
      rw [re_trace_rankOneHermitian_mul, hdot, one_pow]
    have hH : (rankOneHermitian v₀ * rankOneHermitian v₀).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, rankOneHermitian_apply,
        star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have him := him_zero _ hH
    simp [Complex.mul_re, him, hre]
  rw [rankOnePenaltyTerm_def, htr, hmul, sub_self]

/-- Every rank-one positive semidefinite matrix `U` (`U.PosSemidef` and `U.rank = 1`) admits a
unit-norm vector `v₀` and positive power `c > 0` with `U = c • rankOneHermitian v₀` and
`rankOnePenaltyTerm v₀ U = 0`. -/
theorem exists_unit_aligned_of_posSemidef_rank_eq_one {nt : ℕ}
    {U : Matrix (Fin nt) (Fin nt) ℂ} (hU : U.PosSemidef) (hrank : U.rank = 1) :
    ∃ (v₀ : Fin nt → ℂ) (c : ℝ),
      (∑ i : Fin nt, ‖v₀ i‖ ^ 2 = 1) ∧ 0 < c ∧
      U = c • rankOneHermitian v₀ ∧
      rankOnePenaltyTerm v₀ U = 0 := by
  obtain ⟨u, hu_ne, rfl⟩ := posSemidef_rank_eq_one_iff.mp ⟨hU, hrank⟩
  let c : ℝ := ∑ i : Fin nt, ‖u i‖ ^ 2
  have hc_pos : 0 < c := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i₀))
  have hsq_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  let v₀ : Fin nt → ℂ := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • u
  have hv₀ : ∑ i : Fin nt, ‖v₀ i‖ ^ 2 = 1 := by
    have hterm : ∀ i : Fin nt, ‖v₀ i‖ ^ 2 = c⁻¹ * ‖u i‖ ^ 2 := fun i ↦ by
      simp only [v₀, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hc_pos.le]
    simp_rw [hterm, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hc_pos.ne'
  have hU_eq : rankOneHermitian u = c • rankOneHermitian v₀ := by
    have hsmul : rankOneHermitian v₀ = c⁻¹ • rankOneHermitian u := by
      rw [rankOneHermitian_smul]
      congr 1
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), inv_pow,
        Real.sq_sqrt hc_pos.le]
    rw [hsmul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  refine ⟨v₀, c, hv₀, hc_pos, hU_eq, ?_⟩
  rw [hU_eq]
  exact rankOnePenaltyTerm_eq_zero_of_aligned hv₀ c

/-- Converse spectral rank-at-most-one characterization: for `U.PosSemidef` and unit-norm `v₀`,
`rankOnePenaltyTerm v₀ U = 0` implies `U.rank ≤ 1`. -/
theorem rank_le_one_of_rankOnePenaltyTerm_eq_zero {nt : ℕ} {v₀ : Fin nt → ℂ}
    (hv₀ : ∑ i : Fin nt, ‖v₀ i‖ ^ 2 = 1)
    {U : Matrix (Fin nt) (Fin nt) ℂ} (hU : U.PosSemidef)
    (hpen : rankOnePenaltyTerm v₀ U = 0) :
    U.rank ≤ 1 := by
  let hHU : U.IsHermitian := hU.1
  let W : Matrix (Fin nt) (Fin nt) ℂ := (hHU.eigenvectorUnitary : Matrix (Fin nt) (Fin nt) ℂ)
  let z : Fin nt → ℂ := Wᴴ *ᵥ v₀
  have hU_tr : U.trace.re = ∑ i : Fin nt, hHU.eigenvalues i := by
    have htr := hHU.trace_eq_sum_eigenvalues
    rw [htr, Complex.re_sum]
    simp
  have hW_unit : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hHU.eigenvectorUnitary.2
  have hz_sum : (∑ i : Fin nt, ‖z i‖ ^ 2) = 1 := by
    simpa [z] using (unitary_mulVec_norm_sq hW_unit v₀).trans hv₀
  have hprod : (rankOneHermitian v₀ * U).trace.re =
      ∑ i : Fin nt, hHU.eigenvalues i * ‖z i‖ ^ 2 :=
    spectral_rankOne_mul_trace hHU v₀
  have hsum_zero : ∑ i : Fin nt, hHU.eigenvalues i * (1 - ‖z i‖ ^ 2) = 0 := by
    have hsub : rankOnePenaltyTerm v₀ U =
        ∑ i : Fin nt, hHU.eigenvalues i * (1 - ‖z i‖ ^ 2) := by
      rw [rankOnePenaltyTerm_def, hU_tr, hprod, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hterm_nn : ∀ i : Fin nt, 0 ≤ hHU.eigenvalues i * (1 - ‖z i‖ ^ 2) := by
    intro i
    have hz_le : ‖z i‖ ^ 2 ≤ 1 := by
      have hterm := Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
      linarith [hterm, hz_sum]
    exact mul_nonneg (hU.eigenvalues_nonneg i) (sub_nonneg.mpr hz_le)
  have hterm_zero : ∀ i : Fin nt, hHU.eigenvalues i * (1 - ‖z i‖ ^ 2) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum_zero i (Finset.mem_univ i)
  have hcard : Fintype.card {i : Fin nt // hHU.eigenvalues i ≠ 0} ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
    have hzi : ‖z i‖ ^ 2 = 1 := by
      rcases mul_eq_zero.mp (hterm_zero i) with heig | h1
      · exact False.elim (hi heig)
      · linarith
    have hzj : ‖z j‖ ^ 2 = 1 := by
      rcases mul_eq_zero.mp (hterm_zero j) with heig | h1
      · exact False.elim (hj heig)
      · linarith
    by_contra hij
    have hij_val : i ≠ j := fun h ↦ hij (Subtype.ext h)
    have hsum2 : ‖z i‖ ^ 2 + ‖z j‖ ^ 2 ≤ ∑ k : Fin nt, ‖z k‖ ^ 2 :=
      Finset.add_le_sum (f := fun k ↦ ‖z k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ i) (Finset.mem_univ j) hij_val
    linarith [hz_sum, hzi, hzj]
  simpa [hHU.rank_eq_card_non_zero_eigs] using hcard

/-- Zero-penalty preservation: if `(w, s, a)` satisfies `IsP3FixedFeasible net anchor w s a` and
reference vectors `(vc, vm)` have vanishing `rankOnePenaltyTerm` on `w.Uc` and `w.U m`, then
`(w, s, a)` satisfies `IsP4Feasible net anchor vc vm ξc ξm w s a` for arbitrary penalty weights
`(ξc, ξm)`. -/
theorem isP4Feasible_of_zero_penalty {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    {vc : Fin nt → ℂ} {vm : Fin M → Fin nt → ℂ}
    (ξc : ℝ) (ξm : Fin M → ℝ)
    {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hpen_c : rankOnePenaltyTerm vc w.Uc = 0)
    (hpen_m : ∀ m, rankOnePenaltyTerm (vm m) (w.U m) = 0)
    (hp3 : IsP3FixedFeasible net anchor w s a) :
    IsP4Feasible net anchor vc vm ξc ξm w s a := by
  rcases (isP3FixedFeasible_iff net anchor w s a).mp hp3 with
    ⟨hUc, _, hU, hFim, hLowUc, hLowU, hCRB, hRateObj, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩
  have hp4_lhs : p4LeftHandSide net vc vm ξc ξm w s ≤ a := by
    rw [p4LeftHandSide_def, hpen_c, mul_zero, add_zero]
    have hzero : ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hpen_m m, mul_zero]
    linarith
  exact (isP4Feasible_iff net anchor vc vm ξc ξm w s a).mpr
    ⟨hUc, fun m ↦ (hU m).1, hFim, hLowUc, hLowU, hp4_lhs, hRateObj, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩

/-- Callback-free penalty relaxation: every `(w, s, a)` satisfying `IsP3FixedFeasible` admits
unit-norm principal eigenvectors `(vc, vm)` with vanishing `rankOnePenaltyTerm` on `w.Uc` and
every `w.U m`, making `IsP4Feasible net anchor vc vm ξc ξm w s a` hold at the same bound `a` for
all penalty weights `ξc` and `ξm`. -/
theorem p4_relaxes_p3 {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    (ξc : ℝ) (ξm : Fin M → ℝ)
    {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hp3 : IsP3FixedFeasible net anchor w s a) :
    ∃ (vc : Fin nt → ℂ) (vm : Fin M → Fin nt → ℂ),
      (∑ i : Fin nt, ‖vc i‖ ^ 2 = 1) ∧
      (∀ m, ∑ i : Fin nt, ‖vm m i‖ ^ 2 = 1) ∧
      rankOnePenaltyTerm vc w.Uc = 0 ∧
      (∀ m, rankOnePenaltyTerm (vm m) (w.U m) = 0) ∧
      IsP4Feasible net anchor vc vm ξc ξm w s a := by
  rcases (isP3FixedFeasible_iff net anchor w s a).mp hp3 with ⟨hUc, hUcRank, hU, _⟩
  obtain ⟨vc, _, hvc, _, _, hpen_c⟩ :=
    exists_unit_aligned_of_posSemidef_rank_eq_one hUc hUcRank
  have hex_m : ∀ m : Fin M, ∃ v : Fin nt → ℂ,
      (∑ i : Fin nt, ‖v i‖ ^ 2 = 1) ∧ rankOnePenaltyTerm v (w.U m) = 0 := by
    intro m
    obtain ⟨v, _, hv, _, _, hpen⟩ :=
      exists_unit_aligned_of_posSemidef_rank_eq_one (hU m).1 (hU m).2
    exact ⟨v, hv, hpen⟩
  choose vm hvm using hex_m
  exact ⟨vc, vm, hvc, fun m ↦ (hvm m).1, hpen_c, fun m ↦ (hvm m).2,
    isP4Feasible_of_zero_penalty net anchor ξc ξm hpen_c (fun m ↦ (hvm m).2) hp3⟩

/-- Shifted-bound relaxation for arbitrary sub-unit reference directions `(vc, vm)` and nonnegative
penalty weights `0 ≤ ξc`, `∀ m, 0 ≤ ξm m`: every `IsP3FixedFeasible net anchor w s a` point is
`IsP4Feasible` at `a + ξc * rankOnePenaltyTerm vc w.Uc + ∑ m, ξm m * rankOnePenaltyTerm (vm m)
(w.U m)`. -/
theorem isP4Feasible_shift_of_isP3FixedFeasible {nt nr M K : ℕ}
    (net : RsmaIsacNetwork nt nr M K) [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    {vc : Fin nt → ℂ} {vm : Fin M → Fin nt → ℂ}
    (hvc : ∑ i : Fin nt, ‖vc i‖ ^ 2 ≤ 1)
    (hvm : ∀ m, ∑ i : Fin nt, ‖vm m i‖ ^ 2 ≤ 1)
    {ξc : ℝ} {ξm : Fin M → ℝ} (hξc : 0 ≤ ξc) (hξm : ∀ m, 0 ≤ ξm m)
    {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hp3 : IsP3FixedFeasible net anchor w s a) :
    IsP4Feasible net anchor vc vm ξc ξm w s
      (a + ξc * rankOnePenaltyTerm vc w.Uc +
        ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m)) := by
  rcases (isP3FixedFeasible_iff net anchor w s a).mp hp3 with
    ⟨hUc, _, hU, hFim, hLowUc, hLowU, hCRB, hRateObj, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩
  have hpen_c_nn : 0 ≤ ξc * rankOnePenaltyTerm vc w.Uc :=
    mul_nonneg hξc (rankOnePenaltyTerm_nonneg hvc hUc)
  have hpen_m_nn : 0 ≤ ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hξm m) (rankOnePenaltyTerm_nonneg (hvm m) (hU m).1)
  have hp4_lhs : p4LeftHandSide net vc vm ξc ξm w s ≤
      a + ξc * rankOnePenaltyTerm vc w.Uc +
        ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m) := by
    rw [p4LeftHandSide_def]
    linarith
  exact (isP4Feasible_iff net anchor vc vm ξc ξm w s _).mpr
    ⟨hUc, fun m ↦ (hU m).1, hFim, hLowUc, hLowU, hp4_lhs, by linarith, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩

/-- Exact rank-one recovery from vanishing penalty: if `(w, s, a)` satisfies `IsP4Feasible` with
unit-norm directions `(vc, vm)` and `rankOnePenaltyTerm vc w.Uc = 0`,
`∀ m, rankOnePenaltyTerm (vm m) (w.U m) = 0`, then `(w, s, a)` satisfies `IsP3FixedFeasible` with
exact `w.Uc.rank = 1` and `∀ m, (w.U m).rank = 1` (since positive geometric-mean tangent lower
bounds force `w.Uc ≠ 0` and `w.U m ≠ 0`). -/
theorem p4_zero_penalty_implies_p3 {nt nr M K : ℕ} (net : RsmaIsacNetwork nt nr M K)
    [NeZero M] [NeZero K]
    (anchor : TaylorAnchor M)
    {vc : Fin nt → ℂ} {vm : Fin M → Fin nt → ℂ}
    (hvc : ∑ i : Fin nt, ‖vc i‖ ^ 2 = 1)
    (hvm : ∀ m, ∑ i : Fin nt, ‖vm m i‖ ^ 2 = 1)
    {ξc : ℝ} {ξm : Fin M → ℝ}
    {w : WaveformDesign nt M K} {s : P3Slack M K} {a : ℝ}
    (hpen_c : rankOnePenaltyTerm vc w.Uc = 0)
    (hpen_m : ∀ m, rankOnePenaltyTerm (vm m) (w.U m) = 0)
    (hp4 : IsP4Feasible net anchor vc vm ξc ξm w s a) :
    IsP3FixedFeasible net anchor w s a := by
  rcases (isP4Feasible_iff net anchor vc vm ξc ξm w s a).mp hp4 with
    ⟨hUc, hU, hFim, hLowUc, hLowU, hLHS, hRateObj, hPow, hSchur, hAnch,
      hC12, hC34, hC56, hONN, hScnr⟩
  have hUcRankLe : w.Uc.rank ≤ 1 := rank_le_one_of_rankOnePenaltyTerm_eq_zero hvc hUc hpen_c
  have hURankLe : ∀ m, (w.U m).rank ≤ 1 := fun m ↦
    rank_le_one_of_rankOnePenaltyTerm_eq_zero (hvm m) (hU m) (hpen_m m)
  have hUcRank : w.Uc.rank = 1 := by
    let m₀ : Fin M := 0
    rcases hAnch m₀ with ⟨ha1, ha2, _, _, _, _⟩
    rcases hC12 m₀ with ⟨hc1, hc2, _, _, htan⟩
    have hpos : 0 < Real.sqrt ((net.lowerChannel m₀ * w.Uc).trace.re) :=
      lt_of_lt_of_le (geomMeanTangent_pos ha1 ha2 hc1 hc2) htan
    have hne : w.Uc ≠ 0 := by
      intro hzero
      rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero] at hpos
      exact lt_irrefl 0 hpos
    exact posSemidef_rank_eq_one_of_ne_zero hUc hUcRankLe hne
  have hURank : ∀ m, (w.U m).rank = 1 := fun m ↦ by
    rcases hAnch m with ⟨_, _, _, _, ha5, ha6⟩
    rcases hC56 m with ⟨hc5, hc6, _, _, htan⟩
    have hpos : 0 < Real.sqrt ((net.lowerChannel m * w.U m).trace.re) :=
      lt_of_lt_of_le (geomMeanTangent_pos ha5 ha6 hc5 hc6) htan
    have hne : w.U m ≠ 0 := by
      intro hzero
      rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero] at hpos
      exact lt_irrefl 0 hpos
    exact posSemidef_rank_eq_one_of_ne_zero (hU m) (hURankLe m) hne
  have hCRB : net.weightSensing * (∑ i, s.v i) ≤ a := by
    rw [p4LeftHandSide_def, hpen_c, mul_zero, add_zero] at hLHS
    have hzero : ∑ m : Fin M, ξm m * rankOnePenaltyTerm (vm m) (w.U m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hpen_m m, mul_zero]
    linarith
  exact (isP3FixedFeasible_iff net anchor w s a).mpr
    ⟨hUc, hUcRank, fun m ↦ ⟨hU m, hURank m⟩, hFim, hLowUc, hLowU, hCRB, hRateObj, hPow, hSchur,
      hAnch, hC12, hC34, hC56, hONN, hScnr⟩

end Papers.arxiv_2504_03361
