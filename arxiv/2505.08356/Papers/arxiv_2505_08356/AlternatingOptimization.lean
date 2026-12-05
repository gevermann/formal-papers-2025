module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2505_08356.ArlchMapping
public import Papers.arxiv_2505_08356.GmlchMapping
public import Papers.arxiv_2505_08356.RankOneApproximation

/-!
# Alternating Optimization Framework (Algorithm 1)

This module formalizes the alternating optimization (AO) framework of Altinoklu and Musavian
(2025) (`arXiv:2505.08356v2`, Section III and Algorithm 1):

1. **Substage 1 & Substage 2 EVD Rank-1 Wiring**:
   `Papers.arxiv_2505_08356.substage1_dominantEigenVec_optimal`,
   `Papers.arxiv_2505_08356.substage1Precoder`,
   `Papers.arxiv_2505_08356.substage2IdealDmaWeights`,
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_of_substage1_after_mapping`,
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_of_substage1_after_gmlch`,
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_of_substage1_after_arlch`, and
   `Papers.arxiv_2505_08356.exists_substage2_dominantEigenVec_global_optimal_of_card_le_three`.
2. **Concrete `ℕ`-indexed Algorithm 1**:
   `Papers.arxiv_2505_08356.AoIterate`, `Papers.arxiv_2505_08356.aoInit`,
   `Papers.arxiv_2505_08356.aoNextDmaWeights`, `Papers.arxiv_2505_08356.aoStep`,
   `Papers.arxiv_2505_08356.aoRun`,
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_aoRun_curr`,
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_aoRun_best`, and
   `Papers.arxiv_2505_08356.aoRun_pBest_antitone`.
3. **Verbatim Step 11 (`main.tex:352`) execution and feasibility**:
   `Papers.arxiv_2505_08356.aoStepPaper`, `Papers.arxiv_2505_08356.aoRunPaper`, and
   `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_aoRunPaper`.
4. **Joint intended-domain non-vacuity witness on `Fin 2`**:
   `Papers.arxiv_2505_08356.exists_aoRun_witness_fin_two`.

See `Papers/arxiv_2505_08356/AlternatingOptimizationCounterexample.lean` for the compiling
`aoRunPaper` Step 11 incumbent counterexample (`aoStepPaper_incumbent_counterexample`) and the
`Fin 2` strict transmit-power reduction witness (`exists_ao_strict_power_reduction_fin_two`).

## Source correspondence

* Section III (Eqs. (10), (16), (17), and Algorithm 1):
  `Papers.arxiv_2505_08356.substage1Precoder`,
  `Papers.arxiv_2505_08356.substage2IdealDmaWeights`, `Papers.arxiv_2505_08356.AoIterate`,
  `Papers.arxiv_2505_08356.aoRun`,
  `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_of_substage1_after_mapping`,
  `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_aoRun_best`,
  `Papers.arxiv_2505_08356.aoRun_pBest_antitone`.

## Formalization notes

* Algorithm 1 Step 11 (`main.tex:352`) checks
  $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(t-1)}$ rather than
  $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$ and leaves $P_{\mathrm{Tx}}^{(f)}$
  uninitialized at $t = 0$. `aoRunPaper` formalizes the verbatim rule (still preserving SINR and
  Lorentzian feasibility), `aoRun` formalizes the incumbent-monotone tracking
  $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$, and
  `Papers/arxiv_2505_08356/AlternatingOptimizationCounterexample.lean` proves non-monotonicity
  directly on a genuine `aoRunPaper` execution trace ($6/7 \to 1/2 \to 6/7 \to 3/4$).
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2505_08356

/-! ### Substage 1 & Substage 2 EVD Rank-1 Extraction Wiring -/

/-- Whenever any PSD solution tuple `W` to Substage 1 has rank at most `1` on every stream,
extracting the dominant eigenpair `fun m ↦ dominantEigenVec (hW m)` recovers `W` exactly and
achieves global minimum transmit power among all SINR-feasible precoders. -/
theorem substage1_dominantEigenVec_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (hW : ∀ m : Fin M, (W m).PosSemidef)
    (hrank : ∀ m : Fin M, (W m).rank ≤ 1) {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ)
    (hFeas : IsSubstage1SdpFeasible γ H Q W σ δ)
    (hOpt : ∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ,
      IsSubstage1SdpFeasible γ H Q W' σ δ →
        substage1SdpObjective H Q W ≤ substage1SdpObjective H Q W') :
    SatisfiesSinrConstraint γ H Q (fun m ↦ dominantEigenVec (hW m)) σ δ ∧
      ∀ w' : Fin M → Fin Nr → ℂ, SatisfiesSinrConstraint γ H Q w' σ δ →
        totalTransmitPower H Q (fun m ↦ dominantEigenVec (hW m)) ≤
          totalTransmitPower H Q w' := by
  refine substage1_rankOne_global_optimal γ H Q W (fun m ↦ dominantEigenVec (hW m))
    hσ δ hFeas hOpt fun m ↦ ?_
  rw [← dominantRankOneApprox_def]
  exact (dominantRankOneApprox_eq_self_of_rank_le_one (hW m) (hrank m)).symm

/-- **Unconditional Step 9/10 SINR Restoration (Section III-B, Algorithm 1)**: for any Lorentzian
mapping operator `mapOp` producing physically valid DMA weights in $\mathbb{Q}$, re-solving
Substage 1 at `qMapped = mapOp qStar` whenever Substage 1 SDP is feasible yields `w` jointly
satisfying `IsFeasibleDmaBeamformer` with global minimum transmit power for `qMapped`. -/
theorem isFeasibleDmaBeamformer_of_substage1_after_mapping {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    (qStar : Fin Nr × Fin Nc → ℂ) (W₀ : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : IsSubstage1SdpFeasible γ H (dmaWeightMatrix (mapOp qStar)) W₀ σ δ) :
    ∃ w : Fin M → Fin Nr → ℂ,
      IsFeasibleDmaBeamformer γ H (mapOp qStar) w σ δ ∧
      (∀ w' : Fin M → Fin Nr → ℂ,
        SatisfiesSinrConstraint γ H (dmaWeightMatrix (mapOp qStar)) w' σ δ →
          totalTransmitPower H (dmaWeightMatrix (mapOp qStar)) w ≤
            totalTransmitPower H (dmaWeightMatrix (mapOp qStar)) w') := by
  obtain ⟨w, hw_sinr, _, hw_min⟩ := exists_substage1_rankOne_optimal γ H
    (dmaWeightMatrix (mapOp qStar)) W₀ σ δ hσ hδ hFeas
  exact ⟨w, (isFeasibleDmaBeamformer_iff γ H (mapOp qStar) w σ δ).mpr ⟨hw_sinr, hLor qStar⟩,
    hw_min⟩

/-- Concrete Step 9/10 SINR restoration after GMLCH (`gmlchOperator xc yc`). -/
theorem isFeasibleDmaBeamformer_of_substage1_after_gmlch {Nr Nc M : ℕ} (xc yc : ℝ)
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (qStar : Fin Nr × Fin Nc → ℂ) (W₀ : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : IsSubstage1SdpFeasible γ H
      (dmaWeightMatrix (fun i l ↦ gmlchOperator xc yc (fun p ↦ Complex.arg (qStar p)) (i, l)))
      W₀ σ δ) :
    ∃ w : Fin M → Fin Nr → ℂ,
      IsFeasibleDmaBeamformer γ H
        (fun i l ↦ gmlchOperator xc yc (fun p ↦ Complex.arg (qStar p)) (i, l)) w σ δ ∧
      (∀ w' : Fin M → Fin Nr → ℂ,
        SatisfiesSinrConstraint γ H
          (dmaWeightMatrix (fun i l ↦ gmlchOperator xc yc (fun p ↦ Complex.arg (qStar p)) (i, l)))
          w' σ δ →
          totalTransmitPower H
            (dmaWeightMatrix (fun i l ↦
              gmlchOperator xc yc (fun p ↦ Complex.arg (qStar p)) (i, l))) w ≤
            totalTransmitPower H
              (dmaWeightMatrix (fun i l ↦
                gmlchOperator xc yc (fun p ↦ Complex.arg (qStar p)) (i, l))) w') :=
  isFeasibleDmaBeamformer_of_substage1_after_mapping γ H
    (fun qS i l ↦ gmlchOperator xc yc (fun p ↦ Complex.arg (qS p)) (i, l))
    (fun _ ↦ (isLorentzianDmaWeights_iff _).mpr fun i l ↦
      gmlchOperator_mem_lorentzianCircle xc yc _ (i, l))
    qStar W₀ σ δ hσ hδ hFeas

/-- Concrete Step 9/10 SINR restoration after ARLCH (`arlchRun`). -/
theorem isFeasibleDmaBeamformer_of_substage1_after_arlch {Nr Nc M : ℕ} (eps : ℝ) (Tmax : ℕ)
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (qStar : Fin Nr × Fin Nc → ℂ) (W₀ : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : IsSubstage1SdpFeasible γ H
      (dmaWeightMatrix (fun i l ↦
        (arlchRun qStar (fun p ↦ Complex.arg (qStar p)) eps Tmax).weights (i, l)))
      W₀ σ δ) :
    ∃ w : Fin M → Fin Nr → ℂ,
      IsFeasibleDmaBeamformer γ H
        (fun i l ↦ (arlchRun qStar (fun p ↦ Complex.arg (qStar p)) eps Tmax).weights (i, l))
        w σ δ ∧
      (∀ w' : Fin M → Fin Nr → ℂ,
        SatisfiesSinrConstraint γ H
          (dmaWeightMatrix (fun i l ↦
            (arlchRun qStar (fun p ↦ Complex.arg (qStar p)) eps Tmax).weights (i, l)))
          w' σ δ →
          totalTransmitPower H
            (dmaWeightMatrix (fun i l ↦
              (arlchRun qStar (fun p ↦ Complex.arg (qStar p)) eps Tmax).weights (i, l))) w ≤
            totalTransmitPower H
              (dmaWeightMatrix (fun i l ↦
                (arlchRun qStar (fun p ↦ Complex.arg (qStar p)) eps Tmax).weights (i, l))) w') :=
  isFeasibleDmaBeamformer_of_substage1_after_mapping γ H
    (fun qS i l ↦ (arlchRun qS (fun p ↦ Complex.arg (qS p)) eps Tmax).weights (i, l))
    (fun qS ↦ isLorentzianDmaWeights_arlchRun qS _ eps Tmax)
    qStar W₀ σ δ hσ hδ hFeas

/-- Canonical rank-1 optimal digital precoder selector for Substage 1 (Steps 2–3 and 9–10 of
Algorithm 1), chosen via `exists_substage1_rankOne_optimal`. -/
noncomputable def substage1Precoder {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (σ δ : Fin M → ℝ)
    (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : ∃ W₀, IsSubstage1SdpFeasible γ H Q W₀ σ δ) : Fin M → Fin Nr → ℂ :=
  (exists_substage1_rankOne_optimal γ H Q hFeas.choose σ δ hσ hδ hFeas.choose_spec).choose

/-- `substage1Precoder` satisfies all user SINR constraints and achieves the global minimum
transmit power over both the Substage 1 SDP relaxation and all SINR-feasible digital precoders. -/
theorem substage1Precoder_spec {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (σ δ : Fin M → ℝ)
    (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : ∃ W₀, IsSubstage1SdpFeasible γ H Q W₀ σ δ) :
    SatisfiesSinrConstraint γ H Q (substage1Precoder γ H Q σ δ hσ hδ hFeas) σ δ ∧
      (∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ, IsSubstage1SdpFeasible γ H Q W' σ δ →
        substage1SdpObjective H Q (fun m ↦ vecOuter (substage1Precoder γ H Q σ δ hσ hδ hFeas m)) ≤
          substage1SdpObjective H Q W') ∧
      (∀ w' : Fin M → Fin Nr → ℂ, SatisfiesSinrConstraint γ H Q w' σ δ →
        totalTransmitPower H Q (substage1Precoder γ H Q σ δ hσ hδ hFeas) ≤
          totalTransmitPower H Q w') :=
  (exists_substage1_rankOne_optimal γ H Q hFeas.choose σ δ hσ hδ hFeas.choose_spec).choose_spec

/-- Canonical Substage 2 SDP optimal matrix and dominant eigenpair extraction (`[5447068]`,
Steps 5–6 of Algorithm 1). -/
noncomputable def substage2IdealDmaWeights {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ)
    (hFeas : ∃ QTilde₀, IsSubstage2SdpFeasible γ H w QTilde₀ σ δ) : Fin Nr × Fin Nc → ℂ :=
  let hOpt := exists_substage2_sdp_optimal γ H w hFeas.choose σ δ hFeas.choose_spec
  have hPSD : hOpt.choose.PosSemidef := ((isSubstage2SdpFeasible_iff ..).mp hOpt.choose_spec.1).2
  dominantEigenVec hPSD

/-- Unfolding lemma for `substage2IdealDmaWeights`. -/
theorem substage2IdealDmaWeights_def {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ)
    (hFeas : ∃ QTilde₀, IsSubstage2SdpFeasible γ H w QTilde₀ σ δ) :
    substage2IdealDmaWeights γ H w σ δ hFeas =
      let hOpt := exists_substage2_sdp_optimal γ H w hFeas.choose σ δ hFeas.choose_spec
      have hPSD : hOpt.choose.PosSemidef :=
        ((isSubstage2SdpFeasible_iff ..).mp hOpt.choose_spec.1).2
      dominantEigenVec hPSD := by rfl

/-- When $M \le 3$ and `w` is feasible for some DMA weights, Substage 2 possesses a rank-1 global
optimal SDP matrix whose `dominantEigenVec` exactly recovers globally optimal unrestricted DMA
weights (`exists_substage2_rankOne_optimal_of_card_le_three` +
`dominantRankOneApprox_eq_self_of_rank_le_one`). -/
theorem exists_substage2_dominantEigenVec_global_optimal_of_card_le_three {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (w : Fin M → Fin Nr → ℂ) (QTilde₀ : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (σ δ : Fin M → ℝ) (hM : M ≤ 3) (hσ : ∀ k, σ k ≠ 0)
    (hFeas : IsSubstage2SdpFeasible γ H w QTilde₀ σ δ) :
    ∃ (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (hPSD : QTilde.PosSemidef),
      QTilde.rank ≤ 1 ∧
      IsSubstage2SdpFeasible γ H w QTilde σ δ ∧
      (∀ QTilde' : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
        IsSubstage2SdpFeasible γ H w QTilde' σ δ →
          substage2SdpObjective H w QTilde ≤ substage2SdpObjective H w QTilde') ∧
      QTilde = vecOuter (dominantEigenVec hPSD) ∧
      SatisfiesSinrConstraint γ H (dmaWeightMatrix (unflattenDmaVec (dominantEigenVec hPSD)))
        w σ δ ∧
      (∀ q' : Fin Nr → Fin Nc → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q') w σ δ →
        totalTransmitPower H (dmaWeightMatrix (unflattenDmaVec (dominantEigenVec hPSD))) w ≤
          totalTransmitPower H (dmaWeightMatrix q') w) := by
  obtain ⟨q, hSinr, hSdpOpt, hMinP⟩ :=
    exists_substage2_rankOne_optimal_of_card_le_three γ H w QTilde₀ σ δ hM hσ hFeas
  let QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ := vecOuter (activeDmaVec q)
  have hPSD : QTilde.PosSemidef := posSemidef_vecOuter (activeDmaVec q)
  have hRank : QTilde.rank ≤ 1 := by
    by_cases h0 : activeDmaVec q = 0
    · simp [QTilde, h0]
    · exact (rank_vecOuter_eq_one h0).le
  have hRecov : QTilde = vecOuter (dominantEigenVec hPSD) := by
    rw [← dominantRankOneApprox_def]
    exact (dominantRankOneApprox_eq_self_of_rank_le_one hPSD hRank).symm
  have hRecov_eq :
      vecOuter (activeDmaVec (unflattenDmaVec (dominantEigenVec hPSD))) = QTilde := by
    rw [activeDmaVec_unflatten, ← hRecov]
  have hFeasQ : IsSubstage2SdpFeasible γ H w QTilde σ δ :=
    (isSubstage2SdpFeasible_vecOuter_iff γ H q w hσ δ).mpr hSinr
  have hSinrDom : SatisfiesSinrConstraint γ H
      (dmaWeightMatrix (unflattenDmaVec (dominantEigenVec hPSD))) w σ δ := by
    rw [← isSubstage2SdpFeasible_vecOuter_iff γ H _ w hσ δ, hRecov_eq]
    exact hFeasQ
  have hMinDom : ∀ q' : Fin Nr → Fin Nc → ℂ,
      SatisfiesSinrConstraint γ H (dmaWeightMatrix q') w σ δ →
        totalTransmitPower H (dmaWeightMatrix (unflattenDmaVec (dominantEigenVec hPSD))) w ≤
          totalTransmitPower H (dmaWeightMatrix q') w := fun q' hq' ↦ by
    have heqP : totalTransmitPower H
        (dmaWeightMatrix (unflattenDmaVec (dominantEigenVec hPSD))) w =
        totalTransmitPower H (dmaWeightMatrix q) w := by
      rw [← substage2SdpObjective_vecOuter, ← substage2SdpObjective_vecOuter, hRecov_eq]
    rw [heqP]
    exact hMinP q' hq'
  exact ⟨QTilde, hPSD, hRank, hFeasQ, hSdpOpt, hRecov, hSinrDom, hMinDom⟩

/-! ### Algorithm 1 Execution Loop & Invariants -/

/-- Iterate tuple `(qCurr, wCurr, pCurr, qBest, wBest, pBest)` of Algorithm 1. -/
@[ext]
structure AoIterate (Nr Nc M : ℕ) where
  /-- Current iteration DMA weights $\mathbf{Q}^{(t)}$. -/
  qCurr : Fin Nr → Fin Nc → ℂ
  /-- Current iteration digital precoding vectors $\{\mathbf{w}_m^{(t)}\}_{m=1}^M$. -/
  wCurr : Fin M → Fin Nr → ℂ
  /-- Current iteration transmit power $P_{\mathrm{Tx}}^{(t)}$. -/
  pCurr : ℝ
  /-- Incumbent best DMA weights $\mathbf{Q}^{(f)}$. -/
  qBest : Fin Nr → Fin Nc → ℂ
  /-- Incumbent best digital precoding vectors $\{\mathbf{w}_m^{(f)}\}_{m=1}^M$. -/
  wBest : Fin M → Fin Nr → ℂ
  /-- Incumbent best transmit power $P_{\mathrm{Tx}}^{(f)}$. -/
  pBest : ℝ

/-- Algorithm 1 initialization (`t = 0`, Steps 1–3 of Algorithm 1): given an
initial Lorentzian weight array `q₀` admitting a feasible Substage 1 point, extracts global
rank-1 optimal initial precoders `w₀` and records `(q₀, w₀, P_Tx^(0))` as both current and
incumbent iterate. -/
noncomputable def aoInit {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    AoIterate Nr Nc M :=
  let w₀ := substage1Precoder γ H (dmaWeightMatrix q₀) σ δ hσ hδ hFeas₀
  let p₀ := totalTransmitPower H (dmaWeightMatrix q₀) w₀
  { qCurr := q₀, wCurr := w₀, pCurr := p₀, qBest := q₀, wBest := w₀, pBest := p₀ }

/-- Unfolding lemma for `aoInit`. -/
theorem aoInit_def {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    aoInit γ H q₀ σ δ hσ hδ hFeas₀ =
      let w₀ := substage1Precoder γ H (dmaWeightMatrix q₀) σ δ hσ hδ hFeas₀
      let p₀ := totalTransmitPower H (dmaWeightMatrix q₀) w₀
      { qCurr := q₀, wCurr := w₀, pCurr := p₀, qBest := q₀, wBest := w₀, pBest := p₀ } := by
  rfl

/-- Candidate mapped DMA weights at an Algorithm 1 step (`Steps 5–7`): solves Substage 2 SDP for
`wCurr`, extracts `q~^*` via `dominantEigenVec` (`[5447068]`), and applies `mapOp`. -/
noncomputable def aoNextDmaWeights {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (wCurr : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ)
    (hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ H wCurr QTilde₀ σ δ) :
    Fin Nr → Fin Nc → ℂ :=
  mapOp (substage2IdealDmaWeights γ H wCurr σ δ hFeas₂)

/-- Unfolding lemma for `aoNextDmaWeights`. -/
theorem aoNextDmaWeights_def {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (wCurr : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ)
    (hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ H wCurr QTilde₀ σ δ) :
    aoNextDmaWeights γ H mapOp wCurr σ δ hFeas₂ =
      mapOp (substage2IdealDmaWeights γ H wCurr σ δ hFeas₂) := by rfl

/-- One full iteration of Algorithm 1 (Steps 5–14) with
best-so-far incumbent tracking $P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$. -/
noncomputable def aoStep {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M) : AoIterate Nr Nc M := by
  classical
  by_cases hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ
  · let qNext := aoNextDmaWeights γ H mapOp s.wCurr σ δ hFeas₂
    by_cases hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix qNext) W₀ σ δ
    · let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ hFeas₁
      let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
      exact if pNext ≤ s.pBest then
          { qCurr := qNext, wCurr := wNext, pCurr := pNext,
            qBest := qNext, wBest := wNext, pBest := pNext }
        else
          { qCurr := qNext, wCurr := wNext, pCurr := pNext,
            qBest := s.qBest, wBest := s.wBest, pBest := s.pBest }
    · exact s
  · exact s

/-- Evaluation of `aoStep` when Substage 2 and Substage 1 are both feasible. -/
theorem aoStep_of_feasible {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M)
    (h2 : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ)
    (h1 : ∃ W₀, IsSubstage1SdpFeasible γ H
      (dmaWeightMatrix (aoNextDmaWeights γ H mapOp s.wCurr σ δ h2)) W₀ σ δ) :
    let qNext := aoNextDmaWeights γ H mapOp s.wCurr σ δ h2
    let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ h1
    let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
    aoStep γ H mapOp σ δ hσ hδ s =
      if pNext ≤ s.pBest then
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := qNext, wBest := wNext, pBest := pNext }
      else
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := s.qBest, wBest := s.wBest, pBest := s.pBest } := by
  classical
  dsimp only [aoStep]
  simp only [h2, ↓reduceDIte, h1]

/-- $\mathbb{N}$-indexed trajectory of Algorithm 1 with
best-so-far incumbent tracking. -/
noncomputable def aoRun {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    ℕ → AoIterate Nr Nc M
  | 0 => aoInit γ H q₀ σ δ hσ hδ hFeas₀
  | t + 1 => aoStep γ H mapOp σ δ hσ hδ (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t)

/-- Base case of `aoRun` at $t = 0$. -/
@[simp]
theorem aoRun_zero {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ 0 = aoInit γ H q₀ σ δ hσ hδ hFeas₀ := by rfl

/-- Inductive step of `aoRun`. -/
@[simp]
theorem aoRun_succ {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ (t + 1) =
      aoStep γ H mapOp σ δ hσ hδ (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t) := by rfl

/-- Step invariant of `aoStep`: preserves joint feasibility of both current and incumbent
beamformers, physical power bookkeeping, and `pBest ≤ pBest_prev` / `pBest ≤ pCurr`. -/
theorem aoStep_invariant {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k) {s : AoIterate Nr Nc M}
    (hs_curr : IsFeasibleDmaBeamformer γ H s.qCurr s.wCurr σ δ)
    (hs_best : IsFeasibleDmaBeamformer γ H s.qBest s.wBest σ δ)
    (hs_pCurr : s.pCurr = totalTransmitPower H (dmaWeightMatrix s.qCurr) s.wCurr)
    (hs_pBest : s.pBest = totalTransmitPower H (dmaWeightMatrix s.qBest) s.wBest)
    (hs_le : s.pBest ≤ s.pCurr) :
    let s' := aoStep γ H mapOp σ δ hσ hδ s
    IsFeasibleDmaBeamformer γ H s'.qCurr s'.wCurr σ δ ∧
      IsFeasibleDmaBeamformer γ H s'.qBest s'.wBest σ δ ∧
      s'.pCurr = totalTransmitPower H (dmaWeightMatrix s'.qCurr) s'.wCurr ∧
      s'.pBest = totalTransmitPower H (dmaWeightMatrix s'.qBest) s'.wBest ∧
      s'.pBest ≤ s'.pCurr ∧
      s'.pBest ≤ s.pBest := by
  classical
  dsimp only [aoStep]
  split_ifs with h2 h1 hle
  · have hw := (substage1Precoder_spec γ H _ σ δ hσ hδ h1).1
    have hfeas : IsFeasibleDmaBeamformer γ H (aoNextDmaWeights γ H mapOp s.wCurr σ δ h2)
        (substage1Precoder γ H _ σ δ hσ hδ h1) σ δ :=
      (isFeasibleDmaBeamformer_iff ..).mpr ⟨hw, hLor _⟩
    exact ⟨hfeas, hfeas, rfl, rfl, le_rfl, hle⟩
  · have hw := (substage1Precoder_spec γ H _ σ δ hσ hδ h1).1
    have hfeas : IsFeasibleDmaBeamformer γ H (aoNextDmaWeights γ H mapOp s.wCurr σ δ h2)
        (substage1Precoder γ H _ σ δ hσ hδ h1) σ δ :=
      (isFeasibleDmaBeamformer_iff ..).mpr ⟨hw, hLor _⟩
    exact ⟨hfeas, hs_best, rfl, hs_pBest, (lt_of_not_ge hle).le, le_rfl⟩
  · exact ⟨hs_curr, hs_best, hs_pCurr, hs_pBest, hs_le, le_rfl⟩
  · exact ⟨hs_curr, hs_best, hs_pCurr, hs_pBest, hs_le, le_rfl⟩

private lemma aoInit_invariant {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    let s₀ := aoInit γ H q₀ σ δ hσ hδ hFeas₀
    IsFeasibleDmaBeamformer γ H s₀.qCurr s₀.wCurr σ δ ∧
      IsFeasibleDmaBeamformer γ H s₀.qBest s₀.wBest σ δ ∧
      s₀.pCurr = totalTransmitPower H (dmaWeightMatrix s₀.qCurr) s₀.wCurr ∧
      s₀.pBest = totalTransmitPower H (dmaWeightMatrix s₀.qBest) s₀.wBest ∧
      s₀.pBest ≤ s₀.pCurr := by
  have hw := (substage1Precoder_spec γ H (dmaWeightMatrix q₀) σ δ hσ hδ hFeas₀).1
  have hfeas : IsFeasibleDmaBeamformer γ H q₀
      (substage1Precoder γ H (dmaWeightMatrix q₀) σ δ hσ hδ hFeas₀) σ δ :=
    (isFeasibleDmaBeamformer_iff ..).mpr ⟨hw, hq₀⟩
  exact ⟨hfeas, hfeas, rfl, rfl, le_rfl⟩

private lemma aoRun_invariant {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    IsFeasibleDmaBeamformer γ H s.qCurr s.wCurr σ δ ∧
      IsFeasibleDmaBeamformer γ H s.qBest s.wBest σ δ ∧
      s.pCurr = totalTransmitPower H (dmaWeightMatrix s.qCurr) s.wCurr ∧
      s.pBest = totalTransmitPower H (dmaWeightMatrix s.qBest) s.wBest ∧
      s.pBest ≤ s.pCurr := by
  induction t with
  | zero => exact aoInit_invariant γ H hq₀ σ δ hσ hδ hFeas₀
  | succ k ih =>
    obtain ⟨hc, hb, hpc, hpb, hle⟩ := ih
    have hinv := aoStep_invariant γ H mapOp hLor σ δ hσ hδ hc hb hpc hpb hle
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- Every current iterate `(q^(t), w^(t))` of Algorithm 1 jointly satisfies the SINR targets
and Lorentzian resonance constraints (Section III-B, Algorithm 1). -/
theorem isFeasibleDmaBeamformer_aoRun_curr {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    IsFeasibleDmaBeamformer γ H s.qCurr s.wCurr σ δ :=
  (aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t).1

/-- Every incumbent output `(q^(f), w^(f))` of Algorithm 1 jointly satisfies the SINR targets and
Lorentzian resonance constraints. -/
theorem isFeasibleDmaBeamformer_aoRun_best {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    IsFeasibleDmaBeamformer γ H s.qBest s.wBest σ δ :=
  (aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t).2.1

/-- `pCurr` equals the physical total transmit power of `(qCurr, wCurr)` at every iteration. -/
theorem aoRun_pCurr_eq_totalTransmitPower {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    s.pCurr = totalTransmitPower H (dmaWeightMatrix s.qCurr) s.wCurr :=
  (aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t).2.2.1

/-- `pBest` equals the physical total transmit power of `(qBest, wBest)` at every iteration. -/
theorem aoRun_pBest_eq_totalTransmitPower {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    s.pBest = totalTransmitPower H (dmaWeightMatrix s.qBest) s.wBest :=
  (aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t).2.2.2.1

/-- Incumbent transmit power is always at most current iterate power (`pBest ≤ pCurr`). -/
theorem aoRun_pBest_le_pCurr {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    s.pBest ≤ s.pCurr :=
  (aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t).2.2.2.2

/-- **Monotonic incumbent power descent**: along the `ℕ`-indexed Algorithm 1 trajectory `aoRun`,
$P_{\mathrm{Tx}}^{(f)}(t_2) \le P_{\mathrm{Tx}}^{(f)}(t_1)$ whenever $t_1 \le t_2$. -/
theorem aoRun_pBest_antitone {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t₂).pBest ≤
      (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t₁).pBest := by
  induction ht with
  | refl => exact le_rfl
  | @step k _ ih =>
    obtain ⟨hc, hb, hpc, hpb, hle⟩ := aoRun_invariant γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ k
    exact (aoStep_invariant γ H mapOp hLor σ δ hσ hδ hc hb hpc hpb hle).2.2.2.2.2.trans ih

/-- Whenever the mapped DMA weights `qNext` at iteration `t` admit a feasible Substage 1 point,
Step 9/10 of `aoRun` updates `qCurr` to `qNext` and sets `wCurr` to a global minimum-power
digital precoder for `qNext`. -/
theorem aoRun_step_of_substage1_feasible {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ}
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ)
    (hFeas₂ : ∃ QTilde₀,
      IsSubstage2SdpFeasible γ H (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t).wCurr QTilde₀ σ δ)
    (hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ H
      (dmaWeightMatrix (aoNextDmaWeights γ H mapOp
        (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t).wCurr σ δ hFeas₂)) W₀ σ δ) :
    let sNext := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ (t + 1)
    let qNext := aoNextDmaWeights γ H mapOp
      (aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀ t).wCurr σ δ hFeas₂
    sNext.qCurr = qNext ∧
      IsFeasibleDmaBeamformer γ H sNext.qCurr sNext.wCurr σ δ ∧
      (∀ w' : Fin M → Fin Nr → ℂ,
        SatisfiesSinrConstraint γ H (dmaWeightMatrix qNext) w' σ δ →
          sNext.pCurr ≤ totalTransmitPower H (dmaWeightMatrix qNext) w') := by
  classical
  rw [aoRun_succ]
  dsimp only [aoStep]
  simp only [hFeas₂, ↓reduceDIte, hFeas₁]
  have hspec := substage1Precoder_spec γ H _ σ δ hσ hδ hFeas₁
  split_ifs <;>
    exact ⟨rfl, (isFeasibleDmaBeamformer_iff ..).mpr ⟨hspec.1, hLor _⟩, hspec.2.2⟩

/-! ### Verbatim Step 11 (`main.tex:352`) Execution and Feasibility -/

/-- Verbatim Step 11 (`main.tex:352`) transition of Algorithm 1 comparing
$P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(t-1)}$ rather than
$P_{\mathrm{Tx}}^{(t)} \le P_{\mathrm{Tx}}^{(f)}$. -/
noncomputable def aoStepPaper {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M) : AoIterate Nr Nc M := by
  classical
  by_cases hFeas₂ : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ
  · let qNext := aoNextDmaWeights γ H mapOp s.wCurr σ δ hFeas₂
    by_cases hFeas₁ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix qNext) W₀ σ δ
    · let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ hFeas₁
      let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
      exact if pNext ≤ s.pCurr then
          { qCurr := qNext, wCurr := wNext, pCurr := pNext,
            qBest := qNext, wBest := wNext, pBest := pNext }
        else
          { qCurr := qNext, wCurr := wNext, pCurr := pNext,
            qBest := s.qBest, wBest := s.wBest, pBest := s.pBest }
    · exact s
  · exact s

/-- Evaluation of `aoStepPaper` when Substage 2 and Substage 1 are both feasible. -/
theorem aoStepPaper_of_feasible {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (s : AoIterate Nr Nc M)
    (h2 : ∃ QTilde₀, IsSubstage2SdpFeasible γ H s.wCurr QTilde₀ σ δ)
    (h1 : ∃ W₀, IsSubstage1SdpFeasible γ H
      (dmaWeightMatrix (aoNextDmaWeights γ H mapOp s.wCurr σ δ h2)) W₀ σ δ) :
    let qNext := aoNextDmaWeights γ H mapOp s.wCurr σ δ h2
    let wNext := substage1Precoder γ H (dmaWeightMatrix qNext) σ δ hσ hδ h1
    let pNext := totalTransmitPower H (dmaWeightMatrix qNext) wNext
    aoStepPaper γ H mapOp σ δ hσ hδ s =
      if pNext ≤ s.pCurr then
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := qNext, wBest := wNext, pBest := pNext }
      else
        { qCurr := qNext, wCurr := wNext, pCurr := pNext,
          qBest := s.qBest, wBest := s.wBest, pBest := s.pBest } := by
  classical
  dsimp only [aoStepPaper]
  simp only [h2, ↓reduceDIte, h1]

/-- $\mathbb{N}$-indexed execution of Algorithm 1 under the verbatim Step 11 acceptance rule. -/
noncomputable def aoRunPaper {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    ℕ → AoIterate Nr Nc M
  | 0 => aoInit γ H q₀ σ δ hσ hδ hFeas₀
  | t + 1 => aoStepPaper γ H mapOp σ δ hσ hδ
      (aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀ t)

/-- Base case of `aoRunPaper` at $t = 0$. -/
@[simp]
theorem aoRunPaper_zero {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) :
    aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀ 0 = aoInit γ H q₀ σ δ hσ hδ hFeas₀ := by rfl

/-- Inductive step of `aoRunPaper`. -/
@[simp]
theorem aoRunPaper_succ {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (q₀ : Fin Nr → Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀ (t + 1) =
      aoStepPaper γ H mapOp σ δ hσ hδ (aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀ t) := by rfl

/-- The verbatim Step 11 trajectory `aoRunPaper` still guarantees SINR and Lorentzian feasibility
of both current and output iterates at every step $t$ (Section III-B, Algorithm 1). -/
theorem isFeasibleDmaBeamformer_aoRunPaper {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (mapOp : (Fin Nr × Fin Nc → ℂ) → (Fin Nr → Fin Nc → ℂ))
    (hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
    {q₀ : Fin Nr → Fin Nc → ℂ} (hq₀ : IsLorentzianDmaWeights q₀)
    (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ) (t : ℕ) :
    let s := aoRunPaper γ H mapOp q₀ σ δ hσ hδ hFeas₀ t
    IsFeasibleDmaBeamformer γ H s.qCurr s.wCurr σ δ ∧
      IsFeasibleDmaBeamformer γ H s.qBest s.wBest σ δ := by
  classical
  induction t with
  | zero =>
    have h0 := aoInit_invariant γ H hq₀ σ δ hσ hδ hFeas₀
    exact ⟨h0.1, h0.2.1⟩
  | succ k ih =>
    dsimp only [aoRunPaper, aoStepPaper]
    split_ifs with h2 h1
    · have hw := (substage1Precoder_spec γ H _ σ δ hσ hδ h1).1
      have hfeas : IsFeasibleDmaBeamformer γ H _
          (substage1Precoder γ H _ σ δ hσ hδ h1) σ δ :=
        (isFeasibleDmaBeamformer_iff ..).mpr ⟨hw, hLor _⟩
      exact ⟨hfeas, hfeas⟩
    · have hw := (substage1Precoder_spec γ H _ σ δ hσ hδ h1).1
      have hfeas : IsFeasibleDmaBeamformer γ H _
          (substage1Precoder γ H _ σ δ hσ hδ h1) σ δ :=
        (isFeasibleDmaBeamformer_iff ..).mpr ⟨hw, hLor _⟩
      exact ⟨hfeas, ih.2⟩
    · exact ih
    · exact ih

/-! ### Joint Intended-Domain Non-Vacuity Witness (`Fin 2`) -/

/-- Joint intended-domain non-vacuity witness for Algorithm 1 (`aoRun`) on a concrete $2 \times 2$,
$2$-user feasible near-field DMA system (`exists_feasible_dma_system_fin_two`) driven by the LCEH
projection operator `gmlchOperator 0 (1 / 2)`: every iteration remains jointly SINR- and
Lorentzian-feasible with strictly positive transmit power and monotonically nonincreasing
incumbent power. -/
theorem exists_aoRun_witness_fin_two :
    ∃ (γ : Fin 2 → Fin 2 × Fin 2 → ℂ) (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ))
      (_hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar))
      (q₀ : Fin 2 → Fin 2 → ℂ) (_hq₀ : IsLorentzianDmaWeights q₀)
      (σ δ : Fin 2 → ℝ) (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
      (hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ),
      let traj := aoRun γ H mapOp q₀ σ δ hσ hδ hFeas₀
      (∀ k, 0 < δ k) ∧ γ 0 ≠ γ 1 ∧
      (∀ t : ℕ, IsFeasibleDmaBeamformer γ H (traj t).qCurr (traj t).wCurr σ δ) ∧
      (∀ t : ℕ, IsFeasibleDmaBeamformer γ H (traj t).qBest (traj t).wBest σ δ) ∧
      (∀ t : ℕ, 0 < (traj t).pCurr ∧ 0 < (traj t).pBest) ∧
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → (traj t₂).pBest ≤ (traj t₁).pBest) := by
  obtain ⟨γ, H, q₀, w, σ, δ, hσ, hδ_pos, hγ_ne, hFeas, _⟩ := exists_feasible_dma_system_fin_two
  obtain ⟨hSinr, hq₀⟩ := (isFeasibleDmaBeamformer_iff γ H q₀ w σ δ).mp hFeas
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ (hδ_pos k).le
  have hFeas₀ : ∃ W₀, IsSubstage1SdpFeasible γ H (dmaWeightMatrix q₀) W₀ σ δ :=
    ⟨fun m ↦ vecOuter (w m),
      (isSubstage1SdpFeasible_vecOuter_iff γ H (dmaWeightMatrix q₀) w hσ δ).mpr hSinr⟩
  let mapOp : (Fin 2 × Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) :=
    fun qStar i l ↦ gmlchOperator 0 (1 / 2) (fun p ↦ Complex.arg (qStar p)) (i, l)
  have hLor : ∀ qStar, IsLorentzianDmaWeights (mapOp qStar) := fun qStar ↦
    isLorentzianDmaWeights_gmlchOperator 0 (1 / 2) _
  have hPowPos : ∀ (q : Fin 2 → Fin 2 → ℂ) (w' : Fin 2 → Fin 2 → ℂ),
      IsFeasibleDmaBeamformer γ H q w' σ δ →
      0 < totalTransmitPower H (dmaWeightMatrix q) w' := fun q w' hfw ↦ by
    have hSinr' := ((isFeasibleDmaBeamformer_iff γ H q w' σ δ).mp hfw).1
    have hm := (satisfiesSinrConstraint_iff γ H (dmaWeightMatrix q) w' σ δ).mp hSinr' 0
    have hx0 : apertureVec H (dmaWeightMatrix q) (w' 0) ≠ 0 := fun hz ↦ by
      have hzero : receivedBeamPower (γ 0) H (dmaWeightMatrix q) (w' 0) = 0 := by
        rw [receivedBeamPower_def, hz, channelInner_def]; simp
      rw [userSinr_def, hzero, zero_div] at hm
      linarith [hδ_pos 0]
    have hx_pos : 0 < vecNormSq (apertureVec H (dmaWeightMatrix q) (w' 0)) := by
      refine lt_of_le_of_ne (vecNormSq_nonneg _) fun h0 ↦ hx0 ?_
      ext p
      have hle : Complex.normSq (apertureVec H (dmaWeightMatrix q) (w' 0) p) ≤
          vecNormSq (apertureVec H (dmaWeightMatrix q) (w' 0)) := by
        rw [vecNormSq_def]
        exact Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ p)
      exact Complex.normSq_eq_zero.mp
        (le_antisymm (hle.trans_eq h0.symm) (Complex.normSq_nonneg _))
    have hle_tot : vecNormSq (apertureVec H (dmaWeightMatrix q) (w' 0)) ≤
        totalTransmitPower H (dmaWeightMatrix q) w' := by
      rw [totalTransmitPower_def]
      exact Finset.single_le_sum
        (fun (m : Fin 2) _ ↦ vecNormSq_nonneg (apertureVec H (dmaWeightMatrix q) (w' m)))
        (Finset.mem_univ 0)
    linarith
  refine ⟨γ, H, mapOp, hLor, q₀, hq₀, σ, δ, hσ, hδ, hFeas₀, hδ_pos, hγ_ne, ?_, ?_, ?_, ?_⟩
  · intro t; exact isFeasibleDmaBeamformer_aoRun_curr γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t
  · intro t; exact isFeasibleDmaBeamformer_aoRun_best γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t
  · intro t
    refine ⟨?_, ?_⟩
    · rw [aoRun_pCurr_eq_totalTransmitPower γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t]
      exact hPowPos _ _
        (isFeasibleDmaBeamformer_aoRun_curr γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t)
    · rw [aoRun_pBest_eq_totalTransmitPower γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t]
      exact hPowPos _ _
        (isFeasibleDmaBeamformer_aoRun_best γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ t)
  · intro t₁ t₂ ht
    exact aoRun_pBest_antitone γ H mapOp hLor hq₀ σ δ hσ hδ hFeas₀ ht

end Papers.arxiv_2505_08356

end
