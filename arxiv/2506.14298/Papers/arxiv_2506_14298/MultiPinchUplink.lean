module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.MultiPinchBounds

/-!
# Multiple-Pinch Uplink TDMA/FDMA Regions, Inclusion Chain, and Asymptotics (`arXiv:2506.14298`)

Characterization of orthogonal multiple-access (TDMA and FDMA) achievable rate regions, the
multiple-pinch uplink region inclusion chain, and $N \to \infty$ region collapse for a
multiple-pinch pinching-antenna system (PASS), covering Sections III-D-2 through III-D-4:

1. **Multiple-pinch TDMA rate region (Section III-D-2)**: definition of
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}}$, exact agreement with
   `singlePinchTDMARegion` at $N = 1$, and a compiling counterexample on the 28 GHz benchmark
   `asymBenchConfig` with $N = 2 > 1$ showing that omitting `1 + ` in line 524 yields an empty
   TDMA region at low SNR.
2. **Multiple-pinch FDMA rate region and rate-profile Problem (47) (Section III-D-3)**:
   definition of $\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$ (and spacing-relaxed
   $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{spacing}}^{\mathrm{U}}$), exact agreement with
   `singlePinchFDMARegion` at $N = 1$, multiple-pinch FDMA rate-profile formulation Eq. (47)
   (`IsMultiPinchFDMARateProfileFeasible`, `IsMultiPinchFDMARateProfileOptimal`), compact-domain
   attainment, exact rate-profile characterization of `multiPinchFDMARegion`, and inner bound
   $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$.
3. **Inclusion chain and $N \to \infty$ OMA collapse (Section III-D-4)**:
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$, the Table I FDMA sandwich
   $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$, and convergence of all rate sequences in
   $\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$ and
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}}$ to $(0, 0)$ as $N \to \infty$.

## Main declarations

- `multiPinchTDMARegion`, `convex_multiPinchTDMARegion`, `zero_mem_multiPinchTDMARegion`,
  `singlePinchTDMARegion_eq_multiPinchTDMARegion`, `tdma_line524_misprint_counterexample`
  (in `Papers.arxiv_2506_14298`).
- `multiPinchFDMARegion`, `convex_multiPinchFDMARegion`, `zero_mem_multiPinchFDMARegion`,
  `singlePinchFDMARegion_eq_multiPinchFDMARegion`, `spacingMultiPinchFDMARegion`,
  `zero_mem_spacingMultiPinchFDMARegion`.
- `IsMultiPinchFDMARateProfileFeasible`, `IsMultiPinchFDMARateProfileOptimal`,
  `fdmaRateProfileMaxMinObj`, `isMultiPinchFDMARateProfileOptimal_iff_isMaxOn`,
  `exists_isMultiPinchFDMARateProfileOptimal`, `multiPinchFDMAOptBeamformer`,
  `multiPinchFDMAOptBeamformer_def`, `multiPinchFDMAInnerBoundOfBeamformers`,
  `multiPinchFDMAInnerBoundOfBeamformers_subset_multiPinchFDMARegion`,
  `multiPinchFDMARegion_eq_innerBound_of_optimal`,
  `multiPinchFDMARegion_eq_innerBound_optBeamformer`.
- `multiPinchTDMARegion_subset_multiPinchFDMARegion`,
  `multiPinchFDMARegion_subset_uplinkCapacityRegion`, `multiPinch_region_inclusion_chain`,
  `multiPinchFDMAInnerBound_subset_fdma_subset_outerBound`,
  `tendsto_zero_of_mem_spacingMultiPinchFDMARegion`, `tendsto_zero_of_mem_multiPinchFDMARegion`,
  `tendsto_zero_of_mem_multiPinchTDMARegion`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Table I and Section III-D-2, III-D-3 & III-D-4: `multiPinchTDMARegion`,
  `multiPinchFDMARegion`, `IsMultiPinchFDMARateProfileFeasible`,
  `IsMultiPinchFDMARateProfileOptimal`, `multiPinchFDMAInnerBoundOfBeamformers`,
  `multiPinchFDMARegion_eq_innerBound_of_optimal`, `multiPinch_region_inclusion_chain`,
  and `multiPinchFDMAInnerBound_subset_fdma_subset_outerBound`.
- Section III-D-4:
  `tendsto_zero_of_mem_spacingMultiPinchFDMARegion`, `tendsto_zero_of_mem_multiPinchFDMARegion`,
  `tendsto_zero_of_mem_multiPinchTDMARegion`.

## Formalization notes

- Section III-D-2 (`Manuscript.tex` line 524, following Eq. (46)): the parenthetical recall of
  $r_k^{\mathrm{U}}(\mathbf{q}_k^\diamond)$ omits `1 + ` inside $\log_2(\cdot)$, whereas Eq. (12a)
  (line 206) defines $r_k^{\mathrm{U}}(\mathbf{q}) = \log_2(1 + P_k \lvert h_k(\mathbf{q})\rvert^2
  / \sigma^2)$. See `tdma_line524_misprint_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Multiple-pinch TDMA rate region (Section III-D-2) -/

/-- Multiple-pinch uplink TDMA achievable rate region
$\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}}$, using the per-user channel gain maximizer
$\mathbf{q}_k^\diamond$ in user $k$'s dedicated time slot. -/
def multiPinchTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  tdmaRegionOfEndpointRates
    (perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0)
    (perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1)

/-- Definitional unfolding of `multiPinchTDMARegion`. -/
lemma multiPinchTDMARegion_def (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) :
    multiPinchTDMARegion c N hc hne P₁ P₂ =
      tdmaRegionOfEndpointRates
        (perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0)
        (perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1) := rfl

/-- Convexity of `multiPinchTDMARegion`. -/
theorem convex_multiPinchTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) :
    Convex ℝ (multiPinchTDMARegion c N hc hne P₁ P₂) :=
  convex_tdmaRegionOfEndpointRates _ _

/-- `(0, 0)` belongs to `multiPinchTDMARegion c N hc hne P₁ P₂` whenever `0 ≤ P₁` and `0 ≤ P₂`. -/
theorem zero_mem_multiPinchTDMARegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0, 0) ∈ multiPinchTDMARegion c N hc hne P₁ P₂ := by
  rw [multiPinchTDMARegion_def, mem_tdmaRegionOfEndpointRates_iff]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₁ hc.σSq_pos _ 0), le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₂ hc.σSq_pos _ 1)⟩

/-- At $N = 1$, `singlePinchTDMARegion` coincides with `multiPinchTDMARegion c 1`. -/
theorem singlePinchTDMARegion_eq_multiPinchTDMARegion {c : WaveguideConfig}
    (hc : c.IsAdmissible) (hne : {q : Fin 1 → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchTDMARegion c P₁ P₂ = multiPinchTDMARegion c 1 hc hne P₁ P₂ := by
  have hrate : ∀ (Pₖ : ℝ), 0 ≤ Pₖ → ∀ k : Fin 2,
      Real.logb 2 (1 + singlePinchMaxSNR c Pₖ k) =
        perUserRate c Pₖ (maxGainBeamformer c hc hne k) k := by
    intro Pₖ hPₖ k
    apply le_antisymm
    · rw [← perUserRate_singlePinch_userX c hc.η_pos.le Pₖ k]
      exact perUserRate_le_maxGainBeamformer c hc hne hPₖ k
        ((isFeasibleBeamformer_singlePinchBeamformer_iff c (c.userX k)).mpr (hc.userX_mem_Icc k))
    · have hq_eq : singlePinchBeamformer (maxGainBeamformer c hc hne k 0) =
          maxGainBeamformer c hc hne k := by
        ext i; rw [Fin.eq_zero i, singlePinchBeamformer_apply]
      rw [← hq_eq]
      exact perUserRate_singlePinch_le_maxSNR hc hPₖ _ k
  rw [singlePinchTDMARegion_def, multiPinchTDMARegion_def, hrate P₁ hP₁ 0, hrate P₂ hP₂ 1]

/-- Compiling counterexample on the physically exact 28 GHz configuration `asymBenchConfig`
($4 \eta k_0^2 = 1$, $\lambda_{\mathrm{g}} < 2\pi / k_0$) with $N = 2 > 1$ showing that the
parenthetical formula $r_k^{\mathrm{U}}(\mathbf{q}_k^\diamond) =
\log_2(P_k \lvert h_k(\mathbf{q}_k^\diamond)\rvert^2 / \sigma^2)$ (omitting `1 + `) yields
negative endpoint rates and an empty TDMA region at low SNR, whereas the Shannon rate
$\log_2(1 + P_k \lvert h_k(\mathbf{q}_k^\diamond)\rvert^2 / \sigma^2)$ yields a nonempty TDMA
region containing `(0, 0)`. -/
theorem tdma_line524_misprint_counterexample :
    ∃ (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
      (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ),
      1 < N ∧ 4 * c.η * c.k₀ ^ 2 = 1 ∧ c.lamG < 2 * Real.pi / c.k₀ ∧
      0 < P₁ ∧ 0 < P₂ ∧
      let q₁ := maxGainBeamformer c hc hne 0
      let q₂ := maxGainBeamformer c hc hne 1
      tdmaRegionOfEndpointRates
        (Real.logb 2 (P₁ * ‖effectiveChannel c q₁ 0‖ ^ 2 / c.σSq))
        (Real.logb 2 (P₂ * ‖effectiveChannel c q₂ 1‖ ^ 2 / c.σSq)) = ∅ ∧
      (0, 0) ∈ multiPinchTDMARegion c N hc hne P₁ P₂ := by
  have hc := asymBenchConfig_isAdmissible
  have hk₀ : 0 ≤ asymBenchConfig.k₀ := by
    rw [asymBenchConfig_def]
    positivity
  have hexp : expandingWaveguideSeq asymBenchConfig 2 = asymBenchConfig := by
    rw [expandingWaveguideSeq_def, asymBenchConfig_def]
    dsimp only
    congr 1
    norm_num
  obtain ⟨qPos0, hq0_feas, _, hq0_pos⟩ :=
    exists_feasibleBeamformer_normSq_effectiveChannel_pos asymBenchConfig hc hk₀
      (by decide : 1 ≤ 2) 0
  obtain ⟨qPos1, hq1_feas, _, hq1_pos⟩ :=
    exists_feasibleBeamformer_normSq_effectiveChannel_pos asymBenchConfig hc hk₀
      (by decide : 1 ≤ 2) 1
  rw [hexp] at hq0_feas hq0_pos hq1_feas hq1_pos
  have hne : {q : Fin 2 → ℝ | IsFeasibleBeamformer asymBenchConfig q}.Nonempty := ⟨qPos0, hq0_feas⟩
  refine ⟨asymBenchConfig, 2, hc, hne, asymBenchConfig.σSq, asymBenchConfig.σSq,
    by decide, ?_, ?_, hc.σSq_pos, hc.σSq_pos, ?_,
    zero_mem_multiPinchTDMARegion asymBenchConfig 2 hc hne hc.σSq_pos.le hc.σSq_pos.le⟩
  · rw [asymBenchConfig_def]
    dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  · rw [asymBenchConfig_def]
    dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlam : 2 * Real.pi / (2 * Real.pi / (3 / 280 : ℝ)) = 3 / 280 := by field_simp [hpi]
    rw [hlam]
    norm_num
  · have hη_lt : asymBenchConfig.η < 1 / 10 := by
      rw [asymBenchConfig_def]
      dsimp only
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      have hle : (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2) ≤ (3 / 280 : ℝ) ^ 2 / 16 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact hle.trans_lt (by norm_num)
    have hgain_lt : ∀ k : Fin 2,
        ‖effectiveChannel asymBenchConfig (maxGainBeamformer asymBenchConfig hc hne k) k‖ ^ 2 <
          1 := by
      intro k
      have hcs := normSq_effectiveChannel_le_sum_inv_sq asymBenchConfig hc.η_pos.le hc.d_pos
        (maxGainBeamformer asymBenchConfig hc hne k) k
      have hlat_ge : (9 : ℝ) ≤ asymBenchConfig.lateralDistSq k := by
        rw [WaveguideConfig.lateralDistSq_def]
        have hd : asymBenchConfig.d = 3 := by rw [asymBenchConfig_def]
        rw [hd]
        nlinarith [sq_nonneg (asymBenchConfig.userY k - asymBenchConfig.yₚ)]
      have hterm : ∀ n : Fin 2,
          asymBenchConfig.η /
            (asymBenchConfig.lateralDistSq k +
              (asymBenchConfig.userX k - maxGainBeamformer asymBenchConfig hc hne k n) ^ 2) ≤
            asymBenchConfig.η / 9 := by
        intro n
        have hsq :=
          sq_nonneg (asymBenchConfig.userX k - maxGainBeamformer asymBenchConfig hc hne k n)
        exact div_le_div_of_nonneg_left hc.η_pos.le (by norm_num) (by linarith)
      have hsum_le : (∑ n : Fin 2, asymBenchConfig.η /
          (asymBenchConfig.lateralDistSq k +
            (asymBenchConfig.userX k - maxGainBeamformer asymBenchConfig hc hne k n) ^ 2)) ≤
          2 * (asymBenchConfig.η / 9) := by
        refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans_eq ?_
        simp
      linarith
    have hpos0 : 0 < ‖effectiveChannel asymBenchConfig
        (maxGainBeamformer asymBenchConfig hc hne 0) 0‖ ^ 2 :=
      hq0_pos.trans_le (normSq_effectiveChannel_le_maxGainBeamformer asymBenchConfig hc hne 0
        hq0_feas)
    have hpos1 : 0 < ‖effectiveChannel asymBenchConfig
        (maxGainBeamformer asymBenchConfig hc hne 1) 1‖ ^ 2 :=
      hq1_pos.trans_le (normSq_effectiveChannel_le_maxGainBeamformer asymBenchConfig hc hne 1
        hq1_feas)
    have hσ_ne : asymBenchConfig.σSq ≠ 0 := hc.σSq_pos.ne'
    have hlog0 : Real.logb 2 (asymBenchConfig.σSq *
        ‖effectiveChannel asymBenchConfig (maxGainBeamformer asymBenchConfig hc hne 0) 0‖ ^ 2 /
          asymBenchConfig.σSq) < 0 := by
      rw [mul_div_cancel_left₀ _ hσ_ne]
      exact Real.logb_neg (by norm_num) hpos0 (hgain_lt 0)
    have hlog1 : Real.logb 2 (asymBenchConfig.σSq *
        ‖effectiveChannel asymBenchConfig (maxGainBeamformer asymBenchConfig hc hne 1) 1‖ ^ 2 /
          asymBenchConfig.σSq) < 0 := by
      rw [mul_div_cancel_left₀ _ hσ_ne]
      exact Real.logb_neg (by norm_num) hpos1 (hgain_lt 1)
    ext r
    simp only [Set.mem_empty_iff_false, iff_false, mem_tdmaRegionOfEndpointRates_iff]
    rintro ⟨ρT, hρT, hr10, hr1, hr20, hr2⟩
    rcases lt_or_ge 0 ρT with hρ0 | hρ0
    · linarith [mul_neg_of_pos_of_neg hρ0 hlog0]
    · have h1ρ : 0 < 1 - ρT := by linarith
      linarith [mul_neg_of_pos_of_neg h1ρ hlog1]

/-! ### Multiple-pinch FDMA rate region and rate-profile Problem (47) (Section III-D-3) -/

/-- Multiple-pinch uplink FDMA achievable rate region
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \triangleq \mathrm{Conv}\left(\bigcup_{\mathbf{q}
\in \mathcal{P}} \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}(\mathbf{q})\right)$. -/
def multiPinchFDMARegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q}, specificFDMARegion c P₁ P₂ q)

/-- Definitional unfolding of `multiPinchFDMARegion`. -/
lemma multiPinchFDMARegion_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    multiPinchFDMARegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q}, specificFDMARegion c P₁ P₂ q) := rfl

/-- Convexity of `multiPinchFDMARegion`. -/
theorem convex_multiPinchFDMARegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    Convex ℝ (multiPinchFDMARegion c N P₁ P₂) :=
  convex_convexHull ℝ _

/-- Whenever the feasible beamformer set is nonempty, `(0, 0)` belongs to
`multiPinchFDMARegion c N P₁ P₂` for `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem zero_mem_multiPinchFDMARegion (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (0, 0) ∈ multiPinchFDMARegion c N P₁ P₂ := by
  rcases hne with ⟨q₀, hq₀⟩
  have hsub := tdmaRegionOfEndpointRates_subset_convexHull_fdma c hP₁ hP₂ hσ
    {q : Fin N → ℝ | IsFeasibleBeamformer c q} hq₀ hq₀
  refine hsub ?_
  rw [mem_tdmaRegionOfEndpointRates_iff]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₁ hσ q₀ 0), le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₂ hσ q₀ 1)⟩

/-- At $N = 1$, `singlePinchFDMARegion` coincides with `multiPinchFDMARegion c 1`. -/
theorem singlePinchFDMARegion_eq_multiPinchFDMARegion {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchFDMARegion c P₁ P₂ = multiPinchFDMARegion c 1 P₁ P₂ := by
  rw [singlePinchFDMARegion_eq_convexHull_Icc hc hP₁ hP₂, multiPinchFDMARegion_def]
  congr 1
  ext r
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, exists_prop,
    singlePinchSpecificFDMARegion_def]
  constructor
  · rintro ⟨q₁, hq₁, hr⟩
    exact ⟨singlePinchBeamformer q₁,
      (isFeasibleBeamformer_singlePinchBeamformer_iff c q₁).mpr hq₁, hr⟩
  · rintro ⟨q, hq, hr⟩
    refine ⟨q 0, (isFeasibleBeamformer_fin_one_iff c q).mp hq, ?_⟩
    have hq_eq : singlePinchBeamformer (q 0) = q := by
      ext i; rw [Fin.eq_zero i, singlePinchBeamformer_apply]
    rwa [hq_eq]

/-- Unbounded-aperture multiple-pinch uplink FDMA region
$\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{spacing}}^{\mathrm{U}}$ over all spacing-feasible
beamformers $\mathbf{q} \in \mathcal{P}_{\mathrm{spacing}}(\Delta)$ (inhabited for every
$N \in \mathbb{N}$ regardless of waveguide length). -/
def spacingMultiPinchFDMARegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ q ∈ {q : Fin N → ℝ | IsSpacingFeasible c.Δ q}, specificFDMARegion c P₁ P₂ q)

/-- Definitional unfolding of `spacingMultiPinchFDMARegion`. -/
lemma spacingMultiPinchFDMARegion_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    spacingMultiPinchFDMARegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsSpacingFeasible c.Δ q},
          specificFDMARegion c P₁ P₂ q) := rfl

/-- Convexity of `spacingMultiPinchFDMARegion`. -/
theorem convex_spacingMultiPinchFDMARegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    Convex ℝ (spacingMultiPinchFDMARegion c N P₁ P₂) :=
  convex_convexHull ℝ _

/-- For every $N \in \mathbb{N}$, `(0, 0)` belongs to `spacingMultiPinchFDMARegion c N P₁ P₂`
when `0 ≤ c.Δ`, `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem zero_mem_spacingMultiPinchFDMARegion (c : WaveguideConfig) (N : ℕ)
    (hΔ : 0 ≤ c.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (0, 0) ∈ spacingMultiPinchFDMARegion c N P₁ P₂ := by
  let q₀ : Fin N → ℝ := fun n ↦ (n : ℝ) * c.Δ
  have hq₀ : IsSpacingFeasible c.Δ q₀ := by
    intro i j hij
    have hij_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hij_ne
      have h2 : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    dsimp only [q₀]
    rw [← sub_mul, abs_mul, abs_of_nonneg hΔ]
    nlinarith
  have hsub := tdmaRegionOfEndpointRates_subset_convexHull_fdma c hP₁ hP₂ hσ
    {q : Fin N → ℝ | IsSpacingFeasible c.Δ q} hq₀ hq₀
  refine hsub ?_
  rw [mem_tdmaRegionOfEndpointRates_iff]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₁ hσ q₀ 0), le_rfl,
    mul_nonneg (by norm_num) (perUserRate_nonneg c hP₂ hσ q₀ 1)⟩

/-- Box-constrained `multiPinchFDMARegion` is contained in `spacingMultiPinchFDMARegion`. -/
theorem multiPinchFDMARegion_subset_spacingMultiPinchFDMARegion (c : WaveguideConfig) (N : ℕ)
    (P₁ P₂ : ℝ) :
    multiPinchFDMARegion c N P₁ P₂ ⊆ spacingMultiPinchFDMARegion c N P₁ P₂ := by
  rw [multiPinchFDMARegion_def, spacingMultiPinchFDMARegion_def]
  refine convexHull_mono ?_
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr ⊢
  rcases hr with ⟨q, hq, hrq⟩
  exact ⟨q, hq.2, hrq⟩

/-- Spacing-relaxed `spacingMultiPinchFDMARegion` is contained in
`spacingUplinkCapacityRegion`. -/
theorem spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    spacingMultiPinchFDMARegion c N P₁ P₂ ⊆ spacingUplinkCapacityRegion c N P₁ P₂ := by
  rw [spacingMultiPinchFDMARegion_def, spacingUplinkCapacityRegion_def]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
  rcases hr with ⟨q, hq, hrq⟩
  exact subset_convexHull ℝ _
    (Set.mem_biUnion hq (specificFDMARegion_subset_uplinkSpecificCapacityRegion c hP₁ hP₂
      hc.σSq_pos q hrq))

/-- Feasibility predicate for the multiple-pinch FDMA rate-profile problem Eq. (47):
$\mathbf{q} \in \mathcal{P}$, $R \ge 0$, $R_1^{\rho_{\mathrm{F}}}(\mathbf{q}) \ge
\alpha_{\mathrm{F}} R$, and $R_2^{\rho_{\mathrm{F}}}(\mathbf{q}) \ge (1 - \alpha_{\mathrm{F}}) R$.
-/
def IsMultiPinchFDMARateProfileFeasible (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (q : Fin N → ℝ) (R : ℝ) : Prop :=
  IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
    αF * R ≤ fdmaUserRate₁ c P₁ ρF q ∧
    (1 - αF) * R ≤ fdmaUserRate₂ c P₂ ρF q

/-- Definitional unfolding of `IsMultiPinchFDMARateProfileFeasible`. -/
lemma isMultiPinchFDMARateProfileFeasible_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (q : Fin N → ℝ) (R : ℝ) :
    IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
        αF * R ≤ fdmaUserRate₁ c P₁ ρF q ∧
        (1 - αF) * R ≤ fdmaUserRate₂ c P₂ ρF q := Iff.rfl

/-- Equivalence characterization of `IsMultiPinchFDMARateProfileFeasible`. -/
@[simp, grind =] theorem isMultiPinchFDMARateProfileFeasible_iff (c : WaveguideConfig) {N : ℕ}
    (P₁ P₂ ρF αF : ℝ) (q : Fin N → ℝ) (R : ℝ) :
    IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
        αF * R ≤ fdmaUserRate₁ c P₁ ρF q ∧
        (1 - αF) * R ≤ fdmaUserRate₂ c P₂ ρF q := Iff.rfl

/-- Optimality predicate for the multiple-pinch FDMA rate-profile problem Eq. (47). -/
def IsMultiPinchFDMARateProfileOptimal (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (qOpt : Fin N → ℝ) (ROpt : ℝ) : Prop :=
  IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF qOpt ROpt ∧
    ∀ (q : Fin N → ℝ) (R : ℝ),
      IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R → R ≤ ROpt

/-- Definitional unfolding of `IsMultiPinchFDMARateProfileOptimal`. -/
lemma isMultiPinchFDMARateProfileOptimal_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (qOpt : Fin N → ℝ) (ROpt : ℝ) :
    IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF qOpt ROpt ↔
      IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF qOpt ROpt ∧
        ∀ (q : Fin N → ℝ) (R : ℝ),
          IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R → R ≤ ROpt := Iff.rfl

/-- Equivalence characterization of `IsMultiPinchFDMARateProfileOptimal`. -/
@[simp, grind =] theorem isMultiPinchFDMARateProfileOptimal_iff (c : WaveguideConfig) {N : ℕ}
    (P₁ P₂ ρF αF : ℝ) (qOpt : Fin N → ℝ) (ROpt : ℝ) :
    IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF qOpt ROpt ↔
      IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF qOpt ROpt ∧
        ∀ (q : Fin N → ℝ) (R : ℝ),
          IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R → R ≤ ROpt := Iff.rfl

/-- Interior max-min objective $\min(\alpha_{\mathrm{F}}^{-1} R_1^{\rho_{\mathrm{F}}}(\mathbf{q}),
(1 - \alpha_{\mathrm{F}})^{-1} R_2^{\rho_{\mathrm{F}}}(\mathbf{q}))$ for Problem (47). -/
def fdmaRateProfileMaxMinObj (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (q : Fin N → ℝ) : ℝ :=
  min (αF⁻¹ * fdmaUserRate₁ c P₁ ρF q) ((1 - αF)⁻¹ * fdmaUserRate₂ c P₂ ρF q)

/-- Definitional unfolding of `fdmaRateProfileMaxMinObj`. -/
lemma fdmaRateProfileMaxMinObj_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ ρF αF : ℝ)
    (q : Fin N → ℝ) :
    fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF q =
      min (αF⁻¹ * fdmaUserRate₁ c P₁ ρF q) ((1 - αF)⁻¹ * fdmaUserRate₂ c P₂ ρF q) := rfl

/-- For interior rate-profile factors `αF ∈ (0, 1)`, solving Problem (47) is equivalent to
maximizing `fdmaRateProfileMaxMinObj` over feasible beamformers. -/
theorem isMultiPinchFDMARateProfileOptimal_iff_isMaxOn (c : WaveguideConfig) {N : ℕ}
    {P₁ P₂ ρF αF : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    (hρ : ρF ∈ Set.Icc (0 : ℝ) 1) (hα : αF ∈ Set.Ioo (0 : ℝ) 1)
    (qOpt : Fin N → ℝ) (ROpt : ℝ) :
    IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF qOpt ROpt ↔
      IsFeasibleBeamformer c qOpt ∧
        ROpt = fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF qOpt ∧
        IsMaxOn (fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF)
          {q : Fin N → ℝ | IsFeasibleBeamformer c q} qOpt := by
  have h1α : 0 < 1 - αF := sub_pos.mpr hα.2
  have hfeas_iff : ∀ (q : Fin N → ℝ) (R : ℝ),
      IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R ↔
        IsFeasibleBeamformer c q ∧ 0 ≤ R ∧ R ≤ fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF q := by
    intro q R
    rw [isMultiPinchFDMARateProfileFeasible_iff, fdmaRateProfileMaxMinObj_def, le_min_iff,
      ← le_inv_mul_iff₀ hα.1, ← le_inv_mul_iff₀ h1α]
  have hobj_nn : ∀ q : Fin N → ℝ, 0 ≤ fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF q := fun q ↦
    le_min (mul_nonneg (inv_nonneg.mpr hα.1.le) (fdmaUserRate₁_nonneg c hP₁ hρ.1 hσ q))
      (mul_nonneg (inv_nonneg.mpr h1α.le) (fdmaUserRate₂_nonneg c hP₂ hρ.2 hσ q))
  constructor
  · rintro ⟨hfeas, hmax⟩
    rw [hfeas_iff] at hfeas
    rcases hfeas with ⟨hqOpt, _, hRle⟩
    have hle : ∀ q, IsFeasibleBeamformer c q → fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF q ≤ ROpt :=
      fun q hq ↦ hmax q _ ((hfeas_iff q _).mpr ⟨hq, hobj_nn q, le_rfl⟩)
    have hReq : ROpt = fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF qOpt :=
      le_antisymm hRle (hle qOpt hqOpt)
    exact ⟨hqOpt, hReq, fun q hq ↦ hReq ▸ hle q hq⟩
  · rintro ⟨hqOpt, hReq, hmax⟩
    refine ⟨(hfeas_iff qOpt ROpt).mpr ⟨hqOpt, hReq ▸ hobj_nn qOpt, hReq.le⟩, fun q R hfeas ↦ ?_⟩
    rw [hfeas_iff] at hfeas
    exact hfeas.2.2.trans (hReq ▸ hmax hfeas.1)

/-- Existence of an optimal solution `(qOpt, ROpt)` to the multiple-pinch FDMA rate-profile
Problem (47) for all `ρF ∈ [0, 1]` and `αF ∈ [0, 1]` whenever the feasible beamformer set is
nonempty. -/
theorem exists_isMultiPinchFDMARateProfileOptimal (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ ρF αF : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hρ : ρF ∈ Set.Icc (0 : ℝ) 1) (hα : αF ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (qOpt : Fin N → ℝ) (ROpt : ℝ),
      IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF qOpt ROpt := by
  have hcomp := isCompact_isFeasibleBeamformer (N := N) c
  have hcont₁ := continuous_fdmaUserRate₁ (N := N) c hc.d_pos hc.σSq_pos hP₁ hρ.1
  have hcont₂ := continuous_fdmaUserRate₂ (N := N) c hc.d_pos hc.σSq_pos hP₂ hρ.2
  rcases hα.1.eq_or_lt with rfl | hα0
  · obtain ⟨qOpt, hqOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont₂.continuousOn
    refine ⟨qOpt, fdmaUserRate₂ c P₂ ρF qOpt, ?_, ?_⟩
    · rw [isMultiPinchFDMARateProfileFeasible_iff]
      exact ⟨hqOpt, fdmaUserRate₂_nonneg c hP₂ hρ.2 hc.σSq_pos qOpt,
        by simpa using fdmaUserRate₁_nonneg c hP₁ hρ.1 hc.σSq_pos qOpt, by linarith⟩
    · intro q R hfeas
      rw [isMultiPinchFDMARateProfileFeasible_iff] at hfeas
      exact (by linarith [hfeas.2.2.2] : R ≤ fdmaUserRate₂ c P₂ ρF q).trans (hmax hfeas.1)
  · rcases hα.2.eq_or_lt with rfl | hα1
    · obtain ⟨qOpt, hqOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont₁.continuousOn
      refine ⟨qOpt, fdmaUserRate₁ c P₁ ρF qOpt, ?_, ?_⟩
      · rw [isMultiPinchFDMARateProfileFeasible_iff]
        exact ⟨hqOpt, fdmaUserRate₁_nonneg c hP₁ hρ.1 hc.σSq_pos qOpt, by linarith,
          by simpa using fdmaUserRate₂_nonneg c hP₂ hρ.2 hc.σSq_pos qOpt⟩
      · intro q R hfeas
        rw [isMultiPinchFDMARateProfileFeasible_iff] at hfeas
        exact (by linarith [hfeas.2.2.1] : R ≤ fdmaUserRate₁ c P₁ ρF q).trans (hmax hfeas.1)
    · have hαIoo : αF ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
      have hcont : Continuous (fdmaRateProfileMaxMinObj (N := N) c P₁ P₂ ρF αF) :=
        (continuous_const.mul hcont₁).min (continuous_const.mul hcont₂)
      obtain ⟨qOpt, hqOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
      exact ⟨qOpt, fdmaRateProfileMaxMinObj c P₁ P₂ ρF αF qOpt,
        (isMultiPinchFDMARateProfileOptimal_iff_isMaxOn c hP₁ hP₂ hc.σSq_pos hρ hαIoo _ _).mpr
          ⟨hqOpt, rfl, hmax⟩⟩

/-- Canonical optimal beamformer selector $\mathbf{q}_{\alpha_{\mathrm{F}}}^{\rho_{\mathrm{F}}}$
solving Problem (47) for `αF, ρF ∈ [0, 1]`. -/
noncomputable def multiPinchFDMAOptBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (αF ρF : ℝ) : Fin N → ℝ :=
  if h : αF ∈ Set.Icc (0 : ℝ) 1 ∧ ρF ∈ Set.Icc (0 : ℝ) 1 then
    (exists_isMultiPinchFDMARateProfileOptimal c hc hne hP₁ hP₂ h.2 h.1).choose
  else
    hne.some

/-- Definitional unfolding of `multiPinchFDMAOptBeamformer`. -/
lemma multiPinchFDMAOptBeamformer_def (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (αF ρF : ℝ) :
    multiPinchFDMAOptBeamformer c hc hne hP₁ hP₂ αF ρF =
      if h : αF ∈ Set.Icc (0 : ℝ) 1 ∧ ρF ∈ Set.Icc (0 : ℝ) 1 then
        (exists_isMultiPinchFDMARateProfileOptimal c hc hne hP₁ hP₂ h.2 h.1).choose
      else
        hne.some := rfl

/-- `multiPinchFDMAOptBeamformer` is feasible for all `αF, ρF : ℝ`. -/
theorem isFeasibleBeamformer_multiPinchFDMAOptBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (αF ρF : ℝ) :
    IsFeasibleBeamformer c (multiPinchFDMAOptBeamformer c hc hne hP₁ hP₂ αF ρF) := by
  dsimp only [multiPinchFDMAOptBeamformer]
  split_ifs with h
  · exact (exists_isMultiPinchFDMARateProfileOptimal c hc hne hP₁ hP₂
      h.2 h.1).choose_spec.choose_spec.1.1
  · exact hne.some_mem

/-- `multiPinchFDMAOptBeamformer` solves Problem (47) for every `αF ∈ [0, 1]` and `ρF ∈ [0, 1]`. -/
theorem isMultiPinchFDMARateProfileOptimal_multiPinchFDMAOptBeamformer (c : WaveguideConfig)
    {N : ℕ} (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ αF ρF : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hα : αF ∈ Set.Icc (0 : ℝ) 1) (hρ : ρF ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ROpt : ℝ, IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF
      (multiPinchFDMAOptBeamformer c hc hne hP₁ hP₂ αF ρF) ROpt := by
  dsimp only [multiPinchFDMAOptBeamformer]
  split_ifs with h
  · exact (exists_isMultiPinchFDMARateProfileOptimal c hc hne hP₁ hP₂ hρ hα).choose_spec
  · exact absurd ⟨hα, hρ⟩ h

/-- Rate-profile FDMA inner bound $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}}$
generated by a family of pinching beamformers `qF (αF, ρF)` and bandwidth fractions `ρF`. -/
def multiPinchFDMAInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (qF : ℝ → ℝ → (Fin N → ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ αF ∈ Set.Icc (0 : ℝ) 1, ⋃ ρF ∈ Set.Icc (0 : ℝ) 1, fdmaBox c P₁ P₂ ρF (qF αF ρF))

/-- Definitional unfolding of `multiPinchFDMAInnerBoundOfBeamformers`. -/
lemma multiPinchFDMAInnerBoundOfBeamformers_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (qF : ℝ → ℝ → (Fin N → ℝ)) :
    multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ qF =
      convexHull ℝ
        (⋃ αF ∈ Set.Icc (0 : ℝ) 1, ⋃ ρF ∈ Set.Icc (0 : ℝ) 1,
          fdmaBox c P₁ P₂ ρF (qF αF ρF)) := rfl

/-- Convexity of `multiPinchFDMAInnerBoundOfBeamformers`. -/
theorem convex_multiPinchFDMAInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ}
    (P₁ P₂ : ℝ) (qF : ℝ → ℝ → (Fin N → ℝ)) :
    Convex ℝ (multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ qF) :=
  convex_convexHull ℝ _

/-- Any feasible FDMA beamformer family yields an inner bound
$\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$. -/
theorem multiPinchFDMAInnerBoundOfBeamformers_subset_multiPinchFDMARegion
    (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ) (qF : ℝ → ℝ → (Fin N → ℝ))
    (hqF : ∀ αF ∈ Set.Icc (0 : ℝ) 1, ∀ ρF ∈ Set.Icc (0 : ℝ) 1,
      IsFeasibleBeamformer c (qF αF ρF)) :
    multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ qF ⊆ multiPinchFDMARegion c N P₁ P₂ := by
  rw [multiPinchFDMAInnerBoundOfBeamformers_def, multiPinchFDMARegion_def]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro r hr
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
  obtain ⟨αF, hαF, ρF, hρF, hrbox⟩ := hr
  exact subset_convexHull ℝ _ (Set.mem_biUnion (hqF αF hαF ρF hρF)
    ((mem_specificFDMARegion_iff c P₁ P₂ (qF αF ρF) r).mpr
      ⟨ρF, hρF, (mem_fdmaBox_iff c P₁ P₂ ρF (qF αF ρF) r).mp hrbox⟩))

/-- Exact rate-profile characterization of `multiPinchFDMARegion`: for any beamformer family `qOpt`
whose values solve Problem (47) across all `αF, ρF ∈ [0, 1]`, the resulting inner bound equals
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$. -/
theorem multiPinchFDMARegion_eq_innerBound_of_optimal (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (qOpt : ℝ → ℝ → (Fin N → ℝ))
    (hqOpt : ∀ αF ∈ Set.Icc (0 : ℝ) 1, ∀ ρF ∈ Set.Icc (0 : ℝ) 1,
      ∃ ROpt : ℝ, IsMultiPinchFDMARateProfileOptimal c P₁ P₂ ρF αF (qOpt αF ρF) ROpt) :
    multiPinchFDMARegion c N P₁ P₂ = multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ qOpt := by
  apply Set.Subset.antisymm
  · rw [multiPinchFDMARegion_def, multiPinchFDMAInnerBoundOfBeamformers_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
    rcases hr with ⟨q, hq, hrq⟩
    rw [mem_specificFDMARegion_iff] at hrq
    rcases hrq with ⟨ρF, hρ, hr10, hr1, hr20, hr2⟩
    by_cases hsum0 : r.1 + r.2 = 0
    · have hr1_eq : r.1 = 0 := by linarith
      have hr2_eq : r.2 = 0 := by linarith
      rcases hqOpt 0 ⟨le_rfl, zero_le_one⟩ ρF hρ with ⟨_, hopt_feas, _⟩
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ρF, hρ, ?_⟩
      rw [mem_fdmaBox_iff, hr1_eq, hr2_eq]
      exact ⟨le_rfl, fdmaUserRate₁_nonneg c hP₁ hρ.1 hc.σSq_pos _, le_rfl,
        fdmaUserRate₂_nonneg c hP₂ hρ.2 hc.σSq_pos _⟩
    · have hsum_pos : 0 < r.1 + r.2 :=
        lt_of_le_of_ne (add_nonneg hr10 hr20) (Ne.symm hsum0)
      let R : ℝ := r.1 + r.2
      let αF : ℝ := r.1 / R
      have hα0 : 0 ≤ αF := div_nonneg hr10 hsum_pos.le
      have hα1 : αF ≤ 1 := (div_le_one hsum_pos).mpr (by change r.1 ≤ r.1 + r.2; linarith)
      have hα_mem : αF ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
      have hαR : αF * R = r.1 := by
        change (r.1 / (r.1 + r.2)) * (r.1 + r.2) = r.1; field_simp [hsum_pos.ne']
      have h1αR : (1 - αF) * R = r.2 := by
        have hsub : (1 - αF) * R = R - αF * R := by ring
        rw [hsub, hαR]; linarith [show R = r.1 + r.2 from rfl]
      have hfeas : IsMultiPinchFDMARateProfileFeasible c P₁ P₂ ρF αF q R :=
        ⟨hq, hsum_pos.le, hαR.symm ▸ hr1, h1αR.symm ▸ hr2⟩
      rcases hqOpt αF hα_mem ρF hρ with ⟨ROpt, hopt_feas, hopt_max⟩
      have hR_le : R ≤ ROpt := hopt_max q R hfeas
      rw [isMultiPinchFDMARateProfileFeasible_iff] at hopt_feas
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      refine ⟨αF, hα_mem, ρF, hρ, ?_⟩
      rw [mem_fdmaBox_iff]
      exact ⟨hr10, by linarith [mul_le_mul_of_nonneg_left hR_le hα0, hαR, hopt_feas.2.2.1],
        hr20, by linarith [mul_le_mul_of_nonneg_left hR_le (sub_nonneg.mpr hα1),
          h1αR, hopt_feas.2.2.2]⟩
  · exact multiPinchFDMAInnerBoundOfBeamformers_subset_multiPinchFDMARegion c P₁ P₂ qOpt
      fun αF hα ρF hρ ↦ (hqOpt αF hα ρF hρ).choose_spec.1.1

/-- Rate-profile characterization of `multiPinchFDMARegion` via the canonical Problem (47)
selector `multiPinchFDMAOptBeamformer`. -/
theorem multiPinchFDMARegion_eq_innerBound_optBeamformer (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    multiPinchFDMARegion c N P₁ P₂ =
      multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂
        (multiPinchFDMAOptBeamformer c hc hne hP₁ hP₂) :=
  multiPinchFDMARegion_eq_innerBound_of_optimal c N hc hP₁ hP₂ _
    fun _ hα _ hρ ↦
      isMultiPinchFDMARateProfileOptimal_multiPinchFDMAOptBeamformer c hc hne hP₁ hP₂ hα hρ

/-! ### Multiple-pinch uplink inclusion chain and $N \to \infty$ asymptotics (Section III-D-4) -/

/-- Multiple-pinch TDMA region is nested in the multiple-pinch FDMA region:
$\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}$. -/
theorem multiPinchTDMARegion_subset_multiPinchFDMARegion (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    multiPinchTDMARegion c N hc hne P₁ P₂ ⊆ multiPinchFDMARegion c N P₁ P₂ :=
  tdmaRegionOfEndpointRates_subset_convexHull_fdma c hP₁ hP₂ hc.σSq_pos
    {q : Fin N → ℝ | IsFeasibleBeamformer c q}
    (isFeasibleBeamformer_maxGainBeamformer c hc hne 0)
    (isFeasibleBeamformer_maxGainBeamformer c hc hne 1)

/-- Multiple-pinch FDMA region is nested in the multiple-pinch uplink capacity region:
$\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$. -/
theorem multiPinchFDMARegion_subset_uplinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    multiPinchFDMARegion c N P₁ P₂ ⊆ uplinkCapacityRegion c N P₁ P₂ := by
  rw [multiPinchFDMARegion_def, uplinkCapacityRegion_def]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
  obtain ⟨q, hq, hrq⟩ := hr
  exact subset_convexHull ℝ _ (Set.mem_biUnion hq
    (specificFDMARegion_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hc.σSq_pos q hrq))

/-- Full multiple-pinch uplink inclusion chain:
$\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
\mathcal{C}_{\mathrm{M}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$. -/
theorem multiPinch_region_inclusion_chain (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    multiPinchTDMARegion c N hc hne P₁ P₂ ⊆ multiPinchFDMARegion c N P₁ P₂ ∧
      multiPinchFDMARegion c N P₁ P₂ ⊆ uplinkCapacityRegion c N P₁ P₂ ∧
      uplinkCapacityRegion c N P₁ P₂ ⊆ uplinkOuterBound c N hc hne P₁ P₂ :=
  ⟨multiPinchTDMARegion_subset_multiPinchFDMARegion c N hc hne hP₁ hP₂,
    multiPinchFDMARegion_subset_uplinkCapacityRegion c N hc hP₁ hP₂,
    uplinkCapacityRegion_subset_uplinkOuterBound c N hc hne hP₁ hP₂⟩

/-- Bundled multiple-pinch uplink FDMA sandwich corollary: for any feasible FDMA beamformer
family `qF`, $\mathcal{R}_{\mathrm{M},\mathrm{F},\mathrm{IB}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$. -/
theorem multiPinchFDMAInnerBound_subset_fdma_subset_outerBound (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (qF : ℝ → ℝ → (Fin N → ℝ))
    (hqF : ∀ αF ∈ Set.Icc (0 : ℝ) 1, ∀ ρF ∈ Set.Icc (0 : ℝ) 1,
      IsFeasibleBeamformer c (qF αF ρF)) :
    multiPinchFDMAInnerBoundOfBeamformers c P₁ P₂ qF ⊆ multiPinchFDMARegion c N P₁ P₂ ∧
      multiPinchFDMARegion c N P₁ P₂ ⊆ uplinkOuterBound c N hc hne P₁ P₂ :=
  ⟨multiPinchFDMAInnerBoundOfBeamformers_subset_multiPinchFDMARegion c P₁ P₂ qF hqF,
    (multiPinchFDMARegion_subset_uplinkCapacityRegion c N hc hP₁ hP₂).trans
      (uplinkCapacityRegion_subset_uplinkOuterBound c N hc hne hP₁ hP₂)⟩

/-- Asymptotic collapse of the spacing-relaxed multiple-pinch FDMA region as $N \to \infty$:
any sequence `r N ∈ spacingMultiPinchFDMARegion c N P₁ P₂` converges to `(0, 0)`. -/
theorem tendsto_zero_of_mem_spacingMultiPinchFDMARegion (c : WaveguideConfig) (hc : c.IsAdmissible)
    (hΔ : 0 < c.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ spacingMultiPinchFDMARegion c N P₁ P₂) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) :=
  tendsto_zero_of_mem_spacingUplinkCapacityRegion c hc hΔ hP₁ hP₂ r (hr.mono fun N h =>
    spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c N hc hP₁ hP₂ h)

/-- Asymptotic collapse of the multiple-pinch FDMA region along an expanding waveguide sequence
`c`: any sequence `r N ∈ multiPinchFDMARegion (c N) N P₁ P₂` converges to `(0, 0)` as
$N \to \infty$. -/
theorem tendsto_zero_of_mem_multiPinchFDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (r : ℕ → ℝ × ℝ) (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ multiPinchFDMARegion (c N) N P₁ P₂) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) :=
  tendsto_zero_of_mem_uplinkCapacityRegion c₀ c hseq hc₀ hΔ hP₁ hP₂ r (hr.mono fun N h =>
    multiPinchFDMARegion_subset_uplinkCapacityRegion (c N) N (hseq.1 N) hP₁ hP₂ h)

/-- Asymptotic collapse of the multiple-pinch TDMA region along an expanding waveguide sequence
`c`: any sequence `r N ∈ multiPinchTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P₁ P₂`
converges to `(0, 0)` as $N \to \infty$. -/
theorem tendsto_zero_of_mem_multiPinchTDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (r : ℕ → ℝ × ℝ) (hr : ∀ᶠ N : ℕ in Filter.atTop,
      r N ∈ multiPinchTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P₁ P₂) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) :=
  tendsto_zero_of_mem_multiPinchFDMARegion c₀ c hseq hc₀ hΔ hP₁ hP₂ r (hr.mono fun N h =>
    multiPinchTDMARegion_subset_multiPinchFDMARegion (c N) N (hseq.1 N) (hseq.2.2 N)
      hP₁ hP₂ h)

end Papers.arxiv_2506_14298

end
