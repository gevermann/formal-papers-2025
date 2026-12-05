module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.SinglePinchCapacity

/-!
# Single-Pinch Uplink TDMA and FDMA Rate Regions, and Region Comparison (`arXiv:2506.14298`)

Characterization of the orthogonal multiple access (TDMA and FDMA) achievable rate regions and
region nesting chain for a single-pinch pinching-antenna system ($N = 1$), building on
`Papers.arxiv_2506_14298.SinglePinchCapacity`:

1. **Single-pinch TDMA rate region (Section III-C-2)**: closed-form maximum per-user SNR
   $\gamma_k$, optimal slot-wise antenna placement $q[k] = x_k$, union characterization over
   $q[k] \in [q_0, q_{\max}]$, and convexity of $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}}$.
2. **Single-pinch FDMA rate region (Section III-C-3, Theorem 2)**: deployment interval reduction
   from $[q_0, q_{\max}]$ to $[x_1, x_2]$, monotonicity and strict monotonicity of
   $r_1^{\rho_{\mathrm{F}}}(x)$ and $r_2^{\rho_{\mathrm{F}}}(x)$ on $[x_1, x_2]$, closed-form
   rate-profile solution $q_{\alpha_{\mathrm{F}}}^{\rho_{\mathrm{F}}}$ (guarding
   $\alpha_{\mathrm{F}} \in \{0, 1\}$), crossing uniqueness, and exact characterization of
   $\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}$.
3. **Region comparison (Section III-C-4, Theorem 3, Appendix C)**: explicit endpoint-FDMA
   convex-hull intermediate bound Eq. (64) and the inclusion chain
   $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}
   \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$ alongside
   $\mathcal{C}_{\mathrm{f}}^{\mathrm{U}} \subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$.

## Main declarations

- `singlePinchMaxSNR`, `singlePinchTDMARegionOfPositions`, `singlePinchTDMARegion`,
  `perUserRate_singlePinch_userX`, `perUserRate_singlePinch_le_maxSNR`,
  `singlePinchTDMARegion_eq_singlePinchTDMARegionOfPositions`, `singlePinchTDMARegion_eq_iUnion`,
  `convex_singlePinchTDMARegion` (in `Papers.arxiv_2506_14298`).
- `singlePinchFDMAUserRate₁`, `singlePinchFDMAUserRate₂`, `singlePinchSpecificFDMARegion`,
  `singlePinchFDMARegion`, `singlePinchSpecificFDMARegion_subset_clamp`,
  `singlePinchFDMARegion_eq_convexHull_Icc`, `antitoneOn_singlePinchFDMAUserRate₁`,
  `monotoneOn_singlePinchFDMAUserRate₂`, `strictAntiOn_singlePinchFDMAUserRate₁`,
  `strictMonoOn_singlePinchFDMAUserRate₂`, `IsSinglePinchFDMARateProfileFeasible`,
  `IsSinglePinchFDMARateProfileOptimal`, `singlePinchFDMAOptPos`, `singlePinchFDMAOptPos_def`,
  `singlePinchFDMAOptPos_mem_Icc`, `singlePinchFDMAOptPos_eq_x₁_of_gt`,
  `singlePinchFDMAOptPos_eq_x₂_of_gt`, `singlePinchFDMAOptPos_eq_of_else`,
  `singlePinchFDMAOptPos_crossing_unique`, `eq_singlePinchFDMAOptPos_of_crossing`,
  `isSinglePinchFDMARateProfileOptimal_singlePinchFDMAOptPos`,
  `singlePinchFDMARegion_eq_convexHull_closedForm`.
- `singlePinchTDMARegion_subset_convexHull_fdma_endpoints`,
  `singlePinchTDMARegion_subset_singlePinchFDMARegion`,
  `singlePinchFDMARegion_subset_uplinkCapacityRegion_single`,
  `singlePinch_region_inclusion_chain`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-C-2.
- Section III-C-3.
- Section III-C-4 and Appendix C
  (`\label{Proof_Theorem_Comparision_TDMA_FDMA}`, Eq. (64)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology

/-! ### Single-pinch TDMA rate region -/

/-- Maximum per-user single-pinch SNR $\gamma_k = P_k \eta / (d_k^2 \sigma^2)$ achieved when the
pinching antenna is aligned directly above user `k` (`q₁ = c.userX k`). -/
def singlePinchMaxSNR (c : WaveguideConfig) (Pₖ : ℝ) (k : Fin 2) : ℝ :=
  Pₖ * c.η / (c.lateralDistSq k * c.σSq)

/-- Definitional unfolding of `singlePinchMaxSNR`. -/
lemma singlePinchMaxSNR_def (c : WaveguideConfig) (Pₖ : ℝ) (k : Fin 2) :
    singlePinchMaxSNR c Pₖ k = Pₖ * c.η / (c.lateralDistSq k * c.σSq) := rfl

/-- Single-pinch TDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}}(\{q[k]\})$
for arbitrary per-slot antenna positions `qSlot : Fin 2 → ℝ`. -/
def singlePinchTDMARegionOfPositions (c : WaveguideConfig) (P₁ P₂ : ℝ)
    (qSlot : Fin 2 → ℝ) : Set (ℝ × ℝ) :=
  tdmaRegionOfEndpointRates
    (perUserRate c P₁ (singlePinchBeamformer (qSlot 0)) 0)
    (perUserRate c P₂ (singlePinchBeamformer (qSlot 1)) 1)

/-- Definitional unfolding of `singlePinchTDMARegionOfPositions`. -/
lemma singlePinchTDMARegionOfPositions_def (c : WaveguideConfig) (P₁ P₂ : ℝ)
    (qSlot : Fin 2 → ℝ) :
    singlePinchTDMARegionOfPositions c P₁ P₂ qSlot =
      tdmaRegionOfEndpointRates
        (perUserRate c P₁ (singlePinchBeamformer (qSlot 0)) 0)
        (perUserRate c P₂ (singlePinchBeamformer (qSlot 1)) 1) := rfl

/-- Closed-form single-pinch TDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}}$ obtained by setting $q[k] = x_k$. -/
def singlePinchTDMARegion (c : WaveguideConfig) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  tdmaRegionOfEndpointRates
    (Real.logb 2 (1 + singlePinchMaxSNR c P₁ 0))
    (Real.logb 2 (1 + singlePinchMaxSNR c P₂ 1))

/-- Definitional unfolding of `singlePinchTDMARegion`. -/
lemma singlePinchTDMARegion_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    singlePinchTDMARegion c P₁ P₂ =
      tdmaRegionOfEndpointRates
        (Real.logb 2 (1 + singlePinchMaxSNR c P₁ 0))
        (Real.logb 2 (1 + singlePinchMaxSNR c P₂ 1)) := rfl

/-- At `q₁ = c.userX k`, the single-pinch per-user rate equals
`Real.logb 2 (1 + singlePinchMaxSNR c Pₖ k)`. -/
theorem perUserRate_singlePinch_userX (c : WaveguideConfig) (hη : 0 ≤ c.η) (Pₖ : ℝ) (k : Fin 2) :
    perUserRate c Pₖ (singlePinchBeamformer (c.userX k)) k =
      Real.logb 2 (1 + singlePinchMaxSNR c Pₖ k) := by
  rw [perUserRate_def, normSq_effectiveChannel_singlePinch c hη, singlePinchMaxSNR_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  congr 2
  ring

/-- For any single-pinch coordinate `q₁ : ℝ`, `perUserRate c Pₖ (singlePinchBeamformer q₁) k`
is bounded above by `Real.logb 2 (1 + singlePinchMaxSNR c Pₖ k)`. -/
theorem perUserRate_singlePinch_le_maxSNR {c : WaveguideConfig} (hc : c.IsAdmissible) {Pₖ : ℝ}
    (hP : 0 ≤ Pₖ) (q₁ : ℝ) (k : Fin 2) :
    perUserRate c Pₖ (singlePinchBeamformer q₁) k ≤
      Real.logb 2 (1 + singlePinchMaxSNR c Pₖ k) := by
  rw [← perUserRate_singlePinch_userX c hc.η_pos.le Pₖ k, perUserRate_def, perUserRate_def]
  have hpos : 0 < 1 + Pₖ * ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 / c.σSq := by
    have hnn : 0 ≤ Pₖ * ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 :=
      mul_nonneg hP (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  have hch : ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 ≤
      ‖effectiveChannel c (singlePinchBeamformer (c.userX k)) k‖ ^ 2 := by
    rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
      normSq_effectiveChannel_singlePinch c hc.η_pos.le]
    refine div_le_div_of_nonneg_left hc.η_pos.le (hc.lateralDistSq_add_sq_pos k _) ?_
    linarith [sq_nonneg (c.userX k - q₁)]
  have hmul := mul_le_mul_of_nonneg_left hch hP
  linarith [div_le_div_of_nonneg_right hmul hc.σSq_pos.le]

/-- `singlePinchTDMARegion` coincides with `singlePinchTDMARegionOfPositions` evaluated at the
optimal slot positions `c.userX`. -/
theorem singlePinchTDMARegion_eq_singlePinchTDMARegionOfPositions (c : WaveguideConfig)
    (hη : 0 ≤ c.η) (P₁ P₂ : ℝ) :
    singlePinchTDMARegion c P₁ P₂ = singlePinchTDMARegionOfPositions c P₁ P₂ c.userX := by
  rw [singlePinchTDMARegion_def, singlePinchTDMARegionOfPositions_def,
    perUserRate_singlePinch_userX c hη P₁ 0,
    perUserRate_singlePinch_userX c hη P₂ 1]

/-- `singlePinchTDMARegion` equals the union of `singlePinchTDMARegionOfPositions` over all
per-slot positions in `[c.q₀, c.qₘₐₓ]`. -/
theorem singlePinchTDMARegion_eq_iUnion {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchTDMARegion c P₁ P₂ =
      ⋃ qSlot ∈ {qSlot : Fin 2 → ℝ | ∀ k : Fin 2, qSlot k ∈ Set.Icc c.q₀ c.qₘₐₓ},
        singlePinchTDMARegionOfPositions c P₁ P₂ qSlot := by
  apply Set.Subset.antisymm
  · rw [singlePinchTDMARegion_eq_singlePinchTDMARegionOfPositions c hc.η_pos.le]
    exact Set.subset_biUnion_of_mem fun k ↦ hc.userX_mem_Icc k
  · intro r hr
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
    rcases hr with ⟨qSlot, _, hr_slot⟩
    rw [singlePinchTDMARegionOfPositions_def, mem_tdmaRegionOfEndpointRates_iff] at hr_slot
    rw [singlePinchTDMARegion_def, mem_tdmaRegionOfEndpointRates_iff]
    rcases hr_slot with ⟨ρT, hρT, hr10, hr1, hr20, hr2⟩
    refine ⟨ρT, hρT, hr10, ?_, hr20, ?_⟩
    · exact hr1.trans (mul_le_mul_of_nonneg_left
        (perUserRate_singlePinch_le_maxSNR hc hP₁ (qSlot 0) 0) hρT.1)
    · exact hr2.trans (mul_le_mul_of_nonneg_left
        (perUserRate_singlePinch_le_maxSNR hc hP₂ (qSlot 1) 1) (sub_nonneg.mpr hρT.2))

/-- Convexity of the single-pinch TDMA rate region `singlePinchTDMARegion`. -/
theorem convex_singlePinchTDMARegion (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    Convex ℝ (singlePinchTDMARegion c P₁ P₂) :=
  convex_tdmaRegionOfEndpointRates _ _

/-! ### Single-pinch FDMA rate region (Theorem 2) and region comparison (Theorem 3) -/

/-- Single-pinch FDMA achievable rate $r_1^{\rho_{\mathrm{F}}}(x)$ of user 1. -/
def singlePinchFDMAUserRate₁ (c : WaveguideConfig) (P₁ ρF x : ℝ) : ℝ :=
  fdmaUserRate₁ c P₁ ρF (singlePinchBeamformer x)

/-- Definitional unfolding of `singlePinchFDMAUserRate₁`. -/
lemma singlePinchFDMAUserRate₁_def (c : WaveguideConfig) (P₁ ρF x : ℝ) :
    singlePinchFDMAUserRate₁ c P₁ ρF x =
      fdmaUserRate₁ c P₁ ρF (singlePinchBeamformer x) := rfl

/-- Single-pinch FDMA achievable rate $r_2^{\rho_{\mathrm{F}}}(x)$ of user 2. -/
def singlePinchFDMAUserRate₂ (c : WaveguideConfig) (P₂ ρF x : ℝ) : ℝ :=
  fdmaUserRate₂ c P₂ ρF (singlePinchBeamformer x)

/-- Definitional unfolding of `singlePinchFDMAUserRate₂`. -/
lemma singlePinchFDMAUserRate₂_def (c : WaveguideConfig) (P₂ ρF x : ℝ) :
    singlePinchFDMAUserRate₂ c P₂ ρF x =
      fdmaUserRate₂ c P₂ ρF (singlePinchBeamformer x) := rfl

/-- Fixed-position single-pinch FDMA achievable rate region
$\mathcal{R}_{\mathrm{F}}^{\mathrm{U}}(q_1)$. -/
def singlePinchSpecificFDMARegion (c : WaveguideConfig) (P₁ P₂ q₁ : ℝ) : Set (ℝ × ℝ) :=
  specificFDMARegion c P₁ P₂ (singlePinchBeamformer q₁)

/-- Definitional unfolding of `singlePinchSpecificFDMARegion`. -/
lemma singlePinchSpecificFDMARegion_def (c : WaveguideConfig) (P₁ P₂ q₁ : ℝ) :
    singlePinchSpecificFDMARegion c P₁ P₂ q₁ =
      specificFDMARegion c P₁ P₂ (singlePinchBeamformer q₁) := rfl

/-- Overall single-pinch FDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}} =
\mathrm{Conv}(\bigcup_{q_1 \in [x_1, x_2]} \mathcal{R}_{\mathrm{F}}^{\mathrm{U}}(q_1))$. -/
def singlePinchFDMARegion (c : WaveguideConfig) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (⋃ q₁ ∈ Set.Icc c.x₁ c.x₂, singlePinchSpecificFDMARegion c P₁ P₂ q₁)

/-- Definitional unfolding of `singlePinchFDMARegion`. -/
lemma singlePinchFDMARegion_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    singlePinchFDMARegion c P₁ P₂ =
      convexHull ℝ (⋃ q₁ ∈ Set.Icc c.x₁ c.x₂, singlePinchSpecificFDMARegion c P₁ P₂ q₁) := rfl

/-- Clamping any single-pinch coordinate `q₁` onto `[c.x₁, c.x₂]` enlarges the fixed-position
single-pinch FDMA rate region when `c` is admissible and `0 ≤ P₁`, `0 ≤ P₂`. -/
theorem singlePinchSpecificFDMARegion_subset_clamp {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (q₁ : ℝ) :
    singlePinchSpecificFDMARegion c P₁ P₂ q₁ ⊆
      singlePinchSpecificFDMARegion c P₁ P₂ (max c.x₁ (min c.x₂ q₁)) := by
  intro r hr
  rw [singlePinchSpecificFDMARegion_def, mem_specificFDMARegion_iff] at hr ⊢
  rcases hr with ⟨ρF, hρ, hr10, hr1, hr20, hr2⟩
  refine ⟨ρF, hρ, hr10, hr1.trans ?_, hr20, hr2.trans ?_⟩
  · rcases hρ.1.eq_or_lt with rfl | hρ_pos
    · simp
    · rw [fdmaUserRate₁_def, fdmaUserRate₁_def]
      refine mul_le_mul_of_nonneg_left ?_ hρ.1
      have hden_pos : 0 < ρF * c.σSq := mul_pos hρ_pos hc.σSq_pos
      have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer q₁) 0‖ ^ 2 :=
        mul_nonneg hP₁ (sq_nonneg _)
      have hpos : 0 < 1 + P₁ * ‖effectiveChannel c (singlePinchBeamformer q₁) 0‖ ^ 2 /
          (ρF * c.σSq) := by linarith [div_nonneg hnn hden_pos.le]
      apply Real.logb_le_logb_of_le (by norm_num) hpos
      have hch := mul_le_mul_of_nonneg_left (normSq_effectiveChannel_singlePinch_le_clamp hc q₁ 0)
        hP₁
      linarith [div_le_div_of_nonneg_right hch hden_pos.le]
  · have h1ρ : 0 ≤ 1 - ρF := sub_nonneg.mpr hρ.2
    rcases h1ρ.eq_or_lt with h0 | h1ρ_pos
    · simp [← h0, fdmaUserRate₂_def]
    · rw [fdmaUserRate₂_def, fdmaUserRate₂_def]
      refine mul_le_mul_of_nonneg_left ?_ h1ρ
      have hden_pos : 0 < (1 - ρF) * c.σSq := mul_pos h1ρ_pos hc.σSq_pos
      have hnn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer q₁) 1‖ ^ 2 :=
        mul_nonneg hP₂ (sq_nonneg _)
      have hpos : 0 < 1 + P₂ * ‖effectiveChannel c (singlePinchBeamformer q₁) 1‖ ^ 2 /
          ((1 - ρF) * c.σSq) := by linarith [div_nonneg hnn hden_pos.le]
      apply Real.logb_le_logb_of_le (by norm_num) hpos
      have hch := mul_le_mul_of_nonneg_left (normSq_effectiveChannel_singlePinch_le_clamp hc q₁ 1)
        hP₂
      linarith [div_le_div_of_nonneg_right hch hden_pos.le]

/-- Clamping interval reduction for the single-pinch FDMA rate region: taking the convex hull over
all waveguide coordinates `q₁ ∈ [c.q₀, c.qₘₐₓ]` coincides with `singlePinchFDMARegion` over
`[c.x₁, c.x₂]`. -/
theorem singlePinchFDMARegion_eq_convexHull_Icc {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchFDMARegion c P₁ P₂ =
      convexHull ℝ (⋃ q₁ ∈ Set.Icc c.q₀ c.qₘₐₓ, singlePinchSpecificFDMARegion c P₁ P₂ q₁) := by
  rw [singlePinchFDMARegion_def]
  apply Set.Subset.antisymm
  · refine convexHull_mono ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr ⊢
    rcases hr with ⟨q₁, hq₁, hrq⟩
    exact ⟨q₁, ⟨hc.q₀_le_x₁.trans hq₁.1, hq₁.2.trans hc.x₂_le_qₘₐₓ⟩, hrq⟩
  · refine convexHull_mono ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr ⊢
    rcases hr with ⟨q₁, _, hrq⟩
    exact ⟨max c.x₁ (min c.x₂ q₁), clamp_mem_userIcc hc q₁,
      singlePinchSpecificFDMARegion_subset_clamp hc hP₁ hP₂ q₁ hrq⟩

/-- `singlePinchFDMAUserRate₁` is antitone on `[c.x₁, c.x₂]` when `0 ≤ P₁` and `0 ≤ ρF`. -/
theorem antitoneOn_singlePinchFDMAUserRate₁ {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ ρF : ℝ} (hP₁ : 0 ≤ P₁) (hρ : 0 ≤ ρF) :
    AntitoneOn (singlePinchFDMAUserRate₁ c P₁ ρF) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFDMAUserRate₁_def, singlePinchFDMAUserRate₁_def, fdmaUserRate₁_def,
    fdmaUserRate₁_def]
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  · refine mul_le_mul_of_nonneg_left ?_ hρ
    have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 ≤
        P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (normSq_singlePinch_zero_antitoneOn hc hx hy hxy) hP₁
    have hden_pos : 0 < ρF * c.σSq := mul_pos hρ_pos hc.σSq_pos
    have harg_pos : 0 < 1 + P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 /
        (ρF * c.σSq) := by
      have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
        mul_nonneg hP₁ (sq_nonneg _)
      linarith [div_nonneg hnn hden_pos.le]
    apply Real.logb_le_logb_of_le (by norm_num) harg_pos
    linarith [div_le_div_of_nonneg_right hnum hden_pos.le]

/-- `singlePinchFDMAUserRate₂` is monotone on `[c.x₁, c.x₂]` when `0 ≤ P₂` and `ρF ≤ 1`. -/
theorem monotoneOn_singlePinchFDMAUserRate₂ {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₂ ρF : ℝ} (hP₂ : 0 ≤ P₂) (hρ : ρF ≤ 1) :
    MonotoneOn (singlePinchFDMAUserRate₂ c P₂ ρF) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFDMAUserRate₂_def, singlePinchFDMAUserRate₂_def, fdmaUserRate₂_def,
    fdmaUserRate₂_def]
  have h1ρ : 0 ≤ 1 - ρF := sub_nonneg.mpr hρ
  rcases h1ρ.eq_or_lt with h0 | h1ρ_pos
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left ?_ h1ρ
    have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 ≤
        P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (normSq_singlePinch_one_monotoneOn hc hx hy hxy) hP₂
    have hden_pos : 0 < (1 - ρF) * c.σSq := mul_pos h1ρ_pos hc.σSq_pos
    have harg_pos : 0 < 1 + P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 /
        ((1 - ρF) * c.σSq) := by
      have hnn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
        mul_nonneg hP₂ (sq_nonneg _)
      linarith [div_nonneg hnn hden_pos.le]
    apply Real.logb_le_logb_of_le (by norm_num) harg_pos
    linarith [div_le_div_of_nonneg_right hnum hden_pos.le]

/-- `singlePinchFDMAUserRate₁` is strictly antitone on `[c.x₁, c.x₂]` when `0 < P₁` and
`0 < ρF`. -/
theorem strictAntiOn_singlePinchFDMAUserRate₁ {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ ρF : ℝ} (hP₁ : 0 < P₁) (hρ : 0 < ρF) :
    StrictAntiOn (singlePinchFDMAUserRate₁ c P₁ ρF) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFDMAUserRate₁_def, singlePinchFDMAUserRate₁_def, fdmaUserRate₁_def,
    fdmaUserRate₁_def]
  refine mul_lt_mul_of_pos_left ?_ hρ
  have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 <
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_zero_strictAntiOn hc hx hy hxy) hP₁
  have hden_pos : 0 < ρF * c.σSq := mul_pos hρ hc.σSq_pos
  have harg_pos : 0 < 1 + P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 /
      (ρF * c.σSq) := by
    have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
      mul_nonneg hP₁.le (sq_nonneg _)
    linarith [div_nonneg hnn hden_pos.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos
    (by linarith [div_lt_div_of_pos_right hnum hden_pos])

/-- `singlePinchFDMAUserRate₂` is strictly monotone on `[c.x₁, c.x₂]` when `0 < P₂` and
`ρF < 1`. -/
theorem strictMonoOn_singlePinchFDMAUserRate₂ {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₂ ρF : ℝ} (hP₂ : 0 < P₂) (hρ : ρF < 1) :
    StrictMonoOn (singlePinchFDMAUserRate₂ c P₂ ρF) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFDMAUserRate₂_def, singlePinchFDMAUserRate₂_def, fdmaUserRate₂_def,
    fdmaUserRate₂_def]
  have h1ρ : 0 < 1 - ρF := sub_pos.mpr hρ
  refine mul_lt_mul_of_pos_left ?_ h1ρ
  have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 <
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_one_strictMonoOn hc hx hy hxy) hP₂
  have hden_pos : 0 < (1 - ρF) * c.σSq := mul_pos h1ρ hc.σSq_pos
  have harg_pos : 0 < 1 + P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 /
      ((1 - ρF) * c.σSq) := by
    have hnn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
      mul_nonneg hP₂.le (sq_nonneg _)
    linarith [div_nonneg hnn hden_pos.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos
    (by linarith [div_lt_div_of_pos_right hnum hden_pos])

/-- Feasibility predicate for the single-pinch FDMA rate-profile problem on `[c.x₁, c.x₂]`. -/
def IsSinglePinchFDMARateProfileFeasible (c : WaveguideConfig) (P₁ P₂ ρF αF q₁ R : ℝ) : Prop :=
  q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
    αF * R ≤ singlePinchFDMAUserRate₁ c P₁ ρF q₁ ∧
    (1 - αF) * R ≤ singlePinchFDMAUserRate₂ c P₂ ρF q₁

/-- Definitional unfolding of `IsSinglePinchFDMARateProfileFeasible`. -/
lemma isSinglePinchFDMARateProfileFeasible_def (c : WaveguideConfig) (P₁ P₂ ρF αF q₁ R : ℝ) :
    IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R ↔
      q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
        αF * R ≤ singlePinchFDMAUserRate₁ c P₁ ρF q₁ ∧
        (1 - αF) * R ≤ singlePinchFDMAUserRate₂ c P₂ ρF q₁ := Iff.rfl

/-- Equivalence characterization of `IsSinglePinchFDMARateProfileFeasible`. -/
@[simp, grind =] theorem isSinglePinchFDMARateProfileFeasible_iff (c : WaveguideConfig)
    (P₁ P₂ ρF αF q₁ R : ℝ) :
    IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R ↔
      q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
        αF * R ≤ singlePinchFDMAUserRate₁ c P₁ ρF q₁ ∧
        (1 - αF) * R ≤ singlePinchFDMAUserRate₂ c P₂ ρF q₁ := Iff.rfl

/-- Optimality predicate for the single-pinch FDMA rate-profile problem on `[c.x₁, c.x₂]`. -/
def IsSinglePinchFDMARateProfileOptimal (c : WaveguideConfig) (P₁ P₂ ρF αF q₁ R : ℝ) : Prop :=
  IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R ∧
    ∀ q₁' R' : ℝ, IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁' R' → R' ≤ R

/-- Definitional unfolding of `IsSinglePinchFDMARateProfileOptimal`. -/
lemma isSinglePinchFDMARateProfileOptimal_def (c : WaveguideConfig) (P₁ P₂ ρF αF q₁ R : ℝ) :
    IsSinglePinchFDMARateProfileOptimal c P₁ P₂ ρF αF q₁ R ↔
      IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R ∧
        ∀ q₁' R' : ℝ, IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁' R' → R' ≤ R :=
  Iff.rfl

/-- Equivalence characterization of `IsSinglePinchFDMARateProfileOptimal`. -/
@[simp, grind =] theorem isSinglePinchFDMARateProfileOptimal_iff (c : WaveguideConfig)
    (P₁ P₂ ρF αF q₁ R : ℝ) :
    IsSinglePinchFDMARateProfileOptimal c P₁ P₂ ρF αF q₁ R ↔
      IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R ∧
        ∀ q₁' R' : ℝ, IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁' R' → R' ≤ R :=
  Iff.rfl

/-- Closed-form optimal antenna position $q_{\alpha_{\mathrm{F}}}^{\rho_{\mathrm{F}}}$ solving
the single-pinch FDMA rate-profile problem for `ρF ∈ [0, 1]` and `αF ∈ [0, 1]`. -/
noncomputable def singlePinchFDMAOptPos (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1)
    (αF : ℝ) : ℝ :=
  if hα0 : αF ≤ 0 then c.x₂
  else if hα1 : 1 ≤ αF then c.x₁
  else
    let hα : αF ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
    argmaxMinAntitoneMonotone hc.x₁_le_x₂
      (fun x ↦ αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF x)
      (fun x ↦ (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF x)
      ((continuous_const.mul
        ((continuous_fdmaUserRate₁ c hc.d_pos hc.σSq_pos hP₁ hρ.1).comp
           continuous_singlePinchBeamformer)).continuousOn)
      ((continuous_const.mul
        ((continuous_fdmaUserRate₂ c hc.d_pos hc.σSq_pos hP₂ hρ.2).comp
          continuous_singlePinchBeamformer)).continuousOn)
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (antitoneOn_singlePinchFDMAUserRate₁ hc hP₁ hρ.1 hx hy hxy)
        (inv_nonneg.mpr hα.1.le))
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (monotoneOn_singlePinchFDMAUserRate₂ hc hP₂ hρ.2 hx hy hxy)
        (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))

/-- Definitional unfolding of `singlePinchFDMAOptPos`. -/
lemma singlePinchFDMAOptPos_def (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1)
    (αF : ℝ) :
    singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF =
      if hα0 : αF ≤ 0 then c.x₂
      else if hα1 : 1 ≤ αF then c.x₁
      else
        let hα : αF ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
        argmaxMinAntitoneMonotone hc.x₁_le_x₂
          (fun x ↦ αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF x)
          (fun x ↦ (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF x)
          ((continuous_const.mul
            ((continuous_fdmaUserRate₁ c hc.d_pos hc.σSq_pos hP₁ hρ.1).comp
               continuous_singlePinchBeamformer)).continuousOn)
          ((continuous_const.mul
            ((continuous_fdmaUserRate₂ c hc.d_pos hc.σSq_pos hP₂ hρ.2).comp
              continuous_singlePinchBeamformer)).continuousOn)
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (antitoneOn_singlePinchFDMAUserRate₁ hc hP₁ hρ.1 hx hy hxy)
            (inv_nonneg.mpr hα.1.le))
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (monotoneOn_singlePinchFDMAUserRate₂ hc hP₂ hρ.2 hx hy hxy)
            (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))) := rfl

/-- `singlePinchFDMAOptPos` always lies in `[c.x₁, c.x₂]`. -/
theorem singlePinchFDMAOptPos_mem_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1) (αF : ℝ) :
    singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF ∈ Set.Icc c.x₁ c.x₂ := by
  dsimp only [singlePinchFDMAOptPos]
  split_ifs
  · exact ⟨hc.x₁_le_x₂, le_rfl⟩
  · exact ⟨le_rfl, hc.x₁_le_x₂⟩
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).1

/-- First closed-form branch of `singlePinchFDMAOptPos` for `αF ∈ (0, 1)`: when
$(1 - \alpha_{\mathrm{F}})^{-1} r_2^{\rho_{\mathrm{F}}}(x_1) > \alpha_{\mathrm{F}}^{-1}
r_1^{\rho_{\mathrm{F}}}(x_1)$, the optimal position is `c.x₁`. -/
theorem singlePinchFDMAOptPos_eq_x₁_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1)
    {αF : ℝ} (hα : αF ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF c.x₁ >
      αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF c.x₁) :
    singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF = c.x₁ := by
  dsimp only [singlePinchFDMAOptPos]; split_ifs with h0 h1
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.1 hgt

/-- Second closed-form branch of `singlePinchFDMAOptPos` for `αF ∈ (0, 1)`: when
$\alpha_{\mathrm{F}}^{-1} r_1^{\rho_{\mathrm{F}}}(x_2) >
(1 - \alpha_{\mathrm{F}})^{-1} r_2^{\rho_{\mathrm{F}}}(x_2)$, the optimal position is `c.x₂`. -/
theorem singlePinchFDMAOptPos_eq_x₂_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1)
    {αF : ℝ} (hα : αF ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF c.x₂ >
      (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF c.x₂) :
    singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF = c.x₂ := by
  dsimp only [singlePinchFDMAOptPos]; split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.2.1 hgt

/-- Interior equalization branch of `singlePinchFDMAOptPos` for `αF ∈ (0, 1)`: when neither
endpoint branch holds, `singlePinchFDMAOptPos` solves
$(1 - \alpha_{\mathrm{F}})^{-1} r_2^{\rho_{\mathrm{F}}}(x) = \alpha_{\mathrm{F}}^{-1}
r_1^{\rho_{\mathrm{F}}}(x)$ on `[c.x₁, c.x₂]`. -/
theorem singlePinchFDMAOptPos_eq_of_else (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1)
    {αF : ℝ} (hα : αF ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : ¬ ((1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF c.x₁ >
      αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF c.x₁))
    (h2 : ¬ (αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF c.x₂ >
      (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF c.x₂)) :
    (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF
        (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF) =
      αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF
        (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF) := by
  dsimp only [singlePinchFDMAOptPos]; split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec hc.x₁_le_x₂
      (fun x ↦ αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF x)
      (fun x ↦ (1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF x) _ _ _ _).2.2.2.1 h1 h2

/-- Uniqueness of the interior crossing point $x_{\alpha_{\mathrm{F}}}^{\rho_{\mathrm{F}}} \in
[x_1, x_2]$ solving $\frac{1}{1 - \alpha_{\mathrm{F}}} r_2^{\rho_{\mathrm{F}}}(x) =
\frac{1}{\alpha_{\mathrm{F}}} r_1^{\rho_{\mathrm{F}}}(x)$ for `0 < P₁`, `0 < P₂`,
`ρF ∈ (0, 1)`, and `αF ∈ (0, 1)`. -/
theorem singlePinchFDMAOptPos_crossing_unique (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ ρF αF : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hρ : ρF ∈ Set.Ioo (0 : ℝ) 1) (hα : αF ∈ Set.Ioo (0 : ℝ) 1) {x y : ℝ}
    (hx : x ∈ Set.Icc c.x₁ c.x₂) (hy : y ∈ Set.Icc c.x₁ c.x₂)
    (heqx : (1 / (1 - αF)) * singlePinchFDMAUserRate₂ c P₂ ρF x =
      (1 / αF) * singlePinchFDMAUserRate₁ c P₁ ρF x)
    (heqy : (1 / (1 - αF)) * singlePinchFDMAUserRate₂ c P₂ ρF y =
      (1 / αF) * singlePinchFDMAUserRate₁ c P₁ ρF y) :
    x = y :=
  strictAnti_strictMono_crossing_unique
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictAntiOn_singlePinchFDMAUserRate₁ hc hP₁ hρ.1 hx' hy' hxy)
      (one_div_pos.mpr hα.1))
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictMonoOn_singlePinchFDMAUserRate₂ hc hP₂ hρ.2 hx' hy' hxy)
      (one_div_pos.mpr (sub_pos.mpr hα.2)))
    hx hy heqx heqy

/-- Any crossing point `x ∈ [c.x₁, c.x₂]` of the FDMA rate-profile equation with `0 < P₁`,
`0 < P₂`, `ρF ∈ (0, 1)`, and `αF ∈ (0, 1)` coincides with `singlePinchFDMAOptPos`. -/
theorem eq_singlePinchFDMAOptPos_of_crossing (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ ρF αF : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hρ : ρF ∈ Set.Ioo (0 : ℝ) 1) (hα : αF ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc c.x₁ c.x₂)
    (heq : (1 / (1 - αF)) * singlePinchFDMAUserRate₂ c P₂ ρF x =
      (1 / αF) * singlePinchFDMAUserRate₁ c P₁ ρF x) :
    x = singlePinchFDMAOptPos c hc hP₁.le hP₂.le ⟨hρ.1.le, hρ.2.le⟩ αF := by
  have hend := not_endpoint_gt_of_crossing hc.x₁_le_x₂
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_singlePinchFDMAUserRate₁ hc hP₁.le hρ.1.le hx' hy' hxy)
      (inv_nonneg.mpr hα.1.le))
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_singlePinchFDMAUserRate₂ hc hP₂.le hρ.2.le hx' hy' hxy)
      (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))
    hx (by simpa only [one_div] using heq)
  have hopt_eq := singlePinchFDMAOptPos_eq_of_else c hc hP₁.le hP₂.le
    ⟨hρ.1.le, hρ.2.le⟩ hα hend.1 hend.2
  simp only [← one_div] at hopt_eq
  exact singlePinchFDMAOptPos_crossing_unique c hc hP₁ hP₂ hρ hα hx
    (singlePinchFDMAOptPos_mem_Icc c hc hP₁.le hP₂.le ⟨hρ.1.le, hρ.2.le⟩ αF) heq hopt_eq

/-- Optimality of `singlePinchFDMAOptPos` for the single-pinch FDMA rate-profile problem across
all `ρF ∈ [0, 1]` and `αF ∈ [0, 1]`. -/
theorem isSinglePinchFDMARateProfileOptimal_singlePinchFDMAOptPos (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    {ρF : ℝ} (hρ : ρF ∈ Set.Icc (0 : ℝ) 1) {αF : ℝ} (hα : αF ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ROpt : ℝ, IsSinglePinchFDMARateProfileOptimal c P₁ P₂ ρF αF
      (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF) ROpt := by
  have hmem := singlePinchFDMAOptPos_mem_Icc c hc hP₁ hP₂ hρ αF
  have h1nn : ∀ x : ℝ, 0 ≤ singlePinchFDMAUserRate₁ c P₁ ρF x := fun _ ↦
    fdmaUserRate₁_nonneg c hP₁ hρ.1 hc.σSq_pos _
  have h2nn : ∀ x : ℝ, 0 ≤ singlePinchFDMAUserRate₂ c P₂ ρF x := fun _ ↦
    fdmaUserRate₂_nonneg c hP₂ hρ.2 hc.σSq_pos _
  rcases hα.1.eq_or_lt with rfl | h0
  · refine ⟨singlePinchFDMAUserRate₂ c P₂ ρF (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ 0), ?_, ?_⟩
    · rw [isSinglePinchFDMARateProfileFeasible_iff]
      exact ⟨hmem, h2nn _, by simpa using h1nn _, by linarith⟩
    · intro q' R' hfeas'
      rw [isSinglePinchFDMARateProfileFeasible_iff] at hfeas'
      have h2 : R' ≤ singlePinchFDMAUserRate₂ c P₂ ρF q' := by linarith [hfeas'.2.2.2]
      have heq : singlePinchFDMAOptPos c hc hP₁ hP₂ hρ 0 = c.x₂ := by
        dsimp only [singlePinchFDMAOptPos]; split_ifs with h0 h1
        · rfl
        · norm_num at h1
        · exact False.elim (h0 le_rfl)
      rw [heq]
      exact h2.trans (monotoneOn_singlePinchFDMAUserRate₂ hc hP₂ hρ.2 hfeas'.1
        ⟨hc.x₁_le_x₂, le_rfl⟩ hfeas'.1.2)
  · rcases hα.2.eq_or_lt with rfl | h1
    · refine ⟨singlePinchFDMAUserRate₁ c P₁ ρF (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ 1), ?_, ?_⟩
      · rw [isSinglePinchFDMARateProfileFeasible_iff]
        exact ⟨hmem, h1nn _, by linarith, by simpa using h2nn _⟩
      · intro q' R' hfeas'
        rw [isSinglePinchFDMARateProfileFeasible_iff] at hfeas'
        have h1' : R' ≤ singlePinchFDMAUserRate₁ c P₁ ρF q' := by linarith [hfeas'.2.2.1]
        have heq : singlePinchFDMAOptPos c hc hP₁ hP₂ hρ 1 = c.x₁ := by
          dsimp only [singlePinchFDMAOptPos]; split_ifs with h0 h1
          · norm_num at h0
          · rfl
          · exact False.elim (h1 le_rfl)
        rw [heq]
        exact h1'.trans (antitoneOn_singlePinchFDMAUserRate₁ hc hP₁ hρ.1
          ⟨le_rfl, hc.x₁_le_x₂⟩ hfeas'.1 hfeas'.1.1)
    · have hαIoo : αF ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
      have h1α : 0 < 1 - αF := sub_pos.mpr h1
      set qOpt := singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF
      set ROpt := min (αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF qOpt)
        ((1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF qOpt)
      have hROpt_nn : 0 ≤ ROpt := le_min
        (mul_nonneg (inv_nonneg.mpr h0.le) (h1nn _)) (mul_nonneg (inv_nonneg.mpr h1α.le) (h2nn _))
      refine ⟨ROpt, ?_, ?_⟩
      · rw [isSinglePinchFDMARateProfileFeasible_iff, ← le_inv_mul_iff₀ h0, ← le_inv_mul_iff₀ h1α]
        exact ⟨hmem, hROpt_nn, min_le_left _ _, min_le_right _ _⟩
      · intro q' R' hfeas'
        rw [isSinglePinchFDMARateProfileFeasible_iff, ← le_inv_mul_iff₀ h0, ← le_inv_mul_iff₀ h1α]
          at hfeas'
        have hmax : IsMaxOn (fun x ↦ min (αF⁻¹ * singlePinchFDMAUserRate₁ c P₁ ρF x)
            ((1 - αF)⁻¹ * singlePinchFDMAUserRate₂ c P₂ ρF x)) (Set.Icc c.x₁ c.x₂) qOpt := by
          dsimp only [qOpt, singlePinchFDMAOptPos]; split_ifs with h0' h1'
          · linarith [hαIoo.1]
          · linarith [hαIoo.2]
          · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.2.2.2
        exact (le_min hfeas'.2.2.1 hfeas'.2.2.2).trans (hmax hfeas'.1)

/-- Closed-form rate-profile characterization of the single-pinch FDMA achievable rate region
$\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}$. -/
theorem singlePinchFDMARegion_eq_convexHull_closedForm (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchFDMARegion c P₁ P₂ =
      convexHull ℝ
        (⋃ (ρF : ℝ) (hρ : ρF ∈ Set.Icc (0 : ℝ) 1), ⋃ αF ∈ Set.Icc (0 : ℝ) 1,
          fdmaBox c P₁ P₂ ρF
            (singlePinchBeamformer (singlePinchFDMAOptPos c hc hP₁ hP₂ hρ αF))) := by
  rw [singlePinchFDMARegion_def]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨q₁, hq₁, hrq⟩
    rw [singlePinchSpecificFDMARegion_def, mem_specificFDMARegion_iff] at hrq
    rcases hrq with ⟨ρF, hρ, hr10, hr1, hr20, hr2⟩
    by_cases hsum0 : r.1 + r.2 = 0
    · have hr1_eq : r.1 = 0 := by linarith
      have hr2_eq : r.2 = 0 := by linarith
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      refine ⟨ρF, hρ, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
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
      have hfeas : IsSinglePinchFDMARateProfileFeasible c P₁ P₂ ρF αF q₁ R :=
        ⟨hq₁, hsum_pos.le, hαR.symm ▸ hr1, h1αR.symm ▸ hr2⟩
      rcases isSinglePinchFDMARateProfileOptimal_singlePinchFDMAOptPos c hc hP₁ hP₂ hρ hα_mem
        with ⟨ROpt, hopt_feas, hopt_max⟩
      have hR_le : R ≤ ROpt := hopt_max q₁ R hfeas
      rw [isSinglePinchFDMARateProfileFeasible_iff] at hopt_feas
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      refine ⟨ρF, hρ, αF, hα_mem, ?_⟩
      rw [mem_fdmaBox_iff]
      refine ⟨hr10, ?_, hr20, ?_⟩
      · have h1 : αF * R ≤ αF * ROpt := mul_le_mul_of_nonneg_left hR_le hα0
        rw [singlePinchFDMAUserRate₁_def] at hopt_feas; linarith [hαR, hopt_feas.2.2.1]
      · have h2 : (1 - αF) * R ≤ (1 - αF) * ROpt :=
          mul_le_mul_of_nonneg_left hR_le (sub_nonneg.mpr hα1)
        rw [singlePinchFDMAUserRate₂_def] at hopt_feas; linarith [h1αR, hopt_feas.2.2.2]
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr; simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨ρF, hρ, αF, _, hrbox⟩
    refine subset_convexHull ℝ _ (Set.mem_biUnion
      (singlePinchFDMAOptPos_mem_Icc c hc hP₁ hP₂ hρ αF) ?_)
    rw [singlePinchSpecificFDMARegion_def, specificFDMARegion_def]
    exact Set.mem_biUnion hρ hrbox

/-- Appendix C Eq. (64): the single-pinch TDMA rate region is contained in the convex hull of
the union of the two endpoint FDMA rate regions at `c.x₁` and `c.x₂`:
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq \mathrm{Conv}(
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}(x_1) \cup
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}(x_2))$. -/
theorem singlePinchTDMARegion_subset_convexHull_fdma_endpoints {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchTDMARegion c P₁ P₂ ⊆
      convexHull ℝ
        (singlePinchSpecificFDMARegion c P₁ P₂ c.x₁ ∪
          singlePinchSpecificFDMARegion c P₁ P₂ c.x₂) := by
  rw [singlePinchTDMARegion_eq_singlePinchTDMARegionOfPositions c hc.η_pos.le,
    singlePinchTDMARegionOfPositions_def, WaveguideConfig.userX_zero, WaveguideConfig.userX_one]
  have hsub := tdmaRegionOfEndpointRates_subset_convexHull_fdma c hP₁ hP₂ hc.σSq_pos
    {singlePinchBeamformer c.x₁, singlePinchBeamformer c.x₂}
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  refine hsub.trans (convexHull_mono ?_)
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop] at hr
  rcases hr with ⟨q, rfl | rfl, hrq⟩
  · exact Or.inl hrq
  · exact Or.inr hrq

/-- For any admissible configuration and nonnegative transmit powers, the single-pinch TDMA rate
region is contained in the single-pinch FDMA rate region:
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}$. -/
theorem singlePinchTDMARegion_subset_singlePinchFDMARegion {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchTDMARegion c P₁ P₂ ⊆ singlePinchFDMARegion c P₁ P₂ := by
  refine (singlePinchTDMARegion_subset_convexHull_fdma_endpoints hc hP₁ hP₂).trans ?_
  rw [singlePinchFDMARegion_def]
  refine convexHull_mono (Set.union_subset ?_ ?_)
  · exact Set.subset_biUnion_of_mem (u := fun q₁ ↦ singlePinchSpecificFDMARegion c P₁ P₂ q₁)
      ⟨le_rfl, hc.x₁_le_x₂⟩
  · exact Set.subset_biUnion_of_mem (u := fun q₁ ↦ singlePinchSpecificFDMARegion c P₁ P₂ q₁)
      ⟨hc.x₁_le_x₂, le_rfl⟩

/-- The single-pinch FDMA achievable rate region is contained in the single-pinch uplink capacity
region: $\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}} \subseteq
\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$. -/
theorem singlePinchFDMARegion_subset_uplinkCapacityRegion_single {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchFDMARegion c P₁ P₂ ⊆ uplinkCapacityRegion c 1 P₁ P₂ := by
  rw [singlePinchFDMARegion_def, uplinkCapacityRegion_single_eq_convexHull_userIcc hc hP₁ hP₂]
  refine convexHull_mono ?_
  intro r hr; simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr ⊢
  rcases hr with ⟨q₁, hq₁, hrq⟩
  exact ⟨q₁, hq₁, specificFDMARegion_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hc.σSq_pos _ hrq⟩

/-- Full single-pinch uplink inclusion chain:
$\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq
\mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$
alongside $\mathcal{C}_{\mathrm{f}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$. -/
theorem singlePinch_region_inclusion_chain {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    singlePinchTDMARegion c P₁ P₂ ⊆ singlePinchFDMARegion c P₁ P₂ ∧
      singlePinchFDMARegion c P₁ P₂ ⊆ uplinkCapacityRegion c 1 P₁ P₂ ∧
      fixedCapacityRegion c P₁ P₂ ⊆ uplinkCapacityRegion c 1 P₁ P₂ :=
  ⟨singlePinchTDMARegion_subset_singlePinchFDMARegion hc hP₁ hP₂,
    singlePinchFDMARegion_subset_uplinkCapacityRegion_single hc hP₁ hP₂,
    fixedCapacityRegion_subset_uplinkCapacityRegion_single hc P₁ P₂⟩

end Papers.arxiv_2506_14298

end
